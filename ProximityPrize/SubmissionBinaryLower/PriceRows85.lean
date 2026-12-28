import ProximityPrize.SubmissionBinaryLower.QTree74
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
structure Site74 where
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
def coords (z:Site74) : List ℚ := [z.JB,z.back,z.boost,z.cash,z.cr,z.db,z.dt,z.du,z.g,z.ix,z.j,z.joint,z.l,z.mix,z.sl,z.sr,z.trial,z.x1,z.x10,z.x11,z.x12,z.x13,z.x14,z.x15,z.x16,z.x17,z.x18,z.x19,z.x20,z.x23,z.x27,z.x4,z.x5,z.x6,z.x8,z.x9,z.xr]
def R0 : R := (q (a (k (-1319327169190016)) (a (m 84921040 (v 1)) (a (m 7665929200 (v 5)) (a (m 1850840640 (v 6)) (a (m (-4263474240) (v 7)) (a (m (-20840000000) (v 8)) (a (m 6793683200 (v 9)) (a (m 18059411353 (v 10)) (a (m 12200000000 (v 12)) (a (m 4178553200 (v 17)) (a (m 2717975113 (v 31)) (a (m 4976208520 (v 32)) (m (-5074039447) (v 33)))))))))))))))
def F0 (z:Site74) : Prop := holds (coords z) R0
def R1 : R := (q (a (k (-1288524809476992)) (a (m 87101680 (v 1)) (a (m 7862777960 (v 5)) (a (m 2103794880 (v 6)) (a (m (-4167526080) (v 7)) (a (m (-20840000000) (v 8)) (a (m 6968134400 (v 9)) (a (m 19906763251 (v 10)) (a (m 12200000000 (v 12)) (a (m 4080424400 (v 17)) (a (m 2577184851 (v 31)) (a (m 2789394400 (v 32)) (m (-4978354149) (v 33)))))))))))))))
def F1 (z:Site74) : Prop := holds (coords z) R1
def R2 : R := (q (a (k (-1204760589236608)) (a (m 93175120 (v 1)) (a (m 8411034840 (v 5)) (a (m 2808313920 (v 6)) (a (m (-3900294720) (v 7)) (a (m (-20840000000) (v 8)) (a (m 7454009600 (v 9)) (a (m 17745870769 (v 10)) (a (m 12200000000 (v 12)) (a (m 3807119600 (v 17)) (a (m 2173094689 (v 31)) (a (m 3814346440 (v 32)) (m (-4687838271) (v 33)))))))))))))))
def F2 (z:Site74) : Prop := holds (coords z) R2
def R3 : R := (q (a (k (-1114614926107264)) (a (m 99921360 (v 1)) (a (m 9020027000 (v 5)) (a (m 3590877760 (v 6)) (a (m (-3603460160) (v 7)) (a (m (-20840000000) (v 8)) (a (m 7993708800 (v 9)) (a (m 17109353017 (v 10)) (a (m 12200000000 (v 12)) (a (m 3503538800 (v 17)) (a (m 1729438377 (v 31)) (a (m 2868127840 (v 32)) (m (-4375527543) (v 33)))))))))))))))
def F3 (z:Site74) : Prop := holds (coords z) R3
def R4 : R := (q (a (k (-694898683324928)) (a (m 40019120 (v 1)) (a (m 3612576080 (v 5)) (a (m 642217920 (v 6)) (a (m (-2239158720) (v 7)) (a (m (-10420000000) (v 8)) (a (m 3201529600 (v 9)) (a (m 8962773259 (v 10)) (a (m 3800000000 (v 12)) (a (m 2199139600 (v 17)) (a (m 2739462679 (v 31)) (a (m 2836964300 (v 32)) (m (-2657615581) (v 33)))))))))))))))
def F4 (z:Site74) : Prop := holds (coords z) R4
def R5 : R := (q (a (k (-694898035324928)) (a (m 40019120 (v 1)) (a (m 3612576080 (v 5)) (a (m 642217920 (v 6)) (a (m (-2239158720) (v 7)) (a (m (-10420000000) (v 8)) (a (m 3201529600 (v 9)) (a (m 8962720559 (v 10)) (a (m 6100000000 (v 12)) (a (m 2199139600 (v 17)) (a (m 1523324659 (v 31)) (a (m 2836964300 (v 32)) (m (-2657615581) (v 33)))))))))))))))
def F5 (z:Site74) : Prop := holds (coords z) R5
def R6 : R := (q (a (k (-226293925739904)) (a (m 19728080 (v 1)) (a (m 19728080 (v 2)) (a (m 1780878472 (v 5)) (a (m 688457280 (v 6)) (a (m (-731964480) (v 7)) (a (m (-4168000000) (v 8)) (a (m 1578246400 (v 9)) (a (m 3450656241 (v 10)) (a (m 2440000000 (v 12)) (a (m 712236400 (v 17)) (a (m 362684105 (v 31)) (a (m 609456576 (v 32)) (m (-886871559) (v 33))))))))))))))))
def F6 (z:Site74) : Prop := holds (coords z) R6
def R7 : R := (q (a (k (-143935314101248)) (a (m 12141520 (v 1)) (a (m 12141520 (v 2)) (a (m 1192289985 (v 5)) (a (m 408416320 (v 6)) (a (m (-465773120) (v 7)) (a (m (-3400000000) (v 8)) (a (m 971321600 (v 9)) (a (m 2175881914 (v 10)) (a (m 2246000000 (v 12)) (a (m 453631600 (v 17)) (a (m (-171189851) (v 31)) (a (m 407487055 (v 32)) (m (-563153901) (v 33))))))))))))))))
def F7 (z:Site74) : Prop := holds (coords z) R7
def R8 : R := (t (a (k (-289067000000)) (a (m 1000000 (v 17)) (a (m (-85519) (v 30)) (a (m 2350477 (v 31)) (a (m 1175133 (v 32)) (m (-1103560) (v 33))))))))
def F8 (z:Site74) : Prop := holds (coords z) R8
def R9 : R := (t (a (k (-287511314695)) (a (m 1000000 (v 17)) (a (m (-89769) (v 30)) (a (m 2308008 (v 31)) (a (m 1153875 (v 32)) (m (-1087569) (v 33))))))))
def F9 (z:Site74) : Prop := holds (coords z) R9
def R10 : R := (t (a (k (-285316000000)) (a (m 1000000 (v 17)) (a (m (-96674) (v 30)) (a (m 2294668 (v 31)) (a (m 1147192 (v 32)) (m (-1103801) (v 33))))))))
def F10 (z:Site74) : Prop := holds (coords z) R10
def R11 : R := (t (a (k (-284615317267)) (a (m 1000000 (v 17)) (a (m (-99008) (v 30)) (a (m 2277384 (v 31)) (a (m 1138549 (v 32)) (m (-1095446) (v 33))))))))
def F11 (z:Site74) : Prop := holds (coords z) R11
def R12 : R := (t (a (k (-281988000000)) (a (m 1000000 (v 17)) (a (m (-109671) (v 30)) (a (m 2244772 (v 31)) (a (m 1122289 (v 32)) (m (-1101832) (v 33))))))))
def F12 (z:Site74) : Prop := holds (coords z) R12
def R13 : R := (t (a (k (-278682248951)) (a (m 1000000 (v 17)) (a (m (-123822) (v 30)) (a (m 2143824 (v 31)) (a (m 1071734 (v 32)) (m (-1075335) (v 33))))))))
def F13 (z:Site74) : Prop := holds (coords z) R13
def R14 : R := (t (a (k (-34272712800)) (a (m 2009 (v 1)) (a (m 110000 (v 17)) (a (m 142500 (v 31)) (a (m 139500 (v 32)) (m (-135475) (v 33))))))))
def F14 (z:Site74) : Prop := holds (coords z) R14
def R15 : R := (t (a (k (-1371856512)) (a (m 80 (v 1)) (a (m 4400 (v 17)) (a (m 5732 (v 31)) (a (m 5612 (v 32)) (m (-5387) (v 33))))))))
def F15 (z:Site74) : Prop := holds (coords z) R15
def R16 : R := (t (a (k (-1370724512)) (a (m 80 (v 1)) (a (m 4400 (v 17)) (a (m 5700 (v 31)) (a (m 5580 (v 32)) (m (-5419) (v 33))))))))
def F16 (z:Site74) : Prop := holds (coords z) R16
def R17 : R := (q (a (k (-1368656512)) (a (m 80 (v 1)) (a (m 80 (v 2)) (a (m (-32000) (v 5)) (a (m (-38720) (v 6)) (a (m (-4480) (v 7)) (a (m 48000 (v 8)) (a (m (-33600) (v 9)) (a (m (-22079) (v 10)) (a (m (-32400) (v 12)) (a (m 4400 (v 17)) (a (m 15453 (v 31)) (a (m 5652 (v 32)) (m (-5347) (v 33))))))))))))))))
def F17 (z:Site74) : Prop := holds (coords z) R17
def R18 : R := (q (a (k (-158001000)) (a (m 500 (v 17)) (a (m 1266 (v 31)) (a (m 633 (v 32)) (m (-593) (v 33)))))))
def F18 (z:Site74) : Prop := holds (coords z) R18
def R19 : R := (q (a (k (-157807500)) (a (m 500 (v 17)) (a (m 1278 (v 31)) (a (m 639 (v 32)) (m (-605) (v 33)))))))
def F19 (z:Site74) : Prop := holds (coords z) R19
def R20 : R := (q (a (k (-12628320)) (a (m 40 (v 17)) (a (m 102 (v 31)) (a (m 51 (v 32)) (m (-48) (v 33)))))))
def F20 (z:Site74) : Prop := holds (coords z) R20
def R21 : R := (q (a (k (-2190000)) (a (m 6 (v 17)) (a (m 4 (v 22)) (a (m 3 (v 23)) (a (m (-6) (v 27)) (a (m (-2) (v 30)) (a (m 10 (v 31)) (a (m 10 (v 32)) (a (m (-4) (v 33)) (m 2 (v 34))))))))))))
def F21 (z:Site74) : Prop := holds (coords z) R21
def R22 : R := (q (a (k (-2097152)) (a (m 320 (v 11)) (a (m (-133) (v 23)) (m 266 (v 27))))))
def F22 (z:Site74) : Prop := holds (coords z) R22
def R23 : R := (q (a (k (-2097152)) (a (m 320 (v 11)) (a (m (-69) (v 23)) (m 138 (v 27))))))
def F23 (z:Site74) : Prop := holds (coords z) R23
def R24 : R := (q (a (k (-2097152)) (a (m 448 (v 11)) (a (m (-199) (v 23)) (m 398 (v 27))))))
def F24 (z:Site74) : Prop := holds (coords z) R24
def R25 : R := (q (a (k (-2097152)) (a (m 576 (v 11)) (a (m (-265) (v 23)) (m 530 (v 27))))))
def F25 (z:Site74) : Prop := holds (coords z) R25
def R26 : R := (q (a (k (-2097152)) (a (m 7552 (v 11)) (a (m (-3771) (v 23)) (m 7542 (v 27))))))
def F26 (z:Site74) : Prop := holds (coords z) R26
def R27 : R := (q (a (k (-1048577)) (a (m 4 (v 17)) (a (m (-1) (v 30)) (a (m 5 (v 31)) (m 5 (v 32)))))))
def F27 (z:Site74) : Prop := holds (coords z) R27
def R28 : R := (q (a (k (-1048576)) (a (m 256 (v 11)) (a (m (-1) (v 26)) (v 27)))))
def F28 (z:Site74) : Prop := holds (coords z) R28
def R29 : R := (q (a (k (-1048576)) (a (m 512 (v 11)) (a (m (-1) (v 26)) (v 27)))))
def F29 (z:Site74) : Prop := holds (coords z) R29
def R30 : R := (q (a (k (-1048576)) (a (m 1024 (v 11)) (a (m (-1) (v 26)) (v 27)))))
def F30 (z:Site74) : Prop := holds (coords z) R30
def R31 : R := (q (a (k (-1048576)) (a (m 4096 (v 11)) (a (m (-1) (v 26)) (v 27)))))
def F31 (z:Site74) : Prop := holds (coords z) R31
def R32 : R := (q (a (k (-449688)) (a (m (-26) (v 3)) (a (m 500 (v 11)) (a (m (-97) (v 23)) (a (m 17 (v 26)) (m 177 (v 27))))))))
def F32 (z:Site74) : Prop := holds (coords z) R32
def R33 : R := (q (a (k (-449688)) (a (m 500 (v 11)) (a (m (-123) (v 23)) (a (m 69 (v 26)) (m 177 (v 27)))))))
def F33 (z:Site74) : Prop := holds (coords z) R33
def R34 : R := (t (a (k (-195350)) (v 30)))
def F34 (z:Site74) : Prop := holds (coords z) R34
def R35 : R := (q (a (k (-145000)) (a (m 2 (v 22)) (a (m 3 (v 23)) (a (m (-6) (v 27)) (a (m 2 (v 31)) (m 2 (v 32))))))))
def F35 (z:Site74) : Prop := holds (coords z) R35
def R36 : R := (q (a (k (-61439)) (a (m 15 (v 11)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F36 (z:Site74) : Prop := holds (coords z) R36
def R37 : R := (q (a (k (-53247)) (a (m 13 (v 11)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F37 (z:Site74) : Prop := holds (coords z) R37
def R38 : R := (q (a (k (-30783)) (a (m 1024 (v 11)) (a (m (-139) (v 23)) (m 278 (v 27))))))
def F38 (z:Site74) : Prop := holds (coords z) R38
def R39 : R := (q (a (k (-28735)) (a (m 512 (v 11)) (a (m (-176) (v 23)) (m 352 (v 27))))))
def F39 (z:Site74) : Prop := holds (coords z) R39
def R40 : R := (q (a (k (-28735)) (a (m 512 (v 11)) (a (m (-148) (v 23)) (m 296 (v 27))))))
def F40 (z:Site74) : Prop := holds (coords z) R40
def R41 : R := (q (a (k (-25794)) (a (m 7 (v 11)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F41 (z:Site74) : Prop := holds (coords z) R41
def R42 : R := (q (a (k (-24576)) (a (m 128 (v 11)) (a (m (-65) (v 23)) (m 130 (v 27))))))
def F42 (z:Site74) : Prop := holds (coords z) R42
def R43 : R := (q (a (k (-23300)) (a (v 31) (a (v 32) (v 33)))))
def F43 (z:Site74) : Prop := holds (coords z) R43
def R44 : R := (q (a (k (-20928)) (a (v 23) (m (-2) (v 27)))))
def F44 (z:Site74) : Prop := holds (coords z) R44
def R45 : R := (q (a (k (-20480)) (a (m 11 (v 11)) (a (m (-3) (v 23)) (m 6 (v 27))))))
def F45 (z:Site74) : Prop := holds (coords z) R45
def R46 : R := (q (a (k (-20400)) (v 33)))
def F46 (z:Site74) : Prop := holds (coords z) R46
def R47 : R := (q (a (k (-17248)) (a (v 23) (m (-2) (v 27)))))
def F47 (z:Site74) : Prop := holds (coords z) R47
def R48 : R := (q (a (k (-15744)) (a (v 23) (m (-2) (v 27)))))
def F48 (z:Site74) : Prop := holds (coords z) R48
def R49 : R := (q (a (k (-15104)) (a (v 23) (m (-2) (v 27)))))
def F49 (z:Site74) : Prop := holds (coords z) R49
def R50 : R := (q (a (k (-14016)) (a (v 23) (m (-2) (v 27)))))
def F50 (z:Site74) : Prop := holds (coords z) R50
def R51 : R := (q (a (k (-12736)) (a (v 23) (m (-2) (v 27)))))
def F51 (z:Site74) : Prop := holds (coords z) R51
def R52 : R := (q (a (k (-12416)) (a (v 23) (m (-2) (v 27)))))
def F52 (z:Site74) : Prop := holds (coords z) R52
def R53 : R := (q (a (k (-9344)) (a (v 23) (m (-2) (v 27)))))
def F53 (z:Site74) : Prop := holds (coords z) R53
def R54 : R := (q (a (k (-8960)) (a (v 23) (m (-2) (v 27)))))
def F54 (z:Site74) : Prop := holds (coords z) R54
def R55 : R := (q (a (k (-8656)) (a (m 4 (v 11)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F55 (z:Site74) : Prop := holds (coords z) R55
def R56 : R := (q (a (k (-8448)) (a (v 23) (m (-2) (v 27)))))
def F56 (z:Site74) : Prop := holds (coords z) R56
def R57 : R := (q (a (k (-7808)) (a (v 26) (m (-1) (v 27)))))
def F57 (z:Site74) : Prop := holds (coords z) R57
def R58 : R := (q (a (k (-7488)) (a (v 26) (m (-1) (v 27)))))
def F58 (z:Site74) : Prop := holds (coords z) R58
def R59 : R := (q (a (k (-7040)) (a (v 23) (m (-2) (v 27)))))
def F59 (z:Site74) : Prop := holds (coords z) R59
def R60 : R := (q (a (k (-7000)) (a (v 23) (m (-2) (v 27)))))
def F60 (z:Site74) : Prop := holds (coords z) R60
def R61 : R := (q (a (k (-6144)) (a (v 23) (m (-2) (v 27)))))
def F61 (z:Site74) : Prop := holds (coords z) R61
def R62 : R := (q (a (k (-5504)) (a (v 23) (m (-2) (v 27)))))
def F62 (z:Site74) : Prop := holds (coords z) R62
def R63 : R := (q (a (k (-4629)) (a (m 128 (v 11)) (a (m (-66) (v 23)) (m 132 (v 27))))))
def F63 (z:Site74) : Prop := holds (coords z) R63
def R64 : R := (q (a (k (-4608)) (a (v 23) (m (-2) (v 27)))))
def F64 (z:Site74) : Prop := holds (coords z) R64
def R65 : R := (q (a (k (-4550)) (a (m 3 (v 11)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F65 (z:Site74) : Prop := holds (coords z) R65
def R66 : R := (q (a (k (-4400)) (a (m 8 (v 11)) (a (v 26) (m (-1) (v 27))))))
def F66 (z:Site74) : Prop := holds (coords z) R66
def R67 : R := (q (a (k (-4352)) (a (m 32 (v 11)) (a (m (-17) (v 23)) (m 34 (v 27))))))
def F67 (z:Site74) : Prop := holds (coords z) R67
def R68 : R := (q (a (k (-4096)) (a (m 4 (v 11)) (a (v 26) (m (-1) (v 27))))))
def F68 (z:Site74) : Prop := holds (coords z) R68
def R69 : R := (q (a (k (-4096)) (a (v 23) (m (-2) (v 27)))))
def F69 (z:Site74) : Prop := holds (coords z) R69
def R70 : R := (q (a (k (-3840)) (a (v 23) (m (-2) (v 27)))))
def F70 (z:Site74) : Prop := holds (coords z) R70
def R71 : R := (q (a (k (-3584)) (a (v 23) (m (-2) (v 27)))))
def F71 (z:Site74) : Prop := holds (coords z) R71
def R72 : R := (q (a (k (-3072)) (a (v 23) (m (-2) (v 27)))))
def F72 (z:Site74) : Prop := holds (coords z) R72
def R73 : R := (q (a (k (-2816)) (a (v 26) (m (-1) (v 27)))))
def F73 (z:Site74) : Prop := holds (coords z) R73
def R74 : R := (q (a (k (-2560)) (a (v 23) (m (-2) (v 27)))))
def F74 (z:Site74) : Prop := holds (coords z) R74
def R75 : R := (q (a (k (-2432)) (a (v 23) (m (-2) (v 27)))))
def F75 (z:Site74) : Prop := holds (coords z) R75
def R76 : R := (q (a (k (-2304)) (a (v 23) (m (-2) (v 27)))))
def F76 (z:Site74) : Prop := holds (coords z) R76
def R77 : R := (q (a (k (-2048)) (a (v 23) (m (-2) (v 27)))))
def F77 (z:Site74) : Prop := holds (coords z) R77
def R78 : R := (t (a (k (-2048)) (a (v 23) (m (-2) (v 27)))))
def F78 (z:Site74) : Prop := holds (coords z) R78
def R79 : R := (q (a (k (-1800)) (v 11)))
def F79 (z:Site74) : Prop := holds (coords z) R79
def R80 : R := (q (a (k (-1792)) (a (v 23) (m (-2) (v 27)))))
def F80 (z:Site74) : Prop := holds (coords z) R80
def R81 : R := (q (a (k (-1536)) (a (v 23) (m (-2) (v 27)))))
def F81 (z:Site74) : Prop := holds (coords z) R81
def R82 : R := (q (a (k (-1408)) (a (v 23) (m (-2) (v 27)))))
def F82 (z:Site74) : Prop := holds (coords z) R82
def R83 : R := (q (a (k (-1280)) (a (v 23) (m (-2) (v 27)))))
def F83 (z:Site74) : Prop := holds (coords z) R83
def R84 : R := (q (a (k (-1048)) (v 11)))
def F84 (z:Site74) : Prop := holds (coords z) R84
def R85 : R := (q (a (k (-1024)) (a (v 23) (m (-2) (v 27)))))
def F85 (z:Site74) : Prop := holds (coords z) R85
def R86 : R := (q (a (k (-1024)) (a (v 26) (m (-1) (v 27)))))
def F86 (z:Site74) : Prop := holds (coords z) R86
def R87 : R := (q (a (k (-834)) (v 11)))
def F87 (z:Site74) : Prop := holds (coords z) R87
def R88 : R := (q (a (k (-768)) (a (v 23) (m (-2) (v 27)))))
def F88 (z:Site74) : Prop := holds (coords z) R88
def R89 : R := (q (a (k (-768)) (a (v 26) (m (-1) (v 27)))))
def F89 (z:Site74) : Prop := holds (coords z) R89
def R90 : R := (q (a (k (-698)) (v 11)))
def F90 (z:Site74) : Prop := holds (coords z) R90
def R91 : R := (q (a (k (-596)) (v 11)))
def F91 (z:Site74) : Prop := holds (coords z) R91
def R92 : R := (q (a (k (-560)) (v 11)))
def F92 (z:Site74) : Prop := holds (coords z) R92
def R93 : R := (q (a (k (-550)) (v 11)))
def F93 (z:Site74) : Prop := holds (coords z) R93
def R94 : R := (q (a (k (-532)) (v 11)))
def F94 (z:Site74) : Prop := holds (coords z) R94
def R95 : R := (q (a (k (-512)) (a (v 23) (m (-2) (v 27)))))
def F95 (z:Site74) : Prop := holds (coords z) R95
def R96 : R := (t (a (k (-512)) (a (v 23) (m (-2) (v 27)))))
def F96 (z:Site74) : Prop := holds (coords z) R96
def R97 : R := (q (a (k (-512)) (a (v 26) (m (-1) (v 27)))))
def F97 (z:Site74) : Prop := holds (coords z) R97
def R98 : R := (q (a (k (-400)) (a (m 5 (v 11)) (a (m (-2) (v 23)) (m 4 (v 27))))))
def F98 (z:Site74) : Prop := holds (coords z) R98
def R99 : R := (q (a (k (-350)) (v 11)))
def F99 (z:Site74) : Prop := holds (coords z) R99
def R100 : R := (q (a (k (-316)) (v 11)))
def F100 (z:Site74) : Prop := holds (coords z) R100
def R101 : R := (q (a (k (-278)) (v 11)))
def F101 (z:Site74) : Prop := holds (coords z) R101
def R102 : R := (q (a (k (-266)) (v 11)))
def F102 (z:Site74) : Prop := holds (coords z) R102
def R103 : R := (q (a (k (-256)) (a (v 23) (m (-2) (v 27)))))
def F103 (z:Site74) : Prop := holds (coords z) R103
def R104 : R := (q (a (k (-256)) (a (v 26) (m (-1) (v 27)))))
def F104 (z:Site74) : Prop := holds (coords z) R104
def R105 : R := (q (a (k (-249)) (v 11)))
def F105 (z:Site74) : Prop := holds (coords z) R105
def R106 : R := (q (a (k (-240)) (a (m 4 (v 11)) (a (m (-2) (v 23)) (a (v 26) (m 3 (v 27)))))))
def F106 (z:Site74) : Prop := holds (coords z) R106
def R107 : R := (q (a (k (-210)) (v 11)))
def F107 (z:Site74) : Prop := holds (coords z) R107
def R108 : R := (q (a (k (-205)) (v 11)))
def F108 (z:Site74) : Prop := holds (coords z) R108
def R109 : R := (q (a (k (-172)) (v 11)))
def F109 (z:Site74) : Prop := holds (coords z) R109
def R110 : R := (q (a (k (-161)) (v 11)))
def F110 (z:Site74) : Prop := holds (coords z) R110
def R111 : R := (q (a (k (-128)) (v 11)))
def F111 (z:Site74) : Prop := holds (coords z) R111
def R112 : R := (q (a (k (-64)) (v 11)))
def F112 (z:Site74) : Prop := holds (coords z) R112
def R113 : R := (q (a (k (-1)) (v 11)))
def F113 (z:Site74) : Prop := holds (coords z) R113
def R114 : R := (q (a (k 1) (a (m 2 (v 21)) (a (m (-1) (v 34)) (m (-1) (v 35))))))
def F114 (z:Site74) : Prop := holds (coords z) R114
def R115 : R := (q (a (k 1) (a (v 23) (a (m 2 (v 25)) (a (m (-1) (v 34)) (m (-1) (v 35)))))))
def F115 (z:Site74) : Prop := holds (coords z) R115
def R116 : R := (q (a (k 2) (a (m 2 (v 9)) (a (v 14) (a (m (-1) (v 17)) (v 35))))))
def F116 (z:Site74) : Prop := holds (coords z) R116
def R117 : R := (q (a (k 2) (a (m 2 (v 9)) (a (m (-1) (v 17)) (v 35)))))
def F117 (z:Site74) : Prop := holds (coords z) R117
def R118 : R := (q (a (k 2) (a (m (-1) (v 17)) (v 35))))
def F118 (z:Site74) : Prop := holds (coords z) R118
def R119 : R := (q (a (k 2) (a (v 19) (a (m (-2) (v 20)) (m (-2) (v 21))))))
def F119 (z:Site74) : Prop := holds (coords z) R119
def R120 : R := (q (a (k 3) (a (m 5 (v 9)) (a (m (-2) (v 17)) (a (v 20) (m 2 (v 21)))))))
def F120 (z:Site74) : Prop := holds (coords z) R120
def R121 : R := (q (a (k 3) (a (m 7 (v 9)) (a (m (-2) (v 17)) (m 2 (v 21))))))
def F121 (z:Site74) : Prop := holds (coords z) R121
def R122 : R := (q (a (k 3) (a (m (-2) (v 17)) (a (v 20) (m 2 (v 21))))))
def F122 (z:Site74) : Prop := holds (coords z) R122
def R123 : R := (q (a (k 4) (a (m (-1) (v 17)) (a (v 19) (m (-1) (v 21))))))
def F123 (z:Site74) : Prop := holds (coords z) R123
def R124 : R := (q (a (k 4) (a (m (-1) (v 17)) (a (m 2 (v 22)) (a (m (-2) (v 24)) (m 2 (v 25)))))))
def F124 (z:Site74) : Prop := holds (coords z) R124
def R125 : R := (q (a (k 5) (a (m 3 (v 9)) (a (m (-2) (v 17)) (a (v 18) (v 20))))))
def F125 (z:Site74) : Prop := holds (coords z) R125
def R126 : R := (q (a (k 5) (a (m 5 (v 9)) (a (m (-2) (v 17)) (v 18)))))
def F126 (z:Site74) : Prop := holds (coords z) R126
def R127 : R := (q (a (k 5) (a (m (-2) (v 17)) (a (v 18) (v 20)))))
def F127 (z:Site74) : Prop := holds (coords z) R127
def R128 : R := (q (a (k 7) (a (m (-2) (v 17)) (a (v 20) (a (m 2 (v 21)) (a (m 4 (v 22)) (a (m (-4) (v 24)) (a (m 4 (v 25)) (m (-2) (v 35))))))))))
def F128 (z:Site74) : Prop := holds (coords z) R128
def R129 : R := (q (a (k 9) (a (m (-3) (v 17)) (a (m 2 (v 19)) (a (m (-1) (v 20)) (a (m (-2) (v 21)) (a (v 25) (v 26))))))))
def F129 (z:Site74) : Prop := holds (coords z) R129
def R130 : R := (q (a (k 24) (a (m (-9) (v 17)) (a (m 4 (v 18)) (a (m 4 (v 22)) (a (v 23) (a (m (-2) (v 26)) (v 34))))))))
def F130 (z:Site74) : Prop := holds (coords z) R130
def R131 : R := (q (a (k 32) (a (m 2 (v 4)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F131 (z:Site74) : Prop := holds (coords z) R131
def R132 : R := (q (a (k 32) (a (m (-1) (v 23)) (m 2 (v 26)))))
def F132 (z:Site74) : Prop := holds (coords z) R132
def R133 : R := (q (a (k 52) (a (m 28 (v 9)) (a (m (-17) (v 17)) (a (m 8 (v 19)) (a (m (-4) (v 20)) (a (m (-16) (v 24)) (a (m 16 (v 25)) (m (-7) (v 34))))))))))
def F133 (z:Site74) : Prop := holds (coords z) R133
def R134 : R := (q (a (k 52) (a (m (-17) (v 17)) (a (m 8 (v 19)) (a (m (-4) (v 20)) (a (m (-16) (v 24)) (a (m 16 (v 25)) (m (-7) (v 34)))))))))
def F134 (z:Site74) : Prop := holds (coords z) R134
def R135 : R := (q (a (k 64) (a (v 0) (a (m (-1) (v 23)) (a (m (-2) (v 26)) (m 4 (v 27)))))))
def F135 (z:Site74) : Prop := holds (coords z) R135
def R136 : R := (q (a (k 64) (a (m 2 (v 4)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F136 (z:Site74) : Prop := holds (coords z) R136
def R137 : R := (q (a (k 64) (a (m (-1) (v 23)) (m 2 (v 26)))))
def F137 (z:Site74) : Prop := holds (coords z) R137
def R138 : R := (q (a (k 70) (a (m 25 (v 9)) (a (m (-22) (v 17)) (a (m 16 (v 19)) (a (m (-15) (v 20)) (a (m (-13) (v 21)) (a (m (-6) (v 24)) (a (m 9 (v 25)) (a (m 3 (v 26)) (m (-3) (v 34))))))))))))
def F138 (z:Site74) : Prop := holds (coords z) R138
def R139 : R := (q (a (k 70) (a (m (-22) (v 17)) (a (m 16 (v 19)) (a (m (-15) (v 20)) (a (m (-13) (v 21)) (a (m (-6) (v 24)) (a (m 9 (v 25)) (a (m 3 (v 26)) (m (-3) (v 34)))))))))))
def F139 (z:Site74) : Prop := holds (coords z) R139
def R140 : R := (q (a (k 108) (a (m (-39) (v 17)) (a (m 8 (v 18)) (a (m 14 (v 19)) (a (m (-14) (v 21)) (a (m 4 (v 22)) (a (m 7 (v 25)) (a (m 7 (v 26)) (m 2 (v 34)))))))))))
def F140 (z:Site74) : Prop := holds (coords z) R140
def R141 : R := (q (a (k 128) (a (v 0) (a (m (-2) (v 23)) (a (m (-4) (v 26)) (m 8 (v 27)))))))
def F141 (z:Site74) : Prop := holds (coords z) R141
def R142 : R := (q (a (k 128) (m (-1) (v 3))))
def F142 (z:Site74) : Prop := holds (coords z) R142
def R143 : R := (q (a (k 128) (a (m 2 (v 4)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F143 (z:Site74) : Prop := holds (coords z) R143
def R144 : R := (q (a (k 128) (a (m (-1) (v 23)) (m 2 (v 26)))))
def F144 (z:Site74) : Prop := holds (coords z) R144
def R145 : R := (q (a (k 160) (a (m 2 (v 11)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F145 (z:Site74) : Prop := holds (coords z) R145
def R146 : R := (q (a (k 160) (a (m 2 (v 13)) (a (m (-4) (v 18)) (a (m 8 (v 22)) (a (m 3 (v 23)) (a (m 8 (v 25)) (a (m (-12) (v 26)) (m 14 (v 27))))))))))
def F146 (z:Site74) : Prop := holds (coords z) R146
def R147 : R := (q (a (k 160) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-8) (v 26)) (m 18 (v 27)))))))
def F147 (z:Site74) : Prop := holds (coords z) R147
def R148 : R := (q (a (k 160) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-4) (v 26)) (m 14 (v 27)))))))
def F148 (z:Site74) : Prop := holds (coords z) R148
def R149 : R := (q (a (k 192) (a (m (-3) (v 23)) (a (m 6 (v 27)) (m 4 (v 36))))))
def F149 (z:Site74) : Prop := holds (coords z) R149
def R150 : R := (q (a (k 256) (m (-1) (v 3))))
def F150 (z:Site74) : Prop := holds (coords z) R150
def R151 : R := (q (a (k 256) (a (m 2 (v 4)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F151 (z:Site74) : Prop := holds (coords z) R151
def R152 : R := (q (a (k 256) (a (m (-1) (v 23)) (m 2 (v 26)))))
def F152 (z:Site74) : Prop := holds (coords z) R152
def R153 : R := (q (a (k 256) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F153 (z:Site74) : Prop := holds (coords z) R153
def R154 : R := (q (a (k 256) (a (m (-1) (v 26)) (v 27))))
def F154 (z:Site74) : Prop := holds (coords z) R154
def R155 : R := (q (a (k 320) (a (m 2 (v 13)) (a (m (-4) (v 18)) (a (m 8 (v 22)) (a (m 3 (v 23)) (a (m 8 (v 25)) (a (m (-12) (v 26)) (m 14 (v 27))))))))))
def F155 (z:Site74) : Prop := holds (coords z) R155
def R156 : R := (q (a (k 320) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-8) (v 26)) (m 18 (v 27)))))))
def F156 (z:Site74) : Prop := holds (coords z) R156
def R157 : R := (q (a (k 320) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-4) (v 26)) (m 14 (v 27)))))))
def F157 (z:Site74) : Prop := holds (coords z) R157
def R158 : R := (q (a (k 384) (a (v 15) (a (m (-6) (v 23)) (a (m (-12) (v 26)) (m 24 (v 27)))))))
def F158 (z:Site74) : Prop := holds (coords z) R158
def R159 : R := (q (a (k 384) (a (m (-3) (v 23)) (a (m 6 (v 27)) (m 4 (v 36))))))
def F159 (z:Site74) : Prop := holds (coords z) R159
def R160 : R := (q (a (k 512) (a (m 2 (v 4)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F160 (z:Site74) : Prop := holds (coords z) R160
def R161 : R := (q (a (k 512) (a (m (-1) (v 23)) (m 2 (v 26)))))
def F161 (z:Site74) : Prop := holds (coords z) R161
def R162 : R := (q (a (k 512) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F162 (z:Site74) : Prop := holds (coords z) R162
def R163 : R := (t (a (k 512) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F163 (z:Site74) : Prop := holds (coords z) R163
def R164 : R := (q (a (k 512) (a (m (-1) (v 26)) (v 27))))
def F164 (z:Site74) : Prop := holds (coords z) R164
def R165 : R := (q (a (k 640) (a (m 2 (v 13)) (a (m (-4) (v 18)) (a (m 8 (v 22)) (a (m 3 (v 23)) (a (m 8 (v 25)) (a (m (-12) (v 26)) (m 14 (v 27))))))))))
def F165 (z:Site74) : Prop := holds (coords z) R165
def R166 : R := (q (a (k 640) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-8) (v 26)) (m 18 (v 27)))))))
def F166 (z:Site74) : Prop := holds (coords z) R166
def R167 : R := (q (a (k 640) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-4) (v 26)) (m 14 (v 27)))))))
def F167 (z:Site74) : Prop := holds (coords z) R167
def R168 : R := (q (a (k 672) (a (m 4 (v 15)) (a (m (-24) (v 18)) (a (m 48 (v 22)) (a (m 27 (v 23)) (a (m 48 (v 25)) (a (m (-90) (v 26)) (m 84 (v 27))))))))))
def F168 (z:Site74) : Prop := holds (coords z) R168
def R169 : R := (q (a (k 672) (a (m 4 (v 15)) (a (m (-21) (v 23)) (a (m (-42) (v 26)) (m 84 (v 27)))))))
def F169 (z:Site74) : Prop := holds (coords z) R169
def R170 : R := (q (a (k 768) (a (v 15) (a (m (-6) (v 23)) (a (m (-12) (v 26)) (m 24 (v 27)))))))
def F170 (z:Site74) : Prop := holds (coords z) R170
def R171 : R := (q (a (k 768) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F171 (z:Site74) : Prop := holds (coords z) R171
def R172 : R := (q (a (k 768) (a (m (-1) (v 26)) (v 27))))
def F172 (z:Site74) : Prop := holds (coords z) R172
def R173 : R := (q (a (k 1024) (m (-1) (v 3))))
def F173 (z:Site74) : Prop := holds (coords z) R173
def R174 : R := (q (a (k 1024) (a (m 2 (v 4)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F174 (z:Site74) : Prop := holds (coords z) R174
def R175 : R := (q (a (k 1024) (a (m (-1) (v 23)) (m 2 (v 26)))))
def F175 (z:Site74) : Prop := holds (coords z) R175
def R176 : R := (q (a (k 1024) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F176 (z:Site74) : Prop := holds (coords z) R176
def R177 : R := (q (a (k 1280) (a (m 2 (v 13)) (a (m (-4) (v 18)) (a (m 8 (v 22)) (a (m 3 (v 23)) (a (m 8 (v 25)) (a (m (-12) (v 26)) (m 14 (v 27))))))))))
def F177 (z:Site74) : Prop := holds (coords z) R177
def R178 : R := (q (a (k 1280) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-8) (v 26)) (m 18 (v 27)))))))
def F178 (z:Site74) : Prop := holds (coords z) R178
def R179 : R := (q (a (k 1280) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-4) (v 26)) (m 14 (v 27)))))))
def F179 (z:Site74) : Prop := holds (coords z) R179
def R180 : R := (q (a (k 1280) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F180 (z:Site74) : Prop := holds (coords z) R180
def R181 : R := (q (a (k 1344) (a (m 4 (v 15)) (a (m (-24) (v 18)) (a (m 48 (v 22)) (a (m 27 (v 23)) (a (m 48 (v 25)) (a (m (-90) (v 26)) (m 84 (v 27))))))))))
def F181 (z:Site74) : Prop := holds (coords z) R181
def R182 : R := (q (a (k 1344) (a (m 4 (v 15)) (a (m (-21) (v 23)) (a (m (-42) (v 26)) (m 84 (v 27)))))))
def F182 (z:Site74) : Prop := holds (coords z) R182
def R183 : R := (q (a (k 1370) (a (m 2 (v 11)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F183 (z:Site74) : Prop := holds (coords z) R183
def R184 : R := (q (a (k 1460) (a (m 2 (v 11)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F184 (z:Site74) : Prop := holds (coords z) R184
def R185 : R := (q (a (k 1536) (a (v 15) (a (m (-6) (v 23)) (a (m (-12) (v 26)) (m 24 (v 27)))))))
def F185 (z:Site74) : Prop := holds (coords z) R185
def R186 : R := (q (a (k 1536) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F186 (z:Site74) : Prop := holds (coords z) R186
def R187 : R := (q (a (k 1792) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F187 (z:Site74) : Prop := holds (coords z) R187
def R188 : R := (q (a (k 2000) (a (m 2 (v 11)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F188 (z:Site74) : Prop := holds (coords z) R188
def R189 : R := (q (a (k 2048) (a (m 2 (v 4)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F189 (z:Site74) : Prop := holds (coords z) R189
def R190 : R := (q (a (k 2048) (a (m (-1) (v 23)) (m 2 (v 26)))))
def F190 (z:Site74) : Prop := holds (coords z) R190
def R191 : R := (q (a (k 2048) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F191 (z:Site74) : Prop := holds (coords z) R191
def R192 : R := (t (a (k 2048) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F192 (z:Site74) : Prop := holds (coords z) R192
def R193 : R := (q (a (k 2304) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F193 (z:Site74) : Prop := holds (coords z) R193
def R194 : R := (q (a (k 2560) (a (m 2 (v 13)) (a (m (-4) (v 18)) (a (m 8 (v 22)) (a (m 3 (v 23)) (a (m 8 (v 25)) (a (m (-12) (v 26)) (m 14 (v 27))))))))))
def F194 (z:Site74) : Prop := holds (coords z) R194
def R195 : R := (q (a (k 2560) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-8) (v 26)) (m 18 (v 27)))))))
def F195 (z:Site74) : Prop := holds (coords z) R195
def R196 : R := (q (a (k 2560) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-4) (v 26)) (m 14 (v 27)))))))
def F196 (z:Site74) : Prop := holds (coords z) R196
def R197 : R := (q (a (k 2560) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F197 (z:Site74) : Prop := holds (coords z) R197
def R198 : R := (q (a (k 2688) (a (m 4 (v 15)) (a (m (-24) (v 18)) (a (m 48 (v 22)) (a (m 27 (v 23)) (a (m 48 (v 25)) (a (m (-90) (v 26)) (m 84 (v 27))))))))))
def F198 (z:Site74) : Prop := holds (coords z) R198
def R199 : R := (q (a (k 2688) (a (m 4 (v 15)) (a (m (-21) (v 23)) (a (m (-42) (v 26)) (m 84 (v 27)))))))
def F199 (z:Site74) : Prop := holds (coords z) R199
def R200 : R := (q (a (k 3072) (a (v 15) (a (m (-6) (v 23)) (a (m (-12) (v 26)) (m 24 (v 27)))))))
def F200 (z:Site74) : Prop := holds (coords z) R200
def R201 : R := (q (a (k 3072) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F201 (z:Site74) : Prop := holds (coords z) R201
def R202 : R := (q (a (k 3584) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F202 (z:Site74) : Prop := holds (coords z) R202
def R203 : R := (q (a (k 4096) (m (-1) (v 3))))
def F203 (z:Site74) : Prop := holds (coords z) R203
def R204 : R := (q (a (k 4096) (a (m 2 (v 4)) (a (m (-1) (v 23)) (m 2 (v 27))))))
def F204 (z:Site74) : Prop := holds (coords z) R204
def R205 : R := (q (a (k 4096) (a (m (-1) (v 23)) (m 2 (v 26)))))
def F205 (z:Site74) : Prop := holds (coords z) R205
def R206 : R := (q (a (k 4096) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F206 (z:Site74) : Prop := holds (coords z) R206
def R207 : R := (q (a (k 5120) (a (m 2 (v 13)) (a (m (-4) (v 18)) (a (m 8 (v 22)) (a (m 3 (v 23)) (a (m 8 (v 25)) (a (m (-12) (v 26)) (m 14 (v 27))))))))))
def F207 (z:Site74) : Prop := holds (coords z) R207
def R208 : R := (q (a (k 5120) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-8) (v 26)) (m 18 (v 27)))))))
def F208 (z:Site74) : Prop := holds (coords z) R208
def R209 : R := (q (a (k 5120) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-4) (v 26)) (m 14 (v 27)))))))
def F209 (z:Site74) : Prop := holds (coords z) R209
def R210 : R := (q (a (k 5120) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F210 (z:Site74) : Prop := holds (coords z) R210
def R211 : R := (t (a (k 5120) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F211 (z:Site74) : Prop := holds (coords z) R211
def R212 : R := (q (a (k 5376) (a (m 4 (v 15)) (a (m (-24) (v 18)) (a (m 48 (v 22)) (a (m 27 (v 23)) (a (m 48 (v 25)) (a (m (-90) (v 26)) (m 84 (v 27))))))))))
def F212 (z:Site74) : Prop := holds (coords z) R212
def R213 : R := (q (a (k 5376) (a (m 4 (v 15)) (a (m (-21) (v 23)) (a (m (-42) (v 26)) (m 84 (v 27)))))))
def F213 (z:Site74) : Prop := holds (coords z) R213
def R214 : R := (q (a (k 5568) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F214 (z:Site74) : Prop := holds (coords z) R214
def R215 : R := (q (a (k 6144) (a (v 15) (a (m (-6) (v 23)) (a (m (-12) (v 26)) (m 24 (v 27)))))))
def F215 (z:Site74) : Prop := holds (coords z) R215
def R216 : R := (q (a (k 6400) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F216 (z:Site74) : Prop := holds (coords z) R216
def R217 : R := (t (a (k 7040) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F217 (z:Site74) : Prop := holds (coords z) R217
def R218 : R := (q (a (k 7104) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F218 (z:Site74) : Prop := holds (coords z) R218
def R219 : R := (t (a (k 7424) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F219 (z:Site74) : Prop := holds (coords z) R219
def R220 : R := (q (a (k 7936) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F220 (z:Site74) : Prop := holds (coords z) R220
def R221 : R := (q (a (k 8192) (a (m (-1) (v 23)) (m 2 (v 26)))))
def F221 (z:Site74) : Prop := holds (coords z) R221
def R222 : R := (q (a (k 8192) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F222 (z:Site74) : Prop := holds (coords z) R222
def R223 : R := (q (a (k 8448) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F223 (z:Site74) : Prop := holds (coords z) R223
def R224 : R := (q (a (k 8704) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F224 (z:Site74) : Prop := holds (coords z) R224
def R225 : R := (q (a (k 9472) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F225 (z:Site74) : Prop := holds (coords z) R225
def R226 : R := (q (a (k 10240) (a (m 2 (v 13)) (a (m (-4) (v 18)) (a (m 8 (v 22)) (a (m 3 (v 23)) (a (m 8 (v 25)) (a (m (-12) (v 26)) (m 14 (v 27))))))))))
def F226 (z:Site74) : Prop := holds (coords z) R226
def R227 : R := (q (a (k 10240) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-8) (v 26)) (m 18 (v 27)))))))
def F227 (z:Site74) : Prop := holds (coords z) R227
def R228 : R := (q (a (k 10240) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-4) (v 26)) (m 14 (v 27)))))))
def F228 (z:Site74) : Prop := holds (coords z) R228
def R229 : R := (q (a (k 10240) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F229 (z:Site74) : Prop := holds (coords z) R229
def R230 : R := (q (a (k 10752) (a (m 4 (v 15)) (a (m (-24) (v 18)) (a (m 48 (v 22)) (a (m 27 (v 23)) (a (m 48 (v 25)) (a (m (-90) (v 26)) (m 84 (v 27))))))))))
def F230 (z:Site74) : Prop := holds (coords z) R230
def R231 : R := (q (a (k 10752) (a (m 4 (v 15)) (a (m (-21) (v 23)) (a (m (-42) (v 26)) (m 84 (v 27)))))))
def F231 (z:Site74) : Prop := holds (coords z) R231
def R232 : R := (q (a (k 10752) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F232 (z:Site74) : Prop := holds (coords z) R232
def R233 : R := (q (a (k 12032) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F233 (z:Site74) : Prop := holds (coords z) R233
def R234 : R := (q (a (k 12288) (a (v 15) (a (m (-6) (v 23)) (a (m (-12) (v 26)) (m 24 (v 27)))))))
def F234 (z:Site74) : Prop := holds (coords z) R234
def R235 : R := (q (a (k 13520) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F235 (z:Site74) : Prop := holds (coords z) R235
def R236 : R := (q (a (k 13568) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F236 (z:Site74) : Prop := holds (coords z) R236
def R237 : R := (q (a (k 14976) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F237 (z:Site74) : Prop := holds (coords z) R237
def R238 : R := (t (a (k 15000) (m (-1) (v 31))))
def F238 (z:Site74) : Prop := holds (coords z) R238
def R239 : R := (q (a (k 15808) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F239 (z:Site74) : Prop := holds (coords z) R239
def R240 : R := (t (a (k 16500) (a (m (-1) (v 31)) (a (m (-1) (v 32)) (m (-1) (v 33))))))
def F240 (z:Site74) : Prop := holds (coords z) R240
def R241 : R := (q (a (k 18624) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F241 (z:Site74) : Prop := holds (coords z) R241
def R242 : R := (t (a (k 19000) (a (m (-1) (v 31)) (m (-1) (v 32)))))
def F242 (z:Site74) : Prop := holds (coords z) R242
def R243 : R := (t (a (k 20400) (m (-1) (v 33))))
def F243 (z:Site74) : Prop := holds (coords z) R243
def R244 : R := (q (a (k 20480) (a (m 2 (v 13)) (a (m (-4) (v 18)) (a (m 8 (v 22)) (a (m 3 (v 23)) (a (m 8 (v 25)) (a (m (-12) (v 26)) (m 14 (v 27))))))))))
def F244 (z:Site74) : Prop := holds (coords z) R244
def R245 : R := (q (a (k 20480) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-8) (v 26)) (m 18 (v 27)))))))
def F245 (z:Site74) : Prop := holds (coords z) R245
def R246 : R := (q (a (k 20480) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-4) (v 26)) (m 14 (v 27)))))))
def F246 (z:Site74) : Prop := holds (coords z) R246
def R247 : R := (q (a (k 21504) (a (m 4 (v 15)) (a (m (-24) (v 18)) (a (m 48 (v 22)) (a (m 27 (v 23)) (a (m 48 (v 25)) (a (m (-90) (v 26)) (m 84 (v 27))))))))))
def F247 (z:Site74) : Prop := holds (coords z) R247
def R248 : R := (q (a (k 21504) (a (m 4 (v 15)) (a (m (-21) (v 23)) (a (m (-42) (v 26)) (m 84 (v 27)))))))
def F248 (z:Site74) : Prop := holds (coords z) R248
def R249 : R := (t (a (k 23300) (a (m (-1) (v 31)) (a (m (-1) (v 32)) (m (-1) (v 33))))))
def F249 (z:Site74) : Prop := holds (coords z) R249
def R250 : R := (q (a (k 24576) (a (v 15) (a (m (-6) (v 23)) (a (m (-12) (v 26)) (m 24 (v 27)))))))
def F250 (z:Site74) : Prop := holds (coords z) R250
def R251 : R := (q (a (k 25088) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F251 (z:Site74) : Prop := holds (coords z) R251
def R252 : R := (q (a (k 32500) (a (m (-2) (v 17)) (a (m 3 (v 30)) (a (m (-4) (v 31)) (m (-4) (v 32)))))))
def F252 (z:Site74) : Prop := holds (coords z) R252
def R253 : R := (q (a (k 32767) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F253 (z:Site74) : Prop := holds (coords z) R253
def R254 : R := (q (a (k 32768) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F254 (z:Site74) : Prop := holds (coords z) R254
def R255 : R := (q (a (k 33599) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F255 (z:Site74) : Prop := holds (coords z) R255
def R256 : R := (q (a (k 43008) (a (m 4 (v 15)) (a (m (-24) (v 18)) (a (m 48 (v 22)) (a (m 27 (v 23)) (a (m 48 (v 25)) (a (m (-90) (v 26)) (m 84 (v 27))))))))))
def F256 (z:Site74) : Prop := holds (coords z) R256
def R257 : R := (q (a (k 43008) (a (m 4 (v 15)) (a (m (-21) (v 23)) (a (m (-42) (v 26)) (m 84 (v 27)))))))
def F257 (z:Site74) : Prop := holds (coords z) R257
def R258 : R := (q (a (k 86016) (a (m 4 (v 15)) (a (m (-24) (v 18)) (a (m 48 (v 22)) (a (m 27 (v 23)) (a (m 48 (v 25)) (a (m (-90) (v 26)) (m 84 (v 27))))))))))
def F258 (z:Site74) : Prop := holds (coords z) R258
def R259 : R := (q (a (k 86016) (a (m 4 (v 15)) (a (m (-21) (v 23)) (a (m (-42) (v 26)) (m 84 (v 27)))))))
def F259 (z:Site74) : Prop := holds (coords z) R259
def R260 : R := (t (a (k 106850) (a (m (-1) (v 17)) (a (v 30) (a (m (-1) (v 31)) (m (-1) (v 32)))))))
def F260 (z:Site74) : Prop := holds (coords z) R260
def R261 : R := (t (a (k 145000) (a (m (-2) (v 22)) (a (m (-3) (v 23)) (a (m 6 (v 27)) (a (m (-2) (v 31)) (m (-2) (v 32))))))))
def F261 (z:Site74) : Prop := holds (coords z) R261
def R262 : R := (t (a (k 343800) (a (m (-1) (v 17)) (a (m (-3) (v 31)) (m (-3) (v 32))))))
def F262 (z:Site74) : Prop := holds (coords z) R262
def R263 : R := (q (a (k 1048576) (a (m (-2) (v 18)) (a (m (-2) (v 22)) (a (v 26) (a (m (-1) (v 27)) (a (m (-6) (v 31)) (a (m (-4) (v 32)) (m 8 (v 33))))))))))
def F263 (z:Site74) : Prop := holds (coords z) R263
def R264 : R := (q (a (k 1048576) (a (m (-1) (v 18)) (a (m (-2) (v 22)) (a (m 2 (v 23)) (a (m (-2) (v 25)) (a (v 26) (a (m (-7) (v 27)) (a (m (-4) (v 31)) (a (m (-4) (v 32)) (m (-4) (v 33))))))))))))
def F264 (z:Site74) : Prop := holds (coords z) R264
def R265 : R := (t (a (k 1048577) (a (m (-4) (v 17)) (a (v 30) (a (m (-5) (v 31)) (m (-5) (v 32)))))))
def F265 (z:Site74) : Prop := holds (coords z) R265
def R266 : R := (t (a (k 1640000) (a (m (-150) (v 5)) (a (m (-230) (v 6)) (a (m (-183) (v 9)) (m (-90) (v 31)))))))
def F266 (z:Site74) : Prop := holds (coords z) R266
def R267 : R := (t (a (k 2190000) (a (m (-6) (v 17)) (a (m (-4) (v 22)) (a (m (-3) (v 23)) (a (m 6 (v 27)) (a (m 2 (v 30)) (a (m (-10) (v 31)) (a (m (-10) (v 32)) (a (m 4 (v 33)) (m (-2) (v 34))))))))))))
def F267 (z:Site74) : Prop := holds (coords z) R267
def R268 : R := (t (a (k 3145727) (a (m (-8) (v 17)) (a (m (-6) (v 22)) (a (m (-8) (v 23)) (a (m 16 (v 27)) (a (m 6 (v 30)) (a (m (-14) (v 31)) (a (m (-14) (v 32)) (a (m 6 (v 33)) (m (-6) (v 34))))))))))))
def F268 (z:Site74) : Prop := holds (coords z) R268
def R269 : R := (t (a (k 4194303) (a (m (-12) (v 17)) (a (m (-8) (v 22)) (a (m (-6) (v 23)) (a (m 12 (v 27)) (a (m 4 (v 30)) (a (m (-20) (v 31)) (a (m (-20) (v 32)) (a (m 8 (v 33)) (m (-4) (v 34))))))))))))
def F269 (z:Site74) : Prop := holds (coords z) R269
def R270 : R := (q (a (k 5242880) (a (m (-4) (v 18)) (a (m (-2) (v 22)) (a (m (-8) (v 23)) (a (m (-8) (v 25)) (a (v 26) (a (m 7 (v 27)) (a (m 2 (v 29)) (a (m (-20) (v 31)) (a (m (-20) (v 32)) (m 8 (v 33)))))))))))))
def F270 (z:Site74) : Prop := holds (coords z) R270
def R271 : R := (q (a (k 5242880) (a (m (-4) (v 18)) (a (m (-2) (v 22)) (a (m (-8) (v 23)) (a (m (-8) (v 25)) (a (v 26) (a (m 7 (v 27)) (a (m (-20) (v 31)) (a (m (-20) (v 32)) (m 10 (v 33))))))))))))
def F271 (z:Site74) : Prop := holds (coords z) R271
def R272 : R := (q (a (k 20971520) (a (m (-12) (v 18)) (a (m (-40) (v 22)) (a (m (-35) (v 23)) (a (m (-50) (v 25)) (a (m 14 (v 26)) (a (m 6 (v 27)) (a (m (-72) (v 31)) (a (m (-72) (v 32)) (m 120 (v 33))))))))))))
def F272 (z:Site74) : Prop := holds (coords z) R272
def R273 : R := (q (a (k 23068672) (a (m (-12) (v 18)) (a (m (-44) (v 22)) (a (m (-27) (v 23)) (a (m (-60) (v 25)) (a (m 16 (v 26)) (a (m (-22) (v 27)) (a (m (-120) (v 31)) (a (m (-112) (v 32)) (m 52 (v 33))))))))))))
def F273 (z:Site74) : Prop := holds (coords z) R273
def R274 : R := (q (a (k 41943040) (a (m (-40) (v 18)) (a (m (-80) (v 22)) (a (m (-45) (v 23)) (a (m (-60) (v 25)) (a (m 30 (v 26)) (a (m (-200) (v 31)) (a (m (-184) (v 32)) (m 176 (v 33)))))))))))
def F274 (z:Site74) : Prop := holds (coords z) R274
def R275 : R := (q (a (k 232783872) (a (m (-208) (v 18)) (a (m (-228) (v 22)) (a (m (-253) (v 23)) (a (m (-380) (v 25)) (a (m 132 (v 26)) (a (m (-6) (v 27)) (a (m (-1040) (v 31)) (a (m (-1040) (v 32)) (m 1040 (v 33))))))))))))
def F275 (z:Site74) : Prop := holds (coords z) R275
def R276 : R := (q (a (k 40052402791616) (a (m (-14406840) (v 4)) (a (m 244702738 (v 5)) (a (m (-127580994) (v 6)) (a (m 129280436 (v 7)) (a (m (-835882) (v 15)) (a (m (-37754294) (v 18)) (a (m (-39913714) (v 22)) (a (m (-13855664) (v 23)) (a (m (-53771848) (v 25)) (a (m 38196915 (v 26)) (a (m (-64257435) (v 27)) (a (m (-8080100) (v 29)) (a (m 7342204 (v 30)) (a (m (-165903076) (v 31)) (a (m (-165903076) (v 32)) (a (m 200000000 (v 33)) (a (m (-7342204) (v 34)) (m (-1006062) (v 36)))))))))))))))))))))
def F276 (z:Site74) : Prop := holds (coords z) R276
def R277 : R := (q (a (k 45880746002784) (a (m (-10439262) (v 4)) (a (m 283087288 (v 5)) (a (m (-21174624) (v 6)) (a (m 165478166 (v 7)) (a (m 63408 (v 11)) (a (m (-761934) (v 15)) (a (m (-39280416) (v 18)) (a (m (-39048290) (v 22)) (a (m 78497424 (v 23)) (a (m (-86917334) (v 25)) (a (m 43755233 (v 26)) (a (m (-287667415) (v 27)) (a (m 31704 (v 30)) (a (m (-200000000) (v 31)) (a (m (-117609122) (v 32)) (a (m 200000000 (v 33)) (a (m (-31704) (v 34)) (m (-4268416) (v 36)))))))))))))))))))))
def F277 (z:Site74) : Prop := holds (coords z) R277
def R278 : R := (q (a (k 49423055662368) (a (m (-783376) (v 4)) (a (m 298516426 (v 5)) (a (m (-9252922) (v 6)) (a (m 172315876 (v 7)) (a (m 200000000 (v 11)) (a (m (-2093174) (v 15)) (a (m (-48486108) (v 18)) (a (m (-29228334) (v 22)) (a (m 67343126 (v 23)) (a (m (-75343660) (v 25)) (a (m 47133305 (v 26)) (a (m (-257163217) (v 27)) (a (m (-71424888) (v 29)) (a (m 371594 (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (a (m (-371594) (v 34)) (m (-1741686) (v 36))))))))))))))))))))))
def F278 (z:Site74) : Prop := holds (coords z) R278
def R279 : R := (t (a (k 853998964675072) (a (m 40019120 (v 1)) (a (m 3612576080 (v 5)) (a (m 3441644320 (v 6)) (a (m 1760841280 (v 7)) (a (m (-4001912000) (v 9)) (a (m 5262720559 (v 10)) (a (m (-1800860400) (v 17)) (a (m (-4376675341) (v 31)) (a (m (-17263035700) (v 32)) (m (-6457615581) (v 33)))))))))))))
def F279 (z:Site74) : Prop := holds (coords z) R279
def R280 : R := (q (v 0))
def F280 (z:Site74) : Prop := holds (coords z) R280
def R281 : R := (q (a (v 0) (a (v 3) (a (m (-1) (v 23)) (a (m (-2) (v 26)) (m 4 (v 27)))))))
def F281 (z:Site74) : Prop := holds (coords z) R281
def R282 : R := (q (a (v 0) (a (m 2 (v 3)) (a (m (-2) (v 23)) (a (m (-4) (v 26)) (m 8 (v 27)))))))
def F282 (z:Site74) : Prop := holds (coords z) R282
def R283 : R := (q (a (v 0) (a (m (-1) (v 23)) (a (m (-2) (v 26)) (m 4 (v 27))))))
def F283 (z:Site74) : Prop := holds (coords z) R283
def R284 : R := (q (m (-1) (v 1)))
def F284 (z:Site74) : Prop := holds (coords z) R284
def R285 : R := (q (m (-1) (v 2)))
def F285 (z:Site74) : Prop := holds (coords z) R285
def R286 : R := (q (a (v 2) (m (-50) (v 6))))
def F286 (z:Site74) : Prop := holds (coords z) R286
def R287 : R := (q (a (v 3) (a (m (-1) (v 23)) (m 2 (v 26)))))
def F287 (z:Site74) : Prop := holds (coords z) R287
def R288 : R := (q (a (m 5 (v 3)) (a (m 2 (v 13)) (a (m (-4) (v 18)) (a (m 8 (v 22)) (a (m 3 (v 23)) (a (m 8 (v 25)) (a (m (-12) (v 26)) (m 14 (v 27))))))))))
def F288 (z:Site74) : Prop := holds (coords z) R288
def R289 : R := (q (a (m 5 (v 3)) (a (m 2 (v 13)) (a (m (-5) (v 23)) (a (m (-4) (v 26)) (m 14 (v 27)))))))
def F289 (z:Site74) : Prop := holds (coords z) R289
def R290 : R := (q (a (m 21 (v 3)) (a (m 4 (v 15)) (a (m (-24) (v 18)) (a (m 48 (v 22)) (a (m 27 (v 23)) (a (m 48 (v 25)) (a (m (-90) (v 26)) (m 84 (v 27))))))))))
def F290 (z:Site74) : Prop := holds (coords z) R290
def R291 : R := (q (a (m 21 (v 3)) (a (m 4 (v 15)) (a (m (-21) (v 23)) (a (m (-42) (v 26)) (m 84 (v 27)))))))
def F291 (z:Site74) : Prop := holds (coords z) R291
def R292 : R := (q (v 4))
def F292 (z:Site74) : Prop := holds (coords z) R292
def R293 : R := (q (a (m 4 (v 4)) (a (m (-1) (v 23)) (a (m (-2) (v 26)) (m 4 (v 27))))))
def F293 (z:Site74) : Prop := holds (coords z) R293
def R294 : R := (q (m (-1) (v 5)))
def F294 (z:Site74) : Prop := holds (coords z) R294
def R295 : R := (q (a (m (-1) (v 5)) (v 7)))
def F295 (z:Site74) : Prop := holds (coords z) R295
def R296 : R := (q (a (m (-1) (v 5)) (v 8)))
def F296 (z:Site74) : Prop := holds (coords z) R296
def R297 : R := (q (a (m (-2) (v 6)) (a (m (-1) (v 7)) (a (m (-1) (v 28)) (a (m (-1) (v 30)) (v 34))))))
def F297 (z:Site74) : Prop := holds (coords z) R297
def R298 : R := (q (m (-1) (v 6)))
def F298 (z:Site74) : Prop := holds (coords z) R298
def R299 : R := (q (a (m (-1) (v 6)) (v 10)))
def F299 (z:Site74) : Prop := holds (coords z) R299
def R300 : R := (q (v 6))
def F300 (z:Site74) : Prop := holds (coords z) R300
def R301 : R := (q (a (m 4 (v 6)) (a (v 30) (m (-1) (v 34)))))
def F301 (z:Site74) : Prop := holds (coords z) R301
def R302 : R := (q (m (-1) (v 7)))
def F302 (z:Site74) : Prop := holds (coords z) R302
def R303 : R := (q (m (-1) (v 8)))
def F303 (z:Site74) : Prop := holds (coords z) R303
def R304 : R := (q (m (-1) (v 9)))
def F304 (z:Site74) : Prop := holds (coords z) R304
def R305 : R := (q (a (m 4 (v 9)) (a (v 14) (a (m (-1) (v 17)) (v 34)))))
def F305 (z:Site74) : Prop := holds (coords z) R305
def R306 : R := (q (m (-1) (v 10)))
def F306 (z:Site74) : Prop := holds (coords z) R306
def R307 : R := (q (a (v 11) (a (m (-1) (v 23)) (m 2 (v 27)))))
def F307 (z:Site74) : Prop := holds (coords z) R307
def R308 : R := (q (a (m 4 (v 11)) (a (m (-3) (v 23)) (m 6 (v 27)))))
def F308 (z:Site74) : Prop := holds (coords z) R308
def R309 : R := (q (a (m 20 (v 11)) (a (m (-11) (v 23)) (m 22 (v 27)))))
def F309 (z:Site74) : Prop := holds (coords z) R309
def R310 : R := (q (a (m 25 (v 11)) (a (m (-13) (v 23)) (m 26 (v 27)))))
def F310 (z:Site74) : Prop := holds (coords z) R310
def R311 : R := (q (m (-1) (v 12)))
def F311 (z:Site74) : Prop := holds (coords z) R311
def R312 : R := (q (a (v 12) (m (-1) (v 31))))
def F312 (z:Site74) : Prop := holds (coords z) R312
def R313 : R := (q (m (-1) (v 14)))
def F313 (z:Site74) : Prop := holds (coords z) R313
def R314 : R := (q (a (v 15) (a (m (-4) (v 18)) (a (m 8 (v 22)) (a (m 2 (v 23)) (a (m 8 (v 25)) (a (m (-20) (v 26)) (m 24 (v 27)))))))))
def F314 (z:Site74) : Prop := holds (coords z) R314
def R315 : R := (q (a (v 15) (a (m (-6) (v 23)) (a (m (-12) (v 26)) (m 24 (v 27))))))
def F315 (z:Site74) : Prop := holds (coords z) R315
def R316 : R := (q (a (m 2 (v 15)) (a (m (-4) (v 18)) (a (m 8 (v 22)) (a (m 3 (v 23)) (a (m 8 (v 25)) (a (m (-12) (v 26)) (m 14 (v 27)))))))))
def F316 (z:Site74) : Prop := holds (coords z) R316
def R317 : R := (q (a (m 2 (v 15)) (a (m (-5) (v 23)) (a (m (-8) (v 26)) (m 18 (v 27))))))
def F317 (z:Site74) : Prop := holds (coords z) R317
def R318 : R := (q (a (m 2 (v 15)) (a (m (-5) (v 23)) (a (m (-4) (v 26)) (m 14 (v 27))))))
def F318 (z:Site74) : Prop := holds (coords z) R318
def R319 : R := (q (a (m 4 (v 16)) (a (m (-3) (v 23)) (a (m (-6) (v 26)) (m 12 (v 27))))))
def F319 (z:Site74) : Prop := holds (coords z) R319
def R320 : R := (q (a (m (-1) (v 17)) (v 34)))
def F320 (z:Site74) : Prop := holds (coords z) R320
def R321 : R := (q (a (m (-1) (v 18)) (v 19)))
def F321 (z:Site74) : Prop := holds (coords z) R321
def R322 : R := (q (a (m (-1) (v 18)) (a (m 2 (v 22)) (a (m 2 (v 23)) (a (m 2 (v 25)) (m (-2) (v 26)))))))
def F322 (z:Site74) : Prop := holds (coords z) R322
def R323 : R := (q (a (m (-1) (v 18)) (a (m 4 (v 22)) (m 2 (v 34)))))
def F323 (z:Site74) : Prop := holds (coords z) R323
def R324 : R := (q (a (v 18) (m (-1) (v 19))))
def F324 (z:Site74) : Prop := holds (coords z) R324
def R325 : R := (q (a (v 18) (a (m (-4) (v 22)) (m (-2) (v 34)))))
def F325 (z:Site74) : Prop := holds (coords z) R325
def R326 : R := (t (a (v 18) (a (m (-2) (v 22)) (a (m (-2) (v 23)) (a (m (-2) (v 25)) (m 2 (v 26)))))))
def F326 (z:Site74) : Prop := holds (coords z) R326
def R327 : R := (q (a (m (-1) (v 19)) (a (m 2 (v 22)) (a (m 2 (v 23)) (a (m 2 (v 24)) (a (v 25) (m (-1) (v 26))))))))
def F327 (z:Site74) : Prop := holds (coords z) R327
def R328 : R := (q (a (m (-1) (v 19)) (a (m 4 (v 22)) (m 2 (v 34)))))
def F328 (z:Site74) : Prop := holds (coords z) R328
def R329 : R := (q (a (v 19) (a (m (-4) (v 22)) (m (-2) (v 34)))))
def F329 (z:Site74) : Prop := holds (coords z) R329
def R330 : R := (q (a (v 19) (a (m (-2) (v 22)) (a (m (-2) (v 23)) (a (m (-2) (v 24)) (a (m (-1) (v 25)) (v 26)))))))
def F330 (z:Site74) : Prop := holds (coords z) R330
def R331 : R := (q (m (-1) (v 20)))
def F331 (z:Site74) : Prop := holds (coords z) R331
def R332 : R := (q (a (m (-1) (v 21)) (a (v 23) (m 2 (v 24)))))
def F332 (z:Site74) : Prop := holds (coords z) R332
def R333 : R := (q (a (v 21) (a (m (-1) (v 23)) (m (-2) (v 24)))))
def F333 (z:Site74) : Prop := holds (coords z) R333
def R334 : R := (q (a (m (-3) (v 23)) (a (m (-4) (v 24)) (a (m 2 (v 26)) (a (v 34) (v 35))))))
def F334 (z:Site74) : Prop := holds (coords z) R334
def R335 : R := (q (a (m (-2) (v 23)) (a (m (-2) (v 25)) (a (m 2 (v 26)) (a (v 34) (v 35))))))
def F335 (z:Site74) : Prop := holds (coords z) R335
def R336 : R := (q (a (m (-1) (v 23)) (a (m (-4) (v 24)) (m 2 (v 25)))))
def F336 (z:Site74) : Prop := holds (coords z) R336
def R337 : R := (q (a (m (-1) (v 23)) (a (m (-4) (v 26)) (a (m 6 (v 27)) (m 4 (v 36))))))
def F337 (z:Site74) : Prop := holds (coords z) R337
def R338 : R := (q (a (v 23) (a (m 4 (v 24)) (m (-2) (v 25)))))
def F338 (z:Site74) : Prop := holds (coords z) R338
def R339 : R := (q (a (m 2 (v 23)) (a (m 2 (v 25)) (a (m (-2) (v 26)) (a (m (-1) (v 34)) (m (-1) (v 35)))))))
def F339 (z:Site74) : Prop := holds (coords z) R339
def R340 : R := (q (a (m 3 (v 23)) (a (m 4 (v 24)) (a (m (-2) (v 26)) (a (m (-1) (v 34)) (m (-1) (v 35)))))))
def F340 (z:Site74) : Prop := holds (coords z) R340
def R341 : R := (q (a (m (-1) (v 26)) (v 27)))
def F341 (z:Site74) : Prop := holds (coords z) R341
def R342 : R := (t (a (m (-1) (v 26)) (v 27)))
def F342 (z:Site74) : Prop := holds (coords z) R342
def R343 : R := (q (a (v 26) (m (-1) (v 27))))
def F343 (z:Site74) : Prop := holds (coords z) R343
def R344 : R := (t (a (v 26) (m (-1) (v 27))))
def F344 (z:Site74) : Prop := holds (coords z) R344
def R345 : R := (q (a (m (-1) (v 28)) (a (m (-1) (v 30)) (v 34))))
def F345 (z:Site74) : Prop := holds (coords z) R345
def R346 : R := (q (a (v 28) (a (v 30) (m (-1) (v 34)))))
def F346 (z:Site74) : Prop := holds (coords z) R346
def R347 : R := (q (a (v 30) (m (-1) (v 34))))
def F347 (z:Site74) : Prop := holds (coords z) R347
def R348 : R := (q (m (-1) (v 31)))
def F348 (z:Site74) : Prop := holds (coords z) R348
def R349 : R := (q (m (-1) (v 32)))
def F349 (z:Site74) : Prop := holds (coords z) R349
def R350 : R := (q (m (-1) (v 33)))
def F350 (z:Site74) : Prop := holds (coords z) R350
def R351 : R := (q (v 36))
def F351 (z:Site74) : Prop := holds (coords z) R351
def R352 : R := (q (a (k 71303472) (a (m (-50) (v 4)) (a (m 384 (v 5)) (a (m 768 (v 6)) (a (m 224 (v 7)) (a (m (-608) (v 11)) (a (m (-4) (v 15)) (a (m (-61) (v 18)) (a (m (-38) (v 22)) (a (m 122 (v 23)) (a (m (-102) (v 25)) (a (m 56 (v 26)) (a (m (-402) (v 27)) (a (m 80 (v 30)) (a (m (-160) (v 31)) (a (m 448 (v 33)) (m (-80) (v 34)))))))))))))))))))
def F352 (z:Site74) : Prop := holds (coords z) R352
def R353 : R := (q (a (k 74448896) (a (m (-36) (v 4)) (a (m 520 (v 5)) (a (m 544 (v 6)) (a (m 248 (v 7)) (a (m (-224) (v 11)) (a (m (-65) (v 18)) (a (m (-142) (v 22)) (a (m 130 (v 23)) (a (m (-118) (v 25)) (a (m 71 (v 26)) (a (m (-449) (v 27)) (a (m 24 (v 30)) (a (m (-272) (v 31)) (a (m (-272) (v 32)) (a (m 496 (v 33)) (m (-24) (v 34)))))))))))))))))))
def F353 (z:Site74) : Prop := holds (coords z) R353
def R354 : R := (q (a (k 277872640) (a (m (-110) (v 4)) (a (m 1696 (v 5)) (a (m 1888 (v 6)) (a (m 896 (v 7)) (a (m (-992) (v 11)) (a (m (-216) (v 18)) (a (m (-368) (v 22)) (a (m 432 (v 23)) (a (m (-464) (v 25)) (a (m 265 (v 26)) (a (m (-1593) (v 27)) (a (m (-800) (v 31)) (a (m (-800) (v 32)) (a (m 1792 (v 33)) (m (-54) (v 36))))))))))))))))))
def F354 (z:Site74) : Prop := holds (coords z) R354
def R355 : R := (q (a (k 2941261440) (a (m (-656) (v 4)) (a (m 17984 (v 5)) (a (m 21184 (v 6)) (a (m 9792 (v 7)) (a (m (-19584) (v 11)) (a (m (-207) (v 15)) (a (m (-2404) (v 18)) (a (m (-3384) (v 22)) (a (m 4808 (v 23)) (a (m (-4984) (v 25)) (a (m 2805 (v 26)) (a (m (-17405) (v 27)) (a (m (-8192) (v 31)) (a (m (-8192) (v 32)) (a (m 19584 (v 33)) (m (-268) (v 36)))))))))))))))))))
def F355 (z:Site74) : Prop := holds (coords z) R355
def R356 : R := (q (a (k 3281005760) (a (m (-818) (v 4)) (a (m 19392 (v 5)) (a (m 22912 (v 6)) (a (m 11456 (v 7)) (a (m (-53) (v 15)) (a (m (-2758) (v 18)) (a (m (-2420) (v 22)) (a (m 5516 (v 23)) (a (m (-5940) (v 25)) (a (m 3129 (v 26)) (a (m (-20101) (v 27)) (a (m (-7936) (v 31)) (a (m (-7936) (v 32)) (a (m 22912 (v 33)) (m (-272) (v 36))))))))))))))))))
def F356 (z:Site74) : Prop := holds (coords z) R356
def R357 : R := (q (a (k 12277909696) (a (m (-12625) (v 4)) (a (m 66656 (v 5)) (a (m 82880 (v 6)) (a (m 41440 (v 7)) (a (m (-25216) (v 11)) (a (m (-1010) (v 15)) (a (m (-10557) (v 18)) (a (m (-4102) (v 22)) (a (m 21114 (v 23)) (a (m (-20326) (v 25)) (a (m 8679 (v 26)) (a (m (-71233) (v 27)) (a (m (-25216) (v 31)) (m 82880 (v 33)))))))))))))))))
def F357 (z:Site74) : Prop := holds (coords z) R357
def R358 : R := (q (a (k 20260659968) (a (m (-2492) (v 4)) (a (m 124672 (v 5)) (a (m 150528 (v 6)) (a (m 68800 (v 7)) (a (m (-1733) (v 15)) (a (m (-17026) (v 18)) (a (m (-21820) (v 22)) (a (m 34052 (v 23)) (a (m (-34748) (v 25)) (a (m 19322 (v 26)) (a (m (-122174) (v 27)) (a (m (-68800) (v 31)) (a (m (-68800) (v 32)) (a (m 137600 (v 33)) (m (-1366) (v 36))))))))))))))))))
def F358 (z:Site74) : Prop := holds (coords z) R358
def R359 : R := (q (a (k 25846625280) (a (m (-26975) (v 4)) (a (m 137728 (v 5)) (a (m 172544 (v 6)) (a (m 86272 (v 7)) (a (m (-121088) (v 11)) (a (m (-2158) (v 15)) (a (m (-21568) (v 18)) (a (m (-8320) (v 22)) (a (m 43136 (v 23)) (a (m (-43136) (v 25)) (a (m 18175 (v 26)) (a (m (-147583) (v 27)) (a (m (-51456) (v 31)) (a (m (-51456) (v 32)) (m 172544 (v 33))))))))))))))))))
def F359 (z:Site74) : Prop := holds (coords z) R359
def R360 : R := (q (a (k 34108284032) (a (m (-9187) (v 4)) (a (m 203904 (v 5)) (a (m 227328 (v 6)) (a (m 113664 (v 7)) (a (m (-137088) (v 11)) (a (m (-929) (v 13)) (a (m (-33208) (v 18)) (a (m (-23824) (v 22)) (a (m 66416 (v 23)) (a (m (-47248) (v 25)) (a (m 29203 (v 26)) (a (m (-209283) (v 27)) (a (m (-180480) (v 31)) (a (m (-90240) (v 32)) (a (m 137088 (v 33)) (m (-4851) (v 36)))))))))))))))))))
def F360 (z:Site74) : Prop := holds (coords z) R360
def R361 : R := (q (a (k 39186787712) (a (m (-3632) (v 4)) (a (m 227008 (v 5)) (a (m 296512 (v 6)) (a (m 130880 (v 7)) (a (m (-261760) (v 11)) (a (m (-2626) (v 15)) (a (m (-29604) (v 18)) (a (m (-36920) (v 22)) (a (m 59208 (v 23)) (a (m (-71672) (v 25)) (a (m 37371 (v 26)) (a (m (-227459) (v 27)) (a (m (-96128) (v 31)) (m 261760 (v 33)))))))))))))))))
def F361 (z:Site74) : Prop := holds (coords z) R361
def R362 : R := (q (a (k 40394802880) (a (m (-3295) (v 4)) (a (m 230784 (v 5)) (a (m 307840 (v 6)) (a (m 134656 (v 7)) (a (m (-269312) (v 11)) (a (m (-2726) (v 15)) (a (m (-29771) (v 18)) (a (m (-36586) (v 22)) (a (m 59542 (v 23)) (a (m (-75114) (v 25)) (a (m 38523 (v 26)) (a (m (-232721) (v 27)) (a (m (-96128) (v 31)) (a (m (-96128) (v 32)) (m 269312 (v 33))))))))))))))))))
def F362 (z:Site74) : Prop := holds (coords z) R362
def R363 : R := (q (a (k 45312157408) (a (m (-6438) (v 4)) (a (m 269508 (v 5)) (a (m 52 (v 6)) (a (m 154706 (v 7)) (a (m (-8) (v 11)) (a (m (-1486) (v 15)) (a (m (-31592) (v 18)) (a (m (-51618) (v 22)) (a (m 63164 (v 23)) (a (m (-91522) (v 25)) (a (m 43209 (v 26)) (a (m (-261059) (v 27)) (a (m 2714 (v 30)) (a (m (-200008) (v 31)) (a (m (-200008) (v 32)) (a (m 187478 (v 33)) (a (m (-2714) (v 34)) (m (-3590) (v 36)))))))))))))))))))))
def F363 (z:Site74) : Prop := holds (coords z) R363
def R364 : R := (q (a (k 45406586656) (a (m (-1988) (v 4)) (a (m 258936 (v 5)) (a (m 60 (v 6)) (a (m 155174 (v 7)) (a (m (-8) (v 11)) (a (m (-518) (v 13)) (a (m (-1998) (v 15)) (a (m (-31649) (v 18)) (a (m (-40464) (v 22)) (a (m 63276 (v 23)) (a (m (-91876) (v 25)) (a (m 43299 (v 26)) (a (m (-261727) (v 27)) (a (m 8 (v 30)) (a (m (-200008) (v 31)) (a (m (-200008) (v 32)) (a (m 187736 (v 33)) (a (m (-8) (v 34)) (m (-8) (v 36))))))))))))))))))))))
def F364 (z:Site74) : Prop := holds (coords z) R364
def R365 : R := (q (a (k 51755166720) (a (m (-52475) (v 4)) (a (m 274816 (v 5)) (a (m 343808 (v 6)) (a (m 171904 (v 7)) (a (m (-343808) (v 11)) (a (m (-4198) (v 15)) (a (m (-42976) (v 18)) (a (m (-16960) (v 22)) (a (m 85952 (v 23)) (a (m (-85952) (v 25)) (a (m 36763 (v 26)) (a (m (-294619) (v 27)) (a (m (-102912) (v 31)) (a (m (-102912) (v 32)) (m 343808 (v 33))))))))))))))))))
def F365 (z:Site74) : Prop := holds (coords z) R365
def R366 : R := (q (a (k 77303120000) (a (m (-1728) (v 1)) (a (m (-32492) (v 4)) (a (m 445288 (v 5)) (a (m 535864 (v 6)) (a (m 245288 (v 7)) (a (m (-8) (v 11)) (a (m (-3832) (v 15)) (a (m (-52009) (v 18)) (a (m (-95982) (v 22)) (a (m (-186550) (v 23)) (a (m (-141270) (v 25)) (a (m 73718 (v 26)) (a (m 158112 (v 27)) (a (m 5168 (v 30)) (a (m (-200008) (v 31)) (a (m (-200008) (v 32)) (a (m 490540 (v 33)) (a (m (-5168) (v 34)) (m (-5652) (v 36))))))))))))))))))))))
def F366 (z:Site74) : Prop := holds (coords z) R366
def R367 : R := (q (a (k 78043175040) (a (m (-8688) (v 4)) (a (m 452608 (v 5)) (a (m 588800 (v 6)) (a (m 260352 (v 7)) (a (m (-520704) (v 11)) (a (m (-5342) (v 15)) (a (m (-58382) (v 18)) (a (m (-75492) (v 22)) (a (m 116764 (v 23)) (a (m (-143588) (v 25)) (a (m 74427 (v 26)) (a (m (-451543) (v 27)) (a (m (-192256) (v 31)) (m 520704 (v 33)))))))))))))))))
def F367 (z:Site74) : Prop := holds (coords z) R367
def R368 : R := (q (a (k 80780298016) (a (m (-22204) (v 4)) (a (m 458054 (v 5)) (a (m 58 (v 6)) (a (m 258054 (v 7)) (a (m (-316086) (v 11)) (a (m (-5388) (v 13)) (a (m (-1220) (v 15)) (a (m (-58625) (v 18)) (a (m (-82750) (v 22)) (a (m 117228 (v 23)) (a (m (-140804) (v 25)) (a (m 77034 (v 26)) (a (m (-452294) (v 27)) (a (m 8 (v 30)) (a (m (-200008) (v 31)) (a (m (-329252) (v 32)) (a (m 516072 (v 33)) (a (m (-8) (v 34)) (m (-998) (v 36))))))))))))))))))))))
def F368 (z:Site74) : Prop := holds (coords z) R368
def R369 : R := (q (a (k 81584555808) (a (m (-22714) (v 4)) (a (m 460466 (v 5)) (a (m 54 (v 6)) (a (m 260466 (v 7)) (a (m (-320912) (v 11)) (a (m (-5998) (v 13)) (a (m (-1194) (v 15)) (a (m (-58072) (v 18)) (a (m (-83856) (v 22)) (a (m 116124 (v 23)) (a (m (-144322) (v 25)) (a (m 77801 (v 26)) (a (m (-454371) (v 27)) (a (m 8 (v 30)) (a (m (-200008) (v 31)) (a (m (-200008) (v 32)) (a (m 411122 (v 33)) (m (-8) (v 34)))))))))))))))))))))
def F369 (z:Site74) : Prop := holds (coords z) R369
def R370 : R := (q (a (k 149848850432) (a (m (-50521) (v 1)) (a (m (-100000000) (v 4)) (a (m 555502 (v 5)) (a (m 527896 (v 6)) (a (m 347910 (v 7)) (a (m (-100000000) (v 11)) (a (m 106465 (v 18)) (a (m (-325766) (v 22)) (a (m (-482345) (v 23)) (a (m (-655596) (v 25)) (a (m 142907 (v 26)) (a (m 166187 (v 27)) (a (m (-94756) (v 30)) (a (m (-2341696) (v 31)) (a (m (-592712) (v 32)) (a (m (-3053897) (v 33)) (m 94756 (v 34))))))))))))))))))))
def F370 (z:Site74) : Prop := holds (coords z) R370
def R371 : R := (q (a (k 269642451328) (a (m (-187225) (v 4)) (a (m 1470720 (v 5)) (a (m 1786880 (v 6)) (a (m 893440 (v 7)) (a (m (-1786880) (v 11)) (a (m (-16302) (v 13)) (a (m (-5166) (v 15)) (a (m (-230630) (v 18)) (a (m (-116020) (v 22)) (a (m 461260 (v 23)) (a (m (-432180) (v 25)) (a (m 208242 (v 26)) (a (m (-1562942) (v 27)) (a (m (-577280) (v 31)) (a (m (-577280) (v 32)) (a (m 1786880 (v 33)) (m (-2104) (v 36))))))))))))))))))))
def F371 (z:Site74) : Prop := holds (coords z) R371
def R372 : R := (q (a (k 273750630016) (a (m (-160995) (v 4)) (a (m 1544000 (v 5)) (a (m 1851520 (v 6)) (a (m 925760 (v 7)) (a (m (-14654) (v 13)) (a (m (-6102) (v 15)) (a (m (-245290) (v 18)) (a (m (-127660) (v 22)) (a (m 490580 (v 23)) (a (m (-435180) (v 25)) (a (m 217104 (v 26)) (a (m (-1633444) (v 27)) (a (m (-618240) (v 31)) (a (m (-618240) (v 32)) (a (m 1851520 (v 33)) (m (-7748) (v 36)))))))))))))))))))
def F372 (z:Site74) : Prop := holds (coords z) R372
def R373 : R := (q (a (k 284711856704) (a (m (-287475) (v 4)) (a (m 1559024 (v 5)) (a (m (-12042612196) (v 6)) (a (m 955248 (v 7)) (a (m (-1251776) (v 11)) (a (m (-22998) (v 15)) (a (m (-248246) (v 18)) (a (m (-107284) (v 22)) (a (m 496492 (v 23)) (a (m (-458756) (v 25)) (a (m 202527 (v 26)) (a (m (-1654267) (v 27)) (a (m (-603776) (v 31)) (m 1910496 (v 33)))))))))))))))))
def F373 (z:Site74) : Prop := holds (coords z) R373
def R374 : R := (q (a (k 322143966720) (a (m (-24290) (v 4)) (a (m 1850368 (v 5)) (a (m 2458624 (v 6)) (a (m 1077248 (v 7)) (a (m (-2154496) (v 11)) (a (m (-21707) (v 15)) (a (m (-239896) (v 18)) (a (m (-293328) (v 22)) (a (m 479792 (v 23)) (a (m (-597456) (v 25)) (a (m 307213 (v 26)) (a (m (-1864253) (v 27)) (a (m (-773120) (v 31)) (a (m (-773120) (v 32)) (a (m 2154496 (v 33)) (m (-1349) (v 36)))))))))))))))))))
def F374 (z:Site74) : Prop := holds (coords z) R374
def R375 : R := (q (a (k 326435902208) (a (m (-58188) (v 4)) (a (m 1982976 (v 5)) (a (m 2383360 (v 6)) (a (m 1091584 (v 7)) (a (m (-1291776) (v 11)) (a (m (-26180) (v 15)) (a (m (-267206) (v 18)) (a (m (-356980) (v 22)) (a (m 534412 (v 23)) (a (m (-557172) (v 25)) (a (m 311311 (v 26)) (a (m (-1937307) (v 27)) (a (m (-891392) (v 31)) (a (m (-891392) (v 32)) (a (m 2183168 (v 33)) (m (-22338) (v 36)))))))))))))))))))
def F375 (z:Site74) : Prop := holds (coords z) R375
def R376 : R := (q (a (k 646996444160) (a (m (-49390) (v 4)) (a (m 3710464 (v 5)) (a (m 4946432 (v 6)) (a (m 2164224 (v 7)) (a (m (-2782208) (v 11)) (a (m (-43741) (v 15)) (a (m (-476748) (v 18)) (a (m (-592744) (v 22)) (a (m 953496 (v 23)) (a (m (-1210728) (v 25)) (a (m 617009 (v 26)) (a (m (-3734729) (v 27)) (a (m (-1546240) (v 31)) (a (m (-1546240) (v 32)) (a (m 4328448 (v 33)) (m (-1207) (v 36)))))))))))))))))))
def F376 (z:Site74) : Prop := holds (coords z) R376
def R377 : R := (q (a (k 796561124096) (a (m (-132188) (v 4)) (a (m 4935424 (v 5)) (a (m 5381504 (v 6)) (a (m 2690752 (v 7)) (a (m (-2031616) (v 11)) (a (m (-65533) (v 15)) (a (m (-670770) (v 18)) (a (m (-903132) (v 22)) (a (m 1341540 (v 23)) (a (m (-1349212) (v 25)) (a (m 759658 (v 26)) (a (m (-4791950) (v 27)) (a (m (-2244672) (v 31)) (a (m (-213056) (v 32)) (a (m 5381504 (v 33)) (m (-53734) (v 36)))))))))))))))))))
def F377 (z:Site74) : Prop := holds (coords z) R377
def R378 : R := (q (a (k 2477642481664) (a (m (-1152523) (v 4)) (a (m 17778003 (v 5)) (a (m (-9984548619) (v 6)) (a (m 8307346 (v 7)) (a (m (-50) (v 11)) (a (m (-2368936) (v 18)) (a (m (-4732785) (v 22)) (a (m (-2390170) (v 23)) (a (m (-3569474) (v 25)) (a (m 2362864 (v 26)) (a (m (-1151998) (v 27)) (a (m 888994 (v 30)) (a (m (-11101732) (v 31)) (a (m (-549685) (v 32)) (a (m 16613490 (v 33)) (m (-888994) (v 34)))))))))))))))))))
def F378 (z:Site74) : Prop := holds (coords z) R378
def R379 : R := (q (a (k 4201647388544) (a (m (-247563) (v 1)) (a (m (-1096271) (v 4)) (a (m 21352511 (v 5)) (a (m 28822035 (v 6)) (a (m 13607501 (v 7)) (a (m (-50) (v 11)) (a (m (-296353) (v 15)) (a (m (-1818050) (v 18)) (a (m (-4108910) (v 22)) (a (m 3635500 (v 23)) (a (m (-9971401) (v 25)) (a (m 4006989 (v 26)) (a (m (-21249390) (v 27)) (a (m (-18490982) (v 31)) (a (m (-17534051) (v 32)) (a (m 16468080 (v 33)) (m (-366767) (v 36))))))))))))))))))))
def F379 (z:Site74) : Prop := holds (coords z) R379
def R380 : R := (q (a (k 4264955066880) (a (m (-250064) (v 1)) (a (m (-886355) (v 4)) (a (m 21589938 (v 5)) (a (m 30032520 (v 6)) (a (m 13745056 (v 7)) (a (m (-50) (v 11)) (a (m (-464750) (v 15)) (a (m (-2130528) (v 18)) (a (m (-3583826) (v 22)) (a (m 4260456 (v 23)) (a (m (-9484000) (v 25)) (a (m 3510016 (v 26)) (a (m (-21514928) (v 27)) (a (m (-17961176) (v 31)) (a (m (-17710747) (v 32)) (a (m 16635241 (v 33)) (m (-345476) (v 36))))))))))))))))))))
def F380 (z:Site74) : Prop := holds (coords z) R380
def R381 : R := (q (a (k 4512770799072) (a (m (-2145535) (v 4)) (a (m 25620804 (v 5)) (a (m (-9964352780) (v 6)) (a (m 15317006 (v 7)) (a (m (-10779273) (v 11)) (a (m (-119194) (v 15)) (a (m (-3593358) (v 18)) (a (m (-3117082) (v 22)) (a (m 7186116 (v 23)) (a (m (-8130290) (v 25)) (a (m 4303689 (v 26)) (a (m (-26806211) (v 27)) (a (m (-34911842) (v 31)) (a (m (-2456046) (v 32)) (m 30632811 (v 33))))))))))))))))))
def F381 (z:Site74) : Prop := holds (coords z) R381
def R382 : R := (q (a (k 4529229247968) (a (m (-4133687) (v 4)) (a (m 25191969 (v 5)) (a (m (-9963923945) (v 6)) (a (m 15317006 (v 7)) (a (m (-50) (v 11)) (a (m (-330691) (v 15)) (a (m (-4055522) (v 18)) (a (m (-1763919) (v 22)) (a (m (-1711952) (v 23)) (a (m (-7205962) (v 25)) (a (m 3327312 (v 26)) (a (m (-7109370) (v 27)) (a (m (-35266273) (v 31)) (a (m (-2633261) (v 32)) (m 30632811 (v 33))))))))))))))))))
def F382 (z:Site74) : Prop := holds (coords z) R382
def R383 : R := (q (a (k 4532444594176) (a (m (-2033175) (v 4)) (a (m 32647564 (v 5)) (a (m (-9971564228) (v 6)) (a (m 15270834 (v 7)) (a (m (-13132240) (v 11)) (a (m (-4352460) (v 18)) (a (m (-8671810) (v 22)) (a (m 8704320 (v 23)) (a (m (-6565914) (v 25)) (a (m 4322476 (v 26)) (a (m (-28297030) (v 27)) (a (m 1053123 (v 30)) (a (m (-35060363) (v 31)) (a (m (-2529007) (v 32)) (a (m 30540468 (v 33)) (m (-1053123) (v 34)))))))))))))))))))
def F383 (z:Site74) : Prop := holds (coords z) R383
def R384 : R := (q (a (k 4544683823040) (a (m (-391555) (v 4)) (a (m 26717727 (v 5)) (a (m (-9965449703) (v 6)) (a (m 15317006 (v 7)) (a (m (-17865810) (v 11)) (a (m (-310904) (v 15)) (a (m (-3461212) (v 18)) (a (m (-4478297) (v 22)) (a (m 6921824 (v 23)) (a (m (-8394582) (v 25)) (a (m 4334117 (v 26)) (a (m (-26572347) (v 27)) (a (m (-11400971) (v 31)) (a (m (-2506679) (v 32)) (m 30632811 (v 33))))))))))))))))))
def F384 (z:Site74) : Prop := holds (coords z) R384
def R385 : R := (q (a (k 4546268448640) (a (m (-595210) (v 4)) (a (m 28470068 (v 5)) (a (m (-19966257268) (v 6)) (a (m 15553200 (v 7)) (a (m (-11637336) (v 11)) (a (m (-441608) (v 15)) (a (m (-3846751) (v 18)) (a (m (-5223366) (v 22)) (a (m 7692302 (v 23)) (a (m (-7859698) (v 25)) (a (m 4335634 (v 26)) (a (m (-27579936) (v 27)) (a (m (-20000900) (v 31)) (a (m (-700) (v 32)) (a (m 18817840 (v 33)) (m (-153628) (v 36)))))))))))))))))))
def F385 (z:Site74) : Prop := holds (coords z) R385
def R386 : R := (q (a (k 4602531862784) (a (m (-242152) (v 4)) (a (m 26923646 (v 5)) (a (m (-19964516750) (v 6)) (a (m 15601724 (v 7)) (a (m (-100) (v 11)) (a (m (-311382) (v 15)) (a (m (-3510745) (v 18)) (a (m (-4300432) (v 22)) (a (m (-3094696) (v 23)) (a (m (-8580234) (v 25)) (a (m 4389245 (v 26)) (a (m (-6780087) (v 27)) (a (m (-20000900) (v 31)) (a (m (-700) (v 32)) (m 18876556 (v 33))))))))))))))))))
def F386 (z:Site74) : Prop := holds (coords z) R386
def R387 : R := (q (a (k 4602585788928) (a (m (-242152) (v 4)) (a (m 26923646 (v 5)) (a (m (-19964516750) (v 6)) (a (m 15601724 (v 7)) (a (m (-100) (v 11)) (a (m (-311382) (v 15)) (a (m (-3510745) (v 18)) (a (m (-4300432) (v 22)) (a (m (-3094696) (v 23)) (a (m (-8580234) (v 25)) (a (m 4389245 (v 26)) (a (m (-6780087) (v 27)) (a (m (-20000900) (v 31)) (a (m (-700) (v 32)) (m 18876556 (v 33))))))))))))))))))
def F387 (z:Site74) : Prop := holds (coords z) R387
def R388 : R := (q (a (k 4602693641216) (a (m (-242152) (v 4)) (a (m 26923646 (v 5)) (a (m (-19964516750) (v 6)) (a (m 15601724 (v 7)) (a (m (-100) (v 11)) (a (m (-311382) (v 15)) (a (m (-3510745) (v 18)) (a (m (-4300432) (v 22)) (a (m (-3094696) (v 23)) (a (m (-8580234) (v 25)) (a (m 4389245 (v 26)) (a (m (-6780087) (v 27)) (a (m (-20000900) (v 31)) (a (m (-700) (v 32)) (m 18876556 (v 33))))))))))))))))))
def F388 (z:Site74) : Prop := holds (coords z) R388
def R389 : R := (q (a (k 4602909345792) (a (m (-242152) (v 4)) (a (m 26923646 (v 5)) (a (m (-19964516750) (v 6)) (a (m 15601724 (v 7)) (a (m (-100) (v 11)) (a (m (-311382) (v 15)) (a (m (-3510745) (v 18)) (a (m (-4300432) (v 22)) (a (m (-3094696) (v 23)) (a (m (-8580234) (v 25)) (a (m 4389245 (v 26)) (a (m (-6780087) (v 27)) (a (m (-20000900) (v 31)) (a (m (-700) (v 32)) (m 18876556 (v 33))))))))))))))))))
def F389 (z:Site74) : Prop := holds (coords z) R389
def R390 : R := (q (a (k 4700600404992) (a (m (-2142696) (v 4)) (a (m 26664928 (v 5)) (a (m (-19964258032) (v 6)) (a (m 15601724 (v 7)) (a (m (-20401364) (v 11)) (a (m (-119034) (v 15)) (a (m (-3809261) (v 18)) (a (m (-3444682) (v 22)) (a (m 7617322 (v 23)) (a (m (-7983202) (v 25)) (a (m 4482807 (v 26)) (a (m (-27700653) (v 27)) (a (m (-20000900) (v 31)) (a (m (-700) (v 32)) (m 18876556 (v 33))))))))))))))))))
def F390 (z:Site74) : Prop := holds (coords z) R390
def R391 : R := (q (a (k 4758563613408) (a (m (-1054845) (v 4)) (a (m 27141148 (v 5)) (a (m (-9966286620) (v 6)) (a (m 15213632 (v 7)) (a (m (-35141889) (v 11)) (a (m (-237155) (v 15)) (a (m (-3665995) (v 18)) (a (m (-4595526) (v 22)) (a (m 7331390 (v 23)) (a (m (-7881642) (v 25)) (a (m 4538092 (v 26)) (a (m (-27082514) (v 27)) (a (m 2357837 (v 30)) (a (m (-34805262) (v 31)) (a (m (-2399847) (v 32)) (a (m 30426064 (v 33)) (m (-2357837) (v 34))))))))))))))))))))
def F391 (z:Site74) : Prop := holds (coords z) R391
def R392 : R := (q (a (k 5218554085376) (a (m (-2451858) (v 4)) (a (m 37475682 (v 5)) (a (m 32537206 (v 6)) (a (m 17509222 (v 7)) (a (m (-4000) (v 11)) (a (m (-5000429) (v 18)) (a (m (-9965602) (v 22)) (a (m 5050386 (v 23)) (a (m (-7508364) (v 25)) (a (m 4976801 (v 26)) (a (m (-22585937) (v 27)) (a (m (-28430884) (v 31)) (a (m (-22214694) (v 32)) (m 21368604 (v 33)))))))))))))))))
def F392 (z:Site74) : Prop := holds (coords z) R392
def R393 : R := (q (a (k 7222835710976) (a (m (-301796) (v 4)) (a (m 41896912 (v 5)) (a (m (-19943612408) (v 6)) (a (m 24571126 (v 7)) (a (m (-100) (v 11)) (a (m (-506998) (v 15)) (a (m (-5365409) (v 18)) (a (m (-6594968) (v 22)) (a (m 10729616 (v 23)) (a (m (-13840308) (v 25)) (a (m 6888133 (v 26)) (a (m (-42187673) (v 27)) (a (m (-62703602) (v 31)) (a (m (-31352052) (v 32)) (m 49139850 (v 33))))))))))))))))))
def F393 (z:Site74) : Prop := holds (coords z) R393
def R394 : R := (q (a (k 7231644761600) (a (m (-4250494) (v 4)) (a (m 39781538 (v 5)) (a (m (-19941497042) (v 6)) (a (m 24571124 (v 7)) (a (m (-100) (v 11)) (a (m (-236134) (v 15)) (a (m (-5493721) (v 18)) (a (m (-4222972) (v 22)) (a (m 10986242 (v 23)) (a (m (-13583682) (v 25)) (a (m 6896538 (v 26)) (a (m (-42452704) (v 27)) (a (m (-62507042) (v 31)) (a (m (-31253772) (v 32)) (m 49139850 (v 33))))))))))))))))))
def F394 (z:Site74) : Prop := holds (coords z) R394
def R395 : R := (q (a (k 7252630487296) (a (m (-7692558) (v 4)) (a (m 39020166 (v 5)) (a (m (-19940735670) (v 6)) (a (m 24571124 (v 7)) (a (m (-100) (v 11)) (a (m (-615396) (v 15)) (a (m (-6142706) (v 18)) (a (m (-2163630) (v 22)) (a (m 12284212 (v 23)) (a (m (-12285712) (v 25)) (a (m 5070363 (v 26)) (a (m (-41924499) (v 27)) (a (m (-62703602) (v 31)) (a (m (-31352052) (v 32)) (m 49139850 (v 33))))))))))))))))))
def F395 (z:Site74) : Prop := holds (coords z) R395
def R396 : R := (q (a (k 7288834355200) (a (m (-4311094) (v 4)) (a (m 39910818 (v 5)) (a (m (-19941626322) (v 6)) (a (m 24571124 (v 7)) (a (m (-100) (v 11)) (a (m (-239500) (v 15)) (a (m (-5558361) (v 18)) (a (m (-4222972) (v 22)) (a (m (-5173732) (v 23)) (a (m (-13454402) (v 25)) (a (m 6951078 (v 26)) (a (m (-10058016) (v 27)) (a (m (-62703602) (v 31)) (a (m (-31352052) (v 32)) (m 49139850 (v 33))))))))))))))))))
def F396 (z:Site74) : Prop := holds (coords z) R396
def R397 : R := (q (a (k 7301407107264) (a (m (-276360) (v 4)) (a (m 41945602 (v 5)) (a (m (-19943661098) (v 6)) (a (m 24571126 (v 7)) (a (m (-15962538) (v 11)) (a (m (-488322) (v 15)) (a (m (-5465953) (v 18)) (a (m (-6442570) (v 22)) (a (m 10930704 (v 23)) (a (m (-13639220) (v 25)) (a (m 6963121 (v 26)) (a (m (-42463749) (v 27)) (a (m (-62703602) (v 31)) (a (m (-31352052) (v 32)) (a (m 49139850 (v 33)) (m (-5888) (v 36)))))))))))))))))))
def F397 (z:Site74) : Prop := holds (coords z) R397
def R398 : R := (q (a (k 7320089211904) (a (m (-450468) (v 4)) (a (m 42035760 (v 5)) (a (m (-19943751256) (v 6)) (a (m 24571126 (v 7)) (a (m (-32326446) (v 11)) (a (m (-500408) (v 15)) (a (m (-5404605) (v 18)) (a (m (-6655424) (v 22)) (a (m 10808008 (v 23)) (a (m (-13761916) (v 25)) (a (m 6980619 (v 26)) (a (m (-42358551) (v 27)) (a (m (-62408762) (v 31)) (a (m (-31204632) (v 32)) (m 49139850 (v 33))))))))))))))))))
def F398 (z:Site74) : Prop := holds (coords z) R398
def R399 : R := (q (a (k 7320447903744) (a (m (-450468) (v 4)) (a (m 42035760 (v 5)) (a (m (-19943751256) (v 6)) (a (m 24571126 (v 7)) (a (m (-32326446) (v 11)) (a (m (-500408) (v 15)) (a (m (-5404605) (v 18)) (a (m (-6655424) (v 22)) (a (m 10808008 (v 23)) (a (m (-13761916) (v 25)) (a (m 6980619 (v 26)) (a (m (-42358551) (v 27)) (a (m (-62408762) (v 31)) (a (m (-31204632) (v 32)) (m 49139850 (v 33))))))))))))))))))
def F399 (z:Site74) : Prop := holds (coords z) R399
def R400 : R := (q (a (k 7321165287424) (a (m (-450468) (v 4)) (a (m 42035760 (v 5)) (a (m (-19943751256) (v 6)) (a (m 24571126 (v 7)) (a (m (-32326446) (v 11)) (a (m (-500408) (v 15)) (a (m (-5404605) (v 18)) (a (m (-6655424) (v 22)) (a (m 10808008 (v 23)) (a (m (-13761916) (v 25)) (a (m 6980619 (v 26)) (a (m (-42358551) (v 27)) (a (m (-62408762) (v 31)) (a (m (-31204632) (v 32)) (m 49139850 (v 33))))))))))))))))))
def F400 (z:Site74) : Prop := holds (coords z) R400
def R401 : R := (q (a (k 7339371696896) (a (m (-1498618) (v 4)) (a (m 44802728 (v 5)) (a (m (-19946518232) (v 6)) (a (m 24571124 (v 7)) (a (m (-18381216) (v 11)) (a (m (-554858) (v 15)) (a (m (-5890677) (v 18)) (a (m (-8450250) (v 22)) (a (m 11780154 (v 23)) (a (m (-12789770) (v 25)) (a (m 6999343 (v 26)) (a (m (-43349421) (v 27)) (a (m (-62703602) (v 31)) (a (m (-31352052) (v 32)) (a (m 49139850 (v 33)) (m (-580646) (v 36)))))))))))))))))))
def F401 (z:Site74) : Prop := holds (coords z) R401
def R402 : R := (q (a (k 7339857080320) (a (m (-7612590) (v 4)) (a (m 39179668 (v 5)) (a (m (-19940895172) (v 6)) (a (m 24571124 (v 7)) (a (m (-28934228) (v 11)) (a (m (-609000) (v 15)) (a (m (-6142706) (v 18)) (a (m (-2323132) (v 22)) (a (m 12284212 (v 23)) (a (m (-12285712) (v 25)) (a (m 5172505 (v 26)) (a (m (-42026641) (v 27)) (a (m (-62703602) (v 31)) (a (m (-31352052) (v 32)) (m 49139850 (v 33))))))))))))))))))
def F402 (z:Site74) : Prop := holds (coords z) R402
def R403 : R := (q (a (k 7340182331392) (a (m (-7612590) (v 4)) (a (m 39179668 (v 5)) (a (m (-19940895172) (v 6)) (a (m 24571124 (v 7)) (a (m (-28934228) (v 11)) (a (m (-609000) (v 15)) (a (m (-6142706) (v 18)) (a (m (-2323132) (v 22)) (a (m 12284212 (v 23)) (a (m (-12285712) (v 25)) (a (m 5172505 (v 26)) (a (m (-42026641) (v 27)) (a (m (-62703602) (v 31)) (a (m (-31352052) (v 32)) (m 49139850 (v 33))))))))))))))))))
def F403 (z:Site74) : Prop := holds (coords z) R403
def R404 : R := (q (a (k 7340832833536) (a (m (-7612590) (v 4)) (a (m 39179668 (v 5)) (a (m (-19940895172) (v 6)) (a (m 24571124 (v 7)) (a (m (-28934228) (v 11)) (a (m (-609000) (v 15)) (a (m (-6142706) (v 18)) (a (m (-2323132) (v 22)) (a (m 12284212 (v 23)) (a (m (-12285712) (v 25)) (a (m 5172505 (v 26)) (a (m (-42026641) (v 27)) (a (m (-62703602) (v 31)) (a (m (-31352052) (v 32)) (m 49139850 (v 33))))))))))))))))))
def F404 (z:Site74) : Prop := holds (coords z) R404
def R405 : R := (q (a (k 7386855253632) (a (m (-825902) (v 4)) (a (m 42085494 (v 5)) (a (m (-19943800990) (v 6)) (a (m 24571126 (v 7)) (a (m (-28157340) (v 11)) (a (m (-489234) (v 15)) (a (m (-5229199) (v 18)) (a (m (-7055970) (v 22)) (a (m 10457196 (v 23)) (a (m (-14112728) (v 25)) (a (m 7044594 (v 26)) (a (m (-42071714) (v 27)) (a (m (-17514866) (v 31)) (a (m (-31253772) (v 32)) (m 49139850 (v 33))))))))))))))))))
def F405 (z:Site74) : Prop := holds (coords z) R405
def R406 : R := (q (a (k 7548181676032) (a (m (-3581460) (v 4)) (a (m 53947798 (v 5)) (a (m (-19953091070) (v 6)) (a (m 25214182 (v 7)) (a (m (-100) (v 11)) (a (m (-7168036) (v 18)) (a (m (-14397544) (v 22)) (a (m (-7248104) (v 23)) (a (m (-10878110) (v 25)) (a (m 7198507 (v 26)) (a (m (-3580409) (v 27)) (a (m 2357838 (v 30)) (a (m (-64805712) (v 31)) (a (m (-32400198) (v 32)) (a (m 50425964 (v 33)) (m (-2357838) (v 34)))))))))))))))))))
def F406 (z:Site74) : Prop := holds (coords z) R406
def R407 : R := (q (a (k 7548346302464) (a (m (-3556958) (v 4)) (a (m 54049780 (v 5)) (a (m (-19953092764) (v 6)) (a (m 25239254 (v 7)) (a (m (-21646298) (v 11)) (a (m (-7206393) (v 18)) (a (m (-14397740) (v 22)) (a (m 14411586 (v 23)) (a (m (-10826468) (v 25)) (a (m 7198664 (v 26)) (a (m (-46848304) (v 27)) (a (m 1785986 (v 30)) (a (m (-44831560) (v 31)) (a (m (-12413828) (v 32)) (a (m 50476106 (v 33)) (m (-1785986) (v 34)))))))))))))))))))
def F407 (z:Site74) : Prop := holds (coords z) R407
def R408 : R := (q (a (k 7637796126720) (a (m (-3923418) (v 4)) (a (m 54136352 (v 5)) (a (m (-19953279624) (v 6)) (a (m 25214182 (v 7)) (a (m (-100) (v 11)) (a (m (-7176745) (v 18)) (a (m (-14568680) (v 22)) (a (m (-7111146) (v 23)) (a (m (-10860692) (v 25)) (a (m 7283970 (v 26)) (a (m (-3922370) (v 27)) (a (m 2357838 (v 30)) (a (m (-64805712) (v 31)) (a (m (-32400198) (v 32)) (a (m 50425964 (v 33)) (m (-2357838) (v 34)))))))))))))))))))
def F408 (z:Site74) : Prop := holds (coords z) R408
def R409 : R := (q (a (k 7939507179904) (a (m (-3572120) (v 4)) (a (m 41548692 (v 5)) (a (m (-19940691972) (v 6)) (a (m 25214180 (v 7)) (a (m (-55141938) (v 11)) (a (m (-198446) (v 15)) (a (m (-5805843) (v 18)) (a (m (-4722826) (v 22)) (a (m 11610488 (v 23)) (a (m (-13602494) (v 25)) (a (m 7571650 (v 26)) (a (m (-44395120) (v 27)) (a (m 2357838 (v 30)) (a (m (-64805712) (v 31)) (a (m (-32400198) (v 32)) (a (m 50425964 (v 33)) (m (-2357838) (v 34))))))))))))))))))))
def F409 (z:Site74) : Prop := holds (coords z) R409
def R410 : R := (q (a (k 8016918975040) (a (m (-488608) (v 1)) (a (m (-1251404) (v 4)) (a (m 44008834 (v 5)) (a (m 54488846 (v 6)) (a (m 26856454 (v 7)) (a (m (-100) (v 11)) (a (m (-1047358) (v 15)) (a (m (-4554853) (v 18)) (a (m (-8042674) (v 22)) (a (m 9108506 (v 23)) (a (m (-17746748) (v 25)) (a (m 6944119 (v 26)) (a (m (-42907879) (v 27)) (a (m (-38362946) (v 31)) (a (m (-34607530) (v 32)) (a (m 32500442 (v 33)) (m (-202466) (v 36))))))))))))))))))))
def F410 (z:Site74) : Prop := holds (coords z) R410
def R411 : R := (q (a (k 8098472758848) (a (m (-494658) (v 1)) (a (m (-4946114) (v 4)) (a (m 39759824 (v 5)) (a (m 57417612 (v 6)) (a (m 27189268 (v 7)) (a (m (-100) (v 11)) (a (m (-280036) (v 15)) (a (m (-4584629) (v 18)) (a (m (-3401298) (v 22)) (a (m 9168058 (v 23)) (a (m (-18020010) (v 25)) (a (m 7723282 (v 26)) (a (m (-44079408) (v 27)) (a (m (-37081080) (v 31)) (a (m (-35035046) (v 32)) (a (m 32904888 (v 33)) (m (-189248) (v 36))))))))))))))))))))
def F411 (z:Site74) : Prop := holds (coords z) R411
def R412 : R := (q (a (k 8182146596352) (a (m (-501900) (v 1)) (a (m (-287038) (v 4)) (a (m 42953742 (v 5)) (a (m 60922842 (v 6)) (a (m 27587590 (v 7)) (a (m (-100) (v 11)) (a (m (-501516) (v 13)) (a (m (-333418) (v 15)) (a (m (-4527347) (v 18)) (a (m (-6311458) (v 22)) (a (m 9053494 (v 23)) (a (m (-18532896) (v 25)) (a (m 7803058 (v 26)) (a (m (-44442942) (v 27)) (a (m (-35546908) (v 31)) (a (m (-35546708) (v 32)) (m 33388940 (v 33))))))))))))))))))))
def F412 (z:Site74) : Prop := holds (coords z) R412
def R413 : R := (q (a (k 8190941231680) (a (m (-501900) (v 1)) (a (m (-4812452) (v 4)) (a (m 43410526 (v 5)) (a (m 60922846 (v 6)) (a (m 27587590 (v 7)) (a (m (-100) (v 11)) (a (m (-427830) (v 15)) (a (m (-6571981) (v 18)) (a (m (-2678974) (v 22)) (a (m 13142762 (v 23)) (a (m (-14443628) (v 25)) (a (m 6527955 (v 26)) (a (m (-47257107) (v 27)) (a (m (-35546908) (v 31)) (a (m (-35546708) (v 32)) (a (m 33388940 (v 33)) (m (-1071042) (v 36))))))))))))))))))))
def F413 (z:Site74) : Prop := holds (coords z) R413
def R414 : R := (q (a (k 8226260123648) (a (m (-498874) (v 1)) (a (m (-1573410) (v 4)) (a (m 43883558 (v 5)) (a (m 59457762 (v 6)) (a (m 27421104 (v 7)) (a (m (-100) (v 11)) (a (m (-702052) (v 15)) (a (m (-3967370) (v 18)) (a (m (-8527714) (v 22)) (a (m 7933540 (v 23)) (a (m (-19486364) (v 25)) (a (m 7845173 (v 26)) (a (m (-43198617) (v 27)) (a (m (-36188146) (v 31)) (a (m (-35332848) (v 32)) (a (m 33186620 (v 33)) (m (-281420) (v 36))))))))))))))))))))
def F414 (z:Site74) : Prop := holds (coords z) R414
def R415 : R := (q (a (k 8345691962176) (a (m (-507870) (v 1)) (a (m (-4004892) (v 4)) (a (m 43280710 (v 5)) (a (m 63811574 (v 6)) (a (m 27915854 (v 7)) (a (m (-100) (v 11)) (a (m (-398530) (v 13)) (a (m (-220458) (v 15)) (a (m (-6359680) (v 18)) (a (m (-2645496) (v 22)) (a (m 12718162 (v 23)) (a (m (-15196494) (v 25)) (a (m 6763439 (v 26)) (a (m (-47396257) (v 27)) (a (m (-34282566) (v 31)) (a (m (-35968378) (v 32)) (a (m 33787856 (v 33)) (m (-630892) (v 36)))))))))))))))))))))
def F415 (z:Site74) : Prop := holds (coords z) R415
def R416 : R := (q (a (k 8423669315072) (a (m (-493948) (v 1)) (a (m (-9280142) (v 4)) (a (m 37122136 (v 5)) (a (m 57073272 (v 6)) (a (m 27150138 (v 7)) (a (m (-100) (v 11)) (a (m (-756576) (v 15)) (a (m (-4985999) (v 18)) (a (m 9970798 (v 23)) (a (m (-17178140) (v 25)) (a (m 5763484 (v 26)) (a (m (-42883220) (v 27)) (a (m (-37231792) (v 31)) (a (m (-31412840) (v 32)) (a (m 32857336 (v 33)) (m (-354336) (v 36)))))))))))))))))))
def F416 (z:Site74) : Prop := holds (coords z) R416
def R417 : R := (q (a (k 8637545181184) (a (m (-8915648) (v 4)) (a (m 46794026 (v 5)) (a (m (-19930229434) (v 6)) (a (m 29141148 (v 7)) (a (m (-100) (v 11)) (a (m (-713244) (v 15)) (a (m (-7402007) (v 18)) (a (m (-2848864) (v 22)) (a (m (-2549794) (v 23)) (a (m (-14337134) (v 25)) (a (m 6096225 (v 26)) (a (m (-15333771) (v 27)) (a (m (-65406306) (v 31)) (a (m (-2703402) (v 32)) (m 58279898 (v 33))))))))))))))))))
def F417 (z:Site74) : Prop := holds (coords z) R417
def R418 : R := (q (a (k 8786457156096) (a (m (-502950) (v 1)) (a (m (-5769364) (v 4)) (a (m 40732478 (v 5)) (a (m 61430890 (v 6)) (a (m 27645322 (v 7)) (a (m (-42201790) (v 11)) (a (m (-320514) (v 15)) (a (m (-4841073) (v 18)) (a (m (-3405010) (v 22)) (a (m 9680946 (v 23)) (a (m (-17963176) (v 25)) (a (m 8379390 (v 26)) (a (m (-45704458) (v 27)) (a (m (-35324546) (v 31)) (a (m (-35620868) (v 32)) (m 33459098 (v 33)))))))))))))))))))
def F418 (z:Site74) : Prop := holds (coords z) R418
def R419 : R := (q (a (k 8942384844352) (a (m (-502910) (v 1)) (a (m (-7344620) (v 4)) (a (m 40716632 (v 5)) (a (m 61411764 (v 6)) (a (m 27643150 (v 7)) (a (m (-55284198) (v 11)) (a (m (-621506) (v 13)) (a (m (-141438) (v 15)) (a (m (-5583983) (v 18)) (a (m (-1905516) (v 22)) (a (m 11166766 (v 23)) (a (m (-16475184) (v 25)) (a (m 6663547 (v 26)) (a (m (-45472263) (v 27)) (a (m (-35332918) (v 31)) (a (m (-35618076) (v 32)) (m 33456456 (v 33))))))))))))))))))))
def F419 (z:Site74) : Prop := holds (coords z) R419
def R420 : R := (q (a (k 8993069296576) (a (m (-432056) (v 4)) (a (m 53595794 (v 5)) (a (m (-19931059754) (v 6)) (a (m 30634010 (v 7)) (a (m (-21124892) (v 11)) (a (m (-513782) (v 15)) (a (m (-7130991) (v 18)) (a (m (-8699802) (v 22)) (a (m 14260784 (v 23)) (a (m (-16372028) (v 25)) (a (m 8576410 (v 26)) (a (m (-53470006) (v 27)) (a (m (-70532546) (v 31)) (a (m (-5266522) (v 32)) (m 61265622 (v 33))))))))))))))))))
def F420 (z:Site74) : Prop := holds (coords z) R420
def R421 : R := (q (a (k 9106133876736) (a (m (-4223494) (v 4)) (a (m 65806704 (v 5)) (a (m (-19943686944) (v 6)) (a (m 30529940 (v 7)) (a (m (-100) (v 11)) (a (m (-8939157) (v 18)) (a (m (-17398450) (v 22)) (a (m (-8556734) (v 23)) (a (m (-12651626) (v 25)) (a (m 8684286 (v 26)) (a (m (-4222444) (v 27)) (a (m 2373762 (v 30)) (a (m (-35277264) (v 31)) (a (m (-5031532) (v 32)) (a (m 61057478 (v 33)) (m (-2373762) (v 34)))))))))))))))))))
def F421 (z:Site74) : Prop := holds (coords z) R421
def R422 : R := (q (a (k 9114897874944) (a (m (-4251156) (v 4)) (a (m 65359268 (v 5)) (a (m (-19943198476) (v 6)) (a (m 30540198 (v 7)) (a (m (-100) (v 11)) (a (m (-8709879) (v 18)) (a (m (-17399312) (v 22)) (a (m (-8781488) (v 23)) (a (m (-13120440) (v 25)) (a (m 8692644 (v 26)) (a (m (-4250108) (v 27)) (a (m 2139786 (v 30)) (a (m (-70114168) (v 31)) (a (m (-5054694) (v 32)) (a (m 61077996 (v 33)) (m (-2139786) (v 34)))))))))))))))))))
def F422 (z:Site74) : Prop := holds (coords z) R422
def R423 : R := (q (a (k 9337259950080) (a (m (-5166218) (v 4)) (a (m 67432930 (v 5)) (a (m (-19945616914) (v 6)) (a (m 30454004 (v 7)) (a (m (-60905908) (v 11)) (a (m (-9584708) (v 18)) (a (m (-17809510) (v 22)) (a (m 19168216 (v 23)) (a (m (-11284588) (v 25)) (a (m 8904705 (v 26)) (a (m (-58525725) (v 27)) (a (m 4105758 (v 30)) (a (m (-69690484) (v 31)) (a (m (-4840426) (v 32)) (a (m 60905608 (v 33)) (m (-4105758) (v 34)))))))))))))))))))
def F423 (z:Site74) : Prop := holds (coords z) R423
def R424 : R := (q (a (k 11502259721536) (a (m (-1257436) (v 4)) (a (m 70585824 (v 5)) (a (m (-9914113948) (v 6)) (a (m 39117969 (v 7)) (a (m (-50) (v 11)) (a (m (-1019641) (v 15)) (a (m (-9652359) (v 18)) (a (m (-12163137) (v 22)) (a (m 19304117 (v 23)) (a (m (-19813251) (v 25)) (a (m 10969374 (v 26)) (a (m (-69390859) (v 27)) (a (m 2335810 (v 30)) (a (m (-80652459) (v 31)) (a (m (-30323473) (v 32)) (a (m 47251074 (v 33)) (a (m (-2335810) (v 34)) (m (-664315) (v 36)))))))))))))))))))))
def F424 (z:Site74) : Prop := holds (coords z) R424
def R425 : R := (q (a (k 14106981564416) (a (m (-6563435) (v 4)) (a (m 102462799 (v 5)) (a (m (-9916703549) (v 6)) (a (m 45628496 (v 7)) (a (m (-15565055) (v 11)) (a (m (-14152344) (v 18)) (a (m (-26906982) (v 22)) (a (m 2646507 (v 23)) (a (m (-18946441) (v 25)) (a (m 13453466 (v 26)) (a (m (-37692921) (v 27)) (a (m (-1622633) (v 30)) (a (m (-146106668) (v 31)) (a (m (-48041644) (v 32)) (a (m 94501058 (v 33)) (m 1622633 (v 34)))))))))))))))))))
def F425 (z:Site74) : Prop := holds (coords z) R425
def R426 : R := (q (a (k 14302525201760) (a (m (-175667) (v 4)) (a (m 84943891 (v 5)) (a (m (-84380219) (v 6)) (a (m 50140918 (v 7)) (a (m 62345709 (v 11)) (a (m (-310584) (v 13)) (a (m (-305251) (v 15)) (a (m (-9328616) (v 18)) (a (m (-16145741) (v 22)) (a (m (-80563996) (v 23)) (a (m (-31483686) (v 25)) (a (m 13570534 (v 26)) (a (m 116073772 (v 27)) (a (m 8012267 (v 28)) (a (m (-100000000) (v 31)) (a (m (-52200683) (v 32)) (m 100000000 (v 33))))))))))))))))))))
def F426 (z:Site74) : Prop := holds (coords z) R426
def R427 : R := (q (a (k 14400743153280) (a (m (-773739) (v 4)) (a (m 85830724 (v 5)) (a (m (-85600248) (v 6)) (a (m 50057619 (v 7)) (a (m 100000000 (v 11)) (a (m (-498445) (v 13)) (a (m (-342736) (v 15)) (a (m (-9397917) (v 18)) (a (m (-16977271) (v 22)) (a (m (-114329033) (v 23)) (a (m (-31261785) (v 25)) (a (m 13705829 (v 26)) (a (m 183690452 (v 27)) (a (m 7428029 (v 28)) (a (m (-50744401) (v 31)) (a (m (-16934062) (v 32)) (a (m 100000000 (v 33)) (m (-29044) (v 36)))))))))))))))))))))
def F427 (z:Site74) : Prop := holds (coords z) R427
def R428 : R := (q (a (k 14856548253696) (a (m (-3284598) (v 4)) (a (m 90485211 (v 5)) (a (m (-90458511) (v 6)) (a (m 50006675 (v 7)) (a (m (-646712) (v 15)) (a (m (-11178936) (v 18)) (a (m (-18120664) (v 22)) (a (m 22351197 (v 23)) (a (m (-27648803) (v 25)) (a (m 14165196 (v 26)) (a (m (-86516393) (v 27)) (a (m (-3337) (v 28)) (a (m (-100000000) (v 31)) (a (m (-65497052) (v 32)) (a (m 100000000 (v 33)) (m (-1485197) (v 36)))))))))))))))))))
def F428 (z:Site74) : Prop := holds (coords z) R428
def R429 : R := (q (a (k 14856548253696) (a (m (-3284598) (v 4)) (a (m 90485211 (v 5)) (a (m (-90458511) (v 6)) (a (m 50006675 (v 7)) (a (m (-646712) (v 15)) (a (m (-11178936) (v 18)) (a (m (-18120664) (v 22)) (a (m 22351197 (v 23)) (a (m (-27648803) (v 25)) (a (m 14165196 (v 26)) (a (m (-86516393) (v 27)) (a (m 3337 (v 30)) (a (m (-100000000) (v 31)) (a (m (-65497052) (v 32)) (a (m 100000000 (v 33)) (a (m (-3337) (v 34)) (m (-1485197) (v 36))))))))))))))))))))
def F429 (z:Site74) : Prop := holds (coords z) R429
def R430 : R := (q (a (k 14856976584448) (a (m (-2242107) (v 4)) (a (m 90891784 (v 5)) (a (m (-90734408) (v 6)) (a (m 50039344 (v 7)) (a (m 3114286 (v 11)) (a (m (-1274517) (v 15)) (a (m (-12351628) (v 18)) (a (m (-16149184) (v 22)) (a (m (-14715499) (v 23)) (a (m (-25336088) (v 25)) (a (m 12522192 (v 26)) (a (m (-8427282) (v 27)) (a (m (-100000000) (v 31)) (a (m (-4547970) (v 32)) (a (m 100000000 (v 33)) (m (-847497) (v 36)))))))))))))))))))
def F430 (z:Site74) : Prop := holds (coords z) R430
def R431 : R := (q (a (k 14884512202752) (a (m (-6917188) (v 4)) (a (m 107911030 (v 5)) (a (m (-107251086) (v 6)) (a (m 50164986 (v 7)) (a (m (-14595552) (v 18)) (a (m (-28554940) (v 22)) (a (m 29026118 (v 23)) (a (m (-20973882) (v 25)) (a (m 14194977 (v 26)) (a (m (-93221095) (v 27)) (a (m (-5768749) (v 28)) (a (m (-100000000) (v 31)) (a (m (-65275436) (v 32)) (m 100000000 (v 33)))))))))))))))))
def F431 (z:Site74) : Prop := holds (coords z) R431
def R432 : R := (q (a (k 14944162545664) (a (m (-7051567) (v 4)) (a (m 107072946 (v 5)) (a (m (-107833762) (v 6)) (a (m 49607333 (v 7)) (a (m 17 (v 11)) (a (m (-14246628) (v 18)) (a (m (-28567431) (v 22)) (a (m 11893287 (v 23)) (a (m (-21519003) (v 25)) (a (m 14251864 (v 26)) (a (m (-59557441) (v 27)) (a (m (-404926) (v 30)) (a (m (-57895058) (v 31)) (a (m (-63722333) (v 32)) (a (m 100000000 (v 33)) (m 404926 (v 34)))))))))))))))))))
def F432 (z:Site74) : Prop := holds (coords z) R432
def R433 : R := (q (a (k 14944162545664) (a (m (-7051567) (v 4)) (a (m 107072946 (v 5)) (a (m (-107023910) (v 6)) (a (m 50012259 (v 7)) (a (m 17 (v 11)) (a (m (-14246628) (v 18)) (a (m (-28567431) (v 22)) (a (m 11893287 (v 23)) (a (m (-21519003) (v 25)) (a (m 14251864 (v 26)) (a (m (-59557441) (v 27)) (a (m 404926 (v 28)) (a (m (-57895058) (v 31)) (a (m (-63722333) (v 32)) (m 100000000 (v 33))))))))))))))))))
def F433 (z:Site74) : Prop := holds (coords z) R433
def R434 : R := (q (a (k 15017345383680) (a (m (-578614) (v 1)) (a (m (-5966549) (v 4)) (a (m 86785788 (v 5)) (a (m 134725706 (v 6)) (a (m 53318405 (v 7)) (a (v 11) (a (m (-402287) (v 15)) (a (m (-11668900) (v 18)) (a (m (-10129583) (v 22)) (a (m 23271533 (v 23)) (a (m (-29980605) (v 25)) (a (m 14321596 (v 26)) (a (m (-90845267) (v 27)) (a (m 2945647 (v 30)) (a (m (-33533650) (v 31)) (a (m (-66267) (v 32)) (a (m 100000000 (v 33)) (a (m (-2945647) (v 34)) (m (-163647) (v 36))))))))))))))))))))))
def F434 (z:Site74) : Prop := holds (coords z) R434
def R435 : R := (q (a (k 15088383033344) (a (m (-11484478) (v 4)) (a (m 82742032 (v 5)) (a (m (-80550428) (v 6)) (a (m 50547901 (v 7)) (a (m (-992355) (v 13)) (a (m (-268212) (v 15)) (a (m (-12924693) (v 18)) (a (m (-6344745) (v 22)) (a (m 25830161 (v 23)) (a (m (-24698515) (v 25)) (a (m (-20376200) (v 26)) (a (m (-55982637) (v 27)) (a (m (-100000000) (v 31)) (a (m (-66159118) (v 32)) (m 100000000 (v 33))))))))))))))))))
def F435 (z:Site74) : Prop := holds (coords z) R435
def R436 : R := (q (a (k 15111903065088) (a (m (-509893) (v 4)) (a (m 87951551 (v 5)) (a (m (-87820507) (v 6)) (a (m 50032761 (v 7)) (a (m (-1140195) (v 15)) (a (m (-13648385) (v 18)) (a (m (-10622020) (v 22)) (a (m 6140824 (v 23)) (a (m (-22735991) (v 25)) (a (m 14411771 (v 26)) (a (m (-49429410) (v 27)) (a (m (-7135837) (v 29)) (a (m (-100000000) (v 31)) (a (m (-65218938) (v 32)) (m 100000000 (v 33))))))))))))))))))
def F436 (z:Site74) : Prop := holds (coords z) R436
def R437 : R := (q (a (k 15119130034176) (a (m (-7984447) (v 4)) (a (m 107840518 (v 5)) (a (m (-107015070) (v 6)) (a (m 50206362 (v 7)) (a (m (-69014319) (v 11)) (a (m (-14295171) (v 18)) (a (m (-29043814) (v 22)) (a (m (-27673460) (v 23)) (a (m (-21616020) (v 25)) (a (m 14418726 (v 26)) (a (m 19312174 (v 27)) (a (m (-14393139) (v 28)) (a (m (-100000000) (v 31)) (a (m (-206362) (v 32)) (m 100000000 (v 33))))))))))))))))))
def F437 (z:Site74) : Prop := holds (coords z) R437
def R438 : R := (q (a (k 15119130034176) (a (m (-7984447) (v 4)) (a (m 107840518 (v 5)) (a (m (-107015070) (v 6)) (a (m 50206362 (v 7)) (a (m (-69014319) (v 11)) (a (m (-14295171) (v 18)) (a (m (-29043814) (v 22)) (a (m (-27673460) (v 23)) (a (m (-21616020) (v 25)) (a (m 14418726 (v 26)) (a (m 19312174 (v 27)) (a (m 14393139 (v 30)) (a (m (-100000000) (v 31)) (a (m (-206362) (v 32)) (a (m 100000000 (v 33)) (m (-14393139) (v 34)))))))))))))))))))
def F438 (z:Site74) : Prop := holds (coords z) R438
def R439 : R := (q (a (k 15163546058880) (a (m (-9269054) (v 4)) (a (m 84949069 (v 5)) (a (m (-83458349) (v 6)) (a (m 50372680 (v 7)) (a (m (-55947613) (v 11)) (a (m (-828656) (v 13)) (a (m (-192124) (v 15)) (a (m (-13398431) (v 18)) (a (m (-7779527) (v 22)) (a (m 26783552 (v 23)) (a (m (-23575818) (v 25)) (a (m 11935105 (v 26)) (a (m (-89078027) (v 27)) (a (m (-100000000) (v 31)) (a (m (-65944854) (v 32)) (a (m 100000000 (v 33)) (m (-615701) (v 36))))))))))))))))))))
def F439 (z:Site74) : Prop := holds (coords z) R439
def R440 : R := (q (a (k 15235841718784) (a (m (-2227281) (v 4)) (a (m 89712281 (v 5)) (a (m (-86979633) (v 6)) (a (m 50683162 (v 7)) (a (m (-100000000) (v 11)) (a (m (-229560) (v 13)) (a (m (-860433) (v 15)) (a (m (-11753651) (v 18)) (a (m (-15521817) (v 22)) (a (m 23443004 (v 23)) (a (m (-27175860) (v 25)) (a (m 14529962 (v 26)) (a (m (-88591830) (v 27)) (a (m (-3255101) (v 28)) (a (m (-100000000) (v 31)) (a (m (-7812228) (v 32)) (a (m 100000000 (v 33)) (m (-14576) (v 36)))))))))))))))))))))
def F440 (z:Site74) : Prop := holds (coords z) R440
def R441 : R := (q (a (k 15235841718784) (a (m (-2227281) (v 4)) (a (m 89712281 (v 5)) (a (m (-86979633) (v 6)) (a (m 50683162 (v 7)) (a (m (-100000000) (v 11)) (a (m (-229560) (v 13)) (a (m (-860433) (v 15)) (a (m (-11753651) (v 18)) (a (m (-15521817) (v 22)) (a (m 23443004 (v 23)) (a (m (-27175860) (v 25)) (a (m 14529962 (v 26)) (a (m (-88591830) (v 27)) (a (m 3255101 (v 30)) (a (m (-100000000) (v 31)) (a (m (-7812228) (v 32)) (a (m 100000000 (v 33)) (a (m (-3255101) (v 34)) (m (-14576) (v 36))))))))))))))))))))))
def F441 (z:Site74) : Prop := holds (coords z) R441
def R442 : R := (q (a (k 15542592672256) (a (m (-1918576) (v 4)) (a (m 88077609 (v 5)) (a (m (-87868845) (v 6)) (a (m 50052191 (v 7)) (a (m 100000000 (v 11)) (a (m (-234068) (v 13)) (a (m (-837018) (v 15)) (a (m (-13598511) (v 18)) (a (m (-10828396) (v 22)) (a (m 27144831 (v 23)) (a (m (-22855169) (v 25)) (a (m 14821948 (v 26)) (a (m (-91966779) (v 27)) (a (m (-27442633) (v 29)) (a (m (-100000000) (v 31)) (a (m (-100000000) (v 32)) (a (m 100000000 (v 33)) (m (-24410) (v 36)))))))))))))))))))))
def F442 (z:Site74) : Prop := holds (coords z) R442
def R443 : R := (q (a (k 15801828455936) (a (m (-2125524) (v 1)) (a (m (-12438380) (v 4)) (a (m 50198912 (v 5)) (a (m 143838574 (v 6)) (a (m 50099456 (v 7)) (a (m 100000000 (v 11)) (a (m (-794701) (v 15)) (a (m (-851921) (v 18)) (a (m 1604386 (v 22)) (a (m (-98296157) (v 23)) (a (m (-48395614) (v 25)) (a (m 15068525 (v 26)) (a (m 133128175 (v 27)) (a (m (-100000000) (v 31)) (a (m (-18720924) (v 32)) (a (m 100000000 (v 33)) (m (-152032) (v 36))))))))))))))))))))
def F443 (z:Site74) : Prop := holds (coords z) R443
def R444 : R := (q (a (k 15904581666816) (a (m (-3327377) (v 4)) (a (m 99952771 (v 5)) (a (m (-82889555) (v 6)) (a (m 54265804 (v 7)) (a (m 83084900 (v 11)) (a (m (-1178834) (v 15)) (a (m (-12737130) (v 18)) (a (m (-20212707) (v 22)) (a (m 25321910 (v 23)) (a (m (-28791544) (v 25)) (a (m (-34832495) (v 26)) (a (m (-44602869) (v 27)) (a (m (-100000000) (v 31)) (a (m (-152350) (v 32)) (m 100000000 (v 33))))))))))))))))))
def F444 (z:Site74) : Prop := holds (coords z) R444
def R445 : R := (q (a (k 16044760213696) (a (m (-2770987) (v 4)) (a (m 92027827 (v 5)) (a (m (-85589767) (v 6)) (a (m 51609515 (v 7)) (a (m (-1130291) (v 15)) (a (m (-13162347) (v 18)) (a (m (-14093618) (v 22)) (a (m (-87074026) (v 23)) (a (m (-25284821) (v 25)) (a (m 15301406 (v 26)) (a (m 133561825 (v 27)) (a (m (-5089845) (v 28)) (a (m (-100000000) (v 31)) (a (m (-65423974) (v 32)) (a (m 100000000 (v 33)) (m (-330115) (v 36)))))))))))))))))))
def F445 (z:Site74) : Prop := holds (coords z) R445
def R446 : R := (q (a (k 16044760213696) (a (m (-2770987) (v 4)) (a (m 92027827 (v 5)) (a (m (-85589767) (v 6)) (a (m 51609515 (v 7)) (a (m (-1130291) (v 15)) (a (m (-13162347) (v 18)) (a (m (-14093618) (v 22)) (a (m (-87074026) (v 23)) (a (m (-25284821) (v 25)) (a (m 15301406 (v 26)) (a (m 133561825 (v 27)) (a (m 5089845 (v 30)) (a (m (-100000000) (v 31)) (a (m (-65423974) (v 32)) (a (m 100000000 (v 33)) (a (m (-5089845) (v 34)) (m (-330115) (v 36))))))))))))))))))))
def F446 (z:Site74) : Prop := holds (coords z) R446
def R447 : R := (q (a (k 19433252602880) (a (m (-1497423) (v 1)) (a (m (-16376656) (v 4)) (a (m 82711793 (v 5)) (a (m 156407255 (v 6)) (a (m 61660137 (v 7)) (a (m (-100000000) (v 11)) (a (m (-1395309) (v 15)) (a (m (-10525828) (v 18)) (a (m 21045525 (v 23)) (a (m (-40608481) (v 25)) (a (m 14337565 (v 26)) (a (m (-97037096) (v 27)) (a (m (-70418025) (v 31)) (a (m (-62247152) (v 32)) (a (m 76116005 (v 33)) (m (-2052759) (v 36)))))))))))))))))))
def F447 (z:Site74) : Prop := holds (coords z) R447
def R448 : R := (q (a (k 20240098394112) (a (m (-9472589) (v 4)) (a (m 145669930 (v 5)) (a (m (-9880493874) (v 6)) (a (m 64850070 (v 7)) (a (m (-50) (v 11)) (a (m (-19663499) (v 18)) (a (m (-38604974) (v 22)) (a (m (-19120679) (v 23)) (a (m (-28410960) (v 25)) (a (m 19302462 (v 26)) (a (m (-9472064) (v 27)) (a (m (-2887888) (v 30)) (a (m (-83707998) (v 31)) (a (m (-72780253) (v 32)) (a (m 135474716 (v 33)) (m 2887888 (v 34)))))))))))))))))))
def F448 (z:Site74) : Prop := holds (coords z) R448
def R449 : R := (q (a (k 20294770073728) (a (m (-1429216) (v 1)) (a (m (-18835130) (v 4)) (a (m 86508877 (v 5)) (a (m 160448421 (v 6)) (a (m 65850433 (v 7)) (a (m 42016512 (v 11)) (a (m (-1642719) (v 13)) (a (m (-479421) (v 15)) (a (m (-10789217) (v 18)) (a (m 919990 (v 22)) (a (m 21486311 (v 23)) (a (m (-44271999) (v 25)) (a (m 14287925 (v 26)) (a (m (-101532546) (v 27)) (a (m (-100000000) (v 31)) (a (m (-14846702) (v 32)) (a (m 52359309 (v 33)) (m (-134581) (v 36)))))))))))))))))))))
def F449 (z:Site74) : Prop := holds (coords z) R449
def R450 : R := (q (a (k 20585873670144) (a (m (-10067052) (v 4)) (a (m 147228879 (v 5)) (a (m (-9876512453) (v 6)) (a (m 66895690 (v 7)) (a (m (-50) (v 11)) (a (m (-19750934) (v 18)) (a (m (-39264488) (v 22)) (a (m (-19263173) (v 23)) (a (m (-28960655) (v 25)) (a (m 19632219 (v 26)) (a (m (-10066528) (v 27)) (a (m (-1566833) (v 30)) (a (m (-162612507) (v 31)) (a (m (-76298920) (v 32)) (a (m 84725426 (v 33)) (m 1566833 (v 34)))))))))))))))))))
def F450 (z:Site74) : Prop := holds (coords z) R450
def R451 : R := (q (a (k 20618285387648) (a (m (-1202544) (v 1)) (a (m (-25289704) (v 4)) (a (m 110851524 (v 5)) (a (m 142055728 (v 6)) (a (m 65405894 (v 7)) (a (m (-3679435) (v 16)) (a (m (-11310040) (v 18)) (a (m (-22825550) (v 22)) (a (m (-11078091) (v 23)) (a (m (-42785814) (v 25)) (a (m 15698376 (v 26)) (a (m (-36328008) (v 27)) (a (m 1636243 (v 30)) (a (m (-100000000) (v 31)) (a (m (-72234645) (v 32)) (a (m 80521203 (v 33)) (m (-1636243) (v 34))))))))))))))))))))
def F451 (z:Site74) : Prop := holds (coords z) R451
def R452 : R := (q (a (k 20800700678144) (a (m (-1679261) (v 1)) (a (m (-14434627) (v 4)) (a (m 134930307 (v 5)) (a (m 129736445 (v 6)) (a (m 65025138 (v 7)) (a (m (-100000000) (v 11)) (a (m (-15093213) (v 18)) (a (m (-39718743) (v 22)) (a (m 30141870 (v 23)) (a (m (-34838712) (v 25)) (a (m 19837094 (v 26)) (a (m (-114959546) (v 27)) (a (m 2473432 (v 30)) (a (m (-100000000) (v 31)) (a (m (-66726676) (v 32)) (a (m 23580950 (v 33)) (m (-2473432) (v 34))))))))))))))))))))
def F452 (z:Site74) : Prop := holds (coords z) R452
def R453 : R := (q (a (k 21508159884736) (a (m (-11495864) (v 4)) (a (m 123435216 (v 5)) (a (m (-9835838076) (v 6)) (a (m 71899285 (v 7)) (a (m (-70042072) (v 11)) (a (m (-995798) (v 15)) (a (m (-19878101) (v 18)) (a (m (-11779729) (v 22)) (a (m 39755601 (v 23)) (a (m (-32143083) (v 25)) (a (m 17524245 (v 26)) (a (m (-129178530) (v 27)) (a (m (-51536180) (v 31)) (a (m (-94734527) (v 32)) (a (m 143797368 (v 33)) (m (-1903317) (v 36)))))))))))))))))))
def F453 (z:Site74) : Prop := holds (coords z) R453
def R454 : R := (q (a (k 22738324675264) (a (m (-12954346) (v 4)) (a (m 128447325 (v 5)) (a (m (-118128049) (v 6)) (a (m 77580069 (v 7)) (a (m (-50) (v 11)) (a (m (-719683) (v 15)) (a (m (-17763149) (v 18)) (a (m (-15340958) (v 22)) (a (m (-16756207) (v 23)) (a (m (-42053771) (v 25)) (a (m 21684858 (v 26)) (a (m (-30226215) (v 27)) (a (m (-100000360) (v 31)) (a (m (-350) (v 32)) (m 93793538 (v 33))))))))))))))))))
def F454 (z:Site74) : Prop := holds (coords z) R454
def R455 : R := (q (a (k 22961654333440) (a (m (-11188665) (v 4)) (a (m 164407449 (v 5)) (a (m (-9862433133) (v 6)) (a (m 74583365 (v 7)) (a (m (-50) (v 11)) (a (m (-22103863) (v 18)) (a (m (-43795930) (v 22)) (a (m (-21452933) (v 23)) (a (m (-32196067) (v 25)) (a (m 21897940 (v 26)) (a (m (-11188141) (v 27)) (a (m (-1820428) (v 30)) (a (m (-167421866) (v 31)) (a (m (-83703824) (v 32)) (a (m 82177633 (v 33)) (m 1820428 (v 34)))))))))))))))))))
def F455 (z:Site74) : Prop := holds (coords z) R455
def R456 : R := (q (a (k 23540816002480) (a (m (-6356848) (v 4)) (a (m 146969343 (v 5)) (a (m (-7468639) (v 6)) (a (m 84875176 (v 7)) (a (m 5498372 (v 11)) (a (m (-783638) (v 13)) (a (m (-638099) (v 15)) (a (m (-22897759) (v 18)) (a (m (-16298649) (v 22)) (a (m 45681726 (v 23)) (a (m (-39079658) (v 25)) (a (m 19757952 (v 26)) (a (m (-150201062) (v 27)) (a (m (-100000000) (v 31)) (a (m (-62094167) (v 32)) (a (m 100000000 (v 33)) (m (-1683161) (v 36))))))))))))))))))))
def F456 (z:Site74) : Prop := holds (coords z) R456
def R457 : R := (q (a (k 24437473120256) (a (m (-1425517) (v 1)) (a (m (-7352799) (v 4)) (a (m 122405388 (v 5)) (a (m (-8791704) (v 6)) (a (m 78403421 (v 7)) (a (m (-1418393) (v 15)) (a (m (-9789856) (v 18)) (a (m (-24422255) (v 22)) (a (m (-20247232) (v 23)) (a (m (-58823709) (v 25)) (a (m 23305364 (v 26)) (a (m (-41634609) (v 27)) (a (m (-100000000) (v 31)) (a (m (-100000000) (v 32)) (a (m 100000000 (v 33)) (m (-2997045) (v 36)))))))))))))))))))
def F457 (z:Site74) : Prop := holds (coords z) R457
def R458 : R := (q (a (k 24485961509120) (a (m (-2609226) (v 1)) (a (m (-21654295) (v 4)) (a (m 80991248 (v 5)) (a (m 215774638 (v 6)) (a (m 76155772 (v 7)) (a (v 11) (a (m (-1218676) (v 15)) (a (m (-3904942) (v 18)) (a (m 2974408 (v 22)) (a (m (-18590351) (v 23)) (a (m (-68345888) (v 25)) (a (m 23350807 (v 26)) (a (m (-54515993) (v 27)) (a (m (-100000000) (v 31)) (a (m (-58156551) (v 32)) (m 100000000 (v 33)))))))))))))))))))
def F458 (z:Site74) : Prop := holds (coords z) R458
def R459 : R := (q (a (k 24505572677056) (a (m (-972922) (v 0)) (a (m (-1812613) (v 1)) (a (m (-1812613) (v 2)) (a (m (-3368318) (v 4)) (a (m 112413723 (v 5)) (a (m 235904427 (v 6)) (a (m 77838662 (v 7)) (a (m (-100000000) (v 11)) (a (m (-1672202) (v 13)) (a (m (-666658) (v 15)) (a (m (-9837538) (v 18)) (a (m (-14899985) (v 22)) (a (m 19671764 (v 23)) (a (m (-58163586) (v 25)) (a (m 23370153 (v 26)) (a (m (-120877267) (v 27)) (a (m (-90249074) (v 31)) (a (m (-82105056) (v 32)) (m 95804925 (v 33))))))))))))))))))))))
def F459 (z:Site74) : Prop := holds (coords z) R459
def R460 : R := (q (a (k 24554625207296) (a (m (-2689620) (v 1)) (a (m (-200000000) (v 4)) (a (m 100063322 (v 5)) (a (m 199973526 (v 6)) (a (m 77020232 (v 7)) (a (m (-200000000) (v 11)) (a (m (-1071256) (v 15)) (a (m (-11240806) (v 18)) (a (m (-561478) (v 22)) (a (m 22354968 (v 23)) (a (m (-54538620) (v 25)) (a (m 19690331 (v 26)) (a (m (-118938887) (v 27)) (a (m (-200000000) (v 31)) (a (m (-44310080) (v 32)) (a (m 99149580 (v 33)) (m (-5261652) (v 36))))))))))))))))))))
def F460 (z:Site74) : Prop := holds (coords z) R460
def R461 : R := (q (a (k 24675147707712) (a (m (-3321598) (v 1)) (a (m (-21573300) (v 4)) (a (m 75562873 (v 5)) (a (m 217219545 (v 6)) (a (m 75520723 (v 7)) (a (m (-100000000) (v 11)) (a (m (-1245505) (v 15)) (a (m (-1768038) (v 18)) (a (m 3493926 (v 22)) (a (m 3451776 (v 23)) (a (m (-71984647) (v 25)) (a (m 23531842 (v 26)) (a (m (-102420041) (v 27)) (a (m (-100000000) (v 31)) (a (m (-100000000) (v 32)) (a (m 100000000 (v 33)) (m (-174180) (v 36))))))))))))))))))))
def F461 (z:Site74) : Prop := holds (coords z) R461
def R462 : R := (q (a (k 25367059115904) (a (m (-2373896) (v 1)) (a (m (-5504806) (v 4)) (a (m 111952981 (v 5)) (a (m 199167175 (v 6)) (a (m 79540299 (v 7)) (a (m 79540299 (v 11)) (a (m (-3372603) (v 15)) (a (m (-7881456) (v 18)) (a (m (-16649770) (v 22)) (a (m (-163777387) (v 23)) (a (m (-63777387) (v 25)) (a (m 19267998 (v 26)) (a (m 244509389 (v 27)) (a (m (-100000000) (v 31)) (a (m (-92878313) (v 32)) (a (m 100000000 (v 33)) (m (-1444399) (v 36))))))))))))))))))))
def F462 (z:Site74) : Prop := holds (coords z) R462
def R463 : R := (q (a (k 25491171934320) (a (m (-1964740) (v 4)) (a (m 163235842 (v 5)) (a (m 1303602 (v 6)) (a (m 91134861 (v 7)) (a (m 15606319 (v 11)) (a (m (-2285185) (v 15)) (a (m (-22109863) (v 18)) (a (m (-27881255) (v 22)) (a (m 28613408 (v 23)) (a (m (-46915135) (v 25)) (a (m 24310259 (v 26)) (a (m (-128452210) (v 27)) (a (m (-75226451) (v 31)) (a (m (-72100982) (v 32)) (a (m 100000000 (v 33)) (m (-1250640) (v 36)))))))))))))))))))
def F463 (z:Site74) : Prop := holds (coords z) R463
def R464 : R := (q (a (k 25639408107520) (a (m (-740316) (v 1)) (a (m (-12607075) (v 4)) (a (m 186666417 (v 5)) (a (m 202667729 (v 6)) (a (m 87406733 (v 7)) (a (m 51042941 (v 11)) (a (m (-24583806) (v 18)) (a (m (-50092072) (v 22)) (a (m (-40770118) (v 23)) (a (m (-38239121) (v 25)) (a (m 24451645 (v 26)) (a (m 18849470 (v 27)) (a (m 13630357 (v 30)) (a (m (-100000000) (v 31)) (a (m 100000000 (v 33)) (m (-13630357) (v 34)))))))))))))))))))
def F464 (z:Site74) : Prop := holds (coords z) R464
def R465 : R := (q (a (k 25729142732896) (a (m (-1117124) (v 4)) (a (m 146846976 (v 5)) (a (m 180569920 (v 6)) (a (m 87968000 (v 7)) (a (m (-315178) (v 13)) (a (m (-1130510) (v 15)) (a (m (-17961592) (v 18)) (a (m (-22955792) (v 22)) (a (m 35923184 (v 23)) (a (m (-52044816) (v 25)) (a (m 24537169 (v 26)) (a (m (-148428353) (v 27)) (a (m (-112423104) (v 31)) (a (m (-112423104) (v 32)) (m 106441280 (v 33))))))))))))))))))
def F465 (z:Site74) : Prop := holds (coords z) R465
def R466 : R := (q (a (k 25834938572032) (a (m (-1569807) (v 1)) (a (m (-2068809) (v 4)) (a (m 119907107 (v 5)) (a (m 14036645 (v 6)) (a (m 83485938 (v 7)) (a (m 1970623 (v 11)) (a (m (-853305) (v 13)) (a (m (-1684620) (v 15)) (a (m (-10194160) (v 18)) (a (m (-16032849) (v 22)) (a (m 20368145 (v 23)) (a (m (-63097618) (v 25)) (a (m 24637315 (v 26)) (a (m (-128471223) (v 27)) (a (m (-100000000) (v 31)) (a (m (-100000000) (v 32)) (m 100000000 (v 33))))))))))))))))))))
def F466 (z:Site74) : Prop := holds (coords z) R466
def R467 : R := (q (a (k 25972593521664) (a (m (-2229938) (v 1)) (a (m (-200000000) (v 4)) (a (m 119391914 (v 5)) (a (m (-191921498) (v 6)) (a (m 81867604 (v 7)) (a (m (-200000000) (v 11)) (a (m (-3019318) (v 15)) (a (m (-8977641) (v 18)) (a (m (-19569028) (v 22)) (a (m 17836176 (v 23)) (a (m (-63912322) (v 25)) (a (m 24355346 (v 26)) (a (m (-123940020) (v 27)) (a (m (-68156296) (v 31)) (a (m (-102781324) (v 32)) (a (m 69493216 (v 33)) (m (-2439568) (v 36))))))))))))))))))))
def F467 (z:Site74) : Prop := holds (coords z) R467
def R468 : R := (q (a (k 26120432444416) (a (m (-200000000) (v 4)) (a (m 158795980 (v 5)) (a (m (-208915252) (v 6)) (a (m 87470182 (v 7)) (a (m (-200000000) (v 11)) (a (m (-1119284) (v 15)) (a (m (-19787537) (v 18)) (a (m (-31750724) (v 22)) (a (m 39546722 (v 23)) (a (m (-47895108) (v 25)) (a (m 24910320 (v 26)) (a (m (-151898872) (v 27)) (a (m (-8626504) (v 28)) (a (m (-200000000) (v 31)) (a (m (-110883562) (v 32)) (a (m 174883660 (v 33)) (m (-2571500) (v 36))))))))))))))))))))
def F468 (z:Site74) : Prop := holds (coords z) R468
def R469 : R := (q (a (k 26120432444416) (a (m (-200000000) (v 4)) (a (m 158795980 (v 5)) (a (m (-208915252) (v 6)) (a (m 87470182 (v 7)) (a (m (-200000000) (v 11)) (a (m (-1119284) (v 15)) (a (m (-19787537) (v 18)) (a (m (-31750724) (v 22)) (a (m 39546722 (v 23)) (a (m (-47895108) (v 25)) (a (m 24910320 (v 26)) (a (m (-151898872) (v 27)) (a (m 8626504 (v 30)) (a (m (-200000000) (v 31)) (a (m (-110883562) (v 32)) (a (m 174883660 (v 33)) (a (m (-8626504) (v 34)) (m (-2571500) (v 36)))))))))))))))))))))
def F469 (z:Site74) : Prop := holds (coords z) R469
def R470 : R := (q (a (k 26379144921088) (a (m (-13829515) (v 4)) (a (m 186948159 (v 5)) (a (m (-38757599) (v 6)) (a (m 87047640 (v 7)) (a (m (-100000000) (v 11)) (a (m (-24743406) (v 18)) (a (m (-50413707) (v 22)) (a (m 47298230 (v 23)) (a (m (-37560828) (v 25)) (a (m 25157113 (v 26)) (a (m (-157314401) (v 27)) (a (m (-11574580) (v 28)) (a (m (-100000000) (v 31)) (a (m (-93265201) (v 32)) (m 100000000 (v 33))))))))))))))))))
def F470 (z:Site74) : Prop := holds (coords z) R470
def R471 : R := (q (a (k 26379144921088) (a (m (-13829515) (v 4)) (a (m 186948159 (v 5)) (a (m (-38757599) (v 6)) (a (m 87047640 (v 7)) (a (m (-100000000) (v 11)) (a (m (-24743406) (v 18)) (a (m (-50413707) (v 22)) (a (m 47298230 (v 23)) (a (m (-37560828) (v 25)) (a (m 25157113 (v 26)) (a (m (-157314401) (v 27)) (a (m 11574580 (v 30)) (a (m (-100000000) (v 31)) (a (m (-93265201) (v 32)) (a (m 100000000 (v 33)) (m (-11574580) (v 34)))))))))))))))))))
def F471 (z:Site74) : Prop := holds (coords z) R471
def R472 : R := (q (a (k 26713190825984) (a (m (-2110486) (v 1)) (a (m (-16476313) (v 4)) (a (m 170278432 (v 5)) (a (m 175702746 (v 6)) (a (m 85595379 (v 7)) (a (m 18 (v 11)) (a (m (-16790928) (v 18)) (a (m (-51101197) (v 22)) (a (m 33534836 (v 23)) (a (m (-52013523) (v 25)) (a (m 25475684 (v 26)) (a (m (-144558879) (v 27)) (a (m 2355609 (v 30)) (a (m (-100000000) (v 31)) (a (m (-87465163) (v 32)) (a (m 100000000 (v 33)) (m (-2355609) (v 34))))))))))))))))))))
def F472 (z:Site74) : Prop := holds (coords z) R472
def R473 : R := (q (a (k 27017687859200) (a (m (-1562330) (v 1)) (a (m (-17161766) (v 4)) (a (m 175650736 (v 5)) (a (m (-231938144) (v 6)) (a (m 85928148 (v 7)) (a (m (-200000000) (v 11)) (a (m (-19090096) (v 18)) (a (m (-51542396) (v 22)) (a (m 30550324 (v 23)) (a (m (-47747956) (v 25)) (a (m 25766075 (v 26)) (a (m (-134614679) (v 27)) (a (m (-115895158) (v 31)) (a (m (-7609374) (v 32)) (m 171835802 (v 33))))))))))))))))))
def F473 (z:Site74) : Prop := holds (coords z) R473
def R474 : R := (q (a (k 27045505382464) (a (m (-1961617) (v 1)) (a (m (-16757321) (v 4)) (a (m 113274959 (v 5)) (a (m 211053243 (v 6)) (a (m 82702136 (v 7)) (a (m (-954162) (v 15)) (a (m (-11627464) (v 18)) (a (m (-6897549) (v 22)) (a (m (-142149343) (v 23)) (a (m (-59867554) (v 25)) (a (m 25792476 (v 26)) (a (m 198638656 (v 27)) (a (m (-420346) (v 30)) (a (m (-100000000) (v 31)) (a (m (-91803283) (v 32)) (a (m 100000000 (v 33)) (m 420346 (v 34))))))))))))))))))))
def F474 (z:Site74) : Prop := holds (coords z) R474
def R475 : R := (q (a (k 27188361477120) (a (m (-200000000) (v 4)) (a (m 155931384 (v 5)) (a (m (-191824984) (v 6)) (a (m 91026600 (v 7)) (a (m (-200000000) (v 11)) (a (m (-1816268) (v 15)) (a (m (-20084534) (v 18)) (a (m (-24735716) (v 22)) (a (m 40161378 (v 23)) (a (m (-50857532) (v 25)) (a (m 25924495 (v 26)) (a (m (-157104783) (v 27)) (a (m (-8977246) (v 28)) (a (m (-200000000) (v 31)) (a (m (-115391936) (v 32)) (a (m 181822532 (v 33)) (m (-23092) (v 36))))))))))))))))))))
def F475 (z:Site74) : Prop := holds (coords z) R475
def R476 : R := (q (a (k 27492259053440) (a (m (-6142200) (v 4)) (a (m 167995228 (v 5)) (a (m (-201920772) (v 6)) (a (m 91518614 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2523834) (v 15)) (a (m (-22213619) (v 18)) (a (m (-32049376) (v 22)) (a (m 43117190 (v 23)) (a (m (-47091376) (v 25)) (a (m 26202176 (v 26)) (a (m (-159527932) (v 27)) (a (m (-15095742) (v 28)) (a (m (-200000000) (v 31)) (a (m (-9394832) (v 32)) (a (m 182887876 (v 33)) (m (-653686) (v 36))))))))))))))))))))
def F476 (z:Site74) : Prop := holds (coords z) R476
def R477 : R := (q (a (k 27492259053440) (a (m (-6142200) (v 4)) (a (m 167995228 (v 5)) (a (m (-201920772) (v 6)) (a (m 91518614 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2523834) (v 15)) (a (m (-22213619) (v 18)) (a (m (-32049376) (v 22)) (a (m 43117190 (v 23)) (a (m (-47091376) (v 25)) (a (m 26202176 (v 26)) (a (m (-159527932) (v 27)) (a (m 15095742 (v 30)) (a (m (-200000000) (v 31)) (a (m (-9394832) (v 32)) (a (m 182887876 (v 33)) (a (m (-15095742) (v 34)) (m (-653686) (v 36)))))))))))))))))))))
def F477 (z:Site74) : Prop := holds (coords z) R477
def R478 : R := (q (a (k 27910320616448) (a (m (-200000000) (v 4)) (a (m 169620642 (v 5)) (a (m (-196144570) (v 6)) (a (m 93369018 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2207968) (v 15)) (a (m (-23004024) (v 18)) (a (m (-30243576) (v 22)) (a (m 45934060 (v 23)) (a (m (-47360970) (v 25)) (a (m (-73383133) (v 26)) (a (m (-65845957) (v 27)) (a (m (-9208260) (v 28)) (a (m (-200000000) (v 31)) (a (m (-118361356) (v 32)) (a (m 185504888 (v 33)) (m (-1923228) (v 36))))))))))))))))))))
def F478 (z:Site74) : Prop := holds (coords z) R478
def R479 : R := (q (a (k 28184772731648) (a (m (-4194674) (v 4)) (a (m 158076612 (v 5)) (a (m (-157919580) (v 6)) (a (m 100039258 (v 7)) (a (m 200000000 (v 11)) (a (m (-272592) (v 15)) (a (m (-10257534) (v 18)) (a (m (-37522286) (v 22)) (a (m (-220126728) (v 23)) (a (m (-79524190) (v 25)) (a (m 26878813 (v 26)) (a (m 333850453 (v 27)) (a (m 20320898 (v 28)) (a (m (-200000000) (v 31)) (a (m (-101388742) (v 32)) (a (m 200000000 (v 33)) (m (-10626) (v 36))))))))))))))))))))
def F479 (z:Site74) : Prop := holds (coords z) R479
def R480 : R := (q (a (k 28623038085184) (a (m (-25222512) (v 4)) (a (m 165101428 (v 5)) (a (m (-163808292) (v 6)) (a (m 100323284 (v 7)) (a (m (-2150474) (v 15)) (a (m (-26621254) (v 18)) (a (m (-11535636) (v 22)) (a (m 53230962 (v 23)) (a (m (-47080776) (v 25)) (a (m 20810901 (v 26)) (a (m (-174353601) (v 27)) (a (m (-80820) (v 28)) (a (m (-200000000) (v 31)) (a (m (-16315594) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F480 (z:Site74) : Prop := holds (coords z) R480
def R481 : R := (q (a (k 28623038085184) (a (m (-25222512) (v 4)) (a (m 165101428 (v 5)) (a (m (-163808292) (v 6)) (a (m 100323284 (v 7)) (a (m (-2150474) (v 15)) (a (m (-26621254) (v 18)) (a (m (-11535636) (v 22)) (a (m 53230962 (v 23)) (a (m (-47080776) (v 25)) (a (m 20810901 (v 26)) (a (m (-174353601) (v 27)) (a (m 80820 (v 30)) (a (m (-200000000) (v 31)) (a (m (-16315594) (v 32)) (a (m 200000000 (v 33)) (m (-80820) (v 34)))))))))))))))))))
def F481 (z:Site74) : Prop := holds (coords z) R481
def R482 : R := (q (a (k 28741950177760) (a (m (-10774954) (v 1)) (a (m (-12170354) (v 4)) (a (m 88835400 (v 5)) (a (m 442850708 (v 6)) (a (m 88026698 (v 7)) (a (m 960 (v 11)) (a (m (-3998426) (v 15)) (a (m 5986651 (v 18)) (a (m (-12782004) (v 22)) (a (m (-38991121) (v 23)) (a (m (-100000000) (v 25)) (a (m 27208216 (v 26)) (a (m (-49225974) (v 27)) (a (m 51312436 (v 30)) (a (m (-100000000) (v 31)) (a (m (-808701) (v 32)) (a (m 100000000 (v 33)) (a (m (-51312436) (v 34)) (m (-4654300) (v 36))))))))))))))))))))))
def F482 (z:Site74) : Prop := holds (coords z) R482
def R483 : R := (q (a (k 29014406438912) (a (m (-16293970) (v 4)) (a (m 166034094 (v 5)) (a (m (-165859326) (v 6)) (a (m 100043692 (v 7)) (a (m 33335716 (v 11)) (a (m (-934602) (v 15)) (a (m (-23853532) (v 18)) (a (m (-18283338) (v 22)) (a (m 47575988 (v 23)) (a (m (-52336628) (v 25)) (a (m 27669979 (v 26)) (a (m (-175158583) (v 27)) (a (m (-16602320) (v 28)) (a (m (-200000000) (v 31)) (a (m (-43692) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F483 (z:Site74) : Prop := holds (coords z) R483
def R484 : R := (q (a (k 29014406438912) (a (m (-16293970) (v 4)) (a (m 166034094 (v 5)) (a (m (-165859326) (v 6)) (a (m 100043692 (v 7)) (a (m 33335716 (v 11)) (a (m (-934602) (v 15)) (a (m (-23853532) (v 18)) (a (m (-18283338) (v 22)) (a (m 47575988 (v 23)) (a (m (-52336628) (v 25)) (a (m 27669979 (v 26)) (a (m (-175158583) (v 27)) (a (m 16602320 (v 30)) (a (m (-200000000) (v 31)) (a (m (-43692) (v 32)) (a (m 200000000 (v 33)) (m (-16602320) (v 34))))))))))))))))))))
def F484 (z:Site74) : Prop := holds (coords z) R484
def R485 : R := (q (a (k 29083114144896) (a (m (-764132) (v 1)) (a (m (-1764932) (v 4)) (a (m 173136340 (v 5)) (a (m 225819472 (v 6)) (a (m 100211082 (v 7)) (a (m (-1614560) (v 15)) (a (m (-21792847) (v 18)) (a (m (-29339564) (v 22)) (a (m (-24293250) (v 23)) (a (m (-56625388) (v 25)) (a (m 27631824 (v 26)) (a (m (-35670712) (v 27)) (a (m (-125956142) (v 31)) (a (m (-211082) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F485 (z:Site74) : Prop := holds (coords z) R485
def R486 : R := (q (a (k 29115282005760) (a (m (-4604226) (v 4)) (a (m 185298424 (v 5)) (a (m (-182410344) (v 6)) (a (m 100722020 (v 7)) (a (m 162240068 (v 11)) (a (m (-1088628) (v 15)) (a (m (-23872828) (v 18)) (a (m (-36830748) (v 22)) (a (m (-121699420) (v 23)) (a (m (-52976364) (v 25)) (a (m 27067587 (v 26)) (a (m 163354889 (v 27)) (a (m 8303658 (v 28)) (a (m (-200000000) (v 31)) (a (m (-90102906) (v 32)) (a (m 200000000 (v 33)) (m (-3131964) (v 36))))))))))))))))))))
def F486 (z:Site74) : Prop := holds (coords z) R486
def R487 : R := (q (a (k 29295751204864) (a (m (-1573420) (v 4)) (a (m 175770862 (v 5)) (a (m (-174841190) (v 6)) (a (m 100232418 (v 7)) (a (m 61715440 (v 11)) (a (m (-1870608) (v 15)) (a (m (-22950753) (v 18)) (a (m (-29636938) (v 22)) (a (m 45669088 (v 23)) (a (m (-54330912) (v 25)) (a (m (-72067035) (v 26)) (a (m (-73602053) (v 27)) (a (m (-116210) (v 28)) (a (m (-200000000) (v 31)) (a (m (-929674) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F487 (z:Site74) : Prop := holds (coords z) R487
def R488 : R := (q (a (k 29295751204864) (a (m (-1573420) (v 4)) (a (m 175770862 (v 5)) (a (m (-174841190) (v 6)) (a (m 100232418 (v 7)) (a (m 61715440 (v 11)) (a (m (-1870608) (v 15)) (a (m (-22950753) (v 18)) (a (m (-29636938) (v 22)) (a (m 45669088 (v 23)) (a (m (-54330912) (v 25)) (a (m (-72067035) (v 26)) (a (m (-73602053) (v 27)) (a (m 116210 (v 30)) (a (m (-200000000) (v 31)) (a (m (-929674) (v 32)) (a (m 200000000 (v 33)) (m (-116210) (v 34))))))))))))))))))))
def F488 (z:Site74) : Prop := holds (coords z) R488
def R489 : R := (q (a (k 29312933682816) (a (m (-14725236) (v 4)) (a (m 162576142 (v 5)) (a (m (-162433006) (v 6)) (a (m 100035784 (v 7)) (a (m 10840532 (v 11)) (a (m (-800682) (v 15)) (a (m (-23336015) (v 18)) (a (m (-15868328) (v 22)) (a (m 46242630 (v 23)) (a (m (-53363754) (v 25)) (a (m 27954867 (v 26)) (a (m (-173803881) (v 27)) (a (m (-3132188) (v 28)) (a (m (-15531702) (v 29)) (a (m (-200000000) (v 31)) (a (m (-130299498) (v 32)) (a (m 200000000 (v 33)) (m (-22042) (v 36)))))))))))))))))))))
def F489 (z:Site74) : Prop := holds (coords z) R489
def R490 : R := (q (a (k 29391900577792) (a (m (-7278548) (v 4)) (a (m 175194218 (v 5)) (a (m (-173949250) (v 6)) (a (m 100311242 (v 7)) (a (m 37321290 (v 11)) (a (m (-706162) (v 13)) (a (m (-731244) (v 15)) (a (m (-27344753) (v 18)) (a (m (-20193470) (v 22)) (a (m 48153438 (v 23)) (a (m (-45621736) (v 25)) (a (m (-71976526) (v 26)) (a (m (-69952086) (v 27)) (a (m (-21200738) (v 28)) (a (m (-200000000) (v 31)) (a (m (-311242) (v 32)) (a (m 200000000 (v 33)) (m (-2044602) (v 36)))))))))))))))))))))
def F490 (z:Site74) : Prop := holds (coords z) R490
def R491 : R := (q (a (k 29391900577792) (a (m (-7278548) (v 4)) (a (m 175194218 (v 5)) (a (m (-173949250) (v 6)) (a (m 100311242 (v 7)) (a (m 37321290 (v 11)) (a (m (-706162) (v 13)) (a (m (-731244) (v 15)) (a (m (-27344753) (v 18)) (a (m (-20193470) (v 22)) (a (m 48153438 (v 23)) (a (m (-45621736) (v 25)) (a (m (-71976526) (v 26)) (a (m (-69952086) (v 27)) (a (m 21200738 (v 30)) (a (m (-200000000) (v 31)) (a (m (-311242) (v 32)) (a (m 200000000 (v 33)) (a (m (-21200738) (v 34)) (m (-2044602) (v 36))))))))))))))))))))))
def F491 (z:Site74) : Prop := holds (coords z) R491
def R492 : R := (q (a (k 29471749799936) (a (m (-27953780) (v 4)) (a (m 169064364 (v 5)) (a (m (-168010892) (v 6)) (a (m 100263368 (v 7)) (a (m 84847352 (v 11)) (a (m (-2256198) (v 15)) (a (m (-27272493) (v 18)) (a (m (-14256010) (v 22)) (a (m 54281618 (v 23)) (a (m (-45718382) (v 25)) (a (m 18307637 (v 26)) (a (m (-172589255) (v 27)) (a (m (-200000000) (v 28)) (a (m (-188997508) (v 31)) (a (m (-5267382) (v 32)) (a (m 200000000 (v 33)) (m (-42994) (v 36))))))))))))))))))))
def F492 (z:Site74) : Prop := holds (coords z) R492
def R493 : R := (q (a (k 29494294268032) (a (m (-2856521) (v 1)) (a (m (-24585123) (v 4)) (a (m 106356301 (v 5)) (a (m 223162511 (v 6)) (a (m 93643697 (v 7)) (a (m 28057121 (v 11)) (a (m (-1401116) (v 15)) (a (m (-7251639) (v 18)) (a (m 1790674 (v 22)) (a (m 14469216 (v 23)) (a (m (-79140419) (v 25)) (a (m 28127440 (v 26)) (a (m (-136206291) (v 27)) (a (m (-100000000) (v 31)) (a (m (-85231226) (v 32)) (m 100000000 (v 33)))))))))))))))))))
def F493 (z:Site74) : Prop := holds (coords z) R493
def R494 : R := (q (a (k 29520783076160) (a (m (-2031914) (v 4)) (a (m 173245150 (v 5)) (a (m (-172407270) (v 6)) (a (m 100209470 (v 7)) (a (m 200000000 (v 11)) (a (m (-27117085) (v 18)) (a (m (-18801510) (v 22)) (a (m 54024700 (v 23)) (a (m (-45975300) (v 25)) (a (m 27245696 (v 26)) (a (m (-181270396) (v 27)) (a (m (-6807778) (v 28)) (a (m (-97394272) (v 29)) (a (m (-200000000) (v 31)) (a (m (-130760898) (v 32)) (a (m 200000000 (v 33)) (m (-1821040) (v 36))))))))))))))))))))
def F494 (z:Site74) : Prop := holds (coords z) R494
def R495 : R := (q (a (k 29521358094336) (a (m (-13373890) (v 4)) (a (m 218488238 (v 5)) (a (m (-216287910) (v 6)) (a (m 100550082 (v 7)) (a (m 26 (v 11)) (a (m (-30540275) (v 18)) (a (m (-56857606) (v 22)) (a (m (-1229810) (v 23)) (a (m (-39469532) (v 25)) (a (m 28153761 (v 26)) (a (m (-65163673) (v 27)) (a (m 4038952 (v 28)) (a (m (-200000000) (v 31)) (a (m (-107715632) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F495 (z:Site74) : Prop := holds (coords z) R495
def R496 : R := (q (a (k 29548877565952) (a (m (-1689984) (v 4)) (a (m 172205174 (v 5)) (a (m (-172010518) (v 6)) (a (m 100048664 (v 7)) (a (m 200000000 (v 11)) (a (m (-1988756) (v 15)) (a (m (-22156000) (v 18)) (a (m (-27844510) (v 22)) (a (m 44263336 (v 23)) (a (m (-55736664) (v 25)) (a (m 28177283 (v 26)) (a (m (-172440619) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-30888) (v 36)))))))))))))))))))
def F496 (z:Site74) : Prop := holds (coords z) R496
def R497 : R := (q (a (k 29565739208704) (a (m (-16114004) (v 4)) (a (m 166998012 (v 5)) (a (m (-166830892) (v 6)) (a (m 100041780 (v 7)) (a (m (-136937798) (v 11)) (a (m (-937004) (v 15)) (a (m (-23906523) (v 18)) (a (m (-19143186) (v 22)) (a (m 47687702 (v 23)) (a (m (-52228734) (v 25)) (a (m 28195769 (v 26)) (a (m (-175799907) (v 27)) (a (m (-19672190) (v 28)) (a (m (-200000000) (v 31)) (a (m (-41782) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F497 (z:Site74) : Prop := holds (coords z) R497
def R498 : R := (q (a (k 29565739208704) (a (m (-16114004) (v 4)) (a (m 166998012 (v 5)) (a (m (-166830892) (v 6)) (a (m 100041780 (v 7)) (a (m (-136937798) (v 11)) (a (m (-937004) (v 15)) (a (m (-23906523) (v 18)) (a (m (-19143186) (v 22)) (a (m 47687702 (v 23)) (a (m (-52228734) (v 25)) (a (m 28195769 (v 26)) (a (m (-175799907) (v 27)) (a (m 19672190 (v 30)) (a (m (-200000000) (v 31)) (a (m (-41782) (v 32)) (a (m 200000000 (v 33)) (m (-19672190) (v 34))))))))))))))))))))
def F498 (z:Site74) : Prop := holds (coords z) R498
def R499 : R := (q (a (k 29598893522944) (a (m (-4536740) (v 4)) (a (m 182629554 (v 5)) (a (m (-182452730) (v 6)) (a (m 100044206 (v 7)) (a (m 200000000 (v 11)) (a (m (-2375450) (v 15)) (a (m (-24931691) (v 18)) (a (m (-32721966) (v 22)) (a (m 49819176 (v 23)) (a (m (-50180824) (v 25)) (a (m 28226774 (v 26)) (a (m (-178045950) (v 27)) (a (m (-200000000) (v 31)) (a (m (-133895498) (v 32)) (a (m 200000000 (v 33)) (m (-1977532) (v 36)))))))))))))))))))
def F499 (z:Site74) : Prop := holds (coords z) R499
def R500 : R := (q (a (k 29601800041472) (a (m (-16476322) (v 4)) (a (m 164575264 (v 5)) (a (m (-164431440) (v 6)) (a (m 100035956 (v 7)) (a (m 33718892 (v 11)) (a (m (-951308) (v 15)) (a (m (-23039903) (v 18)) (a (m (-18459502) (v 22)) (a (m 12360912 (v 23)) (a (m (-53956150) (v 25)) (a (m 28229190 (v 26)) (a (m (-106907164) (v 27)) (a (m (-200000000) (v 31)) (a (m (-35956) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F500 (z:Site74) : Prop := holds (coords z) R500
def R501 : R := (q (a (k 29608855470080) (a (m (-18272164) (v 4)) (a (m 217489524 (v 5)) (a (m (-215354348) (v 6)) (a (m 100533794 (v 7)) (a (m (-29973764) (v 18)) (a (m (-57008202) (v 22)) (a (m (-23301918) (v 23)) (a (m (-40586266) (v 25)) (a (m 28237205 (v 26)) (a (m (-22219635) (v 27)) (a (m 3203138 (v 28)) (a (m (-200000000) (v 31)) (a (m (-101269804) (v 32)) (m 200000000 (v 33)))))))))))))))))
def F501 (z:Site74) : Prop := holds (coords z) R501
def R502 : R := (q (a (k 29650112569152) (a (m (-2830936) (v 4)) (a (m 174121430 (v 5)) (a (m (-174081302) (v 6)) (a (m 100010032 (v 7)) (a (m 26176582 (v 11)) (a (m (-2316984) (v 13)) (a (m (-443558) (v 15)) (a (m (-22264995) (v 18)) (a (m (-29581408) (v 22)) (a (m (-41428948) (v 23)) (a (m (-55480042) (v 25)) (a (m 28276516 (v 26)) (a (m (-898662) (v 27)) (a (m 662 (v 28)) (a (m (-200000000) (v 31)) (a (m (-127493482) (v 32)) (a (m 200000000 (v 33)) (m (-11998) (v 36)))))))))))))))))))))
def F502 (z:Site74) : Prop := holds (coords z) R502
def R503 : R := (q (a (k 29657569858048) (a (m (-15516276) (v 4)) (a (m 168060212 (v 5)) (a (m (-167837068) (v 6)) (a (m 100055786 (v 7)) (a (m (-199888424) (v 11)) (a (m (-917804) (v 15)) (a (m (-23870035) (v 18)) (a (m (-20264356) (v 22)) (a (m 47572708 (v 23)) (a (m (-52315716) (v 25)) (a (m 28283344 (v 26)) (a (m (-175744476) (v 27)) (a (m (-15426640) (v 28)) (a (m (-200000000) (v 31)) (a (m (-55788) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F503 (z:Site74) : Prop := holds (coords z) R503
def R504 : R := (q (a (k 29674206359552) (a (m (-6187024) (v 4)) (a (m 181055610 (v 5)) (a (m (-180975850) (v 6)) (a (m 100019940 (v 7)) (a (m 14741404 (v 11)) (a (m (-1446954) (v 15)) (a (m (-22685518) (v 18)) (a (m (-35664634) (v 22)) (a (m (-34969940) (v 23)) (a (m (-54648904) (v 25)) (a (m 28289671 (v 26)) (a (m (-12998695) (v 27)) (a (m (-200000000) (v 31)) (a (m (-19940) (v 32)) (a (m 200000000 (v 33)) (m (-2499672) (v 36)))))))))))))))))))
def F504 (z:Site74) : Prop := holds (coords z) R504
def R505 : R := (q (a (k 29705831771136) (a (m (-17193872) (v 4)) (a (m 163783086 (v 5)) (a (m (-163724934) (v 6)) (a (m 100014538 (v 7)) (a (m (-971310) (v 15)) (a (m (-23131731) (v 18)) (a (m (-17505086) (v 22)) (a (m (-20787410) (v 23)) (a (m (-53751076) (v 25)) (a (m 28329051 (v 26)) (a (m (-40505307) (v 27)) (a (m (-16508194) (v 28)) (a (m (-200000000) (v 31)) (a (m (-10072494) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F505 (z:Site74) : Prop := holds (coords z) R505
def R506 : R := (q (a (k 29705831771136) (a (m (-17193872) (v 4)) (a (m 163783086 (v 5)) (a (m (-163724934) (v 6)) (a (m 100014538 (v 7)) (a (m (-971310) (v 15)) (a (m (-23131731) (v 18)) (a (m (-17505086) (v 22)) (a (m (-20787410) (v 23)) (a (m (-53751076) (v 25)) (a (m 28329051 (v 26)) (a (m (-40505307) (v 27)) (a (m 16508194 (v 30)) (a (m (-200000000) (v 31)) (a (m (-10072494) (v 32)) (a (m 200000000 (v 33)) (m (-16508194) (v 34)))))))))))))))))))
def F506 (z:Site74) : Prop := holds (coords z) R506
def R507 : R := (q (a (k 29713757517504) (a (m (-13992940) (v 4)) (a (m 170765158 (v 5)) (a (m (-170677382) (v 6)) (a (m 100021944 (v 7)) (a (m (-1322608) (v 13)) (a (m (-648522) (v 15)) (a (m (-27346407) (v 18)) (a (m (-16050400) (v 22)) (a (m (-14365002) (v 23)) (a (m (-45329130) (v 25)) (a (m 24303496 (v 26)) (a (m (-40902622) (v 27)) (a (m (-224092) (v 28)) (a (m (-175037884) (v 31)) (a (m (-47525910) (v 32)) (a (m 200000000 (v 33)) (m (-924842) (v 36))))))))))))))))))))
def F507 (z:Site74) : Prop := holds (coords z) R507
def R508 : R := (q (a (k 29713757517504) (a (m (-13992940) (v 4)) (a (m 170765158 (v 5)) (a (m (-170677382) (v 6)) (a (m 100021944 (v 7)) (a (m (-1322608) (v 13)) (a (m (-648522) (v 15)) (a (m (-27346407) (v 18)) (a (m (-16050400) (v 22)) (a (m (-14365002) (v 23)) (a (m (-45329130) (v 25)) (a (m 24303496 (v 26)) (a (m (-40902622) (v 27)) (a (m 224092 (v 30)) (a (m (-175037884) (v 31)) (a (m (-47525910) (v 32)) (a (m 200000000 (v 33)) (a (m (-224092) (v 34)) (m (-924842) (v 36)))))))))))))))))))))
def F508 (z:Site74) : Prop := holds (coords z) R508
def R509 : R := (q (a (k 29716882705920) (a (m (-16995284) (v 4)) (a (m 163200866 (v 5)) (a (m (-163169106) (v 6)) (a (m 100007940 (v 7)) (a (m (-955766) (v 15)) (a (m (-22886218) (v 18)) (a (m (-17420490) (v 22)) (a (m 45764496 (v 23)) (a (m (-54235504) (v 25)) (a (m 28339581 (v 26)) (a (m (-174104077) (v 27)) (a (m (-3970) (v 28)) (a (m (-200000000) (v 31)) (a (m (-130987684) (v 32)) (a (m 200000000 (v 33)) (m (-75584) (v 36)))))))))))))))))))
def F509 (z:Site74) : Prop := holds (coords z) R509
def R510 : R := (q (a (k 29716882705920) (a (m (-16995284) (v 4)) (a (m 163200866 (v 5)) (a (m (-163169106) (v 6)) (a (m 100007940 (v 7)) (a (m (-955766) (v 15)) (a (m (-22886218) (v 18)) (a (m (-17420490) (v 22)) (a (m 45764496 (v 23)) (a (m (-54235504) (v 25)) (a (m 28339581 (v 26)) (a (m (-174104077) (v 27)) (a (m 3970 (v 30)) (a (m (-200000000) (v 31)) (a (m (-130987684) (v 32)) (a (m 200000000 (v 33)) (a (m (-3970) (v 34)) (m (-75584) (v 36))))))))))))))))))))
def F510 (z:Site74) : Prop := holds (coords z) R510
def R511 : R := (q (a (k 29740060207104) (a (m (-28519558) (v 4)) (a (m 163123502 (v 5)) (a (m (-160444654) (v 6)) (a (m 100669712 (v 7)) (a (m 14754884 (v 11)) (a (m (-2372006) (v 15)) (a (m (-25312481) (v 18)) (a (m (-11828828) (v 22)) (a (m 50535668 (v 23)) (a (m (-50044750) (v 25)) (a (m 21015478 (v 26)) (a (m (-172131564) (v 27)) (a (m (-200000000) (v 31)) (a (m (-89294) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F511 (z:Site74) : Prop := holds (coords z) R511
def R512 : R := (q (a (k 29745761421312) (a (m (-1722062) (v 4)) (a (m 171279876 (v 5)) (a (m (-170895132) (v 6)) (a (m 100096186 (v 7)) (a (m 4053662 (v 11)) (a (m (-2026832) (v 15)) (a (m (-22066091) (v 18)) (a (m (-27051508) (v 22)) (a (m 44125768 (v 23)) (a (m (-55964004) (v 25)) (a (m 28363842 (v 26)) (a (m (-172579382) (v 27)) (a (m (-3206) (v 28)) (a (m (-200000000) (v 31)) (a (m (-132993312) (v 32)) (a (m 200000000 (v 33)) (m (-15866) (v 36))))))))))))))))))))
def F512 (z:Site74) : Prop := holds (coords z) R512
def R513 : R := (q (a (k 29745761421312) (a (m (-1722062) (v 4)) (a (m 171279876 (v 5)) (a (m (-170895132) (v 6)) (a (m 100096186 (v 7)) (a (m 4053662 (v 11)) (a (m (-2026832) (v 15)) (a (m (-22066091) (v 18)) (a (m (-27051508) (v 22)) (a (m 44125768 (v 23)) (a (m (-55964004) (v 25)) (a (m 28363842 (v 26)) (a (m (-172579382) (v 27)) (a (m 3206 (v 30)) (a (m (-200000000) (v 31)) (a (m (-132993312) (v 32)) (a (m 200000000 (v 33)) (a (m (-3206) (v 34)) (m (-15866) (v 36)))))))))))))))))))))
def F513 (z:Site74) : Prop := holds (coords z) R513
def R514 : R := (q (a (k 29749834084608) (a (m (-15956644) (v 4)) (a (m 167297484 (v 5)) (a (m (-167130812) (v 6)) (a (m 100041668 (v 7)) (a (m 30168294 (v 11)) (a (m (-928148) (v 15)) (a (m (-23758710) (v 18)) (a (m (-19738396) (v 22)) (a (m (-182692542) (v 23)) (a (m (-52524248) (v 25)) (a (m 28371335 (v 26)) (a (m 284489501 (v 27)) (a (m (-8920048) (v 28)) (a (m (-200000000) (v 31)) (a (m (-41668) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F514 (z:Site74) : Prop := holds (coords z) R514
def R515 : R := (q (a (k 29749834084608) (a (m (-15956644) (v 4)) (a (m 167297484 (v 5)) (a (m (-167130812) (v 6)) (a (m 100041668 (v 7)) (a (m 30168294 (v 11)) (a (m (-928148) (v 15)) (a (m (-23758710) (v 18)) (a (m (-19738396) (v 22)) (a (m (-182692542) (v 23)) (a (m (-52524248) (v 25)) (a (m 28371335 (v 26)) (a (m 284489501 (v 27)) (a (m 8920048 (v 30)) (a (m (-200000000) (v 31)) (a (m (-41668) (v 32)) (a (m 200000000 (v 33)) (m (-8920048) (v 34))))))))))))))))))))
def F515 (z:Site74) : Prop := holds (coords z) R515
def R516 : R := (q (a (k 29752298892288) (a (m (-17081466) (v 4)) (a (m 163180006 (v 5)) (a (m (-163139590) (v 6)) (a (m 100010104 (v 7)) (a (m 212200 (v 11)) (a (m (-959102) (v 15)) (a (m (-22938550) (v 18)) (a (m (-17292802) (v 22)) (a (m 45664902 (v 23)) (a (m (-54133004) (v 25)) (a (m 28372663 (v 26)) (a (m (-173835471) (v 27)) (a (m (-200000000) (v 31)) (a (m (-131763208) (v 32)) (a (m 200000000 (v 33)) (m (-944) (v 36)))))))))))))))))))
def F516 (z:Site74) : Prop := holds (coords z) R516
def R517 : R := (q (a (k 29759990482944) (a (m (-29991714) (v 4)) (a (m 160628924 (v 5)) (a (m (-159575260) (v 6)) (a (m 100263416 (v 7)) (a (m 200000000 (v 11)) (a (m (-2445920) (v 15)) (a (m (-25100427) (v 18)) (a (m (-10164654) (v 22)) (a (m 50165730 (v 23)) (a (m (-50062562) (v 25)) (a (m 21000176 (v 26)) (a (m (-171394198) (v 27)) (a (m (-26638318) (v 28)) (a (m (-200000000) (v 31)) (a (m (-125691732) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F517 (z:Site74) : Prop := holds (coords z) R517
def R518 : R := (q (a (k 29763746588672) (a (m (-29590708) (v 4)) (a (m 171015298 (v 5)) (a (m (-171012042) (v 6)) (a (m 100000814 (v 7)) (a (m (-2032220) (v 15)) (a (m (-21943175) (v 18)) (a (m (-27128134) (v 22)) (a (m 43885536 (v 23)) (a (m (-56114464) (v 25)) (a (m (-71617851) (v 26)) (a (m (-72267685) (v 27)) (a (m (-200000000) (v 31)) (a (m (-127501038) (v 32)) (a (m 200000000 (v 33)) (m (-234) (v 36))))))))))))))))))
def F518 (z:Site74) : Prop := holds (coords z) R518
def R519 : R := (q (a (k 29772220661760) (a (m (-6596318) (v 4)) (a (m 180825652 (v 5)) (a (m (-180762780) (v 6)) (a (m 100015718 (v 7)) (a (m (-38841772) (v 11)) (a (m (-1330860) (v 15)) (a (m (-22425252) (v 18)) (a (m (-35959430) (v 22)) (a (m 44834786 (v 23)) (a (m (-55165214) (v 25)) (a (m 28392949 (v 26)) (a (m (-173227735) (v 27)) (a (m (-7860) (v 28)) (a (m (-200000000) (v 31)) (a (m (-130996916) (v 32)) (a (m 200000000 (v 33)) (m (-2851496) (v 36))))))))))))))))))))
def F519 (z:Site74) : Prop := holds (coords z) R519
def R520 : R := (q (a (k 29772220661760) (a (m (-6596318) (v 4)) (a (m 180825652 (v 5)) (a (m (-180762780) (v 6)) (a (m 100015718 (v 7)) (a (m (-38841772) (v 11)) (a (m (-1330860) (v 15)) (a (m (-22425252) (v 18)) (a (m (-35959430) (v 22)) (a (m 44834786 (v 23)) (a (m (-55165214) (v 25)) (a (m 28392949 (v 26)) (a (m (-173227735) (v 27)) (a (m 7860 (v 30)) (a (m (-200000000) (v 31)) (a (m (-130996916) (v 32)) (a (m 200000000 (v 33)) (a (m (-7860) (v 34)) (m (-2851496) (v 36)))))))))))))))))))))
def F520 (z:Site74) : Prop := holds (coords z) R520
def R521 : R := (q (a (k 29772464783360) (a (m (-13958576) (v 4)) (a (m 215759604 (v 5)) (a (m (-214685524) (v 6)) (a (m 100268520 (v 7)) (a (m 14030 (v 11)) (a (m (-29218047) (v 18)) (a (m (-57054990) (v 22)) (a (m 57899054 (v 23)) (a (m (-41832426) (v 25)) (a (m 28393235 (v 26)) (a (m (-186023769) (v 27)) (a (m (-7745542) (v 28)) (a (m (-134856008) (v 31)) (a (m (-67314412) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F521 (z:Site74) : Prop := holds (coords z) R521
def R522 : R := (q (a (k 29772464783360) (a (m (-13958576) (v 4)) (a (m 215759604 (v 5)) (a (m (-214685524) (v 6)) (a (m 100268520 (v 7)) (a (m 14030 (v 11)) (a (m (-29218047) (v 18)) (a (m (-57054990) (v 22)) (a (m 57899054 (v 23)) (a (m (-41832426) (v 25)) (a (m 28393235 (v 26)) (a (m (-186023769) (v 27)) (a (m 7745542 (v 30)) (a (m (-134856008) (v 31)) (a (m (-67314412) (v 32)) (a (m 200000000 (v 33)) (m (-7745542) (v 34)))))))))))))))))))
def F522 (z:Site74) : Prop := holds (coords z) R522
def R523 : R := (q (a (k 29783441960960) (a (m (-57608930) (v 4)) (a (m 181406606 (v 5)) (a (m (-181398862) (v 6)) (a (m 100001936 (v 7)) (a (m (-2432994) (v 15)) (a (m (-24613369) (v 18)) (a (m (-32177932) (v 22)) (a (m 49224802 (v 23)) (a (m (-50775198) (v 25)) (a (m (-71597289) (v 26)) (a (m (-77627513) (v 27)) (a (m (-200000000) (v 31)) (a (m (-127502468) (v 32)) (a (m 200000000 (v 33)) (m (-1991744) (v 36))))))))))))))))))
def F523 (z:Site74) : Prop := holds (coords z) R523
def R524 : R := (q (a (k 29785831450624) (a (m (-4731078) (v 4)) (a (m 181385420 (v 5)) (a (m (-181384668) (v 6)) (a (m 100000188 (v 7)) (a (m (-2432266) (v 15)) (a (m (-24606267) (v 18)) (a (m (-32172698) (v 22)) (a (m 49212346 (v 23)) (a (m (-50787654) (v 25)) (a (m (-63594092) (v 26)) (a (m (-85618254) (v 27)) (a (m (-200000000) (v 31)) (a (m (-130978488) (v 32)) (a (m 200000000 (v 33)) (m (-1994612) (v 36))))))))))))))))))
def F524 (z:Site74) : Prop := holds (coords z) R524
def R525 : R := (q (a (k 29793575151040) (a (m (-756586) (v 1)) (a (m (-11312464) (v 4)) (a (m 176490274 (v 5)) (a (m 232233290 (v 6)) (a (m 102650736 (v 7)) (a (m (-1219354) (v 13)) (a (m (-782260) (v 15)) (a (m (-27135504) (v 18)) (a (m (-19568530) (v 22)) (a (m (-16587168) (v 23)) (a (m (-48379728) (v 25)) (a (m 24076163 (v 26)) (a (m (-39281555) (v 27)) (a (m (-121301192) (v 31)) (a (m (-238166) (v 32)) (a (m 200000000 (v 33)) (m (-378292) (v 36))))))))))))))))))))
def F525 (z:Site74) : Prop := holds (coords z) R525
def R526 : R := (q (a (k 29801789403136) (a (m (-80610356) (v 4)) (a (m 180910746 (v 5)) (a (m (-180910322) (v 6)) (a (m 100000106 (v 7)) (a (m (-1292804) (v 15)) (a (m (-22356241) (v 18)) (a (m (-36198158) (v 22)) (a (m 44712376 (v 23)) (a (m (-55287624) (v 25)) (a (m 28421029 (v 26)) (a (m (-173133405) (v 27)) (a (m (-200000000) (v 31)) (a (m (-130978390) (v 32)) (a (m 200000000 (v 33)) (m (-3003134) (v 36))))))))))))))))))
def F526 (z:Site74) : Prop := holds (coords z) R526
def R527 : R := (q (a (k 29807476615488) (a (m (-793794) (v 1)) (a (m (-6215478) (v 4)) (a (m 184444582 (v 5)) (a (m 258975422 (v 6)) (a (m 102614026 (v 7)) (a (m (-1742602) (v 15)) (a (m (-20982335) (v 18)) (a (m (-39865886) (v 22)) (a (m (-22373150) (v 23)) (a (m (-60649356) (v 25)) (a (m 28294417 (v 26)) (a (m (-44197473) (v 27)) (a (m 8807186 (v 30)) (a (m (-110002344) (v 31)) (a (m (-278252) (v 32)) (a (m 200000000 (v 33)) (a (m (-8807186) (v 34)) (m (-924898) (v 36)))))))))))))))))))))
def F527 (z:Site74) : Prop := holds (coords z) R527
def R528 : R := (q (a (k 29815087947776) (a (m (-4344002) (v 4)) (a (m 181399490 (v 5)) (a (m (-180465378) (v 6)) (a (m 100233528 (v 7)) (a (m (-2480788) (v 15)) (a (m (-24724354) (v 18)) (a (m (-31717254) (v 22)) (a (m 49420686 (v 23)) (a (m (-50784820) (v 25)) (a (m 11369261 (v 26)) (a (m (-160995453) (v 27)) (a (m (-200000000) (v 31)) (a (m (-131263826) (v 32)) (a (m 200000000 (v 33)) (m (-1871902) (v 36))))))))))))))))))
def F528 (z:Site74) : Prop := holds (coords z) R528
def R529 : R := (q (a (k 29821519671296) (a (m (-200000000) (v 4)) (a (m 171353100 (v 5)) (a (m (-171322892) (v 6)) (a (m 100007552 (v 7)) (a (m (-200000000) (v 11)) (a (m (-11976) (v 13)) (a (m (-2024050) (v 15)) (a (m (-21998743) (v 18)) (a (m (-27348062) (v 22)) (a (m 43989934 (v 23)) (a (m (-56010066) (v 25)) (a (m 28437259 (v 26)) (a (m (-172427193) (v 27)) (a (m (-23796834) (v 28)) (a (m (-200000000) (v 31)) (a (m (-129273738) (v 32)) (a (m 200000000 (v 33)) (m (-2590) (v 36)))))))))))))))))))))
def F529 (z:Site74) : Prop := holds (coords z) R529
def R530 : R := (q (a (k 29824552796160) (a (m (-13860724) (v 4)) (a (m 215746520 (v 5)) (a (m (-215337056) (v 6)) (a (m 100102366 (v 7)) (a (m (-29327983) (v 18)) (a (m (-56988188) (v 22)) (a (m 58451232 (v 23)) (a (m (-41446400) (v 25)) (a (m 28442910 (v 26)) (a (m (-186791774) (v 27)) (a (m (-23786578) (v 28)) (a (m (-200000000) (v 31)) (a (m (-129390420) (v 32)) (m 200000000 (v 33)))))))))))))))))
def F530 (z:Site74) : Prop := holds (coords z) R530
def R531 : R := (q (a (k 29831449531392) (a (m (-4389990) (v 4)) (a (m 182121270 (v 5)) (a (m (-180276926) (v 6)) (a (m 100461086 (v 7)) (a (m 16468 (v 11)) (a (m (-2482974) (v 15)) (a (m (-24787271) (v 18)) (a (m (-32085642) (v 22)) (a (m 49558076 (v 23)) (a (m (-50886544) (v 25)) (a (m 25092755 (v 26)) (a (m (-175095451) (v 27)) (a (m (-214076) (v 28)) (a (m (-200000000) (v 31)) (a (m (-131533536) (v 32)) (a (m 200000000 (v 33)) (m (-1889362) (v 36))))))))))))))))))))
def F531 (z:Site74) : Prop := holds (coords z) R531
def R532 : R := (q (a (k 29831449531392) (a (m (-4389990) (v 4)) (a (m 182121270 (v 5)) (a (m (-180276926) (v 6)) (a (m 100461086 (v 7)) (a (m 16468 (v 11)) (a (m (-2482974) (v 15)) (a (m (-24787271) (v 18)) (a (m (-32085642) (v 22)) (a (m 49558076 (v 23)) (a (m (-50886544) (v 25)) (a (m 25092755 (v 26)) (a (m (-175095451) (v 27)) (a (m 214076 (v 30)) (a (m (-200000000) (v 31)) (a (m (-131533536) (v 32)) (a (m 200000000 (v 33)) (a (m (-214076) (v 34)) (m (-1889362) (v 36)))))))))))))))))))))
def F532 (z:Site74) : Prop := holds (coords z) R532
def R533 : R := (q (a (k 29833264400384) (a (m (-200000000) (v 4)) (a (m 181778022 (v 5)) (a (m (-181721438) (v 6)) (a (m 100014146 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2388888) (v 15)) (a (m (-24637477) (v 18)) (a (m (-32488922) (v 22)) (a (m 49260808 (v 23)) (a (m (-50739192) (v 25)) (a (m 28450228 (v 26)) (a (m (-177711036) (v 27)) (a (m (-32520830) (v 28)) (a (m (-200000000) (v 31)) (a (m (-129242164) (v 32)) (a (m 200000000 (v 33)) (m (-2035966) (v 36))))))))))))))))))))
def F533 (z:Site74) : Prop := holds (coords z) R533
def R534 : R := (q (a (k 29837450602112) (a (m (-29190416) (v 4)) (a (m 159726406 (v 5)) (a (m (-158828646) (v 6)) (a (m 100224440 (v 7)) (a (m 130 (v 11)) (a (m (-2343250) (v 15)) (a (m (-25056110) (v 18)) (a (m (-9389746) (v 22)) (a (m (-10616248) (v 23)) (a (m (-50112220) (v 25)) (a (m 21401321 (v 26)) (a (m (-50281045) (v 27)) (a (m (-153935100) (v 31)) (a (m (-60079098) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F534 (z:Site74) : Prop := holds (coords z) R534
def R535 : R := (q (a (k 29844518731776) (a (m (-6823748) (v 4)) (a (m 181229422 (v 5)) (a (m (-181121254) (v 6)) (a (m 100027042 (v 7)) (a (m (-119570266) (v 11)) (a (m (-1396694) (v 15)) (a (m (-22675322) (v 18)) (a (m (-35851736) (v 22)) (a (m 45342918 (v 23)) (a (m (-54676398) (v 25)) (a (m 28458149 (v 26)) (a (m (-173820383) (v 27)) (a (m (-96580) (v 28)) (a (m (-200000000) (v 31)) (a (m (-127527306) (v 32)) (a (m 200000000 (v 33)) (m (-2857152) (v 36))))))))))))))))))))
def F535 (z:Site74) : Prop := holds (coords z) R535
def R536 : R := (q (a (k 29858730891264) (a (m (-22381162) (v 4)) (a (m 163919490 (v 5)) (a (m (-163811826) (v 6)) (a (m 100026916 (v 7)) (a (m (-1935124) (v 13)) (a (m (-534738) (v 15)) (a (m (-25636827) (v 18)) (a (m (-12618920) (v 22)) (a (m 51246738 (v 23)) (a (m (-48753262) (v 25)) (a (m 22658764 (v 26)) (a (m (-173905502) (v 27)) (a (m (-13458) (v 28)) (a (m (-200000000) (v 31)) (a (m (-137688494) (v 32)) (a (m 200000000 (v 33)) (m (-65610) (v 36))))))))))))))))))))
def F536 (z:Site74) : Prop := holds (coords z) R536
def R537 : R := (q (a (k 29858730891264) (a (m (-22381162) (v 4)) (a (m 163919490 (v 5)) (a (m (-163811826) (v 6)) (a (m 100026916 (v 7)) (a (m (-1935124) (v 13)) (a (m (-534738) (v 15)) (a (m (-25636827) (v 18)) (a (m (-12618920) (v 22)) (a (m 51246738 (v 23)) (a (m (-48753262) (v 25)) (a (m 22658764 (v 26)) (a (m (-173905502) (v 27)) (a (m 13458 (v 30)) (a (m (-200000000) (v 31)) (a (m (-137688494) (v 32)) (a (m 200000000 (v 33)) (a (m (-13458) (v 34)) (m (-65610) (v 36)))))))))))))))))))))
def F537 (z:Site74) : Prop := holds (coords z) R537
def R538 : R := (q (a (k 29864447570944) (a (m (-147155688) (v 4)) (a (m 159423162 (v 5)) (a (m (-159409074) (v 6)) (a (m 100003522 (v 7)) (a (m (-2453334) (v 15)) (a (m (-25001074) (v 18)) (a (m (-9417492) (v 22)) (a (m 50001748 (v 23)) (a (m (-50001374) (v 25)) (a (m 19230827 (v 26)) (a (m (-169235697) (v 27)) (a (m (-200000000) (v 31)) (a (m (-127504492) (v 32)) (m 200000000 (v 33)))))))))))))))))
def F538 (z:Site74) : Prop := holds (coords z) R538
def R539 : R := (q (a (k 29864670947328) (a (m (-30660948) (v 4)) (a (m 159431556 (v 5)) (a (m (-159406668) (v 6)) (a (m 100006222 (v 7)) (a (m (-2453232) (v 15)) (a (m (-25001897) (v 18)) (a (m (-9421540) (v 22)) (a (m 50003082 (v 23)) (a (m (-50002428) (v 25)) (a (m 10866686 (v 26)) (a (m (-160875278) (v 27)) (a (m (-200000000) (v 31)) (a (m (-133687088) (v 32)) (m 200000000 (v 33)))))))))))))))))
def F539 (z:Site74) : Prop := holds (coords z) R539
def R540 : R := (q (a (k 29866381402112) (a (m (-22373330) (v 4)) (a (m 163866282 (v 5)) (a (m (-163770202) (v 6)) (a (m 100024020 (v 7)) (a (m (-1933210) (v 13)) (a (m (-533616) (v 15)) (a (m (-25641287) (v 18)) (a (m (-12559688) (v 22)) (a (m 51234534 (v 23)) (a (m (-48741446) (v 25)) (a (m (-71518510) (v 26)) (a (m (-79692004) (v 27)) (a (m (-200000000) (v 31)) (a (m (-127530626) (v 32)) (a (m 200000000 (v 33)) (m (-74762) (v 36)))))))))))))))))))
def F540 (z:Site74) : Prop := holds (coords z) R540
def R541 : R := (q (a (k 29884611074048) (a (m (-30545864) (v 4)) (a (m 160064272 (v 5)) (a (m (-159469320) (v 6)) (a (m 100148738 (v 7)) (a (m (-2459784) (v 15)) (a (m (-25056706) (v 18)) (a (m (-9802122) (v 22)) (a (m 50093580 (v 23)) (a (m (-50035326) (v 25)) (a (m 21058911 (v 26)) (a (m (-171281397) (v 27)) (a (m (-23781562) (v 28)) (a (m (-200000000) (v 31)) (a (m (-129447484) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F541 (z:Site74) : Prop := holds (coords z) R541
def R542 : R := (q (a (k 29884611074048) (a (m (-30545864) (v 4)) (a (m 160064272 (v 5)) (a (m (-159469320) (v 6)) (a (m 100148738 (v 7)) (a (m (-2459784) (v 15)) (a (m (-25056706) (v 18)) (a (m (-9802122) (v 22)) (a (m 50093580 (v 23)) (a (m (-50035326) (v 25)) (a (m 21058911 (v 26)) (a (m (-171281397) (v 27)) (a (m 23781562 (v 30)) (a (m (-200000000) (v 31)) (a (m (-129447484) (v 32)) (a (m 200000000 (v 33)) (m (-23781562) (v 34)))))))))))))))))))
def F542 (z:Site74) : Prop := holds (coords z) R542
def R543 : R := (q (a (k 29894867415552) (a (m (-17012932) (v 4)) (a (m 163897128 (v 5)) (a (m (-163831472) (v 6)) (a (m 100016414 (v 7)) (a (m (-144166828) (v 11)) (a (m (-963118) (v 15)) (a (m (-23007573) (v 18)) (a (m (-17865568) (v 22)) (a (m 45998732 (v 23)) (a (m (-54001268) (v 25)) (a (m 28509311 (v 26)) (a (m (-174508043) (v 27)) (a (m (-8208) (v 28)) (a (m (-200000000) (v 31)) (a (m (-130997742) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F543 (z:Site74) : Prop := holds (coords z) R543
def R544 : R := (q (a (k 29894867415552) (a (m (-17012932) (v 4)) (a (m 163897128 (v 5)) (a (m (-163831472) (v 6)) (a (m 100016414 (v 7)) (a (m (-144166828) (v 11)) (a (m (-963118) (v 15)) (a (m (-23007573) (v 18)) (a (m (-17865568) (v 22)) (a (m 45998732 (v 23)) (a (m (-54001268) (v 25)) (a (m 28509311 (v 26)) (a (m (-174508043) (v 27)) (a (m 8208 (v 30)) (a (m (-200000000) (v 31)) (a (m (-130997742) (v 32)) (a (m 200000000 (v 33)) (m (-8208) (v 34))))))))))))))))))))
def F544 (z:Site74) : Prop := holds (coords z) R544
def R545 : R := (q (a (k 29904964591616) (a (m (-17410410) (v 4)) (a (m 163463536 (v 5)) (a (m (-162336232) (v 6)) (a (m 100281826 (v 7)) (a (m (-967082) (v 15)) (a (m (-22894090) (v 18)) (a (m (-17393530) (v 22)) (a (m 45459384 (v 23)) (a (m (-54493646) (v 25)) (a (m 28516983 (v 26)) (a (m (-173929397) (v 27)) (a (m (-200000000) (v 31)) (a (m (-131322884) (v 32)) (m 200000000 (v 33)))))))))))))))))
def F545 (z:Site74) : Prop := holds (coords z) R545
def R546 : R := (q (a (k 29910131436032) (a (m (-200000000) (v 4)) (a (m 163987640 (v 5)) (a (m (-163921672) (v 6)) (a (m 100016492 (v 7)) (a (m (-188158716) (v 11)) (a (m (-972494) (v 15)) (a (m (-23103212) (v 18)) (a (m (-17764724) (v 22)) (a (m 46189932 (v 23)) (a (m (-53810068) (v 25)) (a (m 28523877 (v 26)) (a (m (-174713809) (v 27)) (a (m (-9863848) (v 28)) (a (m (-200000000) (v 31)) (a (m (-126788176) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F546 (z:Site74) : Prop := holds (coords z) R546
def R547 : R := (q (a (k 29937503305728) (a (m (-14353682) (v 4)) (a (m 214424616 (v 5)) (a (m (-214171336) (v 6)) (a (m 100063320 (v 7)) (a (m (-58) (v 11)) (a (m (-28542171) (v 18)) (a (m (-57276954) (v 22)) (a (m 214526 (v 23)) (a (m (-42978978) (v 25)) (a (m 28550628 (v 26)) (a (m (-71958658) (v 27)) (a (m (-20572702) (v 28)) (a (m (-200000000) (v 31)) (a (m (-129915490) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F547 (z:Site74) : Prop := holds (coords z) R547
def R548 : R := (q (a (k 29938597515136) (a (m (-4380662) (v 4)) (a (m 176471768 (v 5)) (a (m (-176471496) (v 6)) (a (m 100000068 (v 7)) (a (m (-337042) (v 15)) (a (m (-24449033) (v 18)) (a (m (-27573634) (v 22)) (a (m (-28484554) (v 23)) (a (m (-51102002) (v 25)) (a (m 28551636 (v 26)) (a (m (-22684530) (v 27)) (a (m (-200000000) (v 31)) (a (m (-127500088) (v 32)) (a (m 200000000 (v 33)) (m (-3369740) (v 36))))))))))))))))))
def F548 (z:Site74) : Prop := holds (coords z) R548
def R549 : R := (q (a (k 29950568875520) (a (m (-22731002) (v 4)) (a (m 163219084 (v 5)) (a (m (-162583684) (v 6)) (a (m 100158850 (v 7)) (a (m (-1951364) (v 13)) (a (m (-541068) (v 15)) (a (m (-25338800) (v 18)) (a (m (-12382634) (v 22)) (a (m 20103832 (v 23)) (a (m (-49481250) (v 25)) (a (m 22691323 (v 26)) (a (m (-112380237) (v 27)) (a (m (-200000000) (v 31)) (a (m (-131172506) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F549 (z:Site74) : Prop := holds (coords z) R549
def R550 : R := (q (a (k 29973065760768) (a (m (-14475038) (v 4)) (a (m 214621664 (v 5)) (a (m (-214256688) (v 6)) (a (m 100091244 (v 7)) (a (m (-28635045) (v 18)) (a (m (-57260330) (v 22)) (a (m (-28465330) (v 23)) (a (m (-42821154) (v 25)) (a (m 28584543 (v 26)) (a (m (-14475037) (v 27)) (a (m (-7184560) (v 28)) (a (m (-200000000) (v 31)) (a (m (-127082548) (v 32)) (m 200000000 (v 33)))))))))))))))))
def F550 (z:Site74) : Prop := holds (coords z) R550
def R551 : R := (q (a (k 30000779624448) (a (m (-8092540) (v 4)) (a (m 184157054 (v 5)) (a (m (-183858990) (v 6)) (a (m 100074516 (v 7)) (a (m (-200000000) (v 11)) (a (m (-1730578) (v 15)) (a (m (-23236759) (v 18)) (a (m (-37609020) (v 22)) (a (m 44908702 (v 23)) (a (m (-53600998) (v 25)) (a (m 25609653 (v 26)) (a (m (-169028055) (v 27)) (a (m (-200000000) (v 31)) (a (m (-1694910) (v 32)) (a (m 200000000 (v 33)) (m (-1569452) (v 36)))))))))))))))))))
def F551 (z:Site74) : Prop := holds (coords z) R551
def R552 : R := (q (a (k 30002218357504) (a (m (-2901167) (v 1)) (a (m (-2621196) (v 4)) (a (m 120069760 (v 5)) (a (m 250455018 (v 6)) (a (m 94776270 (v 7)) (a (m 15555810 (v 11)) (a (m (-2011823) (v 13)) (a (m (-1622155) (v 15)) (a (m (-5996329) (v 18)) (a (m (-13300832) (v 22)) (a (m 11969140 (v 23)) (a (m (-82783612) (v 25)) (a (m 28611276 (v 26)) (a (m (-135333168) (v 27)) (a (m (-100000000) (v 31)) (a (m (-100000000) (v 32)) (m 100000000 (v 33))))))))))))))))))))
def F552 (z:Site74) : Prop := holds (coords z) R552
def R553 : R := (q (a (k 30003710852608) (a (m (-22367354) (v 4)) (a (m 166946738 (v 5)) (a (m (-162915786) (v 6)) (a (m 101007738 (v 7)) (a (m (-1937198) (v 13)) (a (m (-541894) (v 15)) (a (m (-26085865) (v 18)) (a (m (-13767270) (v 22)) (a (m (-10170516) (v 23)) (a (m (-48836008) (v 25)) (a (m 22693587 (v 26)) (a (m (-51188563) (v 27)) (a (m (-200000000) (v 31)) (a (m (-35990) (v 32)) (a (m 200000000 (v 33)) (m (-4444) (v 36)))))))))))))))))))
def F553 (z:Site74) : Prop := holds (coords z) R553
def R554 : R := (q (a (k 30013134682112) (a (m (-4761678) (v 4)) (a (m 183257816 (v 5)) (a (m (-180007664) (v 6)) (a (m 100812538 (v 7)) (a (m 200000000 (v 11)) (a (m (-2476688) (v 15)) (a (m (-24928618) (v 18)) (a (m (-32588042) (v 22)) (a (m (-232579916) (v 23)) (a (m (-50955302) (v 25)) (a (m (-71377763) (v 26)) (a (m 485582293 (v 27)) (a (m (-45635850) (v 28)) (a (m (-200000000) (v 31)) (a (m (-8126) (v 32)) (a (m 200000000 (v 33)) (m (-1865286) (v 36))))))))))))))))))))
def F554 (z:Site74) : Prop := holds (coords z) R554
def R555 : R := (q (a (k 30013134682112) (a (m (-4761678) (v 4)) (a (m 183257816 (v 5)) (a (m (-180007664) (v 6)) (a (m 100812538 (v 7)) (a (m 200000000 (v 11)) (a (m (-2476688) (v 15)) (a (m (-24928618) (v 18)) (a (m (-32588042) (v 22)) (a (m (-232579916) (v 23)) (a (m (-50955302) (v 25)) (a (m (-71377763) (v 26)) (a (m 485582293 (v 27)) (a (m 45635850 (v 30)) (a (m (-200000000) (v 31)) (a (m (-8126) (v 32)) (a (m 200000000 (v 33)) (a (m (-45635850) (v 34)) (m (-1865286) (v 36)))))))))))))))))))))
def F555 (z:Site74) : Prop := holds (coords z) R555
def R556 : R := (q (a (k 30023189828096) (a (m (-22882142) (v 4)) (a (m 163585532 (v 5)) (a (m (-162494444) (v 6)) (a (m 100272772 (v 7)) (a (m (-1964052) (v 13)) (a (m (-535408) (v 15)) (a (m (-25400049) (v 18)) (a (m (-12512662) (v 22)) (a (m (-10190414) (v 23)) (a (m (-49472674) (v 25)) (a (m 22710316 (v 26)) (a (m (-51802162) (v 27)) (a (m (-200000000) (v 31)) (a (m (-127847782) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F556 (z:Site74) : Prop := holds (coords z) R556
def R557 : R := (q (a (k 30044338520064) (a (m (-7741506) (v 4)) (a (m 181783724 (v 5)) (a (m (-181773340) (v 6)) (a (m 100002596 (v 7)) (a (m (-199999258) (v 11)) (a (m (-1237310) (v 15)) (a (m (-22540872) (v 18)) (a (m (-36699384) (v 22)) (a (m 45081002 (v 23)) (a (m (-54920852) (v 25)) (a (m 28652149 (v 26)) (a (m (-173735005) (v 27)) (a (m (-9268) (v 28)) (a (m (-200000000) (v 31)) (a (m (-127502620) (v 32)) (a (m 200000000 (v 33)) (m (-3158844) (v 36))))))))))))))))))))
def F557 (z:Site74) : Prop := holds (coords z) R557
def R558 : R := (q (a (k 30066220204032) (a (m (-7987638) (v 4)) (a (m 180579100 (v 5)) (a (m (-180572580) (v 6)) (a (m 100001630 (v 7)) (a (m (-107424682) (v 11)) (a (m (-1298300) (v 15)) (a (m (-21680296) (v 18)) (a (m (-37216878) (v 22)) (a (m 43326382 (v 23)) (a (m (-56641038) (v 25)) (a (m 28672593 (v 26)) (a (m (-171966395) (v 27)) (a (m (-200000000) (v 31)) (a (m (-130980252) (v 32)) (a (m 200000000 (v 33)) (m (-2819948) (v 36)))))))))))))))))))
def F558 (z:Site74) : Prop := holds (coords z) R558
def R559 : R := (q (a (k 30119225233920) (a (m (-4651260) (v 4)) (a (m 178992598 (v 5)) (a (m (-178740774) (v 6)) (a (m 100062956 (v 7)) (a (m (-101092782) (v 11)) (a (m (-2819516) (v 15)) (a (m (-24146071) (v 18)) (a (m (-30637500) (v 22)) (a (m 8514748 (v 23)) (a (m (-51770814) (v 25)) (a (m 28709953 (v 26)) (a (m (-97510263) (v 27)) (a (m (-9868430) (v 28)) (a (m (-200000000) (v 31)) (a (m (-126847078) (v 32)) (a (m 200000000 (v 33)) (m (-601318) (v 36))))))))))))))))))))
def F559 (z:Site74) : Prop := holds (coords z) R559
def R560 : R := (q (a (k 30163885727744) (a (m (-16212924) (v 4)) (a (m 168213148 (v 5)) (a (m (-159494628) (v 6)) (a (m 102179630 (v 7)) (a (m 50924666 (v 11)) (a (m (-948074) (v 15)) (a (m (-23430194) (v 18)) (a (m (-19173130) (v 22)) (a (m 44317486 (v 23)) (a (m (-55319242) (v 25)) (a (m 28763743 (v 26)) (a (m (-172717957) (v 27)) (a (m (-200000000) (v 31)) (a (m (-51896) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F560 (z:Site74) : Prop := holds (coords z) R560
def R561 : R := (q (a (k 30215662109952) (a (m (-7010714) (v 4)) (a (m 186238090 (v 5)) (a (m (-186219042) (v 6)) (a (m 100004762 (v 7)) (a (m (-2115102) (v 15)) (a (m (-26260695) (v 18)) (a (m (-33711938) (v 22)) (a (m 1619266 (v 23)) (a (m (-47483372) (v 25)) (a (m 27766212 (v 26)) (a (m (-78488116) (v 27)) (a (m (-14831332) (v 29)) (a (m (-200000000) (v 31)) (a (m (-128504438) (v 32)) (a (m 200000000 (v 33)) (m (-3174680) (v 36)))))))))))))))))))
def F561 (z:Site74) : Prop := holds (coords z) R561
def R562 : R := (q (a (k 30239788567552) (a (m (-1499742) (v 4)) (a (m 178106354 (v 5)) (a (m (-177755970) (v 6)) (a (m 100087596 (v 7)) (a (m (-2464022) (v 15)) (a (m (-27808729) (v 18)) (a (m (-22401300) (v 22)) (a (m 15891288 (v 23)) (a (m (-44470138) (v 25)) (a (m 28838487 (v 26)) (a (m (-105091201) (v 27)) (a (m (-14813432) (v 29)) (a (m (-200000000) (v 31)) (a (m (-128607016) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F562 (z:Site74) : Prop := holds (coords z) R562
def R563 : R := (q (a (k 30268736258496) (a (m (-4295150) (v 4)) (a (m 185241490 (v 5)) (a (m (-184567458) (v 6)) (a (m 100168508 (v 7)) (a (m (-2109918) (v 15)) (a (m (-28999931) (v 18)) (a (m (-27073120) (v 22)) (a (m 15702108 (v 23)) (a (m (-42168646) (v 25)) (a (m 27985566 (v 26)) (a (m (-101558428) (v 27)) (a (m (-13382962) (v 28)) (a (m (-14374946) (v 29)) (a (m (-200000000) (v 31)) (a (m (-129595528) (v 32)) (a (m 200000000 (v 33)) (m (-1761782) (v 36))))))))))))))))))))
def F563 (z:Site74) : Prop := holds (coords z) R563
def R564 : R := (q (a (k 30284810340608) (a (m (-6986088) (v 4)) (a (m 192907020 (v 5)) (a (m (-192064428) (v 6)) (a (m 100210648 (v 7)) (a (m (-2070348) (v 15)) (a (m (-30473683) (v 18)) (a (m (-31749006) (v 22)) (a (m 18959798 (v 23)) (a (m (-39263282) (v 25)) (a (m 27741005 (v 26)) (a (m (-104923883) (v 27)) (a (m (-21275706) (v 28)) (a (m (-14439838) (v 29)) (a (m (-200000000) (v 31)) (a (m (-129075832) (v 32)) (a (m 200000000 (v 33)) (m (-2614028) (v 36))))))))))))))))))))
def F564 (z:Site74) : Prop := holds (coords z) R564
def R565 : R := (q (a (k 30420703521216) (a (m (-1068908) (v 4)) (a (m 176358640 (v 5)) (a (m (-173754464) (v 6)) (a (m 100651044 (v 7)) (a (m (-130934) (v 13)) (a (m (-2173476) (v 15)) (a (m (-27482723) (v 18)) (a (m (-20742150) (v 22)) (a (m 11628792 (v 23)) (a (m (-45685598) (v 25)) (a (m 28458862 (v 26)) (a (m (-97402044) (v 27)) (a (m (-14146204) (v 29)) (a (m (-200000000) (v 31)) (a (m (-131159324) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F565 (z:Site74) : Prop := holds (coords z) R565
def R566 : R := (q (a (k 30447503959168) (a (m (-5661686) (v 4)) (a (m 178688844 (v 5)) (a (m (-178415780) (v 6)) (a (m 100068266 (v 7)) (a (m (-198702968) (v 11)) (a (m (-2842430) (v 15)) (a (m (-23827585) (v 18)) (a (m (-30965408) (v 22)) (a (m 46221608 (v 23)) (a (m (-52413096) (v 25)) (a (m 29005528 (v 26)) (a (m (-173861840) (v 27)) (a (m (-39344422) (v 28)) (a (m (-200000000) (v 31)) (a (m (-132726614) (v 32)) (a (m 200000000 (v 33)) (m (-359826) (v 36))))))))))))))))))))
def F566 (z:Site74) : Prop := holds (coords z) R566
def R567 : R := (q (a (k 30458994382080) (a (m (-23295250) (v 4)) (a (m 171336636 (v 5)) (a (m (-166351356) (v 6)) (a (m 101246320 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2007356) (v 13)) (a (m (-438116) (v 15)) (a (m (-26439918) (v 18)) (a (m (-17210480) (v 22)) (a (m 52799442 (v 23)) (a (m (-48366484) (v 25)) (a (m 22784585 (v 26)) (a (m (-176749953) (v 27)) (a (m (-6178488) (v 28)) (a (m (-200000000) (v 31)) (a (m (-14769222) (v 32)) (m 200000000 (v 33))))))))))))))))))))
def F567 (z:Site74) : Prop := holds (coords z) R567
def R568 : R := (q (a (k 30458994382080) (a (m (-23295250) (v 4)) (a (m 171336636 (v 5)) (a (m (-166351356) (v 6)) (a (m 101246320 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2007356) (v 13)) (a (m (-438116) (v 15)) (a (m (-26439918) (v 18)) (a (m (-17210480) (v 22)) (a (m 52799442 (v 23)) (a (m (-48366484) (v 25)) (a (m 22784585 (v 26)) (a (m (-176749953) (v 27)) (a (m 6178488 (v 30)) (a (m (-200000000) (v 31)) (a (m (-14769222) (v 32)) (a (m 200000000 (v 33)) (m (-6178488) (v 34)))))))))))))))))))))
def F568 (z:Site74) : Prop := holds (coords z) R568
def R569 : R := (q (a (k 30522694902848) (a (m (-6590660) (v 4)) (a (m 187526238 (v 5)) (a (m (-183714854) (v 6)) (a (m 100952846 (v 7)) (a (m (-2059836) (v 15)) (a (m (-26724574) (v 18)) (a (m (-33124244) (v 22)) (a (m 182356 (v 23)) (a (m (-47503698) (v 25)) (a (m 27078439 (v 26)) (a (m (-74946849) (v 27)) (a (m (-14081532) (v 29)) (a (m (-200000000) (v 31)) (a (m (-131531186) (v 32)) (a (m 200000000 (v 33)) (m (-3101314) (v 36)))))))))))))))))))
def F569 (z:Site74) : Prop := holds (coords z) R569
def R570 : R := (q (a (k 30560507650688) (a (m (-3455523) (v 1)) (a (m (-47503413) (v 4)) (a (m 94623758 (v 5)) (a (m 273515246 (v 6)) (a (m 94552882 (v 7)) (a (m 12148001 (v 11)) (a (m (-3864022) (v 15)) (a (m (-7568512) (v 18)) (a (m 15066148 (v 22)) (a (m (-179415858) (v 23)) (a (m (-79415858) (v 25)) (a (m (-7166005) (v 26)) (a (m 286581863 (v 27)) (a (m (-100000000) (v 31)) (a (m (-93084925) (v 32)) (m 100000000 (v 33)))))))))))))))))))
def F570 (z:Site74) : Prop := holds (coords z) R570
def R571 : R := (q (a (k 30585998273024) (a (m (-6922946) (v 4)) (a (m 191898750 (v 5)) (a (m (-180806270) (v 6)) (a (m 102773120 (v 7)) (a (m (-198514400) (v 11)) (a (m (-2109392) (v 15)) (a (m (-25981963) (v 18)) (a (m (-37161704) (v 22)) (a (m 50478326 (v 23)) (a (m (-50809194) (v 25)) (a (m 26816920 (v 26)) (a (m (-178582766) (v 27)) (a (m (-200000000) (v 31)) (a (m (-396160) (v 32)) (a (m 200000000 (v 33)) (m (-2601240) (v 36)))))))))))))))))))
def F571 (z:Site74) : Prop := holds (coords z) R571
def R572 : R := (q (a (k 30605920687104) (a (m (-6022324) (v 4)) (a (m 191209330 (v 5)) (a (m (-172583538) (v 6)) (a (m 104656448 (v 7)) (a (m 127539366 (v 11)) (a (m (-1514790) (v 15)) (a (m (-23484001) (v 18)) (a (m (-39584880) (v 22)) (a (m (-206498164) (v 23)) (a (m (-57688446) (v 25)) (a (m 22428618 (v 26)) (a (m 332879264 (v 27)) (a (m 9788262 (v 28)) (a (m (-200000000) (v 31)) (a (m (-119417196) (v 32)) (a (m 200000000 (v 33)) (m (-2949732) (v 36))))))))))))))))))))
def F572 (z:Site74) : Prop := holds (coords z) R572
def R573 : R := (q (a (k 30613657623424) (a (m (-14844700) (v 4)) (a (m 175883446 (v 5)) (a (m (-173407118) (v 6)) (a (m 100619082 (v 7)) (a (m (-182318300) (v 11)) (a (m (-1322712) (v 15)) (a (m (-28176309) (v 18)) (a (m (-18911746) (v 22)) (a (m 56338052 (v 23)) (a (m (-44266464) (v 25)) (a (m 25183456 (v 26)) (a (m (-182126024) (v 27)) (a (m (-28179532) (v 28)) (a (m (-200000000) (v 31)) (a (m (-128534002) (v 32)) (a (m 200000000 (v 33)) (m (-3014254) (v 36))))))))))))))))))))
def F573 (z:Site74) : Prop := holds (coords z) R573
def R574 : R := (q (a (k 30613657623424) (a (m (-14844700) (v 4)) (a (m 175883446 (v 5)) (a (m (-173407118) (v 6)) (a (m 100619082 (v 7)) (a (m (-182318300) (v 11)) (a (m (-1322712) (v 15)) (a (m (-28176309) (v 18)) (a (m (-18911746) (v 22)) (a (m 56338052 (v 23)) (a (m (-44266464) (v 25)) (a (m 25183456 (v 26)) (a (m (-182126024) (v 27)) (a (m 28179532 (v 30)) (a (m (-200000000) (v 31)) (a (m (-128534002) (v 32)) (a (m 200000000 (v 33)) (a (m (-28179532) (v 34)) (m (-3014254) (v 36)))))))))))))))))))))
def F574 (z:Site74) : Prop := holds (coords z) R574
def R575 : R := (q (a (k 30617756508416) (a (m (-16904262) (v 4)) (a (m 164627252 (v 5)) (a (m (-164596796) (v 6)) (a (m 100007614 (v 7)) (a (m (-197419968) (v 11)) (a (m (-946950) (v 15)) (a (m (-22356895) (v 18)) (a (m (-19905848) (v 22)) (a (m 44706176 (v 23)) (a (m (-55293824) (v 25)) (a (m 29199211 (v 26)) (a (m (-173905387) (v 27)) (a (m (-31145420) (v 28)) (a (m (-200000000) (v 31)) (a (m (-135980488) (v 32)) (a (m 200000000 (v 33)) (m (-7598) (v 36))))))))))))))))))))
def F575 (z:Site74) : Prop := holds (coords z) R575
def R576 : R := (q (a (k 30617756508416) (a (m (-16904262) (v 4)) (a (m 164627252 (v 5)) (a (m (-164596796) (v 6)) (a (m 100007614 (v 7)) (a (m (-197419968) (v 11)) (a (m (-946950) (v 15)) (a (m (-22356895) (v 18)) (a (m (-19905848) (v 22)) (a (m 44706176 (v 23)) (a (m (-55293824) (v 25)) (a (m 29199211 (v 26)) (a (m (-173905387) (v 27)) (a (m 31145420 (v 30)) (a (m (-200000000) (v 31)) (a (m (-135980488) (v 32)) (a (m 200000000 (v 33)) (a (m (-31145420) (v 34)) (m (-7598) (v 36)))))))))))))))))))))
def F576 (z:Site74) : Prop := holds (coords z) R576
def R577 : R := (q (a (k 30622748483584) (a (m (-15095274) (v 4)) (a (m 174392286 (v 5)) (a (m (-156721774) (v 6)) (a (m 104417628 (v 7)) (a (m 81080266 (v 11)) (a (m (-916390) (v 15)) (a (m (-23998673) (v 18)) (a (m (-21977312) (v 22)) (a (m 47893400 (v 23)) (a (m (-56420282) (v 25)) (a (m 29198772 (v 26)) (a (m (-181405854) (v 27)) (a (m (-51972) (v 28)) (a (m (-200000000) (v 31)) (a (m (-103944) (v 32)) (a (m 200000000 (v 33)) (m (-193496) (v 36))))))))))))))))))))
def F577 (z:Site74) : Prop := holds (coords z) R577
def R578 : R := (q (a (k 30622748483584) (a (m (-15095274) (v 4)) (a (m 174392286 (v 5)) (a (m (-156721774) (v 6)) (a (m 104417628 (v 7)) (a (m 81080266 (v 11)) (a (m (-916390) (v 15)) (a (m (-23998673) (v 18)) (a (m (-21977312) (v 22)) (a (m 47893400 (v 23)) (a (m (-56420282) (v 25)) (a (m 29198772 (v 26)) (a (m (-181405854) (v 27)) (a (m 51972 (v 30)) (a (m (-200000000) (v 31)) (a (m (-103944) (v 32)) (a (m 200000000 (v 33)) (a (m (-51972) (v 34)) (m (-193496) (v 36)))))))))))))))))))))
def F578 (z:Site74) : Prop := holds (coords z) R578
def R579 : R := (q (a (k 30657454408448) (a (m (-856730) (v 1)) (a (m (-13629854) (v 4)) (a (m 172358276 (v 5)) (a (m 278566260 (v 6)) (a (m 104401330 (v 7)) (a (m (-200000000) (v 11)) (a (m (-945750) (v 15)) (a (m (-21684721) (v 18)) (a (m (-24587504) (v 22)) (a (m 39767518 (v 23)) (a (m (-61031888) (v 25)) (a (m 29237062 (v 26)) (a (m (-169803986) (v 27)) (a (m 8920790 (v 30)) (a (m (-111156244) (v 31)) (a (m (-185892) (v 32)) (a (m 200000000 (v 33)) (a (m (-8920790) (v 34)) (m (-95192) (v 36))))))))))))))))))))))
def F579 (z:Site74) : Prop := holds (coords z) R579
def R580 : R := (q (a (k 31127762225664) (a (m (-1818184) (v 1)) (a (m (-200000000) (v 4)) (a (m 144997854 (v 5)) (a (m (-144997262) (v 6)) (a (m 100000148 (v 7)) (a (m (-200000000) (v 11)) (a (m (-1138342) (v 13)) (a (m (-1990236) (v 15)) (a (m (-12780727) (v 18)) (a (m (-19436252) (v 22)) (a (m 25561156 (v 23)) (a (m (-74438694) (v 25)) (a (m 29684820 (v 26)) (a (m (-155245826) (v 27)) (a (m (-130272922) (v 31)) (a (m (-127545644) (v 32)) (m 122432000 (v 33))))))))))))))))))))
def F580 (z:Site74) : Prop := holds (coords z) R580
def R581 : R := (q (a (k 31139563078592) (a (m (-6214888) (v 4)) (a (m 194292226 (v 5)) (a (m (-186658126) (v 6)) (a (m 97146112 (v 7)) (a (m 89732858 (v 11)) (a (m (-1346358) (v 15)) (a (m (-23775440) (v 18)) (a (m (-40070408) (v 22)) (a (m (-114981786) (v 23)) (a (m (-59120058) (v 25)) (a (m 29554233 (v 26)) (a (m 141289281 (v 27)) (a (m (-9524826) (v 30)) (a (m (-200000000) (v 31)) (a (m (-106670940) (v 32)) (a (m 200000000 (v 33)) (a (m 9524826 (v 34)) (m (-2569322) (v 36)))))))))))))))))))))
def F581 (z:Site74) : Prop := holds (coords z) R581
def R582 : R := (q (a (k 31139563078592) (a (m (-6214888) (v 4)) (a (m 194292226 (v 5)) (a (m (-167608474) (v 6)) (a (m 106670938 (v 7)) (a (m 89732858 (v 11)) (a (m (-1346358) (v 15)) (a (m (-23775440) (v 18)) (a (m (-40070408) (v 22)) (a (m (-114981786) (v 23)) (a (m (-59120058) (v 25)) (a (m 29554233 (v 26)) (a (m 141289281 (v 27)) (a (m 9524826 (v 28)) (a (m (-200000000) (v 31)) (a (m (-106670940) (v 32)) (a (m 200000000 (v 33)) (m (-2569322) (v 36))))))))))))))))))))
def F582 (z:Site74) : Prop := holds (coords z) R582
def R583 : R := (q (a (k 31474156830720) (a (m (-1819182) (v 1)) (a (m (-10799012) (v 4)) (a (m 158363886 (v 5)) (a (m 56002 (v 6)) (a (m 100032000 (v 7)) (a (m (-132603204) (v 11)) (a (m (-2087236) (v 15)) (a (m (-13077904) (v 18)) (a (m (-32176078) (v 22)) (a (m 26123808 (v 23)) (a (m (-73876192) (v 25)) (a (m 30015995 (v 26)) (a (m (-156139803) (v 27)) (a (m (-130278728) (v 31)) (a (m (-127551454) (v 32)) (a (m 122425818 (v 33)) (m (-3027662) (v 36))))))))))))))))))))
def F583 (z:Site74) : Prop := holds (coords z) R583
def R584 : R := (q (a (k 31601616740352) (a (m (-1753640) (v 4)) (a (m 185013424 (v 5)) (a (m (-168449856) (v 6)) (a (m 104140892 (v 7)) (a (m (-2655540) (v 15)) (a (m (-28959362) (v 18)) (a (m (-22953808) (v 22)) (a (m 15038038 (v 23)) (a (m (-46222168) (v 25)) (a (m 30002935 (v 26)) (a (m (-106301179) (v 27)) (a (m (-13937482) (v 29)) (a (m (-200000000) (v 31)) (a (m (-133626366) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F584 (z:Site74) : Prop := holds (coords z) R584
def R585 : R := (q (a (k 31690291006784) (a (m (-993372) (v 4)) (a (m 194951472 (v 5)) (a (m (-142025472) (v 6)) (a (m 113231500 (v 7)) (a (m (-1871640) (v 13)) (a (m (-959712) (v 15)) (a (m (-24954745) (v 18)) (a (m (-31810482) (v 22)) (a (m 49081854 (v 23)) (a (m (-63322010) (v 25)) (a (m 30222181 (v 26)) (a (m (-191707899) (v 27)) (a (m (-200000000) (v 31)) (a (m (-81719972) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F585 (z:Site74) : Prop := holds (coords z) R585
def R586 : R := (q (a (k 32462174639744) (a (m (-3944592) (v 1)) (a (m (-29046041) (v 4)) (a (m 100014041 (v 5)) (a (m 288371083 (v 6)) (a (m 99985959 (v 7)) (a (m (-99943836) (v 11)) (a (m (-1641751) (v 15)) (a (m (-3259001) (v 18)) (a (m 6489920 (v 22)) (a (m 6461838 (v 23)) (a (m (-93467957) (v 25)) (a (m 30957732 (v 26)) (a (m (-137349365) (v 27)) (a (m (-100000000) (v 31)) (a (m (-100000000) (v 32)) (m 100000000 (v 33)))))))))))))))))))
def F586 (z:Site74) : Prop := holds (coords z) R586
def R587 : R := (q (a (k 32565419419456) (a (m (-3079932) (v 1)) (a (m (-20712594) (v 4)) (a (m 135745800 (v 5)) (a (m 252868484 (v 6)) (a (m 100058288 (v 7)) (a (m (-200000000) (v 11)) (a (m (-1208988) (v 15)) (a (m (-13098325) (v 18)) (a (m (-9490862) (v 22)) (a (m 26080074 (v 23)) (a (m (-73861638) (v 25)) (a (m 31056666 (v 26)) (a (m (-157078452) (v 27)) (a (m (-142092346) (v 31)) (a (m (-71027512) (v 32)) (m 125790446 (v 33)))))))))))))))))))
def F587 (z:Site74) : Prop := holds (coords z) R587
def R588 : R := (q (a (k 32721308254432) (a (m (-6428227) (v 4)) (a (m 206965270 (v 5)) (a (m 41454878 (v 6)) (a (m 112105037 (v 7)) (a (m 31002930 (v 11)) (a (m (-1446670) (v 15)) (a (m (-25938069) (v 18)) (a (m (-42984095) (v 22)) (a (m (-56855793) (v 23)) (a (m (-60228899) (v 25)) (a (m 31175094 (v 26)) (a (m 22307593 (v 27)) (a (m (-3850827) (v 28)) (a (m (-100000000) (v 31)) (a (m (-72391) (v 32)) (a (m 100000000 (v 33)) (m (-1925413) (v 36))))))))))))))))))))
def F588 (z:Site74) : Prop := holds (coords z) R588
def R589 : R := (q (a (k 32721308254432) (a (m (-6428227) (v 4)) (a (m 206965270 (v 5)) (a (m 41454878 (v 6)) (a (m 112105037 (v 7)) (a (m 31002930 (v 11)) (a (m (-1446670) (v 15)) (a (m (-25938069) (v 18)) (a (m (-42984095) (v 22)) (a (m (-56855793) (v 23)) (a (m (-60228899) (v 25)) (a (m 31175094 (v 26)) (a (m 22307593 (v 27)) (a (m 3850827 (v 30)) (a (m (-100000000) (v 31)) (a (m (-72391) (v 32)) (a (m 100000000 (v 33)) (a (m (-3850827) (v 34)) (m (-1925413) (v 36)))))))))))))))))))))
def F589 (z:Site74) : Prop := holds (coords z) R589
def R590 : R := (q (a (k 33036010782720) (a (m (-2134556) (v 1)) (a (m (-21482104) (v 4)) (a (m 212366744 (v 5)) (a (m 208340652 (v 6)) (a (m 104627286 (v 7)) (a (m (-200000000) (v 11)) (a (m (-22346732) (v 18)) (a (m (-63045994) (v 22)) (a (m 44658660 (v 23)) (a (m (-59933822) (v 25)) (a (m 31505595 (v 26)) (a (m (-180756737) (v 27)) (a (m 2166506 (v 30)) (a (m (-119583162) (v 31)) (a (m (-110462950) (v 32)) (a (m 128891186 (v 33)) (m (-2166506) (v 34))))))))))))))))))))
def F590 (z:Site74) : Prop := holds (coords z) R590
def R591 : R := (q (a (k 33100003006208) (a (m (-2975182) (v 4)) (a (m 191633096 (v 5)) (a (m (-171091376) (v 6)) (a (m 96112200 (v 7)) (a (m (-266120) (v 15)) (a (m (-18889363) (v 18)) (a (m (-39695710) (v 22)) (a (m (-62459508) (v 23)) (a (m (-76379934) (v 25)) (a (m 31566538 (v 26)) (a (m 16972544 (v 27)) (a (m (-18046460) (v 30)) (a (m (-200000000) (v 31)) (a (m (-122525564) (v 32)) (a (m 134699360 (v 33)) (a (m 18046460 (v 34)) (m (-1923048) (v 36))))))))))))))))))))
def F591 (z:Site74) : Prop := holds (coords z) R591
def R592 : R := (q (a (k 33100003006208) (a (m (-2975182) (v 4)) (a (m 191633096 (v 5)) (a (m (-134998456) (v 6)) (a (m 114158660 (v 7)) (a (m (-266120) (v 15)) (a (m (-18889363) (v 18)) (a (m (-39695710) (v 22)) (a (m (-62459508) (v 23)) (a (m (-76379934) (v 25)) (a (m 31566538 (v 26)) (a (m 16972544 (v 27)) (a (m 18046460 (v 28)) (a (m (-200000000) (v 31)) (a (m (-122525564) (v 32)) (a (m 134699360 (v 33)) (m (-1923048) (v 36)))))))))))))))))))
def F592 (z:Site74) : Prop := holds (coords z) R592
def R593 : R := (q (a (k 33122898399232) (a (m (-6417822) (v 4)) (a (m 166785110 (v 5)) (a (m (-166526566) (v 6)) (a (m 100064636 (v 7)) (a (m 200000000 (v 11)) (a (m (-587956) (v 15)) (a (m (-25271515) (v 18)) (a (m (-16177444) (v 22)) (a (m 50478394 (v 23)) (a (m (-49521606) (v 25)) (a (m 29634596 (v 26)) (a (m (-180112990) (v 27)) (a (m (-3905366) (v 28)) (a (m (-149017432) (v 29)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-176872) (v 36)))))))))))))))))))))
def F593 (z:Site74) : Prop := holds (coords z) R593
def R594 : R := (q (a (k 33161740288000) (a (m (-17063686) (v 4)) (a (m 237817253 (v 5)) (a (m 200011999 (v 6)) (a (m 109460313 (v 7)) (a (m (-2000) (v 11)) (a (m (-32549970) (v 18)) (a (m (-63257000) (v 22)) (a (m (-29464593) (v 23)) (a (m (-44360373) (v 25)) (a (m 31625500 (v 26)) (a (m (-17056687) (v 27)) (a (m 10235403 (v 30)) (a (m (-201320523) (v 31)) (a (m (-140648635) (v 32)) (a (m 145932044 (v 33)) (m (-10235403) (v 34)))))))))))))))))))
def F594 (z:Site74) : Prop := holds (coords z) R594
def R595 : R := (q (a (k 33234428369472) (a (m (-8960379) (v 1)) (a (m (-9528499) (v 4)) (a (m 100563586 (v 5)) (a (m 412791810 (v 6)) (a (m 100281793 (v 7)) (a (m (-100000000) (v 11)) (a (m (-1391934) (v 13)) (a (m (-1752984) (v 15)) (a (m (-4864117) (v 18)) (a (m 9446441 (v 22)) (a (m 9446441 (v 23)) (a (m (-90553559) (v 25)) (a (m 26968760 (v 26)) (a (m (-136415201) (v 27)) (a (m 33560411 (v 30)) (a (m (-100000000) (v 31)) (a (m 100000000 (v 33)) (a (m (-33560411) (v 34)) (m (-2681967) (v 36))))))))))))))))))))))
def F595 (z:Site74) : Prop := holds (coords z) R595
def R596 : R := (q (a (k 33836245549056) (a (m (-6084240) (v 4)) (a (m 222707082 (v 5)) (a (m (-138003358) (v 6)) (a (m 121131894 (v 7)) (a (m 340 (v 11)) (a (m (-28678930) (v 18)) (a (m (-44129254) (v 22)) (a (m 57181374 (v 23)) (a (m (-63862108) (v 25)) (a (m 32268757 (v 26)) (a (m (-210493613) (v 27)) (a (m (-88074) (v 30)) (a (m (-200000000) (v 31)) (a (m (-101487114) (v 32)) (a (m 200000000 (v 33)) (a (m 88074 (v 34)) (m (-6949554) (v 36))))))))))))))))))))
def F596 (z:Site74) : Prop := holds (coords z) R596
def R597 : R := (q (a (k 33836245549056) (a (m (-6084240) (v 4)) (a (m 222707082 (v 5)) (a (m (-137827210) (v 6)) (a (m 121219968 (v 7)) (a (m 340 (v 11)) (a (m (-28678930) (v 18)) (a (m (-44129254) (v 22)) (a (m 57181374 (v 23)) (a (m (-63862108) (v 25)) (a (m 32268757 (v 26)) (a (m (-210493613) (v 27)) (a (m 88074 (v 28)) (a (m (-200000000) (v 31)) (a (m (-101487114) (v 32)) (a (m 200000000 (v 33)) (m (-6949554) (v 36)))))))))))))))))))
def F597 (z:Site74) : Prop := holds (coords z) R597
def R598 : R := (q (a (k 33974480906240) (a (m (-200000000) (v 4)) (a (m 177948142 (v 5)) (a (m (-177211926) (v 6)) (a (m 100184054 (v 7)) (a (m 200000000 (v 11)) (a (m (-642290) (v 13)) (a (m (-27158631) (v 18)) (a (m (-23446826) (v 22)) (a (m 54133208 (v 23)) (a (m (-45866792) (v 25)) (a (m 24757613 (v 26)) (a (m (-178890821) (v 27)) (a (m (-954980) (v 28)) (a (m (-146858272) (v 29)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-70740) (v 36)))))))))))))))))))))
def F598 (z:Site74) : Prop := holds (coords z) R598
def R599 : R := (q (a (k 34937003464192) (a (m (-9634348) (v 4)) (a (m 169030916 (v 5)) (a (m (-165738996) (v 6)) (a (m 100822980 (v 7)) (a (m 200000000 (v 11)) (a (m (-39312) (v 15)) (a (m (-25103369) (v 18)) (a (m (-18001198) (v 22)) (a (m 50187374 (v 23)) (a (m (-50616242) (v 25)) (a (m 33317057 (v 26)) (a (m (-184308047) (v 27)) (a (m (-200000000) (v 29)) (a (m (-200000000) (v 31)) (a (m (-143140864) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F599 (z:Site74) : Prop := holds (coords z) R599
def R600 : R := (q (a (k 35063405215744) (a (m (-15041714) (v 4)) (a (m 258438514 (v 5)) (a (m (-191278802) (v 6)) (a (m 114862710 (v 7)) (a (m (-36421098) (v 18)) (a (m (-66879172) (v 22)) (a (m 3787922 (v 23)) (a (m (-45874950) (v 25)) (a (m 33439069 (v 26)) (a (m (-86889863) (v 27)) (a (m (-3854436) (v 30)) (a (m (-200000000) (v 31)) (a (m (-125748526) (v 32)) (a (m 177232166 (v 33)) (m 3854436 (v 34))))))))))))))))))
def F600 (z:Site74) : Prop := holds (coords z) R600
def R601 : R := (q (a (k 35063405215744) (a (m (-15041714) (v 4)) (a (m 258438514 (v 5)) (a (m (-183569930) (v 6)) (a (m 118717146 (v 7)) (a (m (-36421098) (v 18)) (a (m (-66879172) (v 22)) (a (m 3787922 (v 23)) (a (m (-45874950) (v 25)) (a (m 33439069 (v 26)) (a (m (-86889863) (v 27)) (a (m 3854436 (v 28)) (a (m (-200000000) (v 31)) (a (m (-125748526) (v 32)) (m 177232166 (v 33)))))))))))))))))
def F601 (z:Site74) : Prop := holds (coords z) R601
def R602 : R := (q (a (k 35138252983808) (a (m (-17001408) (v 4)) (a (m 208723444 (v 5)) (a (m (-187260868) (v 6)) (a (m 105365644 (v 7)) (a (m (-200000000) (v 11)) (a (m (-31240776) (v 18)) (a (m (-40876248) (v 22)) (a (m 61684388 (v 23)) (a (m (-42884092) (v 25)) (a (m 33148959 (v 26)) (a (m (-199401827) (v 27)) (a (m (-142725110) (v 29)) (a (m (-200000000) (v 31)) (a (m (-165633780) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F602 (z:Site74) : Prop := holds (coords z) R602
def R603 : R := (q (a (k 35422675664896) (a (m (-16682508) (v 4)) (a (m 253978452 (v 5)) (a (m (-19790954512) (v 6)) (a (m 113051892 (v 7)) (a (m (-100) (v 11)) (a (m (-33977441) (v 18)) (a (m (-67563492) (v 22)) (a (m (-4809970) (v 23)) (a (m (-50505196) (v 25)) (a (m 33781696 (v 26)) (a (m (-74666952) (v 27)) (a (m (-5408186) (v 30)) (a (m (-278669590) (v 31)) (a (m (-129322140) (v 32)) (a (m 201579856 (v 33)) (m 5408186 (v 34)))))))))))))))))))
def F603 (z:Site74) : Prop := holds (coords z) R603
def R604 : R := (q (a (k 37897869156608) (a (m (-2925082) (v 1)) (a (m (-200000000) (v 4)) (a (m 167858084 (v 5)) (a (m 299735288 (v 6)) (a (m 120236562 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2035682) (v 13)) (a (m (-320424) (v 15)) (a (m (-21888211) (v 18)) (a (m (-3845100) (v 22)) (a (m 43775924 (v 23)) (a (m (-76460140) (v 25)) (a (m 30033821 (v 26)) (a (m (-194045809) (v 27)) (a (m (-141505652) (v 31)) (a (m (-121150396) (v 32)) (a (m 148441468 (v 33)) (m (-5017328) (v 36)))))))))))))))))))))
def F604 (z:Site74) : Prop := holds (coords z) R604
def R605 : R := (q (a (k 38240571769056) (a (m (-9843766) (v 4)) (a (m 231978258 (v 5)) (a (m (-125001858) (v 6)) (a (m 126744100 (v 7)) (a (m 33961892 (v 11)) (a (m (-1107856) (v 13)) (a (m (-937710) (v 15)) (a (m (-28810005) (v 18)) (a (m (-47614148) (v 22)) (a (m (-109360602) (v 23)) (a (m (-69124090) (v 25)) (a (m 36469003 (v 26)) (a (m 113128111 (v 27)) (a (m 13707732 (v 28)) (a (m (-200000000) (v 31)) (a (m (-120469480) (v 32)) (a (m 200000000 (v 33)) (m (-242344) (v 36)))))))))))))))))))))
def F605 (z:Site74) : Prop := holds (coords z) R605
def R606 : R := (q (a (k 38438187375232) (a (m (-4733856) (v 1)) (a (m (-4733856) (v 2)) (a (m (-19237113) (v 4)) (a (m 127599197 (v 5)) (a (m 141970275 (v 6)) (a (m 117392368 (v 7)) (a (m (-100000000) (v 11)) (a (m (-1754832) (v 13)) (a (m (-435139) (v 15)) (a (m (-8696184) (v 18)) (a (m 7185539 (v 22)) (a (m (-21645956) (v 23)) (a (m (-100000000) (v 25)) (a (m 29527916 (v 26)) (a (m (-86236004) (v 27)) (a (m (-100000000) (v 31)) (a (m (-100000000) (v 32)) (a (m 100000000 (v 33)) (m (-2951973) (v 36))))))))))))))))))))))
def F606 (z:Site74) : Prop := holds (coords z) R606
def R607 : R := (q (a (k 38495086460160) (a (m (-1935930) (v 1)) (a (m (-25200250) (v 4)) (a (m 173909456 (v 5)) (a (m (-77112984) (v 6)) (a (m 124199118 (v 7)) (a (m (-98086856) (v 11)) (a (m (-1428202) (v 15)) (a (m (-19142363) (v 18)) (a (m (-11425612) (v 22)) (a (m 38263008 (v 23)) (a (m (-85914392) (v 25)) (a (m 36711238 (v 26)) (a (m (-199151646) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 98108574 (v 33)) (m (-623830) (v 36))))))))))))))))))))
def F607 (z:Site74) : Prop := holds (coords z) R607
def R608 : R := (q (a (k 38880557478912) (a (m (-2994674) (v 1)) (a (m (-200000000) (v 4)) (a (m 165511826 (v 5)) (a (m 312703806 (v 6)) (a (m 123309774 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2775618) (v 15)) (a (m (-21101026) (v 18)) (a (m 42200998 (v 23)) (a (m (-81107722) (v 25)) (a (m 28750341 (v 26)) (a (m (-194260059) (v 27)) (a (m (-140891082) (v 31)) (a (m (-124480012) (v 32)) (a (m 152219306 (v 33)) (m (-4158230) (v 36)))))))))))))))))))
def F608 (z:Site74) : Prop := holds (coords z) R608
def R609 : R := (q (a (k 39512507631104) (a (m (-1713834) (v 1)) (a (m (-32439422) (v 4)) (a (m 184132380 (v 5)) (a (m (-74240988) (v 6)) (a (m 127472848 (v 7)) (a (m (-108096470) (v 11)) (a (m (-2850182) (v 13)) (a (m (-886534) (v 15)) (a (m (-25358173) (v 18)) (a (m (-5943186) (v 22)) (a (m 50635256 (v 23)) (a (m (-76756502) (v 25)) (a (m 29009346 (v 26)) (a (m (-207036360) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 101322226 (v 33)) (m (-569930) (v 36)))))))))))))))))))))
def F609 (z:Site74) : Prop := holds (coords z) R609
def R610 : R := (q (a (k 39802857518144) (a (m (-11425272) (v 4)) (a (m 221344754 (v 5)) (a (m (-114687378) (v 6)) (a (m 126664344 (v 7)) (a (m (-139619898) (v 11)) (a (m (-34406) (v 13)) (a (m (-2589438) (v 15)) (a (m (-27080307) (v 18)) (a (m (-40519796) (v 22)) (a (m 35820352 (v 23)) (a (m (-72503730) (v 25)) (a (m 37958917 (v 26)) (a (m (-182103351) (v 27)) (a (m (-43008) (v 28)) (a (m (-200000000) (v 31)) (a (m (-95368530) (v 32)) (m 200000000 (v 33))))))))))))))))))))
def F610 (z:Site74) : Prop := holds (coords z) R610
def R611 : R := (q (a (k 39852789418752) (a (m (-13356907) (v 4)) (a (m 240321225 (v 5)) (a (m (-9683128337) (v 6)) (a (m 139298222 (v 7)) (a (m (-1309219) (v 15)) (a (m (-37301965) (v 18)) (a (m (-26419073) (v 22)) (a (m 74603890 (v 23)) (a (m (-64694292) (v 25)) (a (m 34052709 (v 26)) (a (m (-247954781) (v 27)) (a (m (-143378272) (v 31)) (a (m (-109703944) (v 32)) (a (m 269915584 (v 33)) (m (-4598336) (v 36))))))))))))))))))
def F611 (z:Site74) : Prop := holds (coords z) R611
def R612 : R := (q (a (k 40194256100352) (a (m (-6524630) (v 4)) (a (m 244671392 (v 5)) (a (m (-19705305808) (v 6)) (a (m 134841396 (v 7)) (a (m (-171812734) (v 11)) (a (m (-3262266) (v 15)) (a (m (-33166563) (v 18)) (a (m (-43496870) (v 22)) (a (m 66331924 (v 23)) (a (m (-68508270) (v 25)) (a (m 34589286 (v 26)) (a (m (-235761404) (v 27)) (a (m (-300000900) (v 31)) (a (m (-174447874) (v 32)) (a (m 269680390 (v 33)) (m (-2718554) (v 36)))))))))))))))))))
def F612 (z:Site74) : Prop := holds (coords z) R612
def R613 : R := (q (a (k 40194952050688) (a (m (-6524630) (v 4)) (a (m 244671392 (v 5)) (a (m (-19705305808) (v 6)) (a (m 134841396 (v 7)) (a (m (-171812734) (v 11)) (a (m (-3262266) (v 15)) (a (m (-33166563) (v 18)) (a (m (-43496870) (v 22)) (a (m 66331924 (v 23)) (a (m (-68508270) (v 25)) (a (m 34589286 (v 26)) (a (m (-235761404) (v 27)) (a (m (-300000900) (v 31)) (a (m (-174447874) (v 32)) (a (m 269680390 (v 33)) (m (-2718554) (v 36)))))))))))))))))))
def F613 (z:Site74) : Prop := holds (coords z) R613
def R614 : R := (q (a (k 40196343951360) (a (m (-6524630) (v 4)) (a (m 244671392 (v 5)) (a (m (-19705305808) (v 6)) (a (m 134841396 (v 7)) (a (m (-171812734) (v 11)) (a (m (-3262266) (v 15)) (a (m (-33166563) (v 18)) (a (m (-43496870) (v 22)) (a (m 66331924 (v 23)) (a (m (-68508270) (v 25)) (a (m 34589286 (v 26)) (a (m (-235761404) (v 27)) (a (m (-300000900) (v 31)) (a (m (-174447874) (v 32)) (a (m 269680390 (v 33)) (m (-2718554) (v 36)))))))))))))))))))
def F614 (z:Site74) : Prop := holds (coords z) R614
def R615 : R := (q (a (k 40282296350976) (a (m (-1607886) (v 0)) (a (m (-2951756) (v 1)) (a (m (-2951756) (v 2)) (a (m (-6751646) (v 4)) (a (m 180382796 (v 5)) (a (m 386034112 (v 6)) (a (m 126795002 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2956054) (v 15)) (a (m (-14539117) (v 18)) (a (m (-24509560) (v 22)) (a (m 29077128 (v 23)) (a (m (-97716768) (v 25)) (a (m 38415897 (v 26)) (a (m (-194286921) (v 27)) (a (m (-144956524) (v 31)) (a (m (-133784516) (v 32)) (m 156059038 (v 33)))))))))))))))))))))
def F615 (z:Site74) : Prop := holds (coords z) R615
def R616 : R := (q (a (k 40877268699392) (a (m (-1661166) (v 0)) (a (m (-3009046) (v 1)) (a (m (-3009046) (v 2)) (a (m (-6274354) (v 4)) (a (m 188397734 (v 5)) (a (m 398548422 (v 6)) (a (m 129469556 (v 7)) (a (m (-200000000) (v 11)) (a (m (-3950494) (v 13)) (a (m (-230036) (v 15)) (a (m (-16635921) (v 18)) (a (m (-25656336) (v 22)) (a (m 33266374 (v 23)) (a (m (-96197714) (v 25)) (a (m 38983297 (v 26)) (a (m (-201713759) (v 27)) (a (m (-145096422) (v 31)) (a (m (-136831014) (v 32)) (m 159334546 (v 33))))))))))))))))))))))
def F616 (z:Site74) : Prop := holds (coords z) R616
def R617 : R := (q (a (k 40953184561920) (a (m (-10990) (v 0)) (a (m (-3003238) (v 1)) (a (m (-3003238) (v 2)) (a (m (-6045026) (v 4)) (a (m 186960896 (v 5)) (a (m 396535540 (v 6)) (a (m 129160838 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2532760) (v 13)) (a (m (-2103304) (v 15)) (a (m (-16615683) (v 18)) (a (m (-24568692) (v 22)) (a (m 33167926 (v 23)) (a (m (-95929472) (v 25)) (a (m 39055700 (v 26)) (a (m (-201321024) (v 27)) (a (m (-145333118) (v 31)) (a (m (-136442914) (v 32)) (m 158959234 (v 33))))))))))))))))))))))
def F617 (z:Site74) : Prop := holds (coords z) R617
def R618 : R := (q (a (k 41551557530624) (a (m (-4588374) (v 1)) (a (m (-200000000) (v 4)) (a (m 168558848 (v 5)) (a (m 337782224 (v 6)) (a (m 129935248 (v 7)) (a (m (-200000000) (v 11)) (a (m (-1851934) (v 15)) (a (m (-19311800) (v 18)) (a (m 38522384 (v 23)) (a (m (-91311648) (v 25)) (a (m 33345085 (v 26)) (a (m (-201701501) (v 27)) (a (m (-200000000) (v 31)) (a (m (-190065302) (v 32)) (a (m 166155806 (v 33)) (m (-8927430) (v 36)))))))))))))))))))
def F618 (z:Site74) : Prop := holds (coords z) R618
def R619 : R := (q (a (k 42376228440960) (a (m (-2453694) (v 1)) (a (m (-6326708) (v 4)) (a (m 199676090 (v 5)) (a (m (-59863258) (v 6)) (a (m 134953208 (v 7)) (a (m (-200000000) (v 11)) (a (m (-709778) (v 13)) (a (m (-3155522) (v 15)) (a (m (-17765320) (v 18)) (a (m (-29192242) (v 22)) (a (m 35529518 (v 23)) (a (m (-99422568) (v 25)) (a (m 40412831 (v 26)) (a (m (-210894435) (v 27)) (a (m (-175807224) (v 31)) (a (m (-172126682) (v 32)) (m 165225666 (v 33))))))))))))))))))))
def F619 (z:Site74) : Prop := holds (coords z) R619
def R620 : R := (q (a (k 42617527757056) (a (m (-43216138) (v 4)) (a (m 229546294 (v 5)) (a (m 351970982 (v 6)) (a (m 142966836 (v 7)) (a (m (-3501468) (v 15)) (a (m (-35783859) (v 18)) (a (m (-15011740) (v 22)) (a (m (-13325510) (v 23)) (a (m (-71399118) (v 25)) (a (m 29981253 (v 26)) (a (m (-74729351) (v 27)) (a (m 3098852 (v 30)) (a (m (-200000000) (v 31)) (a (m (-182387118) (v 32)) (a (m 172513128 (v 33)) (m (-3098852) (v 34)))))))))))))))))))
def F620 (z:Site74) : Prop := holds (coords z) R620
def R621 : R := (q (a (k 42764114360000) (a (m (-1540198) (v 0)) (a (m (-3126310) (v 1)) (a (m (-3126310) (v 2)) (a (m (-7963802) (v 4)) (a (m 202046786 (v 5)) (a (m 399999998 (v 6)) (a (m 134018158 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2524842) (v 13)) (a (m (-1114428) (v 15)) (a (m (-20125319) (v 18)) (a (m (-27777990) (v 22)) (a (m 40242950 (v 23)) (a (m (-93767520) (v 25)) (a (m 40782866 (v 26)) (a (m (-215036286) (v 27)) (a (m (-158187438) (v 31)) (a (m (-141118230) (v 32)) (m 164968102 (v 33))))))))))))))))))))))
def F621 (z:Site74) : Prop := holds (coords z) R621
def R622 : R := (q (a (k 42970000654336) (a (m (-4188402) (v 1)) (a (m (-28850904) (v 4)) (a (m 273526290 (v 5)) (a (m 282102930 (v 6)) (a (m 138564322 (v 7)) (a (m 200000000 (v 11)) (a (m (-25758401) (v 18)) (a (m (-83445166) (v 22)) (a (m 50030408 (v 23)) (a (m (-87047520) (v 25)) (a (m 40979386 (v 26)) (a (m (-228087722) (v 27)) (a (m 3066230 (v 30)) (a (m (-200000000) (v 31)) (a (m (-1486394) (v 32)) (a (m 200000000 (v 33)) (m (-3066230) (v 34))))))))))))))))))))
def F622 (z:Site74) : Prop := holds (coords z) R622
def R623 : R := (q (a (k 43313861641728) (a (m (-17195780) (v 4)) (a (m 239722066 (v 5)) (a (m (-82289586) (v 6)) (a (m 139358120 (v 7)) (a (m (-1596292) (v 13)) (a (m (-478366) (v 15)) (a (m (-37788357) (v 18)) (a (m (-24787232) (v 22)) (a (m (-14194586) (v 23)) (a (m (-63781406) (v 25)) (a (m 34869990 (v 26)) (a (m (-70262224) (v 27)) (a (m (-363948) (v 28)) (a (m (-200000000) (v 31)) (a (m (-179080186) (v 32)) (a (m 200000000 (v 33)) (m (-2470460) (v 36))))))))))))))))))))
def F623 (z:Site74) : Prop := holds (coords z) R623
def R624 : R := (q (a (k 43313861641728) (a (m (-17195780) (v 4)) (a (m 239722066 (v 5)) (a (m (-82289586) (v 6)) (a (m 139358120 (v 7)) (a (m (-1596292) (v 13)) (a (m (-478366) (v 15)) (a (m (-37788357) (v 18)) (a (m (-24787232) (v 22)) (a (m (-14194586) (v 23)) (a (m (-63781406) (v 25)) (a (m 34869990 (v 26)) (a (m (-70262224) (v 27)) (a (m 363948 (v 30)) (a (m (-200000000) (v 31)) (a (m (-179080186) (v 32)) (a (m 200000000 (v 33)) (a (m (-363948) (v 34)) (m (-2470460) (v 36)))))))))))))))))))))
def F624 (z:Site74) : Prop := holds (coords z) R624
def R625 : R := (q (a (k 43537711236608) (a (m (-41811146) (v 4)) (a (m 228944520 (v 5)) (a (m (-19658712184) (v 6)) (a (m 142558084 (v 7)) (a (m (-255316128) (v 11)) (a (m (-3344884) (v 15)) (a (m (-35639446) (v 18)) (a (m (-15107544) (v 22)) (a (m 71277690 (v 23)) (a (m (-71279192) (v 25)) (a (m 31485855 (v 26)) (a (m (-245320427) (v 27)) (a (m 28294050 (v 30)) (a (m (-86386934) (v 31)) (a (m (-188794666) (v 32)) (a (m 285113764 (v 33)) (m (-28294050) (v 34))))))))))))))))))))
def F625 (z:Site74) : Prop := holds (coords z) R625
def R626 : R := (q (a (k 43903167200992) (a (m (-3705336) (v 1)) (a (m (-24083358) (v 4)) (a (m 209939092 (v 5)) (a (m 300042568 (v 6)) (a (m 139625846 (v 7)) (a (m 73163306 (v 11)) (a (m (-2272640) (v 13)) (a (m (-852790) (v 15)) (a (m (-28784806) (v 18)) (a (m (-12743634) (v 22)) (a (m (-72923548) (v 23)) (a (m (-82056234) (v 25)) (a (m 34240819 (v 26)) (a (m 29550043 (v 27)) (a (m 1470724 (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 149564938 (v 33)) (a (m (-1470724) (v 34)) (m (-1680108) (v 36)))))))))))))))))))))))
def F626 (z:Site74) : Prop := holds (coords z) R626
def R627 : R := (q (a (k 44631402362432) (a (m (-3242252) (v 1)) (a (m (-3242252) (v 2)) (a (m (-15193428) (v 4)) (a (m 212605630 (v 5)) (a (m 407115638 (v 6)) (a (m 138725344 (v 7)) (a (m (-200000000) (v 11)) (a (m (-3799456) (v 15)) (a (m (-17008763) (v 18)) (a (m (-39862760) (v 22)) (a (m 34004944 (v 23)) (a (m (-104707818) (v 25)) (a (m 42563764 (v 26)) (a (m (-215281470) (v 27)) (a (m (-160963388) (v 31)) (a (m (-145798692) (v 32)) (a (m 200000000 (v 33)) (m (-1168660) (v 36)))))))))))))))))))))
def F627 (z:Site74) : Prop := holds (coords z) R627
def R628 : R := (q (a (k 45609619574784) (a (m (-39827028) (v 4)) (a (m 258593148 (v 5)) (a (m 735577676 (v 6)) (a (m 155296830 (v 7)) (a (m (-3493232) (v 15)) (a (m (-40637815) (v 18)) (a (m (-22020688) (v 22)) (a (m 81023622 (v 23)) (a (m (-74021200) (v 25)) (a (m 32427140 (v 26)) (a (m (-268495584) (v 27)) (a (m 93497886 (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (a (m (-93497886) (v 34)) (m (-270658) (v 36))))))))))))))))))))
def F628 (z:Site74) : Prop := holds (coords z) R628
def R629 : R := (q (a (k 45611751943360) (a (m (-5398380) (v 4)) (a (m 286316438 (v 5)) (a (m (-265677886) (v 6)) (a (m 155160138 (v 7)) (a (m (-100) (v 11)) (a (m (-4285250) (v 15)) (a (m (-40168130) (v 18)) (a (m (-50820040) (v 22)) (a (m (-37972160) (v 23)) (a (m (-74823878) (v 25)) (a (m 43498681 (v 26)) (a (m (-42378239) (v 27)) (a (m (-200000720) (v 31)) (a (m (-700) (v 32)) (a (m 187587076 (v 33)) (m (-330186) (v 36)))))))))))))))))))
def F629 (z:Site74) : Prop := holds (coords z) R629
def R630 : R := (q (a (k 45667469657408) (a (m (-2624406) (v 1)) (a (m (-13704390) (v 4)) (a (m 230276320 (v 5)) (a (m 290967352 (v 6)) (a (m 144248734 (v 7)) (a (m (-3157754) (v 15)) (a (m (-20540448) (v 18)) (a (m (-44946690) (v 22)) (a (m (-33351224) (v 23)) (a (m (-103167838) (v 25)) (a (m 43551839 (v 26)) (a (m (-80017229) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (m 174568870 (v 33))))))))))))))))))
def F630 (z:Site74) : Prop := holds (coords z) R630
def R631 : R := (q (a (k 45732090317312) (a (m (-40355984) (v 4)) (a (m 258599896 (v 5)) (a (m (-237961344) (v 6)) (a (m 155160138 (v 7)) (a (m (-101835748) (v 11)) (a (m (-3232480) (v 15)) (a (m (-42022439) (v 18)) (a (m (-19394880) (v 22)) (a (m 84043678 (v 23)) (a (m (-71115260) (v 25)) (a (m 33915932 (v 26)) (a (m (-273118548) (v 27)) (a (m (-200000720) (v 31)) (a (m (-700) (v 32)) (m 187587076 (v 33))))))))))))))))))
def F631 (z:Site74) : Prop := holds (coords z) R631
def R632 : R := (q (a (k 45921925019200) (a (m (-5342022) (v 1)) (a (m (-41911668) (v 4)) (a (m 175635106 (v 5)) (a (m 370114986 (v 6)) (a (m 141237766 (v 7)) (a (m (-183345520) (v 11)) (a (m (-3580744) (v 15)) (a (m (-19578967) (v 18)) (a (m 4760594 (v 22)) (a (m 39006418 (v 23)) (a (m (-102079832) (v 25)) (a (m 32824838 (v 26)) (a (m (-212917506) (v 27)) (a (m (-200000000) (v 31)) (a (m (-196198710) (v 32)) (a (m 90198696 (v 33)) (m (-3801290) (v 36))))))))))))))))))))
def F632 (z:Site74) : Prop := holds (coords z) R632
def R633 : R := (q (a (k 46099180901248) (a (m (-3499498) (v 1)) (a (m (-12384844) (v 4)) (a (m 219979262 (v 5)) (a (m 350910154 (v 6)) (a (m 145255524 (v 7)) (a (m (-200000000) (v 11)) (a (m (-5795130) (v 15)) (a (m (-18429767) (v 18)) (a (m (-37864204) (v 22)) (a (m 21096444 (v 23)) (a (m (-108395990) (v 25)) (a (m 43935882 (v 26)) (a (m (-194524760) (v 27)) (a (m (-177908424) (v 31)) (a (m (-147928966) (v 32)) (a (m 179179012 (v 33)) (m (-2039158) (v 36))))))))))))))))))))
def F633 (z:Site74) : Prop := holds (coords z) R633
def R634 : R := (q (a (k 46519768891392) (a (m (-1219100) (v 1)) (a (m (-200000000) (v 4)) (a (m 232992628 (v 5)) (a (m 365317880 (v 6)) (a (m 152015828 (v 7)) (a (m (-200000000) (v 11)) (a (m (-3059630) (v 13)) (a (m (-807022) (v 15)) (a (m (-34206194) (v 18)) (a (m (-12564412) (v 22)) (a (m 68400510 (v 23)) (a (m (-83603440) (v 25)) (a (m 35149023 (v 26)) (a (m (-255553483) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m (-13701474) (v 33)) (m (-1353504) (v 36)))))))))))))))))))))
def F634 (z:Site74) : Prop := holds (coords z) R634
def R635 : R := (q (a (k 46808353211616) (a (m (-5218228) (v 4)) (a (m 273622144 (v 5)) (a (m (-59141584) (v 6)) (a (m 153620140 (v 7)) (a (m 158305050 (v 11)) (a (m (-135580) (v 13)) (a (m (-1883846) (v 15)) (a (m (-43166409) (v 18)) (a (m (-33669186) (v 22)) (a (m (-84151694) (v 23)) (a (m (-67287322) (v 25)) (a (m 43291772 (v 26)) (a (m 57724294 (v 27)) (a (m 4006 (v 28)) (a (m (-21255456) (v 29)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-2603748) (v 36))))))))))))))))))))))
def F635 (z:Site74) : Prop := holds (coords z) R635
def R636 : R := (q (a (k 46822280795904) (a (m (-2852314) (v 1)) (a (m (-12032842) (v 4)) (a (m 244077060 (v 5)) (a (m 289625164 (v 6)) (a (m 146996270 (v 7)) (a (m 28 (v 11)) (a (m (-4738984) (v 15)) (a (m (-26636806) (v 18)) (a (m (-42528050) (v 22)) (a (m (-43277212) (v 23)) (a (m (-95001786) (v 25)) (a (m 35199437 (v 26)) (a (m (-43646799) (v 27)) (a (m (-1279128) (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 173205232 (v 33)) (m 1279128 (v 34)))))))))))))))))))))
def F636 (z:Site74) : Prop := holds (coords z) R636
def R637 : R := (q (a (k 47182263284480) (a (m (-4556346) (v 1)) (a (m (-9928556) (v 4)) (a (m 205801666 (v 5)) (a (m 349775306 (v 6)) (a (m 147883120 (v 7)) (a (m (-200000000) (v 11)) (a (m (-6436318) (v 15)) (a (m (-13954377) (v 18)) (a (m (-30009792) (v 22)) (a (m 27803534 (v 23)) (a (m (-119974366) (v 25)) (a (m 35188116 (v 26)) (a (m (-210769550) (v 27)) (a (m (-200000000) (v 31)) (a (m (-182522540) (v 32)) (a (m 186436184 (v 33)) (m (-2343702) (v 36))))))))))))))))))))
def F637 (z:Site74) : Prop := holds (coords z) R637
def R638 : R := (q (a (k 47205129912320) (a (m (-2744010) (v 1)) (a (m (-29462474) (v 4)) (a (m 304794258 (v 5)) (a (m (-101112058) (v 6)) (a (m 150920550 (v 7)) (a (m (-141178784) (v 11)) (a (m (-31855513) (v 18)) (a (m (-90162682) (v 22)) (a (m 57048460 (v 23)) (a (m (-87209524) (v 25)) (a (m 45018320 (v 26)) (a (m (-246324764) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F638 (z:Site74) : Prop := holds (coords z) R638
def R639 : R := (q (a (k 48147498344992) (a (m (-3341558) (v 1)) (a (m (-9268588) (v 4)) (a (m 242657316 (v 5)) (a (m 312458276 (v 6)) (a (m 150948278 (v 7)) (a (m 52339256 (v 11)) (a (m (-4354040) (v 13)) (a (m (-18660) (v 15)) (a (m (-24717120) (v 18)) (a (m (-40110554) (v 22)) (a (m (-99883480) (v 23)) (a (m (-103678282) (v 25)) (a (m 45811117 (v 26)) (a (m 50277561 (v 27)) (a (m (-2164244) (v 30)) (a (m (-200000000) (v 31)) (a (m (-197461554) (v 32)) (a (m 185386278 (v 33)) (a (m 2164244 (v 34)) (m (-37670) (v 36)))))))))))))))))))))))
def F639 (z:Site74) : Prop := holds (coords z) R639
def R640 : R := (q (a (k 48154836915776) (a (m (-2413900) (v 4)) (a (m 292766880 (v 5)) (a (m (-31609848) (v 6)) (a (m 165289258 (v 7)) (a (m (-2555454) (v 15)) (a (m (-39222822) (v 18)) (a (m (-49031978) (v 22)) (a (m (-38344526) (v 23)) (a (m (-86843614) (v 25)) (a (m 45923875 (v 26)) (a (m (-56078437) (v 27)) (a (m (-200000000) (v 31)) (a (m (-72642) (v 32)) (m 200000000 (v 33)))))))))))))))))
def F640 (z:Site74) : Prop := holds (coords z) R640
def R641 : R := (q (a (k 48702233193856) (a (m (-3698770) (v 1)) (a (m (-16871782) (v 4)) (a (m 232623500 (v 5)) (a (m 370834576 (v 6)) (a (m 153526398 (v 7)) (a (m (-200000000) (v 11)) (a (m (-3580484) (v 15)) (a (m (-16082723) (v 18)) (a (m (-46931656) (v 22)) (a (m 32064280 (v 23)) (a (m (-121360952) (v 25)) (a (m 46446052 (v 26)) (a (m (-231935564) (v 27)) (a (m (-187975824) (v 31)) (a (m (-156351572) (v 32)) (a (m 189381488 (v 33)) (m (-4360200) (v 36))))))))))))))))))))
def F641 (z:Site74) : Prop := holds (coords z) R641
def R642 : R := (q (a (k 48857166092416) (a (m (-1543876) (v 0)) (a (m (-3770462) (v 1)) (a (m (-3770462) (v 2)) (a (m (-2488932) (v 4)) (a (m 236866884 (v 5)) (a (m 501478768 (v 6)) (a (m 162537978 (v 7)) (a (m (-2391862) (v 13)) (a (m (-1896220) (v 15)) (a (m (-22684834) (v 18)) (a (m (-28959238) (v 22)) (a (m 45362002 (v 23)) (a (m (-117168310) (v 25)) (a (m 46593621 (v 26)) (a (m (-254485935) (v 27)) (a (m (-181100648) (v 31)) (a (m (-172104044) (v 32)) (m 200000000 (v 33)))))))))))))))))))))
def F642 (z:Site74) : Prop := holds (coords z) R642
def R643 : R := (q (a (k 49198298774176) (a (m (-502858) (v 1)) (a (m (-9342690) (v 4)) (a (m 318009494 (v 5)) (a (m 380549402 (v 6)) (a (m 174870532 (v 7)) (a (m 248592 (v 11)) (a (m (-39840806) (v 18)) (a (m (-63457350) (v 22)) (a (m 79137142 (v 23)) (a (m (-95188920) (v 25)) (a (m 46862193 (v 26)) (a (m (-300325397) (v 27)) (a (m (-200000000) (v 31)) (a (m (-158727538) (v 32)) (a (m 200000000 (v 33)) (m (-10050722) (v 36)))))))))))))))))))
def F643 (z:Site74) : Prop := holds (coords z) R643
def R644 : R := (q (a (k 49414349361152) (a (m (-1949896) (v 0)) (a (m (-3640958) (v 1)) (a (m (-3640958) (v 2)) (a (m (-7198130) (v 4)) (a (m 222419612 (v 5)) (a (m 476060408 (v 6)) (a (m 156393378 (v 7)) (a (m (-200000000) (v 11)) (a (m (-3706500) (v 15)) (a (m (-18321558) (v 18)) (a (m (-29383118) (v 22)) (a (m 36635212 (v 23)) (a (m (-119750262) (v 25)) (a (m 47124833 (v 26)) (a (m (-240145519) (v 27)) (a (m (-178805084) (v 31)) (a (m (-165007254) (v 32)) (m 192489230 (v 33)))))))))))))))))))))
def F644 (z:Site74) : Prop := holds (coords z) R644
def R645 : R := (q (a (k 49469676598336) (a (m (-901192) (v 0)) (a (m (-3407746) (v 1)) (a (m (-3407746) (v 2)) (a (m (-9417770) (v 4)) (a (m 259854806 (v 5)) (a (m 458321974 (v 6)) (a (m 164020044 (v 7)) (a (m 14410462 (v 11)) (a (m (-4100144) (v 15)) (a (m (-24683563) (v 18)) (a (m (-46406888) (v 22)) (a (m 49105760 (v 23)) (a (m (-114713666) (v 25)) (a (m 47177950 (v 26)) (a (m (-260103136) (v 27)) (a (m (-60748) (v 30)) (a (m (-200000000) (v 31)) (a (m (-192380022) (v 32)) (a (m 200000000 (v 33)) (a (m 60748 (v 34)) (m (-2854118) (v 36))))))))))))))))))))))))
def F645 (z:Site74) : Prop := holds (coords z) R645
def R646 : R := (q (a (k 49488663148416) (a (m (-2870464) (v 1)) (a (m (-15023810) (v 4)) (a (m 254074812 (v 5)) (a (m (-22572860) (v 6)) (a (m 157875488 (v 7)) (a (m (-174611228) (v 11)) (a (m (-5188240) (v 15)) (a (m (-24091670) (v 18)) (a (m (-48015984) (v 22)) (a (m 9070926 (v 23)) (a (m (-109692148) (v 25)) (a (m 47196009 (v 26)) (a (m (-175030009) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 193289830 (v 33)) (m (-3962810) (v 36))))))))))))))))))))
def F646 (z:Site74) : Prop := holds (coords z) R646
def R647 : R := (q (a (k 49534907808768) (a (m (-32239914) (v 4)) (a (m 282795434 (v 5)) (a (m 447881666 (v 6)) (a (m 165705130 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2891030) (v 15)) (a (m (-44093359) (v 18)) (a (m (-28903586) (v 22)) (a (m 39520060 (v 23)) (a (m (-77518412) (v 25)) (a (m 37939188 (v 26)) (a (m (-194497720) (v 27)) (a (m 17173352 (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (a (m (-17173352) (v 34)) (m (-2565742) (v 36)))))))))))))))))))))
def F647 (z:Site74) : Prop := holds (coords z) R647
def R648 : R := (q (a (k 49588116932480) (a (m (-1899110) (v 0)) (a (m (-3923668) (v 1)) (a (m (-3923668) (v 2)) (a (m (-3966666) (v 4)) (a (m 231147064 (v 5)) (a (m 508986152 (v 6)) (a (m 161894666 (v 7)) (a (m (-5031790) (v 13)) (a (m (-348936) (v 15)) (a (m (-20254855) (v 18)) (a (m (-28742688) (v 22)) (a (m 40492168 (v 23)) (a (m (-121384956) (v 25)) (a (m 47290531 (v 26)) (a (m (-249659823) (v 27)) (a (m (-193041734) (v 31)) (a (m (-159981208) (v 32)) (m 200000000 (v 33)))))))))))))))))))))
def F648 (z:Site74) : Prop := holds (coords z) R648
def R649 : R := (q (a (k 49726633418592) (a (m (-3096402) (v 1)) (a (m (-13238656) (v 4)) (a (m 260393970 (v 5)) (a (m 325150446 (v 6)) (a (m 157290500 (v 7)) (a (m 20 (v 11)) (a (m (-5260502) (v 15)) (a (m (-27517431) (v 18)) (a (m (-47160528) (v 22)) (a (m (-46911058) (v 23)) (a (m (-103163718) (v 25)) (a (m 39613844 (v 26)) (a (m (-48955446) (v 27)) (a (m (-908080) (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 194235138 (v 33)) (m 908080 (v 34)))))))))))))))))))))
def F649 (z:Site74) : Prop := holds (coords z) R649
def R650 : R := (q (a (k 49766173027328) (a (m (-6658064) (v 1)) (a (m (-200000000) (v 4)) (a (m 173267114 (v 5)) (a (m 416350982 (v 6)) (a (m 152453294 (v 7)) (a (m 200000000 (v 11)) (a (m (-4826790) (v 15)) (a (m 2466063 (v 18)) (a (m (-25745946) (v 22)) (a (m (-5005644) (v 23)) (a (m (-157385420) (v 25)) (a (m (-52541086) (v 26)) (a (m (-94833046) (v 27)) (a (m (-196781200) (v 31)) (a (m (-18797922) (v 32)) (a (m 200000000 (v 33)) (m (-3863052) (v 36))))))))))))))))))))
def F650 (z:Site74) : Prop := holds (coords z) R650
def R651 : R := (q (a (k 49857704505472) (a (m (-1951978) (v 0)) (a (m (-3774576) (v 1)) (a (m (-3774576) (v 2)) (a (m (-4153402) (v 4)) (a (m 231621384 (v 5)) (a (m 491272356 (v 6)) (a (m 162548638 (v 7)) (a (m (-3220422) (v 13)) (a (m (-1596198) (v 15)) (a (m (-20074279) (v 18)) (a (m (-28924188) (v 22)) (a (m 40143070 (v 23)) (a (m (-122400080) (v 25)) (a (m 47547635 (v 26)) (a (m (-250233855) (v 27)) (a (m (-194170020) (v 31)) (a (m (-171943564) (v 32)) (m 200000000 (v 33)))))))))))))))))))))
def F651 (z:Site74) : Prop := holds (coords z) R651
def R652 : R := (q (a (k 50104799657472) (a (m (-2938016) (v 1)) (a (m (-4806460) (v 4)) (a (m 234230208 (v 5)) (a (m 9237496 (v 6)) (a (m 160866926 (v 7)) (a (m (-198119452) (v 11)) (a (m (-1581424) (v 13)) (a (m (-3297522) (v 15)) (a (m (-20887467) (v 18)) (a (m (-31588348) (v 22)) (a (m 41772142 (v 23)) (a (m (-119091992) (v 25)) (a (m 47782222 (v 26)) (a (m (-250418498) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (m 198122244 (v 33))))))))))))))))))))
def F652 (z:Site74) : Prop := holds (coords z) R652
def R653 : R := (q (a (k 50392257263616) (a (m (-2477334) (v 1)) (a (m (-57003162) (v 4)) (a (m 223583080 (v 5)) (a (m 30387752 (v 6)) (a (m 163492708 (v 7)) (a (m 200000000 (v 11)) (a (m (-4662376) (v 15)) (a (m (-30045186) (v 18)) (a (m 60033960 (v 23)) (a (m (-103402336) (v 25)) (a (m (-51947695) (v 26)) (a (m (-171522561) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-1405754) (v 36)))))))))))))))))))
def F653 (z:Site74) : Prop := holds (coords z) R653
def R654 : R := (q (a (k 50577483446272) (a (m (-1452) (v 0)) (a (m (-3802778) (v 1)) (a (m (-3802778) (v 2)) (a (m (-3020558) (v 4)) (a (m 230034102 (v 5)) (a (m 479467342 (v 6)) (a (m 162436678 (v 7)) (a (m (-5124040) (v 13)) (a (m (-1515514) (v 15)) (a (m (-21492168) (v 18)) (a (m (-24613088) (v 22)) (a (m 42980174 (v 23)) (a (m (-119452342) (v 25)) (a (m 40007239 (v 26)) (a (m (-245419929) (v 27)) (a (m (-192474942) (v 31)) (a (m (-170427546) (v 32)) (a (m 200000000 (v 33)) (m (-26534) (v 36))))))))))))))))))))))
def F654 (z:Site74) : Prop := holds (coords z) R654
def R655 : R := (q (a (k 50645426294784) (a (m (-3912960) (v 1)) (a (m (-96114646) (v 4)) (a (m 223056404 (v 5)) (a (m 413573676 (v 6)) (a (m 162092192 (v 7)) (a (m (-6798166) (v 13)) (a (m (-16885776) (v 18)) (a (m (-27192660) (v 22)) (a (m 33739422 (v 23)) (a (m (-128320640) (v 25)) (a (m (-51714389) (v 26)) (a (m (-144085095) (v 27)) (a (m (-200000000) (v 31)) (a (m (-164705288) (v 32)) (a (m 200000000 (v 33)) (m (-255528) (v 36)))))))))))))))))))
def F655 (z:Site74) : Prop := holds (coords z) R655
def R656 : R := (q (a (k 50689560314880) (a (m (-4476548) (v 1)) (a (m (-92583502) (v 4)) (a (m 229924000 (v 5)) (a (m 396185088 (v 6)) (a (m 159882918 (v 7)) (a (m 780 (v 11)) (a (m (-6041606) (v 15)) (a (m (-17036912) (v 18)) (a (m (-35967258) (v 22)) (a (m 34006432 (v 23)) (a (m (-125809094) (v 25)) (a (m (-51659899) (v 26)) (a (m (-142162059) (v 27)) (a (m (-185646320) (v 31)) (a (m (-134519452) (v 32)) (a (m 200000000 (v 33)) (m (-4857062) (v 36))))))))))))))))))))
def F656 (z:Site74) : Prop := holds (coords z) R656
def R657 : R := (q (a (k 50785490609152) (a (m (-4005526) (v 1)) (a (m (-28560222) (v 4)) (a (m 222638484 (v 5)) (a (m 412380800 (v 6)) (a (m 161723718 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2694430) (v 13)) (a (m (-340512) (v 15)) (a (m (-28405858) (v 18)) (a (m (-4103050) (v 22)) (a (m 56732704 (v 23)) (a (m (-104912002) (v 25)) (a (m 40250767 (v 26)) (a (m (-258628177) (v 27)) (a (m (-182413754) (v 31)) (a (m (-159740770) (v 32)) (a (m 200000000 (v 33)) (m (-7237002) (v 36)))))))))))))))))))))
def F657 (z:Site74) : Prop := holds (coords z) R657
def R658 : R := (q (a (k 50791201726464) (a (m (-4421806) (v 1)) (a (m (-12012696) (v 4)) (a (m 231785428 (v 5)) (a (m 395491108 (v 6)) (a (m 160099620 (v 7)) (a (m 686 (v 11)) (a (m (-6152122) (v 15)) (a (m (-17419649) (v 18)) (a (m (-36846510) (v 22)) (a (m (-48455490) (v 23)) (a (m (-125260322) (v 25)) (a (m 33389952 (v 26)) (a (m (-61739294) (v 27)) (a (m (-187348832) (v 31)) (a (m (-137457218) (v 32)) (a (m 200000000 (v 33)) (m (-4440154) (v 36))))))))))))))))))))
def F658 (z:Site74) : Prop := holds (coords z) R658
def R659 : R := (q (a (k 50819245277184) (a (m (-25410558) (v 4)) (a (m 365300436 (v 5)) (a (m (-94294816) (v 6)) (a (m 166959450 (v 7)) (a (m (-187642608) (v 11)) (a (m (-49894753) (v 18)) (a (m (-96967570) (v 22)) (a (m 16651804 (v 23)) (a (m (-68753854) (v 25)) (a (m 48465009 (v 26)) (a (m (-150522471) (v 27)) (a (m (-1583910) (v 30)) (a (m (-200000000) (v 31)) (a (m (-66306410) (v 32)) (a (m 200000000 (v 33)) (m 1583910 (v 34)))))))))))))))))))
def F659 (z:Site74) : Prop := holds (coords z) R659
def R660 : R := (q (a (k 50819245277184) (a (m (-25410558) (v 4)) (a (m 365300436 (v 5)) (a (m (-91126996) (v 6)) (a (m 168543360 (v 7)) (a (m (-187642608) (v 11)) (a (m (-49894753) (v 18)) (a (m (-96967570) (v 22)) (a (m 16651804 (v 23)) (a (m (-68753854) (v 25)) (a (m 48465009 (v 26)) (a (m (-150522471) (v 27)) (a (m 1583910 (v 28)) (a (m (-200000000) (v 31)) (a (m (-66306410) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F660 (z:Site74) : Prop := holds (coords z) R660
def R661 : R := (q (a (k 50827380011008) (a (m (-3998544) (v 1)) (a (m (-58211270) (v 4)) (a (m 216900120 (v 5)) (a (m 418136000 (v 6)) (a (m 161744300 (v 7)) (a (m (-2842250) (v 13)) (a (m (-2913102) (v 15)) (a (m (-14536047) (v 18)) (a (m (-26083726) (v 22)) (a (m 29071976 (v 23)) (a (m (-132672206) (v 25)) (a (m (-51533966) (v 26)) (a (m (-139282192) (v 27)) (a (m (-177869714) (v 31)) (a (m (-160099648) (v 32)) (a (m 200000000 (v 33)) (m (-34) (v 36))))))))))))))))))))
def F661 (z:Site74) : Prop := holds (coords z) R661
def R662 : R := (q (a (k 50905048879104) (a (m (-5515610) (v 1)) (a (m (-77082536) (v 4)) (a (m 159052898 (v 5)) (a (m 460131174 (v 6)) (a (m 158874708 (v 7)) (a (m 71515610 (v 11)) (a (m (-6399334) (v 15)) (a (m (-12511696) (v 18)) (a (m 24845202 (v 22)) (a (m 24845202 (v 23)) (a (m (-133851316) (v 25)) (a (m (-51460041) (v 26)) (a (m (-132081679) (v 27)) (a (m (-200000000) (v 31)) (a (m (-107461316) (v 32)) (a (m 200000000 (v 33)) (m (-109304) (v 36))))))))))))))))))))
def F662 (z:Site74) : Prop := holds (coords z) R662
def R663 : R := (q (a (k 50917750979840) (a (m (-24128) (v 0)) (a (m (-3818300) (v 1)) (a (m (-3818300) (v 2)) (a (m (-4369550) (v 4)) (a (m 236786852 (v 5)) (a (m 466627456 (v 6)) (a (m 162391030 (v 7)) (a (m (-199978558) (v 11)) (a (m (-5336776) (v 13)) (a (m (-418384) (v 15)) (a (m (-24014053) (v 18)) (a (m (-26367716) (v 22)) (a (m 48006662 (v 23)) (a (m (-114362924) (v 25)) (a (m 39293163 (v 26)) (a (m (-249669411) (v 27)) (a (m (-199199320) (v 31)) (a (m (-169629540) (v 32)) (a (m 200000000 (v 33)) (m (-2425102) (v 36)))))))))))))))))))))))
def F663 (z:Site74) : Prop := holds (coords z) R663
def R664 : R := (q (a (k 50921918731776) (a (m (-2970114) (v 1)) (a (m (-47917792) (v 4)) (a (m 219091460 (v 5)) (a (m 34333452 (v 6)) (a (m 163356228 (v 7)) (a (m (-4175866) (v 13)) (a (m (-1125434) (v 15)) (a (m (-28172611) (v 18)) (a (m 609990 (v 22)) (a (m (-16585166) (v 23)) (a (m (-107011006) (v 25)) (a (m 35749470 (v 26)) (a (m (-109590144) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-303618) (v 36))))))))))))))))))))
def F664 (z:Site74) : Prop := holds (coords z) R664
def R665 : R := (q (a (k 50965497739008) (a (m (-2291464) (v 0)) (a (m (-3837264) (v 1)) (a (m (-3837264) (v 2)) (a (m (-5980814) (v 4)) (a (m 228908326 (v 5)) (a (m 461093978 (v 6)) (a (m 162327030 (v 7)) (a (m (-199981040) (v 11)) (a (m (-4044326) (v 13)) (a (m (-964266) (v 15)) (a (m (-19416398) (v 18)) (a (m (-27748500) (v 22)) (a (m 38813836 (v 23)) (a (m (-123494234) (v 25)) (a (m 48603649 (v 26)) (a (m (-249725555) (v 27)) (a (m (-191244834) (v 31)) (a (m (-168631316) (v 32)) (m 200000000 (v 33))))))))))))))))))))))
def F665 (z:Site74) : Prop := holds (coords z) R665
def R666 : R := (q (a (k 51049134322176) (a (m (-4531338) (v 1)) (a (m (-49694280) (v 4)) (a (m 193058212 (v 5)) (a (m 436102736 (v 6)) (a (m 160747494 (v 7)) (a (m (-4367474) (v 13)) (a (m (-1075950) (v 15)) (a (m (-20773763) (v 18)) (a (m 9236808 (v 22)) (a (m (-20179308) (v 23)) (a (m (-119199968) (v 25)) (a (m 35188516 (v 26)) (a (m (-114029868) (v 27)) (a (m (-200000000) (v 31)) (a (m (-137849838) (v 32)) (a (m 200000000 (v 33)) (m (-1622240) (v 36))))))))))))))))))))
def F666 (z:Site74) : Prop := holds (coords z) R666
def R667 : R := (q (a (k 51082842278208) (a (m (-4025200) (v 1)) (a (m (-4025200) (v 2)) (a (m (-28824870) (v 4)) (a (m 211661206 (v 5)) (a (m 311209654 (v 6)) (a (m 161769822 (v 7)) (a (m (-817014) (v 13)) (a (m (-1023014) (v 15)) (a (m (-24675270) (v 18)) (a (m (-540844) (v 22)) (a (m (-40888632) (v 23)) (a (m (-112419282) (v 25)) (a (m 30405115 (v 26)) (a (m (-61047133) (v 27)) (a (m (-200000000) (v 31)) (a (m (-158956840) (v 32)) (a (m 200000000 (v 33)) (m (-3346592) (v 36)))))))))))))))))))))
def F667 (z:Site74) : Prop := holds (coords z) R667
def R668 : R := (q (a (k 51084124406784) (a (m (-4021996) (v 1)) (a (m (-4021996) (v 2)) (a (m (-32197732) (v 4)) (a (m 209156552 (v 5)) (a (m 314738164 (v 6)) (a (m 161778536 (v 7)) (a (m (-254166) (v 15)) (a (m (-22164011) (v 18)) (a (m (-3049994) (v 22)) (a (m (-48818618) (v 23)) (a (m (-117450514) (v 25)) (a (m 30008928 (v 26)) (a (m (-49822206) (v 27)) (a (m (-200000000) (v 31)) (a (m (-159119604) (v 32)) (a (m 200000000 (v 33)) (m (-8191324) (v 36))))))))))))))))))))
def F668 (z:Site74) : Prop := holds (coords z) R668
def R669 : R := (q (a (k 51136026658368) (a (m (-3828358) (v 1)) (a (m (-3828358) (v 2)) (a (m (-24705122) (v 4)) (a (m 226856514 (v 5)) (a (m 460541550 (v 6)) (a (m 162359644 (v 7)) (a (m (-876930) (v 15)) (a (m (-26986859) (v 18)) (a (m (-10523152) (v 22)) (a (m (-47140704) (v 23)) (a (m (-108385926) (v 25)) (a (m 38218175 (v 26)) (a (m (-52322693) (v 27)) (a (m (-200000000) (v 31)) (a (m (-169107406) (v 32)) (a (m 200000000 (v 33)) (m (-6134704) (v 36))))))))))))))))))))
def F669 (z:Site74) : Prop := holds (coords z) R669
def R670 : R := (q (a (k 51181542879232) (a (m (-3789478) (v 1)) (a (m (-3789478) (v 2)) (a (m (-6564876) (v 4)) (a (m 244428544 (v 5)) (a (m 485814912 (v 6)) (a (m 162479564 (v 7)) (a (m (-182845038) (v 11)) (a (m (-3283504) (v 13)) (a (m (-2188514) (v 15)) (a (m (-25025867) (v 18)) (a (m (-31897246) (v 22)) (a (m 50010658 (v 23)) (a (m (-112427830) (v 25)) (a (m 48810320 (v 26)) (a (m (-261259466) (v 27)) (a (m (-192129300) (v 31)) (a (m (-171122002) (v 32)) (a (m 200000000 (v 33)) (m (-32862) (v 36))))))))))))))))))))))
def F670 (z:Site74) : Prop := holds (coords z) R670
def R671 : R := (q (a (k 51412896579584) (a (m (-27532258) (v 4)) (a (m 368658932 (v 5)) (a (m (-93845716) (v 6)) (a (m 168703304 (v 7)) (a (m 35962772 (v 11)) (a (m (-50924470) (v 18)) (a (m (-98106688) (v 22)) (a (m (-266854364) (v 23)) (a (m (-66854364) (v 25)) (a (m 49031159 (v 26)) (a (m 417823205 (v 27)) (a (m (-3930380) (v 28)) (a (m (-200000000) (v 31)) (a (m (-54732632) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F671 (z:Site74) : Prop := holds (coords z) R671
def R672 : R := (q (a (k 51412896579584) (a (m (-27532258) (v 4)) (a (m 368658932 (v 5)) (a (m (-93845716) (v 6)) (a (m 168703304 (v 7)) (a (m 35962772 (v 11)) (a (m (-50924470) (v 18)) (a (m (-98106688) (v 22)) (a (m (-266854364) (v 23)) (a (m (-66854364) (v 25)) (a (m 49031159 (v 26)) (a (m 417823205 (v 27)) (a (m 3930380 (v 30)) (a (m (-200000000) (v 31)) (a (m (-54732632) (v 32)) (a (m 200000000 (v 33)) (m (-3930380) (v 34)))))))))))))))))))
def F672 (z:Site74) : Prop := holds (coords z) R672
def R673 : R := (q (a (k 51435172941056) (a (m (-2384124) (v 0)) (a (m (-4026218) (v 1)) (a (m (-4026218) (v 2)) (a (m (-200000000) (v 4)) (a (m 224109388 (v 5)) (a (m 522464400 (v 6)) (a (m 162902912 (v 7)) (a (m (-200000000) (v 11)) (a (m (-97982) (v 13)) (a (m (-3795544) (v 15)) (a (m (-16990421) (v 18)) (a (m (-27225634) (v 22)) (a (m (-6861050) (v 23)) (a (m (-128922070) (v 25)) (a (m 49051583 (v 26)) (a (m (-164251553) (v 27)) (a (m (-171474156) (v 31)) (a (m (-164753490) (v 32)) (m 200000000 (v 33))))))))))))))))))))))
def F673 (z:Site74) : Prop := holds (coords z) R673
def R674 : R := (q (a (k 51472975364096) (a (m (-4544750) (v 1)) (a (m (-15253980) (v 4)) (a (m 236469440 (v 5)) (a (m 404912444 (v 6)) (a (m 163729500 (v 7)) (a (m 19799466 (v 11)) (a (m (-3612848) (v 15)) (a (m (-13366494) (v 18)) (a (m (-46006952) (v 22)) (a (m 26629614 (v 23)) (a (m (-136996512) (v 25)) (a (m 49040625 (v 26)) (a (m (-239296365) (v 27)) (a (m (-200000000) (v 31)) (a (m (-182888056) (v 32)) (a (m 200000000 (v 33)) (m (-6372314) (v 36))))))))))))))))))))
def F674 (z:Site74) : Prop := holds (coords z) R674
def R675 : R := (q (a (k 51702267904000) (a (m (-7656082) (v 1)) (a (m (-37573164) (v 4)) (a (m 306905024 (v 5)) (a (m 323110748 (v 6)) (a (m 160421868 (v 7)) (a (m (-127799652) (v 11)) (a (m (-23843150) (v 18)) (a (m (-98796856) (v 22)) (a (m 47028350 (v 23)) (a (m (-112735568) (v 25)) (a (m 49307125 (v 26)) (a (m (-256099393) (v 27)) (a (m (-200000000) (v 31)) (a (m (-657950) (v 32)) (m 200000000 (v 33))))))))))))))))))
def F675 (z:Site74) : Prop := holds (coords z) R675
def R676 : R := (q (a (k 51805609263104) (a (m (-1238968) (v 1)) (a (m (-25607156) (v 4)) (a (m 374442568 (v 5)) (a (m 395635416 (v 6)) (a (m 175897430 (v 7)) (a (m 31301738 (v 11)) (a (m (-49072128) (v 18)) (a (m (-100400882) (v 22)) (a (m 96689394 (v 23)) (a (m (-77753174) (v 25)) (a (m 49405679 (v 26)) (a (m (-320537641) (v 27)) (a (m 23375140 (v 30)) (a (m (-200000000) (v 31)) (a (m (-1454862) (v 32)) (a (m 200000000 (v 33)) (m (-23375140) (v 34))))))))))))))))))))
def F676 (z:Site74) : Prop := holds (coords z) R676
def R677 : R := (q (a (k 52001980364032) (a (m (-2592022) (v 0)) (a (m (-4882420) (v 1)) (a (m (-4882420) (v 2)) (a (m (-7352838) (v 4)) (a (m 222478286 (v 5)) (a (m 542361894 (v 6)) (a (m 166661904 (v 7)) (a (m 200840 (v 11)) (a (m (-5265176) (v 13)) (a (m (-328484) (v 15)) (a (m (-15409841) (v 18)) (a (m (-24996700) (v 22)) (a (m 30618840 (v 23)) (a (m (-135842222) (v 25)) (a (m 49592040 (v 26)) (a (m (-246671942) (v 27)) (a (m (-200000000) (v 31)) (a (m (-195818512) (v 32)) (a (m 200000000 (v 33)) (m (-85336) (v 36)))))))))))))))))))))))
def F677 (z:Site74) : Prop := holds (coords z) R677
def R678 : R := (q (a (k 52030107287552) (a (m (-1483524) (v 1)) (a (m (-26560144) (v 4)) (a (m 374253032 (v 5)) (a (m 398590660 (v 6)) (a (m 175797440 (v 7)) (a (m 31628850 (v 11)) (a (m (-48815459) (v 18)) (a (m (-100824674) (v 22)) (a (m (-72014010) (v 23)) (a (m (-78166522) (v 25)) (a (m 49619777 (v 26)) (a (m 16241721 (v 27)) (a (m 24236326 (v 30)) (a (m (-200000000) (v 31)) (a (m (-1544408) (v 32)) (a (m 200000000 (v 33)) (m (-24236326) (v 34))))))))))))))))))))
def F678 (z:Site74) : Prop := holds (coords z) R678
def R679 : R := (q (a (k 52038635608064) (a (m (-51258722) (v 4)) (a (m 282441150 (v 5)) (a (m 481286450 (v 6)) (a (m 175394126 (v 7)) (a (m (-4206064) (v 15)) (a (m (-43867111) (v 18)) (a (m (-19312802) (v 22)) (a (m 87627136 (v 23)) (a (m (-87659904) (v 25)) (a (m (-50376588) (v 26)) (a (m (-212537588) (v 27)) (a (m 15642182 (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-15642182) (v 34)))))))))))))))))))
def F679 (z:Site74) : Prop := holds (coords z) R679
def R680 : R := (q (a (k 52232785105920) (a (m (-5120720) (v 1)) (a (m (-45595166) (v 4)) (a (m 177307760 (v 5)) (a (m 74248928 (v 6)) (a (m 162889172 (v 7)) (a (m 12648 (v 11)) (a (m (-2539388) (v 15)) (a (m (-9894063) (v 18)) (a (m 5369538 (v 22)) (a (m 19775476 (v 23)) (a (m (-143101046) (v 25)) (a (m 49809526 (v 26)) (a (m (-232461524) (v 27)) (a (m (-193643796) (v 31)) (a (m (-200000000) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F680 (z:Site74) : Prop := holds (coords z) R680
def R681 : R := (q (a (k 52528047644608) (a (m (-3468564) (v 1)) (a (m (-22162388) (v 4)) (a (m 250912216 (v 5)) (a (m 394536476 (v 6)) (a (m 163730632 (v 7)) (a (m 43206496 (v 11)) (a (m (-2090398) (v 13)) (a (m (-88468) (v 15)) (a (m (-34825466) (v 18)) (a (m (-17530652) (v 22)) (a (m (-294079700) (v 23)) (a (m (-94079700) (v 25)) (a (m 43620777 (v 26)) (a (m 450458923 (v 27)) (a (m (-200000000) (v 31)) (a (m (-188437592) (v 32)) (a (m 200000000 (v 33)) (m (-6269492) (v 36)))))))))))))))))))))
def F681 (z:Site74) : Prop := holds (coords z) R681
def R682 : R := (q (a (k 52588894147072) (a (m (-3523366) (v 1)) (a (m (-40497840) (v 4)) (a (m 213721558 (v 5)) (a (m 56520666 (v 6)) (a (m 167560556 (v 7)) (a (m (-2262684) (v 15)) (a (m (-19771647) (v 18)) (a (m (-6617708) (v 22)) (a (m (-49412400) (v 23)) (a (m (-128017262) (v 25)) (a (m 50151086 (v 26)) (a (m (-79343548) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (m 184805486 (v 33))))))))))))))))))
def F682 (z:Site74) : Prop := holds (coords z) R682
def R683 : R := (q (a (k 52708743275008) (a (m (-2343794) (v 0)) (a (m (-4138042) (v 1)) (a (m (-4138042) (v 2)) (a (m (-5797914) (v 4)) (a (m 228899678 (v 5)) (a (m 470751134 (v 6)) (a (m 166936804 (v 7)) (a (m (-195811008) (v 11)) (a (m (-345912) (v 13)) (a (m (-3742234) (v 15)) (a (m (-17399041) (v 18)) (a (m (-27164792) (v 22)) (a (m 34747134 (v 23)) (a (m (-132138722) (v 25)) (a (m 50266106 (v 26)) (a (m (-251899096) (v 27)) (a (m (-200000000) (v 31)) (a (m (-180485894) (v 32)) (m 200000000 (v 33))))))))))))))))))))))
def F683 (z:Site74) : Prop := holds (coords z) R683
def R684 : R := (q (a (k 52739526015744) (a (m (-3778726) (v 1)) (a (m (-3778726) (v 2)) (a (m (-10426170) (v 4)) (a (m 245420416 (v 5)) (a (m 498796588 (v 6)) (a (m 162507872 (v 7)) (a (m (-4124434) (v 13)) (a (m (-1286650) (v 15)) (a (m (-25487503) (v 18)) (a (m (-31937538) (v 22)) (a (m (-274040738) (v 23)) (a (m (-111532866) (v 25)) (a (m 50296084 (v 26)) (a (m 386252526 (v 27)) (a (m (-182957504) (v 31)) (a (m (-171665376) (v 32)) (m 200000000 (v 33))))))))))))))))))))
def F684 (z:Site74) : Prop := holds (coords z) R684
def R685 : R := (q (a (k 52779679065856) (a (m (-187272) (v 0)) (a (m (-3778150) (v 1)) (a (m (-3778150) (v 2)) (a (m (-10655152) (v 4)) (a (m 244616618 (v 5)) (a (m 499490898 (v 6)) (a (m 162509386 (v 7)) (a (m (-2699562) (v 13)) (a (m (-2221030) (v 15)) (a (m (-25141289) (v 18)) (a (m (-31824654) (v 22)) (a (m (-274736194) (v 23)) (a (m (-112226808) (v 25)) (a (m 50334377 (v 26)) (a (m 386911203 (v 27)) (a (m (-182360192) (v 31)) (a (m (-171694438) (v 32)) (m 200000000 (v 33)))))))))))))))))))))
def F685 (z:Site74) : Prop := holds (coords z) R685
def R686 : R := (q (a (k 52817696915456) (a (m (-2012508) (v 1)) (a (m (-27779144) (v 4)) (a (m 376518870 (v 5)) (a (m 297613974 (v 6)) (a (m 178626360 (v 7)) (a (m (-47521629) (v 18)) (a (m (-102849252) (v 22)) (a (m 92935770 (v 23)) (a (m (-83583102) (v 25)) (a (m 50370881 (v 26)) (a (m (-319825523) (v 27)) (a (m 21590760 (v 30)) (a (m (-200000000) (v 31)) (a (m (-2107490) (v 32)) (a (m 200000000 (v 33)) (m (-21590760) (v 34)))))))))))))))))))
def F686 (z:Site74) : Prop := holds (coords z) R686
def R687 : R := (q (a (k 52912504374016) (a (m (-7266) (v 0)) (a (m (-4241136) (v 1)) (a (m (-4241136) (v 2)) (a (m (-4676078) (v 4)) (a (m 232308974 (v 5)) (a (m 478051570 (v 6)) (a (m 167285818 (v 7)) (a (m (-200000000) (v 11)) (a (m (-4133016) (v 13)) (a (m (-2374386) (v 15)) (a (m (-19725387) (v 18)) (a (m (-25572382) (v 22)) (a (m 39429956 (v 23)) (a (m (-127835044) (v 25)) (a (m 49178884 (v 26)) (a (m (-255873840) (v 27)) (a (m (-200000000) (v 31)) (a (m (-179452650) (v 32)) (a (m 199615610 (v 33)) (m (-135070) (v 36)))))))))))))))))))))))
def F687 (z:Site74) : Prop := holds (coords z) R687
def R688 : R := (q (a (k 53380044029952) (a (m (-17494622) (v 1)) (a (m (-66053222) (v 4)) (a (m 182295756 (v 5)) (a (m (-118641136) (v 6)) (a (m 92025340 (v 7)) (a (m 115871476 (v 11)) (a (m 30099015 (v 18)) (a (m (-102691816) (v 22)) (a (m (-157506216) (v 23)) (a (m (-200000000) (v 25)) (a (m 50907177 (v 26)) (a (m 64105255 (v 27)) (a (m (-47776630) (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 23930494 (v 33)) (m 47776630 (v 34))))))))))))))))))))
def F688 (z:Site74) : Prop := holds (coords z) R688
def R689 : R := (q (a (k 53456260409088) (a (m (-5277040) (v 1)) (a (m (-15122288) (v 4)) (a (m 228550532 (v 5)) (a (m 424021644 (v 6)) (a (m 167061770 (v 7)) (a (m (-200000000) (v 11)) (a (m (-4428536) (v 15)) (a (m (-10427584) (v 18)) (a (m (-40633594) (v 22)) (a (m 20684356 (v 23)) (a (m (-146206602) (v 25)) (a (m 50924345 (v 26)) (a (m (-238499659) (v 27)) (a (m (-200000000) (v 31)) (a (m (-112844566) (v 32)) (a (m 200000000 (v 33)) (m (-4271068) (v 36))))))))))))))))))))
def F689 (z:Site74) : Prop := holds (coords z) R689
def R690 : R := (q (a (k 53678194032640) (a (m (-2230412) (v 1)) (a (m (-29117946) (v 4)) (a (m 378502232 (v 5)) (a (m 405008696 (v 6)) (a (m 180384006 (v 7)) (a (m (-8566) (v 11)) (a (m (-46873492) (v 18)) (a (m (-104371242) (v 22)) (a (m 91865210 (v 23)) (a (m (-86637022) (v 25)) (a (m 51191515 (v 26)) (a (m (-321558957) (v 27)) (a (m 21338612 (v 30)) (a (m (-200000000) (v 31)) (a (m (-1881774) (v 32)) (a (m 200000000 (v 33)) (m (-21338612) (v 34))))))))))))))))))))
def F690 (z:Site74) : Prop := holds (coords z) R690
def R691 : R := (q (a (k 54156253805056) (a (m (-3528946) (v 1)) (a (m (-52021712) (v 4)) (a (m 227286452 (v 5)) (a (m 441390432 (v 6)) (a (m 172713550 (v 7)) (a (m (-199803834) (v 11)) (a (m (-4517486) (v 13)) (a (m (-1286120) (v 15)) (a (m (-28144209) (v 18)) (a (m 1715516 (v 22)) (a (m 56092250 (v 23)) (a (m (-116425132) (v 25)) (a (m 4764443 (v 26)) (a (m (-233374075) (v 27)) (a (m (-200000000) (v 31)) (a (m (-141191346) (v 32)) (m 200000000 (v 33))))))))))))))))))))
def F691 (z:Site74) : Prop := holds (coords z) R691
def R692 : R := (q (a (k 54747820195840) (a (m (-16669076) (v 4)) (a (m 372305054 (v 5)) (a (m (-21205270) (v 6)) (a (m 187774946 (v 7)) (a (m 200000000 (v 11)) (a (m (-1426848) (v 15)) (a (m (-59826835) (v 18)) (a (m (-64876438) (v 22)) (a (m 118360144 (v 23)) (a (m (-68121276) (v 25)) (a (m 47390049 (v 26)) (a (m (-352231613) (v 27)) (a (m (-83115256) (v 29)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-10809488) (v 36))))))))))))))))))))
def F692 (z:Site74) : Prop := holds (coords z) R692
def R693 : R := (q (a (k 54897880410240) (a (m (-4223176) (v 1)) (a (m (-38488084) (v 4)) (a (m 231455162 (v 5)) (a (m 420851482 (v 6)) (a (m 172941376 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2176274) (v 15)) (a (m (-23365714) (v 18)) (a (m (-11782358) (v 22)) (a (m 46655334 (v 23)) (a (m (-126209948) (v 25)) (a (m 52354479 (v 26)) (a (m (-271875095) (v 27)) (a (m (-200000000) (v 31)) (a (m (-195590022) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F693 (z:Site74) : Prop := holds (coords z) R693
def R694 : R := (q (a (k 56242701598720) (a (m (-8274958) (v 4)) (a (m 356302022 (v 5)) (a (m 44101194 (v 6)) (a (m 200100804 (v 7)) (a (m 4393268 (v 11)) (a (m (-2247036) (v 15)) (a (m (-43324651) (v 18)) (a (m (-69551916) (v 22)) (a (m 86548498 (v 23)) (a (m (-113451502) (v 25)) (a (m 53589968 (v 26)) (a (m (-340138466) (v 27)) (a (m (-12781068) (v 28)) (a (m (-200000000) (v 31)) (a (m (-156201218) (v 32)) (a (m 200000000 (v 33)) (m (-6135480) (v 36))))))))))))))))))))
def F694 (z:Site74) : Prop := holds (coords z) R694
def R695 : R := (q (a (k 56242701598720) (a (m (-8274958) (v 4)) (a (m 356302022 (v 5)) (a (m 44101194 (v 6)) (a (m 200100804 (v 7)) (a (m 4393268 (v 11)) (a (m (-2247036) (v 15)) (a (m (-43324651) (v 18)) (a (m (-69551916) (v 22)) (a (m 86548498 (v 23)) (a (m (-113451502) (v 25)) (a (m 53589968 (v 26)) (a (m (-340138466) (v 27)) (a (m 12781068 (v 30)) (a (m (-200000000) (v 31)) (a (m (-156201218) (v 32)) (a (m 200000000 (v 33)) (a (m (-12781068) (v 34)) (m (-6135480) (v 36)))))))))))))))))))))
def F695 (z:Site74) : Prop := holds (coords z) R695
def R696 : R := (q (a (k 56341945724416) (a (m (-7123074) (v 1)) (a (m (-14238014) (v 4)) (a (m 201921316 (v 5)) (a (m 465544352 (v 6)) (a (m 172127104 (v 7)) (a (m 1210 (v 11)) (a (m (-5361118) (v 15)) (a (m 105967 (v 18)) (a (m (-30006146) (v 22)) (a (m (-206273426) (v 23)) (a (m (-172339038) (v 25)) (a (m 53730772 (v 26)) (a (m 186477042 (v 27)) (a (m (-200000000) (v 31)) (a (m (-145317000) (v 32)) (a (m 200000000 (v 33)) (m (-3963196) (v 36))))))))))))))))))))
def F696 (z:Site74) : Prop := holds (coords z) R696
def R697 : R := (q (a (k 56532837521088) (a (m (-5049166) (v 1)) (a (m (-5049166) (v 2)) (a (m (-41332638) (v 4)) (a (m 221562856 (v 5)) (a (m 333095652 (v 6)) (a (m 177292284 (v 7)) (a (m 2544024 (v 11)) (a (m (-1169744) (v 15)) (a (m (-25546116) (v 18)) (a (m 7029394 (v 22)) (a (m (-47031056) (v 23)) (a (m (-126407786) (v 25)) (a (m 35476213 (v 26)) (a (m (-67821887) (v 27)) (a (m (-207734) (v 30)) (a (m (-200000000) (v 31)) (a (m (-181461180) (v 32)) (a (m 200000000 (v 33)) (a (m 207734 (v 34)) (m (-4705288) (v 36)))))))))))))))))))))))
def F697 (z:Site74) : Prop := holds (coords z) R697
def R698 : R := (q (a (k 56781940309152) (a (m (-9291340) (v 4)) (a (m 359378628 (v 5)) (a (m 35723748 (v 6)) (a (m 198775594 (v 7)) (a (m 200000000 (v 11)) (a (m (-2535286) (v 15)) (a (m (-41641131) (v 18)) (a (m (-77320772) (v 22)) (a (m (-154890298) (v 23)) (a (m (-115493332) (v 25)) (a (m 54151470 (v 26)) (a (m 140135794 (v 27)) (a (m 19086280 (v 28)) (a (m (-200000000) (v 31)) (a (m (-198163390) (v 32)) (a (m 200000000 (v 33)) (m (-3849602) (v 36))))))))))))))))))))
def F698 (z:Site74) : Prop := holds (coords z) R698
def R699 : R := (q (a (k 57561010336768) (a (m (-4599166) (v 1)) (a (m (-20076920) (v 4)) (a (m 273257366 (v 5)) (a (m 445852522 (v 6)) (a (m 183003608 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2139380) (v 13)) (a (m (-36408618) (v 18)) (a (m (-17436522) (v 22)) (a (m (-2936222) (v 23)) (a (m (-110186372) (v 25)) (a (m 47738813 (v 26)) (a (m (-152052741) (v 27)) (a (m (-200000000) (v 31)) (a (m (-198466944) (v 32)) (a (m 200000000 (v 33)) (m (-10731838) (v 36))))))))))))))))))))
def F699 (z:Site74) : Prop := holds (coords z) R699
def R700 : R := (q (a (k 57887578652672) (a (m (-29356922) (v 4)) (a (m 410956624 (v 5)) (a (m 355062040 (v 6)) (a (m 191510666 (v 7)) (a (m (-4000) (v 11)) (a (m (-54511082) (v 18)) (a (m (-110423794) (v 22)) (a (m (-54175738) (v 23)) (a (m (-82488502) (v 25)) (a (m 55205897 (v 26)) (a (m (-29342923) (v 27)) (a (m 9252852 (v 30)) (a (m (-326436920) (v 31)) (a (m (-243190358) (v 32)) (a (m 382609862 (v 33)) (m (-9252852) (v 34)))))))))))))))))))
def F700 (z:Site74) : Prop := holds (coords z) R700
def R701 : R := (q (a (k 58369191706624) (a (m (-3652330) (v 1)) (a (m (-34542076) (v 4)) (a (m 384551564 (v 5)) (a (m (-33541924) (v 6)) (a (m 186815176 (v 7)) (a (m 200000000 (v 11)) (a (m (-42168475) (v 18)) (a (m (-111524970) (v 22)) (a (m 57578164 (v 23)) (a (m (-104352694) (v 25)) (a (m 55665199 (v 26)) (a (m (-275174221) (v 27)) (a (m (-1874468) (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m 1874468 (v 34))))))))))))))))))))
def F701 (z:Site74) : Prop := holds (coords z) R701
def R702 : R := (q (a (k 58758693999104) (a (m (-6495170) (v 1)) (a (m (-25470284) (v 4)) (a (m 239009642 (v 5)) (a (m 478995578 (v 6)) (a (m 184253868 (v 7)) (a (m (-148835160) (v 11)) (a (m (-2623640) (v 15)) (a (m (-27377887) (v 18)) (a (m 54568710 (v 23)) (a (m (-129498094) (v 25)) (a (m 47280851 (v 26)) (a (m (-285916365) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-12312138) (v 36)))))))))))))))))))
def F702 (z:Site74) : Prop := holds (coords z) R702
def R703 : R := (q (a (k 58822430294016) (a (m (-25037080) (v 4)) (a (m 432404396 (v 5)) (a (m (-234990060) (v 6)) (a (m 199354084 (v 7)) (a (m (-175634312) (v 11)) (a (m (-60427665) (v 18)) (a (m (-112194982) (v 22)) (a (m 120854130 (v 23)) (a (m (-78498754) (v 25)) (a (m 56097441 (v 26)) (a (m (-376304455) (v 27)) (a (m 19205618 (v 30)) (a (m (-314878674) (v 31)) (a (m (-57416400) (v 32)) (a (m 370272688 (v 33)) (m (-19205618) (v 34)))))))))))))))))))
def F703 (z:Site74) : Prop := holds (coords z) R703
def R704 : R := (q (a (k 58826640387584) (a (m (-13302350) (v 4)) (a (m 360768148 (v 5)) (a (m 439201056 (v 6)) (a (m 200184790 (v 7)) (a (m (-200000000) (v 11)) (a (m (-1509782) (v 13)) (a (m (-58157888) (v 18)) (a (m (-44267582) (v 22)) (a (m 116130986 (v 23)) (a (m (-83869014) (v 25)) (a (m 50510667 (v 26)) (a (m (-366641653) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m (-200000000) (v 33)) (m (-8094466) (v 36)))))))))))))))))))
def F704 (z:Site74) : Prop := holds (coords z) R704
def R705 : R := (q (a (k 59469475560000) (a (m (-4179792) (v 1)) (a (m (-17596110) (v 4)) (a (m 282586334 (v 5)) (a (m 437470562 (v 6)) (a (m 183091090 (v 7)) (a (m 16908910 (v 11)) (a (m (-7176446) (v 15)) (a (m (-26435829) (v 18)) (a (m (-46623586) (v 22)) (a (m (-330219432) (v 23)) (a (m (-130219432) (v 25)) (a (m 56714329 (v 26)) (a (m 473505103 (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F705 (z:Site74) : Prop := holds (coords z) R705
def R706 : R := (q (a (k 61262301663232) (a (m (-9174184) (v 1)) (a (m (-5775638) (v 4)) (a (m 187289340 (v 5)) (a (m 534221264 (v 6)) (a (m 187020338 (v 7)) (a (m 28060072 (v 11)) (a (m (-7181270) (v 13)) (a (m (-2319036) (v 15)) (a (m 6489831 (v 18)) (a (m (-13248664) (v 22)) (a (m (-13517668) (v 23)) (a (m (-200000000) (v 25)) (a (m (-41596241) (v 26)) (a (m (-131368423) (v 27)) (a (m (-200000000) (v 31)) (m 162117036 (v 33)))))))))))))))))))
def F706 (z:Site74) : Prop := holds (coords z) R706
def R707 : R := (q (a (k 61608365554560) (a (m (-9991474) (v 4)) (a (m 378521216 (v 5)) (a (m (-9547793600) (v 6)) (a (m 207681904 (v 7)) (a (m (-83547741) (v 11)) (a (m (-5351479) (v 15)) (a (m (-51101298) (v 18)) (a (m (-68636716) (v 22)) (a (m 30395878 (v 23)) (a (m (-105479308) (v 25)) (a (m 53498674 (v 26)) (a (m (-219769738) (v 27)) (a (m (-298262753) (v 31)) (a (m (-109817879) (v 32)) (a (m 415363707 (v 33)) (m (-3481622) (v 36)))))))))))))))))))
def F707 (z:Site74) : Prop := holds (coords z) R707
def R708 : R := (q (a (k 61718694379520) (a (m (-9253780) (v 1)) (a (m (-5646562) (v 4)) (a (m 188443856 (v 5)) (a (m 164119320 (v 6)) (a (m 188140794 (v 7)) (a (m 200000000 (v 11)) (a (m (-7712690) (v 13)) (a (m (-2038080) (v 15)) (a (m 5929603 (v 18)) (a (m (-12162268) (v 22)) (a (m (-12465332) (v 23)) (a (m (-200000000) (v 25)) (a (m (-41161065) (v 26)) (a (m (-133908271) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (m 200000000 (v 33))))))))))))))))))))
def F708 (z:Site74) : Prop := holds (coords z) R708
def R709 : R := (q (a (k 62363063015424) (a (m (-7351080) (v 1)) (a (m (-200000000) (v 4)) (a (m 193898026 (v 5)) (a (m 559805018 (v 6)) (a (m 193765132 (v 7)) (a (m 135333312 (v 11)) (a (m (-3232564) (v 15)) (a (m (-5308927) (v 18)) (a (m 10484960 (v 22)) (a (m 10352064 (v 23)) (a (m (-183147278) (v 25)) (a (m 59465130 (v 26)) (a (m (-263316536) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F709 (z:Site74) : Prop := holds (coords z) R709
def R710 : R := (q (a (k 62531358949376) (a (m (-4242034) (v 1)) (a (m (-39738160) (v 4)) (a (m 399503668 (v 5)) (a (m 412162024 (v 6)) (a (m 199911726 (v 7)) (a (m 200000000 (v 11)) (a (m (-39957391) (v 18)) (a (m (-119677160) (v 22)) (a (m 79506726 (v 23)) (a (m (-119996944) (v 25)) (a (m 59634551 (v 26)) (a (m (-338644947) (v 27)) (a (m 6058620 (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 144746528 (v 33)) (m (-6058620) (v 34))))))))))))))))))))
def F710 (z:Site74) : Prop := holds (coords z) R710
def R711 : R := (q (a (k 63651477658112) (a (m (-8258960) (v 1)) (a (m (-60143198) (v 4)) (a (m 204920840 (v 5)) (a (m 551606416 (v 6)) (a (m 195079162 (v 7)) (a (m (-199784816) (v 11)) (a (m (-5354902) (v 13)) (a (m (-1299382) (v 15)) (a (m (-16607649) (v 18)) (a (m 23373620 (v 22)) (a (m 33000114 (v 23)) (a (m (-161863864) (v 25)) (a (m 44314048 (v 26)) (a (m (-272178140) (v 27)) (a (m (-200000000) (v 31)) (a (m (-173672632) (v 32)) (a (m 200000000 (v 33)) (m (-4498784) (v 36)))))))))))))))))))))
def F711 (z:Site74) : Prop := holds (coords z) R711
def R712 : R := (q (a (k 64740265033728) (a (m (-34621322) (v 4)) (a (m 463464248 (v 5)) (a (m (-19614085888) (v 6)) (a (m 212344590 (v 7)) (a (m (-182231782) (v 11)) (a (m (-63818651) (v 18)) (a (m (-123482356) (v 22)) (a (m 64856288 (v 23)) (a (m (-84707288) (v 25)) (a (m 61741128 (v 26)) (a (m (-276160992) (v 27)) (a (m 3692930 (v 30)) (a (m (-484953408) (v 31)) (a (m (-242455998) (v 32)) (a (m 307791112 (v 33)) (m (-3692930) (v 34)))))))))))))))))))
def F712 (z:Site74) : Prop := holds (coords z) R712
def R713 : R := (q (a (k 64740265033728) (a (m (-34621322) (v 4)) (a (m 463464248 (v 5)) (a (m (-19614085888) (v 6)) (a (m 212344590 (v 7)) (a (m (-182231782) (v 11)) (a (m (-63818651) (v 18)) (a (m (-123482356) (v 22)) (a (m 64856288 (v 23)) (a (m (-84707288) (v 25)) (a (m 61741128 (v 26)) (a (m (-276160992) (v 27)) (a (m 3692930 (v 30)) (a (m (-368015828) (v 31)) (a (m (-242455998) (v 32)) (a (m 307791112 (v 33)) (m (-3692930) (v 34)))))))))))))))))))
def F713 (z:Site74) : Prop := holds (coords z) R713
def R714 : R := (q (a (k 65314208467200) (a (m (-3773191) (v 4)) (a (m 379701515 (v 5)) (a (m (-9487436447) (v 6)) (a (m 223066267 (v 7)) (a (m (-4312376) (v 15)) (a (m (-47304308) (v 18)) (a (m (-62026632) (v 22)) (a (m 94608576 (v 23)) (a (m (-128457651) (v 25)) (a (m 62288111 (v 26)) (a (m (-379962914) (v 27)) (a (m (-313270656) (v 31)) (a (m (-195836407) (v 32)) (a (m 445689955 (v 33)) (m (-234907) (v 36))))))))))))))))))
def F714 (z:Site74) : Prop := holds (coords z) R714
def R715 : R := (q (a (k 65494264805024) (a (m (-6050555) (v 4)) (a (m 389612015 (v 5)) (a (m 304876873 (v 6)) (a (m 223622222 (v 7)) (a (m (-50) (v 11)) (a (m (-4323844) (v 15)) (a (m (-50000100) (v 18)) (a (m (-65989593) (v 22)) (a (m 99999600 (v 23)) (a (m (-123622022) (v 25)) (a (m 62460097 (v 26)) (a (m (-386081319) (v 27)) (a (m 3424552 (v 30)) (a (m (-576214657) (v 31)) (a (m (-288103274) (v 32)) (a (m 272386279 (v 33)) (a (m (-3424552) (v 34)) (m (-3025253) (v 36)))))))))))))))))))))
def F715 (z:Site74) : Prop := holds (coords z) R715
def R716 : R := (q (a (k 69007423007120) (a (m (-23916583) (v 4)) (a (m 400161264 (v 5)) (a (m 281381868 (v 6)) (a (m 220385783 (v 7)) (a (m (-260995235) (v 11)) (a (m (-5417335) (v 15)) (a (m (-50000100) (v 18)) (a (m (-79775281) (v 22)) (a (m 99999600 (v 23)) (a (m (-120385583) (v 25)) (a (m 65810559 (v 26)) (a (m (-386195342) (v 27)) (a (m (-462809532) (v 31)) (a (m (-179775701) (v 32)) (a (m 368229252 (v 33)) (m (-3130016) (v 36)))))))))))))))))))
def F716 (z:Site74) : Prop := holds (coords z) R716
def R717 : R := (q (a (k 69906651639264) (a (m (-22169212) (v 4)) (a (m 429588010 (v 5)) (a (m 724513418 (v 6)) (a (m 230376646 (v 7)) (a (m 127205538 (v 11)) (a (m (-3923170) (v 15)) (a (m (-54526217) (v 18)) (a (m (-90158930) (v 22)) (a (m (-272170896) (v 23)) (a (m (-121324212) (v 25)) (a (m 66298449 (v 26)) (a (m 356719131 (v 27)) (a (m 61756664 (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-61756664) (v 34))))))))))))))))))))
def F717 (z:Site74) : Prop := holds (coords z) R717
def R718 : R := (q (a (k 73267719000320) (a (m (-41654698) (v 4)) (a (m 399333032 (v 5)) (a (m (-16529656) (v 6)) (a (m 245701344 (v 7)) (a (m (-163323506) (v 11)) (a (m (-2314144) (v 15)) (a (m (-54133908) (v 18)) (a (m (-45363872) (v 22)) (a (m 108266618 (v 23)) (a (m (-137433528) (v 25)) (a (m 69873161 (v 26)) (a (m (-423839925) (v 27)) (a (m (-627027748) (v 31)) (a (m (-313514214) (v 32)) (m 491400292 (v 33))))))))))))))))))
def F718 (z:Site74) : Prop := holds (coords z) R718
def R719 : R := (q (a (k 74735763528000) (a (m (-23195488) (v 4)) (a (m 475208282 (v 5)) (a (m 227659686 (v 6)) (a (m 275716992 (v 7)) (a (m 200000000 (v 11)) (a (m (-1873684) (v 15)) (a (m (-68186906) (v 18)) (a (m (-63117478) (v 22)) (a (m 60656820 (v 23)) (a (m (-139343180) (v 25)) (a (m 71273319 (v 26)) (a (m (-331930139) (v 27)) (a (m (-4560498) (v 28)) (a (m (-200000000) (v 31)) (a (m (-254354) (v 32)) (a (m 193188062 (v 33)) (m (-253362) (v 36))))))))))))))))))))
def F719 (z:Site74) : Prop := holds (coords z) R719
def R720 : R := (q (a (k 74735763528000) (a (m (-23195488) (v 4)) (a (m 475208282 (v 5)) (a (m 227659686 (v 6)) (a (m 275716992 (v 7)) (a (m 200000000 (v 11)) (a (m (-1873684) (v 15)) (a (m (-68186906) (v 18)) (a (m (-63117478) (v 22)) (a (m 60656820 (v 23)) (a (m (-139343180) (v 25)) (a (m 71273319 (v 26)) (a (m (-331930139) (v 27)) (a (m 4560498 (v 30)) (a (m (-200000000) (v 31)) (a (m (-254354) (v 32)) (a (m 193188062 (v 33)) (a (m (-4560498) (v 34)) (m (-253362) (v 36)))))))))))))))))))))
def F720 (z:Site74) : Prop := holds (coords z) R720
def R721 : R := (q (a (k 75167770345472) (a (m (-36098116) (v 4)) (a (m 536382414 (v 5)) (a (m (-79533782222) (v 6)) (a (m 250650548 (v 7)) (a (m (-214293762) (v 11)) (a (m (-71175335) (v 18)) (a (m (-143381196) (v 22)) (a (m 142349470 (v 23)) (a (m (-108299878) (v 25)) (a (m 71685572 (v 26)) (a (m (-464684390) (v 27)) (a (m 21570136 (v 30)) (a (m (-649938314) (v 31)) (a (m (-324944316) (v 32)) (a (m 501298696 (v 33)) (m (-21570136) (v 34)))))))))))))))))))
def F721 (z:Site74) : Prop := holds (coords z) R721
def R722 : R := (q (a (k 76161249610240) (a (m (-8737670) (v 1)) (a (m (-8737670) (v 2)) (a (m (-109201970) (v 4)) (a (m 239165046 (v 5)) (a (m 436268022 (v 6)) (a (m 234536014 (v 7)) (a (m 154524426 (v 11)) (a (m (-1375724) (v 15)) (a (m (-17268007) (v 18)) (a (m 29906982 (v 22)) (a (m (-135490908) (v 23)) (a (m (-200000000) (v 25)) (a (m 72630134 (v 26)) (a (m (-1648318) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-9566318) (v 36)))))))))))))))))))))
def F722 (z:Site74) : Prop := holds (coords z) R722
def R723 : R := (q (a (k 77035534125312) (a (m (-9128316) (v 1)) (a (m (-9128316) (v 2)) (a (m (-41839288) (v 4)) (a (m 264647736 (v 5)) (a (m 882410836 (v 6)) (a (m 234401472 (v 7)) (a (m (-200000000) (v 11)) (a (m (-3142788) (v 13)) (a (m (-1569006) (v 15)) (a (m (-17200736) (v 18)) (a (m 4155208 (v 22)) (a (m (-84330884) (v 23)) (a (m (-200000000) (v 25)) (a (m 58333033 (v 26)) (a (m (-89671265) (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-5924560) (v 36))))))))))))))))))))))
def F723 (z:Site74) : Prop := holds (coords z) R723
def R724 : R := (q (a (k 77912992876672) (a (m (-80530575) (v 4)) (a (m 415573988 (v 5)) (a (m 521055240 (v 6)) (a (m 260527620 (v 7)) (a (m (-153679288) (v 11)) (a (m (-6442446) (v 15)) (a (m (-65131905) (v 18)) (a (m (-24782558) (v 22)) (a (m 130263810 (v 23)) (a (m (-130263810) (v 25)) (a (m 54974623 (v 26)) (a (m (-445766053) (v 27)) (a (m (-155046368) (v 31)) (a (m (-155046368) (v 32)) (m 521055240 (v 33))))))))))))))))))
def F724 (z:Site74) : Prop := holds (coords z) R724
def R725 : R := (q (a (k 79714161864704) (a (m (-63071990) (v 4)) (a (m 475965420 (v 5)) (a (m 231221844 (v 6)) (a (m 276796816 (v 7)) (a (m 672 (v 11)) (a (m (-5870432) (v 15)) (a (m (-74300491) (v 18)) (a (m (-50567622) (v 22)) (a (m 71804166 (v 23)) (a (m (-128195834) (v 25)) (a (m 57620017 (v 26)) (a (m (-329424183) (v 27)) (a (m (-12136396) (v 28)) (a (m (-200000000) (v 31)) (a (m (-16627922) (v 32)) (a (m 179615116 (v 33)) (m (-111866) (v 36))))))))))))))))))))
def F725 (z:Site74) : Prop := holds (coords z) R725
def R726 : R := (q (a (k 79714161864704) (a (m (-63071990) (v 4)) (a (m 475965420 (v 5)) (a (m 231221844 (v 6)) (a (m 276796816 (v 7)) (a (m 672 (v 11)) (a (m (-5870432) (v 15)) (a (m (-74300491) (v 18)) (a (m (-50567622) (v 22)) (a (m 71804166 (v 23)) (a (m (-128195834) (v 25)) (a (m 57620017 (v 26)) (a (m (-329424183) (v 27)) (a (m 12136396 (v 30)) (a (m (-200000000) (v 31)) (a (m (-16627922) (v 32)) (a (m 179615116 (v 33)) (a (m (-12136396) (v 34)) (m (-111866) (v 36)))))))))))))))))))))
def F726 (z:Site74) : Prop := holds (coords z) R726
def R727 : R := (q (a (k 80695690603200) (a (m (-44960744) (v 4)) (a (m 476149390 (v 5)) (a (m 229355738 (v 6)) (a (m 276376282 (v 7)) (a (m 117342490 (v 11)) (a (m (-4043098) (v 13)) (a (m (-1405542) (v 15)) (a (m (-75149413) (v 18)) (a (m (-49474282) (v 22)) (a (m (-157018810) (v 23)) (a (m (-126077456) (v 25)) (a (m 64147175 (v 26)) (a (m 123812989 (v 27)) (a (m (-200000000) (v 31)) (a (m (-226892) (v 32)) (m 200000000 (v 33)))))))))))))))))))
def F727 (z:Site74) : Prop := holds (coords z) R727
def R728 : R := (q (a (k 83079357236768) (a (m (-8424277) (v 4)) (a (m 474187296 (v 5)) (a (m 634379104 (v 6)) (a (m 277141600 (v 7)) (a (m (-279983424) (v 11)) (a (m (-5512186) (v 15)) (a (m (-58915841) (v 18)) (a (m (-79214014) (v 22)) (a (m 117831682 (v 23)) (a (m (-159309918) (v 25)) (a (m 79230197 (v 26)) (a (m (-474203479) (v 27)) (a (m (-197045696) (v 31)) (a (m (-197045696) (v 32)) (m 554283200 (v 33))))))))))))))))))
def F728 (z:Site74) : Prop := holds (coords z) R728
def R729 : R := (q (a (k 83172300696832) (a (m (-7439482) (v 1)) (a (m (-7439482) (v 2)) (a (m (-110315638) (v 4)) (a (m 293836806 (v 5)) (a (m 340912930 (v 6)) (a (m 258687434 (v 7)) (a (m 55477646 (v 11)) (a (m (-1480620) (v 15)) (a (m (-29343717) (v 18)) (a (m 23538062 (v 22)) (a (m (-158038398) (v 23)) (a (m (-200000000) (v 25)) (a (m 79316247 (v 26)) (a (m 36760549 (v 27)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (m (-8902454) (v 36)))))))))))))))))))))
def F729 (z:Site74) : Prop := holds (coords z) R729
def R730 : R := (q (a (k 86136593580032) (a (m (-17771506) (v 4)) (a (m 527807232 (v 5)) (a (m 582045696 (v 6)) (a (m 291022848 (v 7)) (a (m (-194779904) (v 11)) (a (m (-4123494) (v 15)) (a (m (-65975904) (v 18)) (a (m (-104832576) (v 22)) (a (m 131951808 (v 23)) (a (m (-159071040) (v 25)) (a (m 82146257 (v 26)) (a (m (-505120913) (v 27)) (a (m (-236784384) (v 31)) (a (m (-36377856) (v 32)) (a (m 582045696 (v 33)) (m (-7464150) (v 36)))))))))))))))))))
def F730 (z:Site74) : Prop := holds (coords z) R730
def R731 : R := (q (a (k 86814570682816) (a (m (-3177542) (v 4)) (a (m 531460010 (v 5)) (a (m (-19321022370) (v 6)) (a (m 302609410 (v 7)) (a (m (-7867302) (v 15)) (a (m (-71572176) (v 18)) (a (m (-85706248) (v 22)) (a (m 143144272 (v 23)) (a (m (-159465058) (v 25)) (a (m 80844331 (v 26)) (a (m (-526597933) (v 27)) (a (m (-302609770) (v 31)) (a (m (-239918552) (v 32)) (a (m 605218618 (v 33)) (m (-2727632) (v 36))))))))))))))))))
def F731 (z:Site74) : Prop := holds (coords z) R731
def R732 : R := (q (a (k 87509736357888) (a (m (-41635942) (v 4)) (a (m 626069764 (v 5)) (a (m (-19457315324) (v 6)) (a (m 292188610 (v 7)) (a (m (-212085398) (v 11)) (a (m (-83484739) (v 18)) (a (m (-166911676) (v 22)) (a (m 146534294 (v 23)) (a (m (-125219132) (v 25)) (a (m 83455788 (v 26)) (a (m (-501743508) (v 27)) (a (m 15738126 (v 30)) (a (m (-418396952) (v 31)) (a (m (-269493570) (v 32)) (a (m 499859522 (v 33)) (m (-15738126) (v 34)))))))))))))))))))
def F732 (z:Site74) : Prop := holds (coords z) R732
def R733 : R := (q (a (k 88144702006784) (a (m (-41411114) (v 4)) (a (m 492089090 (v 5)) (a (m 1077361478 (v 6)) (a (m 292362642 (v 7)) (a (m (-200000000) (v 11)) (a (m (-2574650) (v 15)) (a (m (-66218723) (v 18)) (a (m (-67289002) (v 22)) (a (m (-294016366) (v 23)) (a (m (-159925196) (v 25)) (a (m 84060854 (v 26)) (a (m 344046682 (v 27)) (a (m 125377848 (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m (-200000000) (v 33)) (a (m (-125377848) (v 34)) (m (-17348) (v 36)))))))))))))))))))))
def F733 (z:Site74) : Prop := holds (coords z) R733
def R734 : R := (q (a (k 89174145019648) (a (m (-5835646) (v 1)) (a (m (-37665050) (v 4)) (a (m 418340644 (v 5)) (a (m 700389854 (v 6)) (a (m 286871864 (v 7)) (a (m (-5000) (v 11)) (a (m (-3834217) (v 13)) (a (m (-1446332) (v 15)) (a (m (-57056400) (v 18)) (a (m (-17355980) (v 22)) (a (m 114096800 (v 23)) (a (m (-172759064) (v 25)) (a (m 73537542 (v 26)) (a (m (-474490206) (v 27)) (a (m (-358362232) (v 31)) (a (m (-250819430) (v 32)) (a (m 349537901 (v 33)) (m (-11847343) (v 36)))))))))))))))))))))
def F734 (z:Site74) : Prop := holds (coords z) R734
def R735 : R := (q (a (k 90979112929024) (a (m (-5903619) (v 1)) (a (m (-87258919) (v 4)) (a (m 394074207 (v 5)) (a (m 733288889 (v 6)) (a (m 290610391 (v 7)) (a (m (-354089061) (v 11)) (a (m (-7235551) (v 15)) (a (m (-51731908) (v 18)) (a (m 103447816 (v 23)) (a (m (-187146575) (v 25)) (a (m 65056340 (v 26)) (a (m (-459098547) (v 27)) (a (m (-343962956) (v 31)) (a (m (-255621738) (v 32)) (a (m 354081061 (v 33)) (m (-6370938) (v 36)))))))))))))))))))
def F735 (z:Site74) : Prop := holds (coords z) R735
def R736 : R := (q (a (k 91358741135360) (a (m (-4844332) (v 1)) (a (m (-55043546) (v 4)) (a (m 596050744 (v 5)) (a (m 524706596 (v 6)) (a (m 293463780 (v 7)) (a (m (-440870868) (v 11)) (a (m (-64166961) (v 18)) (a (m (-174253042) (v 22)) (a (m 123486962 (v 23)) (a (m (-165129858) (v 25)) (a (m 87126485 (v 26)) (a (m (-499230267) (v 27)) (a (m 3350502 (v 30)) (a (m (-461023584) (v 31)) (a (m (-377412778) (v 32)) (a (m 355883836 (v 33)) (m (-3350502) (v 34))))))))))))))))))))
def F736 (z:Site74) : Prop := holds (coords z) R736
def R737 : R := (q (a (k 93059219274240) (a (m (-11945624) (v 4)) (a (m 543555220 (v 5)) (a (m (-19338198500) (v 6)) (a (m 283815356 (v 7)) (a (m (-3926302) (v 15)) (a (m (-64174731) (v 18)) (a (m (-96342754) (v 22)) (a (m 58254088 (v 23)) (a (m (-190513542) (v 25)) (a (m 88747073 (v 26)) (a (m (-395768791) (v 27)) (a (m (-35047648) (v 30)) (a (m (-392526698) (v 31)) (a (m (-317266936) (v 32)) (a (m 434844040 (v 33)) (a (m 35047648 (v 34)) (m (-3708716) (v 36))))))))))))))))))))
def F737 (z:Site74) : Prop := holds (coords z) R737
def R738 : R := (q (a (k 93060366758912) (a (m (-11945624) (v 4)) (a (m 543555220 (v 5)) (a (m (-19338198500) (v 6)) (a (m 283815356 (v 7)) (a (m (-3926302) (v 15)) (a (m (-64174731) (v 18)) (a (m (-96342754) (v 22)) (a (m 58254088 (v 23)) (a (m (-190513542) (v 25)) (a (m 88747073 (v 26)) (a (m (-395768791) (v 27)) (a (m (-35047648) (v 30)) (a (m (-392526698) (v 31)) (a (m (-317266936) (v 32)) (a (m 434844040 (v 33)) (a (m 35047648 (v 34)) (m (-3708716) (v 36))))))))))))))))))))
def F738 (z:Site74) : Prop := holds (coords z) R738
def R739 : R := (q (a (k 93062661728256) (a (m (-11945624) (v 4)) (a (m 543555220 (v 5)) (a (m (-19338198500) (v 6)) (a (m 283815356 (v 7)) (a (m (-3926302) (v 15)) (a (m (-64174731) (v 18)) (a (m (-96342754) (v 22)) (a (m 58254088 (v 23)) (a (m (-190513542) (v 25)) (a (m 88747073 (v 26)) (a (m (-395768791) (v 27)) (a (m (-35047648) (v 30)) (a (m (-392526698) (v 31)) (a (m (-317266936) (v 32)) (a (m 434844040 (v 33)) (a (m 35047648 (v 34)) (m (-3708716) (v 36))))))))))))))))))))
def F739 (z:Site74) : Prop := holds (coords z) R739
def R740 : R := (q (a (k 93067251666944) (a (m (-11945624) (v 4)) (a (m 543555220 (v 5)) (a (m (-19338198500) (v 6)) (a (m 283815356 (v 7)) (a (m (-3926302) (v 15)) (a (m (-64174731) (v 18)) (a (m (-96342754) (v 22)) (a (m 58254088 (v 23)) (a (m (-190513542) (v 25)) (a (m 88747073 (v 26)) (a (m (-395768791) (v 27)) (a (m (-35047648) (v 30)) (a (m (-392526698) (v 31)) (a (m (-317266936) (v 32)) (a (m 434844040 (v 33)) (a (m 35047648 (v 34)) (m (-3708716) (v 36))))))))))))))))))))
def F740 (z:Site74) : Prop := holds (coords z) R740
def R741 : R := (q (a (k 93076431544320) (a (m (-11945624) (v 4)) (a (m 543555220 (v 5)) (a (m (-19338198500) (v 6)) (a (m 283815356 (v 7)) (a (m (-3926302) (v 15)) (a (m (-64174731) (v 18)) (a (m (-96342754) (v 22)) (a (m 58254088 (v 23)) (a (m (-190513542) (v 25)) (a (m 88747073 (v 26)) (a (m (-395768791) (v 27)) (a (m (-35047648) (v 30)) (a (m (-392526698) (v 31)) (a (m (-317266936) (v 32)) (a (m 434844040 (v 33)) (a (m 35047648 (v 34)) (m (-3708716) (v 36))))))))))))))))))))
def F741 (z:Site74) : Prop := holds (coords z) R741
def R742 : R := (q (a (k 98226011111424) (a (m (-4969618) (v 1)) (a (m (-55833914) (v 4)) (a (m 651325240 (v 5)) (a (m 585345532 (v 6)) (a (m 319643426 (v 7)) (a (m (-100) (v 11)) (a (m (-71949313) (v 18)) (a (m (-187783188) (v 22)) (a (m 142725286 (v 23)) (a (m (-175744800) (v 25)) (a (m 93675624 (v 26)) (a (m (-554870996) (v 27)) (a (m 5726508 (v 30)) (a (m (-483115766) (v 31)) (a (m (-410578548) (v 32)) (a (m 388128750 (v 33)) (m (-5726508) (v 34))))))))))))))))))))
def F742 (z:Site74) : Prop := holds (coords z) R742
def R743 : R := (q (a (k 102697137547520) (a (m (-18893500) (v 4)) (a (m 623801024 (v 5)) (a (m (-19298309100) (v 6)) (a (m 311900532 (v 7)) (a (m (-5612598) (v 15)) (a (m (-70963007) (v 18)) (a (m (-131029580) (v 22)) (a (m 45694104 (v 23)) (a (m (-208919416) (v 25)) (a (m 97939382 (v 26)) (a (m (-398247006) (v 27)) (a (m (-38944898) (v 30)) (a (m (-436661034) (v 31)) (a (m (-348431480) (v 32)) (a (m 499040684 (v 33)) (a (m 38944898 (v 34)) (m (-8409468) (v 36))))))))))))))))))))
def F743 (z:Site74) : Prop := holds (coords z) R743
def R744 : R := (q (a (k 102697368703488) (a (m (-18893500) (v 4)) (a (m 623801024 (v 5)) (a (m (-19298309100) (v 6)) (a (m 311900532 (v 7)) (a (m (-5612598) (v 15)) (a (m (-70963007) (v 18)) (a (m (-131029580) (v 22)) (a (m 45694104 (v 23)) (a (m (-208919416) (v 25)) (a (m 97939382 (v 26)) (a (m (-398247006) (v 27)) (a (m (-38944898) (v 30)) (a (m (-436661034) (v 31)) (a (m (-348431480) (v 32)) (a (m 499040684 (v 33)) (a (m 38944898 (v 34)) (m (-8409468) (v 36))))))))))))))))))))
def F744 (z:Site74) : Prop := holds (coords z) R744
def R745 : R := (q (a (k 102697831015424) (a (m (-18893500) (v 4)) (a (m 623801024 (v 5)) (a (m (-19298309100) (v 6)) (a (m 311900532 (v 7)) (a (m (-5612598) (v 15)) (a (m (-70963007) (v 18)) (a (m (-131029580) (v 22)) (a (m 45694104 (v 23)) (a (m (-208919416) (v 25)) (a (m 97939382 (v 26)) (a (m (-398247006) (v 27)) (a (m (-38944898) (v 30)) (a (m (-436661034) (v 31)) (a (m (-348431480) (v 32)) (a (m 499040684 (v 33)) (a (m 38944898 (v 34)) (m (-8409468) (v 36))))))))))))))))))))
def F745 (z:Site74) : Prop := holds (coords z) R745
def R746 : R := (q (a (k 102698755639296) (a (m (-18893500) (v 4)) (a (m 623801024 (v 5)) (a (m (-19298309100) (v 6)) (a (m 311900532 (v 7)) (a (m (-5612598) (v 15)) (a (m (-70963007) (v 18)) (a (m (-131029580) (v 22)) (a (m 45694104 (v 23)) (a (m (-208919416) (v 25)) (a (m 97939382 (v 26)) (a (m (-398247006) (v 27)) (a (m (-38944898) (v 30)) (a (m (-436661034) (v 31)) (a (m (-348431480) (v 32)) (a (m 499040684 (v 33)) (a (m 38944898 (v 34)) (m (-8409468) (v 36))))))))))))))))))))
def F746 (z:Site74) : Prop := holds (coords z) R746
def R747 : R := (q (a (k 102700604887040) (a (m (-18893500) (v 4)) (a (m 623801024 (v 5)) (a (m (-19298309100) (v 6)) (a (m 311900532 (v 7)) (a (m (-5612598) (v 15)) (a (m (-70963007) (v 18)) (a (m (-131029580) (v 22)) (a (m 45694104 (v 23)) (a (m (-208919416) (v 25)) (a (m 97939382 (v 26)) (a (m (-398247006) (v 27)) (a (m (-38944898) (v 30)) (a (m (-436661034) (v 31)) (a (m (-348431480) (v 32)) (a (m 499040684 (v 33)) (a (m 38944898 (v 34)) (m (-8409468) (v 36))))))))))))))))))))
def F747 (z:Site74) : Prop := holds (coords z) R747
def R748 : R := (q (a (k 103208122748032) (a (m (-17584) (v 1)) (a (m (-17584) (v 2)) (a (m (-54662270) (v 4)) (a (m 537141252 (v 5)) (a (m 413815260 (v 6)) (a (m 337739128 (v 7)) (a (m 200000000 (v 11)) (a (m (-2806714) (v 15)) (a (m (-82114216) (v 18)) (a (m (-35173692) (v 22)) (a (m (-324063184) (v 23)) (a (m (-173510696) (v 25)) (a (m 98426255 (v 26)) (a (m 376189417 (v 27)) (a (m 1653674 (v 30)) (a (m (-200000000) (v 31)) (a (m (-200000000) (v 32)) (a (m 200000000 (v 33)) (a (m (-1653674) (v 34)) (m (-2596328) (v 36)))))))))))))))))))))))
def F748 (z:Site74) : Prop := holds (coords z) R748
def R749 : R := (q (a (k 104907134770176) (a (m (-14884354) (v 4)) (a (m 647705310 (v 5)) (a (m 710283274 (v 6)) (a (m 355145636 (v 7)) (a (m (-10000) (v 11)) (a (m (-9182144) (v 15)) (a (m (-88521965) (v 18)) (a (m (-115515744) (v 22)) (a (m (-89861170) (v 23)) (a (m (-178101706) (v 25)) (a (m 100046353 (v 26)) (a (m (-98425719) (v 27)) (a (m (-454551454) (v 31)) (a (m (-6000) (v 32)) (a (m 429681500 (v 33)) (m (-5600672) (v 36)))))))))))))))))))
def F749 (z:Site74) : Prop := holds (coords z) R749
def R750 : R := (q (a (k 109802905785984) (a (m (-892332) (v 4)) (a (m 645249454 (v 5)) (a (m (-19122998998) (v 6)) (a (m 380565014 (v 7)) (a (m (-7457888) (v 15)) (a (m (-83831344) (v 18)) (a (m (-97021752) (v 22)) (a (m 167661408 (v 23)) (a (m (-212902326) (v 25)) (a (m 104715543 (v 26)) (a (m (-652940685) (v 27)) (a (m (-529371002) (v 31)) (a (m (-331368938) (v 32)) (a (m 730048498 (v 33)) (m (-338472) (v 36))))))))))))))))))
def F750 (z:Site74) : Prop := holds (coords z) R750
def R751 : R := (q (a (k 121499042430336) (a (m (-20202650) (v 4)) (a (m 734836776 (v 5)) (a (m (-19168145148) (v 6)) (a (m 367418408 (v 7)) (a (m (-6586586) (v 15)) (a (m (-82544294) (v 18)) (a (m (-153820782) (v 22)) (a (m 55944176 (v 23)) (a (m (-250838818) (v 25)) (a (m 115870343 (v 26)) (a (m (-478597513) (v 27)) (a (m (-48508998) (v 30)) (a (m (-637819062) (v 31)) (a (m (-409760252) (v 32)) (a (m 643986098 (v 33)) (a (m 48508998 (v 34)) (m (-9452718) (v 36))))))))))))))))))))
def F751 (z:Site74) : Prop := holds (coords z) R751
def R752 : R := (q (a (k 122481662536320) (a (m (-121836730) (v 4)) (a (m 660603726 (v 5)) (a (m (-18999148502) (v 6)) (a (m 415363806 (v 7)) (a (m (-9735088) (v 15)) (a (m (-98924652) (v 18)) (a (m (-47390616) (v 22)) (a (m 109088400 (v 23)) (a (m (-217514502) (v 25)) (a (m 87601715 (v 26)) (a (m (-523293017) (v 27)) (a (m (-413666598) (v 31)) (a (m (-219635758) (v 32)) (m 830727414 (v 33)))))))))))))))))
def F752 (z:Site74) : Prop := holds (coords z) R752
def R753 : R := (q (a (k 122966172786688) (a (m (-124147200) (v 4)) (a (m 662095408 (v 5)) (a (m (-19000640184) (v 6)) (a (m 415363806 (v 7)) (a (m (-20799642) (v 11)) (a (m (-10037986) (v 15)) (a (m (-101417763) (v 18)) (a (m (-43896076) (v 22)) (a (m (-21792762) (v 23)) (a (m (-212528280) (v 25)) (a (m 87145600 (v 26)) (a (m (-256088356) (v 27)) (a (m (-329391420) (v 31)) (a (m (-219635758) (v 32)) (m 830727414 (v 33))))))))))))))))))
def F753 (z:Site74) : Prop := holds (coords z) R753
def R754 : R := (q (a (k 122975520723456) (a (m (-70779220) (v 4)) (a (m 676242664 (v 5)) (a (m (-19014787440) (v 6)) (a (m 415363806 (v 7)) (a (m (-55007318) (v 11)) (a (m (-3992380) (v 15)) (a (m (-93639859) (v 18)) (a (m (-73599140) (v 22)) (a (m (-34374560) (v 23)) (a (m (-228084088) (v 25)) (a (m 117275996 (v 26)) (a (m (-276610964) (v 27)) (a (m (-445105120) (v 31)) (a (m (-219635758) (v 32)) (m 830727414 (v 33))))))))))))))))))
def F754 (z:Site74) : Prop := holds (coords z) R754
def R755 : R := (q (a (k 130401217032192) (a (m (-107282972) (v 4)) (a (m 727533706 (v 5)) (a (m (-18947439002) (v 6)) (a (m 445026076 (v 7)) (a (m (-9031356) (v 15)) (a (m (-112044175) (v 18)) (a (m (-58419280) (v 22)) (a (m 224087070 (v 23)) (a (m (-220937726) (v 25)) (a (m 97243705 (v 26)) (a (m (-766355571) (v 27)) (a (m (-363508960) (v 31)) (a (m (-282510392) (v 32)) (a (m 890048352 (v 33)) (m (-4264414) (v 36))))))))))))))))))
def F755 (z:Site74) : Prop := holds (coords z) R755
def R756 : R := (q (a (k 139018644283808) (a (m (-79611182) (v 4)) (a (m 731394146 (v 5)) (a (m 627405486 (v 6)) (a (m 439699908 (v 7)) (a (m (-478622132) (v 11)) (a (m (-4422838) (v 15)) (a (m (-100000200) (v 18)) (a (m (-91693838) (v 22)) (a (m 125446298 (v 23)) (a (m (-239699508) (v 25)) (a (m 132578335 (v 26)) (a (m (-623170439) (v 27)) (a (m (-892969060) (v 31)) (a (m (-326223524) (v 32)) (m 819713822 (v 33))))))))))))))))))
def F756 (z:Site74) : Prop := holds (coords z) R756
def R757 : R := (q (a (k 139576881518560) (a (m (-61718122) (v 4)) (a (m 761979066 (v 5)) (a (m 738759742 (v 6)) (a (m 475184702 (v 7)) (a (m (-100) (v 11)) (a (m (-3428778) (v 15)) (a (m (-100000200) (v 18)) (a (m (-86793964) (v 22)) (a (m 199999200 (v 23)) (a (m (-275184302) (v 25)) (a (m 133110575 (v 26)) (a (m (-808293277) (v 27)) (a (m (-1225024324) (v 31)) (a (m (-612512502) (v 32)) (m 579395484 (v 33))))))))))))))))))
def F757 (z:Site74) : Prop := holds (coords z) R757
def R758 : R := (q (a (k 145458328064320) (a (m (-61781820) (v 4)) (a (m 764675622 (v 5)) (a (m 957041078 (v 6)) (a (m 466642056 (v 7)) (a (m (-100) (v 11)) (a (m (-3432318) (v 15)) (a (m (-100000200) (v 18)) (a (m (-98033166) (v 22)) (a (m (-121790232) (v 23)) (a (m (-266641656) (v 25)) (a (m 121095187 (v 26)) (a (m (-144156379) (v 27)) (a (m (-675447524) (v 31)) (a (m (-611493320) (v 32)) (m 576417474 (v 33))))))))))))))))))
def F758 (z:Site74) : Prop := holds (coords z) R758
def R759 : R := (q (a (k 176499044446464) (a (m (-11479068) (v 1)) (a (m (-44445700) (v 4)) (a (m 880581260 (v 5)) (a (m 1338059880 (v 6)) (a (m 563171430 (v 7)) (a (m (-686244056) (v 11)) (a (m (-18960928) (v 15)) (a (m (-82596599) (v 18)) (a (m (-152216632) (v 22)) (a (m 165161198 (v 23)) (a (m (-397978232) (v 25)) (a (m 151311725 (v 26)) (a (m (-879612353) (v 27)) (a (m (-757444632) (v 31)) (a (m (-488058262) (v 32)) (a (m 686228056 (v 33)) (m (-15064802) (v 36))))))))))))))))))))
def F759 (z:Site74) : Prop := holds (coords z) R759
def R760 : R := (q (a (k 178254876725248) (a (m (-11586922) (v 1)) (a (m (-43056102) (v 4)) (a (m 882059348 (v 5)) (a (m 1359944256 (v 6)) (a (m 569103336 (v 7)) (a (m (-825212662) (v 11)) (a (m (-19416070) (v 15)) (a (m (-81532786) (v 18)) (a (m (-149890440) (v 22)) (a (m 163033572 (v 23)) (a (m (-406037764) (v 25)) (a (m 150822929 (v 26)) (a (m (-882927837) (v 27)) (a (m (-734597356) (v 31)) (a (m (-495678066) (v 32)) (a (m 693436672 (v 33)) (m (-15523616) (v 36))))))))))))))))))))
def F760 (z:Site74) : Prop := holds (coords z) R760
def R761 : R := (q (a (k 179541127197184) (a (m (-11675226) (v 1)) (a (m (-86250140) (v 4)) (a (m 835276744 (v 5)) (a (m 1402683912 (v 6)) (a (m 573960116 (v 7)) (a (m (-699354762) (v 11)) (a (m (-8414082) (v 13)) (a (m (-2818228) (v 15)) (a (m (-113748945) (v 18)) (a (m (-33818738) (v 22)) (a (m 227465888 (v 23)) (a (m (-346462226) (v 25)) (a (m 145978537 (v 26)) (a (m (-947372539) (v 27)) (a (m (-715891032) (v 31)) (a (m (-501916818) (v 32)) (a (m 699338762 (v 33)) (m (-20942424) (v 36)))))))))))))))))))))
def F761 (z:Site74) : Prop := holds (coords z) R761
def R762 : R := (q (a (k 186673448491008) (a (m (-12038022) (v 1)) (a (m (-143918408) (v 4)) (a (m 761348508 (v 5)) (a (m 1578276820 (v 6)) (a (m 593913854 (v 7)) (a (m (-1187773710) (v 11)) (a (m (-7995468) (v 15)) (a (m (-71718665) (v 18)) (a (m (-23997324) (v 22)) (a (m 143405330 (v 23)) (a (m (-450476524) (v 25)) (a (m 107938167 (v 26)) (a (m (-845225351) (v 27)) (a (m (-639037390) (v 31)) (a (m (-527548304) (v 32)) (m 723587090 (v 33)))))))))))))))))))
def F762 (z:Site74) : Prop := holds (coords z) R762
def R763 : R := (q (a (k 200899944251392) (a (m (-73822408) (v 4)) (a (m 1473552910 (v 5)) (a (m (-18689442374) (v 6)) (a (m 696027634 (v 7)) (a (m (-100) (v 11)) (a (m (-193693297) (v 18)) (a (m (-390138682) (v 22)) (a (m 387385396 (v 23)) (a (m (-308641040) (v 25)) (a (m 191593117 (v 26)) (a (m (-1275004949) (v 27)) (a (m 40749170 (v 30)) (a (m (-1000000900) (v 31)) (a (m (-782617370) (v 32)) (a (m 999999800 (v 33)) (m (-40749170) (v 34)))))))))))))))))))
def F763 (z:Site74) : Prop := holds (coords z) R763
def R764 : R := (q (a (k 218633449868032) (a (m (-14468279) (v 4)) (a (m 1254106880 (v 5)) (a (m 1676748032 (v 6)) (a (m 732713728 (v 7)) (a (m (-936272384) (v 11)) (a (m (-14914782) (v 15)) (a (m (-161371259) (v 18)) (a (m (-198650634) (v 22)) (a (m 322742518 (v 23)) (a (m (-409971210) (v 25)) (a (m 208494839 (v 26)) (a (m (-1263951085) (v 27)) (a (m (-521393152) (v 31)) (a (m (-521393152) (v 32)) (m 1465427456 (v 33))))))))))))))))))
def F764 (z:Site74) : Prop := holds (coords z) R764
def R765 : R := (q (a (k 219892266565632) (a (m (-102943120) (v 4)) (a (m 1575738028 (v 5)) (a (m (-18629680836) (v 6)) (a (m 736514298 (v 7)) (a (m (-100) (v 11)) (a (m (-209798571) (v 18)) (a (m (-419626588) (v 22)) (a (m 269285828 (v 23)) (a (m (-316917156) (v 25)) (a (m 209705607 (v 26)) (a (m (-1065194419) (v 27)) (a (m 13777538 (v 30)) (a (m (-1000000900) (v 31)) (a (m (-811668954) (v 32)) (a (m 999999800 (v 33)) (m (-13777538) (v 34)))))))))))))))))))
def F765 (z:Site74) : Prop := holds (coords z) R765
def R766 : R := (q (a (k 219942908592128) (a (m (-99969900) (v 4)) (a (m 1580018210 (v 5)) (a (m (-18623093634) (v 6)) (a (m 739231144 (v 7)) (a (m (-100) (v 11)) (a (m (-210455547) (v 18)) (a (m (-419875972) (v 22)) (a (m 264909220 (v 23)) (a (m (-318320050) (v 25)) (a (m 209753903 (v 26)) (a (m (-1057892393) (v 27)) (a (m 11778142 (v 30)) (a (m (-840787566) (v 31)) (a (m (-858026812) (v 32)) (a (m 999999800 (v 33)) (m (-11778142) (v 34)))))))))))))))))))
def F766 (z:Site74) : Prop := holds (coords z) R766
def R767 : R := (q (a (k 276363771632128) (a (m (-14539466) (v 4)) (a (m 1594539656 (v 5)) (a (m 1540496648 (v 6)) (a (m 933759576 (v 7)) (a (m (-100) (v 11)) (a (m (-18768906) (v 15)) (a (m (-206027533) (v 18)) (a (m (-248725014) (v 22)) (a (m 412053866 (v 23)) (a (m (-521704510) (v 25)) (a (m 263557732 (v 26)) (a (m (-1609369974) (v 27)) (a (m (-2007230068) (v 31)) (a (m (-803615374) (v 32)) (a (m 1128913796 (v 33)) (m (-456354) (v 36)))))))))))))))))))
def F767 (z:Site74) : Prop := holds (coords z) R767
def R768 : R := (q (a (k 287043564339200) (a (m (-20418184) (v 1)) (a (m (-187961480) (v 4)) (a (m 1839877052 (v 5)) (a (m 1747946604 (v 6)) (a (m 907078820 (v 7)) (a (m (-1846191422) (v 11)) (a (m (-192647041) (v 18)) (a (m (-547504150) (v 22)) (a (m 352986264 (v 23)) (a (m (-521784738) (v 25)) (a (m 273746075 (v 26)) (a (m (-1501503341) (v 27)) (a (m 4798752 (v 30)) (a (m (-1705596980) (v 31)) (a (m (-41879320) (v 32)) (a (m 1814087638 (v 33)) (m (-4798752) (v 34))))))))))))))))))))
def F768 (z:Site74) : Prop := holds (coords z) R768
def R769 : R := (q (a (k 402086256316032) (a (m (-29056903) (v 1)) (a (m (-152005347) (v 4)) (a (m 1888828262 (v 5)) (a (m 3175810508 (v 6)) (a (m 1298683599 (v 7)) (a (m (-5000) (v 11)) (a (m (-15990174) (v 13)) (a (m (-6300521) (v 15)) (a (m (-257269204) (v 18)) (a (m (-75606255) (v 22)) (a (m 514522408 (v 23)) (a (m (-784145191) (v 25)) (a (m 335482022 (v 26)) (a (m (-2148672029) (v 27)) (a (m (-1597285302) (v 31)) (a (m (-994486403) (v 32)) (a (m 1592110262 (v 33)) (m (-57940522) (v 36)))))))))))))))))))))
def F769 (z:Site74) : Prop := holds (coords z) R769
def R770 : R := (q (a (k 412477245679296) (a (m (-65757662) (v 4)) (a (m 2248633492 (v 5)) (a (m (-17061409276) (v 6)) (a (m 1153633570 (v 7)) (a (m (-3653204) (v 15)) (a (m (-139702363) (v 18)) (a (m (-529250228) (v 22)) (a (m (-674240828) (v 23)) (a (m (-1160573812) (v 25)) (a (m 341342396 (v 26)) (a (m (-153434552) (v 27)) (a (m (-286344968) (v 30)) (a (m (-2116789612) (v 31)) (a (m (-1381345252) (v 32)) (a (m 1729492008 (v 33)) (m 286344968 (v 34)))))))))))))))))))
def F770 (z:Site74) : Prop := holds (coords z) R770
def R771 : R := (q (a (k 416460984811520) (a (m (-23367056) (v 1)) (a (m (-268812681) (v 4)) (a (m 2764266957 (v 5)) (a (m 2209909557 (v 6)) (a (m 1319882919 (v 7)) (a (m (-1788309899) (v 11)) (a (m (-325019874) (v 18)) (a (m (-794344290) (v 22)) (a (m 418550345 (v 23)) (a (m (-669843171) (v 25)) (a (m 397168145 (v 26)) (a (m (-1904112006) (v 27)) (a (m 4380964 (v 30)) (a (m (-1832886221) (v 31)) (a (m (-1700111931) (v 32)) (a (m 1597977550 (v 33)) (m (-4380964) (v 34))))))))))))))))))))
def F771 (z:Site74) : Prop := holds (coords z) R771
def R772 : R := (q (a (k 420940696874240) (a (m (-27849232) (v 1)) (a (m (-23862469) (v 4)) (a (m 1980520397 (v 5)) (a (m 3419419223 (v 6)) (a (m 1370281928 (v 7)) (a (m (-5000) (v 11)) (a (m (-46951184) (v 13)) (a (m (-5249180) (v 15)) (a (m (-179721786) (v 18)) (a (m (-250794897) (v 22)) (a (m 359427572 (v 23)) (a (m (-1010838356) (v 25)) (a (m 401433472 (v 26)) (a (m (-2131126972) (v 27)) (a (m (-1652568929) (v 31)) (a (m (-1202857080) (v 32)) (m 1729251902 (v 33))))))))))))))))))))
def F772 (z:Site74) : Prop := holds (coords z) R772
def R773 : R := (q (a (k 421709388892160) (a (m (-24683277) (v 1)) (a (m (-447693488) (v 4)) (a (m 1850580545 (v 5)) (a (m 2846960461 (v 6)) (a (m 1356709613 (v 7)) (a (m (-10) (v 11)) (a (m (-36694337) (v 15)) (a (m (-246935466) (v 18)) (a (m 493863912 (v 23)) (a (m (-862838681) (v 25)) (a (m (-1039677825) (v 26)) (a (m (-810888680) (v 27)) (a (m (-1864460724) (v 31)) (a (m (-1748271510) (v 32)) (a (m 1641936221 (v 33)) (m (-21971481) (v 36)))))))))))))))))))
def F773 (z:Site74) : Prop := holds (coords z) R773
def R774 : R := (q (a (k 427378991151104) (a (m (-27899027) (v 1)) (a (m (-32756540) (v 4)) (a (m 1965098453 (v 5)) (a (m 3443519773 (v 6)) (a (m 1373020626 (v 7)) (a (m (-2746014253) (v 11)) (a (m (-47722381) (v 13)) (a (m (-5323562) (v 15)) (a (m (-168652776) (v 18)) (a (m (-254772275) (v 22)) (a (m 337289553 (v 23)) (a (m (-1035715074) (v 25)) (a (m 407552718 (v 26)) (a (m (-2117846898) (v 27)) (a (m (-1642020581) (v 31)) (a (m (-1206375063) (v 32)) (m 1732580043 (v 33))))))))))))))))))))
def F774 (z:Site74) : Prop := holds (coords z) R774
def R775 : R := (q (a (k 427570258296832) (a (m (-25016586) (v 1)) (a (m (-90682351) (v 4)) (a (m 2154184927 (v 5)) (a (m 3008281999 (v 6)) (a (m 1375041606 (v 7)) (a (m (-10) (v 11)) (a (m (-45580176) (v 15)) (a (m (-211417316) (v 18)) (a (m (-356308689) (v 22)) (a (m 422827612 (v 23)) (a (m (-952206974) (v 25)) (a (m (-1332437392) (v 26)) (a (m (-465424806) (v 27)) (a (m (-1793853387) (v 31)) (a (m (-1771819788) (v 32)) (a (m 1759797004 (v 33)) (m (-37128190) (v 36))))))))))))))))))))
def F775 (z:Site74) : Prop := holds (coords z) R775
def R776 : R := (q (a (k 440900678111232) (a (m (-25779071) (v 1)) (a (m (-132817855) (v 4)) (a (m 2213447976 (v 5)) (a (m 3377151686 (v 6)) (a (m 1416967984 (v 7)) (a (m (-1073355697) (v 11)) (a (m (-25964111) (v 15)) (a (m (-177112797) (v 18)) (a (m (-442254398) (v 22)) (a (m 354209594 (v 23)) (a (m (-1062742390) (v 25)) (a (m (-1010562838) (v 26)) (a (m (-760598740) (v 27)) (a (m (-1860595789) (v 31)) (a (m (-1825630537) (v 32)) (a (m 1715168114 (v 33)) (m (-55022373) (v 36))))))))))))))))))))
def F776 (z:Site74) : Prop := holds (coords z) R776
def R777 : R := (q (a (k 457819243846528) (a (m (-35275668) (v 4)) (a (m 2580050862 (v 5)) (a (m (-16849857190) (v 6)) (a (m 1294703950 (v 7)) (a (m (-18910142) (v 15)) (a (m (-240108907) (v 18)) (a (m (-529440162) (v 22)) (a (m (-546586440) (v 23)) (a (m (-1090175072) (v 25)) (a (m 436607823 (v 26)) (a (m (-433610015) (v 27)) (a (m (-275688936) (v 30)) (a (m (-2064040996) (v 31)) (a (m (-1561036206) (v 32)) (a (m 1886126686 (v 33)) (a (m 275688936 (v 34)) (m (-814244) (v 36))))))))))))))))))))
def F777 (z:Site74) : Prop := holds (coords z) R777
def R778 : R := (q (a (k 463240487279232) (a (m (-34003886) (v 4)) (a (m 2612235460 (v 5)) (a (m (-16805488744) (v 6)) (a (m 1314593406 (v 7)) (a (m (-19053046) (v 15)) (a (m (-245203487) (v 18)) (a (m (-533048534) (v 22)) (a (m (-552038316) (v 23)) (a (m (-1098372978) (v 25)) (a (m 441779199 (v 26)) (a (m (-436075545) (v 27)) (a (m (-274186546) (v 30)) (a (m (-2065901078) (v 31)) (a (m (-1585017102) (v 32)) (a (m 1908210544 (v 33)) (a (m 274186546 (v 34)) (m (-1305136) (v 36))))))))))))))))))))
def F778 (z:Site74) : Prop := holds (coords z) R778
def R779 : R := (q (a (k 475099083870208) (a (m (-27914468) (v 1)) (a (m (-41897426) (v 4)) (a (m 2220272882 (v 5)) (a (m 56002 (v 6)) (a (m 1535272754 (v 7)) (a (m (-10000) (v 11)) (a (m (-36138596) (v 15)) (a (m (-195510764) (v 18)) (a (m (-293978600) (v 22)) (a (m 390989528 (v 23)) (a (m (-1144251226) (v 25)) (a (m 453031311 (v 26)) (a (m (-2379261593) (v 27)) (a (m (-2000006000) (v 31)) (a (m (-1958135798) (v 32)) (a (m 1879617168 (v 33)) (m (-15903982) (v 36))))))))))))))))))))
def F779 (z:Site74) : Prop := holds (coords z) R779
def R780 : R := (q (a (k 475506749657088) (a (m (-29714468) (v 1)) (a (m (-41722720) (v 4)) (a (m 2217065524 (v 5)) (a (m 3839691164 (v 6)) (a (m 1535272754 (v 7)) (a (m (-10000) (v 11)) (a (m (-36435180) (v 15)) (a (m (-194443981) (v 18)) (a (m (-292904808) (v 22)) (a (m 388855962 (v 23)) (a (m (-1146384792) (v 25)) (a (m 453361111 (v 26)) (a (m (-2377457827) (v 27)) (a (m (-2000006000) (v 31)) (a (m (-1958135798) (v 32)) (a (m 1879617168 (v 33)) (m (-15184230) (v 36))))))))))))))))))))
def F780 (z:Site74) : Prop := holds (coords z) R780
def R781 : R := (q (a (k 550783198224128) (a (m (-189720728) (v 4)) (a (m 3003669418 (v 5)) (a (m (-15914790974) (v 6)) (a (m 1647707560 (v 7)) (a (m (-757677716) (v 11)) (a (m (-9402378) (v 15)) (a (m (-268940348) (v 18)) (a (m (-569057060) (v 22)) (a (m 39832414 (v 23)) (a (m (-1358850966) (v 25)) (a (m 492217427 (v 26)) (a (m (-1930733221) (v 27)) (a (m (-249024102) (v 30)) (a (m (-2314335500) (v 31)) (a (m (-1896731984) (v 32)) (a (m 2278077184 (v 33)) (m 249024102 (v 34))))))))))))))))))))
def F781 (z:Site74) : Prop := holds (coords z) R781
def R782 : R := (q (a (k 550789578866176) (a (m (-189720728) (v 4)) (a (m 3003669418 (v 5)) (a (m (-15914790974) (v 6)) (a (m 1647707560 (v 7)) (a (m (-757677716) (v 11)) (a (m (-9402378) (v 15)) (a (m (-268940348) (v 18)) (a (m (-569057060) (v 22)) (a (m 39832414 (v 23)) (a (m (-1358850966) (v 25)) (a (m 492217427 (v 26)) (a (m (-1930733221) (v 27)) (a (m (-249024102) (v 30)) (a (m (-2314335500) (v 31)) (a (m (-1896731984) (v 32)) (a (m 2278077184 (v 33)) (m 249024102 (v 34))))))))))))))))))))
def F782 (z:Site74) : Prop := holds (coords z) R782
def R783 : R := (q (a (k 550802340150272) (a (m (-189720728) (v 4)) (a (m 3003669418 (v 5)) (a (m (-15914790974) (v 6)) (a (m 1647707560 (v 7)) (a (m (-757677716) (v 11)) (a (m (-9402378) (v 15)) (a (m (-268940348) (v 18)) (a (m (-569057060) (v 22)) (a (m 39832414 (v 23)) (a (m (-1358850966) (v 25)) (a (m 492217427 (v 26)) (a (m (-1930733221) (v 27)) (a (m (-249024102) (v 30)) (a (m (-2314335500) (v 31)) (a (m (-1896731984) (v 32)) (a (m 2278077184 (v 33)) (m 249024102 (v 34))))))))))))))))))))
def F783 (z:Site74) : Prop := holds (coords z) R783
def R784 : R := (q (a (k 550827862718464) (a (m (-189720728) (v 4)) (a (m 3003669418 (v 5)) (a (m (-15914790974) (v 6)) (a (m 1647707560 (v 7)) (a (m (-757677716) (v 11)) (a (m (-9402378) (v 15)) (a (m (-268940348) (v 18)) (a (m (-569057060) (v 22)) (a (m 39832414 (v 23)) (a (m (-1358850966) (v 25)) (a (m 492217427 (v 26)) (a (m (-1930733221) (v 27)) (a (m (-249024102) (v 30)) (a (m (-2314335500) (v 31)) (a (m (-1896731984) (v 32)) (a (m 2278077184 (v 33)) (m 249024102 (v 34))))))))))))))))))))
def F784 (z:Site74) : Prop := holds (coords z) R784
def R785 : R := (q (a (k 550878907854848) (a (m (-189720728) (v 4)) (a (m 3003669418 (v 5)) (a (m (-15914790974) (v 6)) (a (m 1647707560 (v 7)) (a (m (-757677716) (v 11)) (a (m (-9402378) (v 15)) (a (m (-268940348) (v 18)) (a (m (-569057060) (v 22)) (a (m 39832414 (v 23)) (a (m (-1358850966) (v 25)) (a (m 492217427 (v 26)) (a (m (-1930733221) (v 27)) (a (m (-249024102) (v 30)) (a (m (-2314335500) (v 31)) (a (m (-1896731984) (v 32)) (a (m 2278077184 (v 33)) (m 249024102 (v 34))))))))))))))))))))
def F785 (z:Site74) : Prop := holds (coords z) R785
def R786 : R := (q (a (k 584791158161408) (a (m (-278202680) (v 4)) (a (m 4234505677 (v 5)) (a (m (-96424109865) (v 6)) (a (m 1952598953 (v 7)) (a (m (-583253004) (v 18)) (a (m (-1115400716) (v 22)) (a (m 204633812 (v 23)) (a (m (-786092945) (v 25)) (a (m 557700308 (v 26)) (a (m (-1753060877) (v 27)) (a (m 246281655 (v 30)) (a (m (-3841928214) (v 31)) (a (m (-2115855192) (v 32)) (a (m 2345176817 (v 33)) (m (-246281655) (v 34))))))))))))))))))
def F786 (z:Site74) : Prop := holds (coords z) R786
def R787 : R := (q (a (k 588036506110976) (a (m (-200103362) (v 4)) (a (m 3205331574 (v 5)) (a (m (-15615534334) (v 6)) (a (m 1777852644 (v 7)) (a (m (-534183316) (v 11)) (a (m (-11116854) (v 15)) (a (m (-302142515) (v 18)) (a (m (-584000568) (v 22)) (a (m (-201470338) (v 23)) (a (m (-1412760946) (v 25)) (a (m 525454203 (v 26)) (a (m (-1535274473) (v 27)) (a (m (-239193332) (v 30)) (a (m (-2542539316) (v 31)) (a (m (-2030345888) (v 32)) (a (m 2422581174 (v 33)) (m 239193332 (v 34))))))))))))))))))))
def F787 (z:Site74) : Prop := holds (coords z) R787
def R788 : R := (q (a (k 594699048976384) (a (m (-291568088) (v 4)) (a (m 4239360790 (v 5)) (a (m 3068757802 (v 6)) (a (m 1977030148 (v 7)) (a (m (-1081285120) (v 11)) (a (m (-564016062) (v 18)) (a (m (-1134298518) (v 22)) (a (m 1128030924 (v 23)) (a (m (-848998024) (v 25)) (a (m 567149209 (v 26)) (a (m (-3672209081) (v 27)) (a (m 190466504 (v 30)) (a (m (-4706162898) (v 31)) (a (m (-2152850950) (v 32)) (a (m 2420743364 (v 33)) (m (-190466504) (v 34)))))))))))))))))))
def F788 (z:Site74) : Prop := holds (coords z) R788
def R789 : R := (q (a (k 609507954562304) (a (m (-471849264) (v 4)) (a (m 3271028356 (v 5)) (a (m (-15457683892) (v 6)) (a (m 1835933060 (v 7)) (a (m (-37747942) (v 15)) (a (m (-400281737) (v 18)) (a (m (-399725710) (v 22)) (a (m (-463310852) (v 23)) (a (m (-1270175698) (v 25)) (a (m 468026738 (v 26)) (a (m (-811580732) (v 27)) (a (m (-234806112) (v 30)) (a (m (-3271769982) (v 31)) (a (m (-2213601016) (v 32)) (a (m 2487069604 (v 33)) (m 234806112 (v 34)))))))))))))))))))
def F789 (z:Site74) : Prop := holds (coords z) R789
def R790 : R := (q (a (k 612841701769216) (a (m (-279588895) (v 4)) (a (m 4457199718 (v 5)) (a (m (-96149926082) (v 6)) (a (m 2076818409 (v 7)) (a (m (-595568220) (v 18)) (a (m (-1189244869) (v 22)) (a (m 832410462 (v 23)) (a (m (-885681969) (v 25)) (a (m 584451391 (v 26)) (a (m (-3134954284) (v 27)) (a (m 144473643 (v 30)) (a (m (-3807284291) (v 31)) (a (m (-1098177978) (v 32)) (a (m 4153636319 (v 33)) (m (-144473643) (v 34))))))))))))))))))
def F790 (z:Site74) : Prop := holds (coords z) R790
def R791 : R := (q (a (k 628191577014016) (a (m (-124638544) (v 4)) (a (m 3792219470 (v 5)) (a (m (-15747259362) (v 6)) (a (m 1896109754 (v 7)) (a (m (-34642184) (v 15)) (a (m (-439809118) (v 18)) (a (m (-786230934) (v 22)) (a (m (-689177852) (v 23)) (a (m (-1246752064) (v 25)) (a (m 576682381 (v 26)) (a (m (-445078741) (v 27)) (a (m (-230260546) (v 30)) (a (m (-3040539292) (v 31)) (a (m (-2172929734) (v 32)) (a (m 2553885590 (v 33)) (a (m 230260546 (v 34)) (m (-51963276) (v 36))))))))))))))))))))
def F791 (z:Site74) : Prop := holds (coords z) R791
def R792 : R := (q (a (k 652029724727712) (a (m (-128019346) (v 4)) (a (m 3988902883 (v 5)) (a (m 4746941213 (v 6)) (a (m 2183964024 (v 7)) (a (m (-5000) (v 11)) (a (m (-50919473) (v 15)) (a (m (-532477584) (v 18)) (a (m (-739983691) (v 22)) (a (m (-572412796) (v 23)) (a (m (-1119008856) (v 25)) (a (m 621823611 (v 26)) (a (m (-596006875) (v 27)) (a (m (-3275035500) (v 31)) (a (m (-2773539577) (v 32)) (a (m 2668628273 (v 33)) (m (-51152140) (v 36)))))))))))))))))))
def F792 (z:Site74) : Prop := holds (coords z) R792
def R793 : R := (q (a (k 672594783607552) (a (m (-523272634) (v 4)) (a (m 3608359968 (v 5)) (a (m (-14908620184) (v 6)) (a (m 2066229854 (v 7)) (a (m (-41861812) (v 15)) (a (m (-455341077) (v 18)) (a (m (-414037776) (v 22)) (a (m (-494386262) (v 23)) (a (m (-1372957884) (v 25)) (a (m 515843567 (v 26)) (a (m (-900028927) (v 27)) (a (m (-217410184) (v 30)) (a (m (-2787902144) (v 31)) (a (m (-2283640356) (v 32)) (a (m 2742775040 (v 33)) (m 217410184 (v 34)))))))))))))))))))
def F793 (z:Site74) : Prop := holds (coords z) R793
def R794 : R := (q (a (k 672602492188160) (a (m (-523272634) (v 4)) (a (m 3608359968 (v 5)) (a (m (-14908620184) (v 6)) (a (m 2066229854 (v 7)) (a (m (-41861812) (v 15)) (a (m (-455341077) (v 18)) (a (m (-414037776) (v 22)) (a (m (-494386262) (v 23)) (a (m (-1372957884) (v 25)) (a (m 515843567 (v 26)) (a (m (-900028927) (v 27)) (a (m (-217410184) (v 30)) (a (m (-2787902144) (v 31)) (a (m (-2283640356) (v 32)) (a (m 2742775040 (v 33)) (m 217410184 (v 34)))))))))))))))))))
def F794 (z:Site74) : Prop := holds (coords z) R794
def R795 : R := (q (a (k 672617909349376) (a (m (-523272634) (v 4)) (a (m 3608359968 (v 5)) (a (m (-14908620184) (v 6)) (a (m 2066229854 (v 7)) (a (m (-41861812) (v 15)) (a (m (-455341077) (v 18)) (a (m (-414037776) (v 22)) (a (m (-494386262) (v 23)) (a (m (-1372957884) (v 25)) (a (m 515843567 (v 26)) (a (m (-900028927) (v 27)) (a (m (-217410184) (v 30)) (a (m (-2787902144) (v 31)) (a (m (-2283640356) (v 32)) (a (m 2742775040 (v 33)) (m 217410184 (v 34)))))))))))))))))))
def F795 (z:Site74) : Prop := holds (coords z) R795
def R796 : R := (q (a (k 672648743671808) (a (m (-523272634) (v 4)) (a (m 3608359968 (v 5)) (a (m (-14908620184) (v 6)) (a (m 2066229854 (v 7)) (a (m (-41861812) (v 15)) (a (m (-455341077) (v 18)) (a (m (-414037776) (v 22)) (a (m (-494386262) (v 23)) (a (m (-1372957884) (v 25)) (a (m 515843567 (v 26)) (a (m (-900028927) (v 27)) (a (m (-217410184) (v 30)) (a (m (-2787902144) (v 31)) (a (m (-2283640356) (v 32)) (a (m 2742775040 (v 33)) (m 217410184 (v 34)))))))))))))))))))
def F796 (z:Site74) : Prop := holds (coords z) R796
def R797 : R := (q (a (k 672710412316672) (a (m (-523272634) (v 4)) (a (m 3608359968 (v 5)) (a (m (-14908620184) (v 6)) (a (m 2066229854 (v 7)) (a (m (-41861812) (v 15)) (a (m (-455341077) (v 18)) (a (m (-414037776) (v 22)) (a (m (-494386262) (v 23)) (a (m (-1372957884) (v 25)) (a (m 515843567 (v 26)) (a (m (-900028927) (v 27)) (a (m (-217410184) (v 30)) (a (m (-2787902144) (v 31)) (a (m (-2283640356) (v 32)) (a (m 2742775040 (v 33)) (m 217410184 (v 34)))))))))))))))))))
def F797 (z:Site74) : Prop := holds (coords z) R797
def R798 : R := (q (a (k 712583021679616) (a (m (-44119437) (v 4)) (a (m 4132696064 (v 5)) (a (m 4917886976 (v 6)) (a (m 2400796672 (v 7)) (a (m (-1548093440) (v 11)) (a (m (-48127382) (v 15)) (a (m (-537342736) (v 18)) (a (m (-657213920) (v 22)) (a (m 1074685472 (v 23)) (a (m (-1326111200) (v 25)) (a (m 679556218 (v 26)) (a (m (-4155038362) (v 27)) (a (m (-1731899392) (v 31)) (a (m (-300099584) (v 32)) (a (m 4801593344 (v 33)) (m (-2704682) (v 36)))))))))))))))))))
def F798 (z:Site74) : Prop := holds (coords z) R798
def R799 : R := (q (a (k 720629184593920) (a (m (-323669303) (v 4)) (a (m 5190663084 (v 5)) (a (m (-95489409972) (v 6)) (a (m 2425313278 (v 7)) (a (m (-657364105) (v 11)) (a (m (-695429308) (v 18)) (a (m (-1374491190) (v 22)) (a (m (-41651348) (v 23)) (a (m (-1034454662) (v 25)) (a (m 687245545 (v 26)) (a (m (-1638397511) (v 27)) (a (m 170018314 (v 30)) (a (m (-3043779282) (v 31)) (a (m (-1552694167) (v 32)) (a (m 4572197481 (v 33)) (m (-170018314) (v 34)))))))))))))))))))
def F799 (z:Site74) : Prop := holds (coords z) R799
def R800 : R := (q (a (k 727159894004992) (a (m (-609413188) (v 4)) (a (m 3897231768 (v 5)) (a (m (-14456825188) (v 6)) (a (m 2258664522 (v 7)) (a (m (-48753056) (v 15)) (a (m (-513947569) (v 18)) (a (m (-407797862) (v 22)) (a (m (-466331848) (v 23)) (a (m (-1433643630) (v 25)) (a (m 547210748 (v 26)) (a (m (-1048190682) (v 27)) (a (m (-202874246) (v 30)) (a (m (-2929920270) (v 31)) (a (m (-2522122406) (v 32)) (a (m 2956441028 (v 33)) (m 202874246 (v 34)))))))))))))))))))
def F800 (z:Site74) : Prop := holds (coords z) R800
def R801 : R := (q (a (k 804905810919424) (a (m (-57498643) (v 1)) (a (m (-540250782) (v 4)) (a (m 5093022774 (v 5)) (a (m 4842262512 (v 6)) (a (m 2530222014 (v 7)) (a (m (-3544084980) (v 11)) (a (m (-513782281) (v 18)) (a (m (-1535236198) (v 22)) (a (m 962406271 (v 23)) (a (m (-1502657452) (v 25)) (a (m 767617999 (v 26)) (a (m (-4195087993) (v 27)) (a (m (-3513088182) (v 31)) (a (m (-2733838471) (v 32)) (m 3104216793 (v 33))))))))))))))))))
def F801 (z:Site74) : Prop := holds (coords z) R801
def R802 : R := (q (a (k 809278880730624) (a (m (-57719568) (v 1)) (a (m (-181520602) (v 4)) (a (m 3898135986 (v 5)) (a (m 6160809894 (v 6)) (a (m 2575684116 (v 7)) (a (m (-10000) (v 11)) (a (m (-91934256) (v 15)) (a (m (-345170709) (v 18)) (a (m (-632110452) (v 22)) (a (m (-865298834) (v 23)) (a (m (-1885342698) (v 25)) (a (m 771778808 (v 26)) (a (m (-926523838) (v 27)) (a (m (-3278084966) (v 31)) (a (m (-2819424702) (v 32)) (a (m 3157870652 (v 33)) (m (-67657024) (v 36))))))))))))))))))))
def F802 (z:Site74) : Prop := holds (coords z) R802
def R803 : R := (q (a (k 811232428065792) (a (m (-57943804) (v 1)) (a (m (-174810354) (v 4)) (a (m 3909413608 (v 5)) (a (m 6269340112 (v 6)) (a (m 2588017094 (v 7)) (a (m (-10000) (v 11)) (a (m (-91562958) (v 15)) (a (m (-346573513) (v 18)) (a (m (-628249488) (v 22)) (a (m 693115028 (v 23)) (a (m (-1894870068) (v 25)) (a (m (-2356798162) (v 26)) (a (m (-924301962) (v 27)) (a (m (-3230583374) (v 31)) (a (m (-2835266974) (v 32)) (a (m 3172858026 (v 33)) (m (-72382004) (v 36))))))))))))))))))))
def F803 (z:Site74) : Prop := holds (coords z) R803
def R804 : R := (q (a (k 812131074541568) (a (m (-57946534) (v 1)) (a (m (-179595084) (v 4)) (a (m 3908619366 (v 5)) (a (m 6270662026 (v 6)) (a (m 2588167312 (v 7)) (a (m (-10000) (v 11)) (a (m (-91148492) (v 15)) (a (m (-344122791) (v 18)) (a (m (-632206472) (v 22)) (a (m 688213584 (v 23)) (a (m (-1899921730) (v 25)) (a (m (-2347607057) (v 26)) (a (m (-928741841) (v 27)) (a (m (-3230004796) (v 31)) (a (m (-2263158118) (v 32)) (a (m 3173040574 (v 33)) (m (-74086276) (v 36))))))))))))))))))))
def F804 (z:Site74) : Prop := holds (coords z) R804
def R805 : R := (q (a (k 833444627580928) (a (m (-59199500) (v 1)) (a (m (-699069398) (v 4)) (a (m 3573950246 (v 5)) (a (m 6877096910 (v 6)) (a (m 2657080368 (v 7)) (a (m (-4397252858) (v 11)) (a (m (-59461142) (v 15)) (a (m (-458434939) (v 18)) (a (m 916837878 (v 23)) (a (m (-1740210490) (v 25)) (a (m 616345644 (v 26)) (a (m (-4190231890) (v 27)) (a (m (-2964579904) (v 31)) (a (m (-2923981886) (v 32)) (a (m 3256785598 (v 33)) (m (-88389776) (v 36)))))))))))))))))))
def F805 (z:Site74) : Prop := holds (coords z) R805
def R806 : R := (q (a (k 836254270816320) (a (m (-57967724) (v 1)) (a (m (-178175144) (v 4)) (a (m 3909734944 (v 5)) (a (m 6280917596 (v 6)) (a (m 2589332718 (v 7)) (a (m (-10000) (v 11)) (a (m (-36436594) (v 13)) (a (m (-35415542) (v 15)) (a (m (-374834672) (v 18)) (a (m (-570732882) (v 22)) (a (m (-4428964094) (v 23)) (a (m (-1839663374) (v 25)) (a (m 797510405 (v 26)) (a (m 6220754409 (v 27)) (a (m (-3225516130) (v 31)) (a (m (-2264655134) (v 32)) (m 3174456806 (v 33))))))))))))))))))))
def F806 (z:Site74) : Prop := holds (coords z) R806
def R807 : R := (q (a (k 842714984263680) (a (m (-55003890) (v 1)) (a (m (-249863370) (v 4)) (a (m 4143518006 (v 5)) (a (m 6502664590 (v 6)) (a (m 2702362280 (v 7)) (a (m (-10000) (v 11)) (a (m (-51279034) (v 15)) (a (m (-308905305) (v 18)) (a (m (-823345116) (v 22)) (a (m 617778612 (v 23)) (a (m (-2084551670) (v 25)) (a (m 803675100 (v 26)) (a (m (-4123783994) (v 27)) (a (m (-3452274694) (v 31)) (a (m (-2356642502) (v 32)) (a (m 3412080210 (v 33)) (m (-105117888) (v 36))))))))))))))))))))
def F807 (z:Site74) : Prop := holds (coords z) R807
def R808 : R := (q (a (k 849102544830464) (a (m (-54426934) (v 1)) (a (m (-562835312) (v 4)) (a (m 5577603540 (v 5)) (a (m 5031706108 (v 6)) (a (m 2676289842 (v 7)) (a (m (-3945648550) (v 11)) (a (m (-640883560) (v 18)) (a (m (-1619546578) (v 22)) (a (m 932307890 (v 23)) (a (m (-1394522722) (v 25)) (a (m 809767289 (v 26)) (a (m (-4068905791) (v 27)) (a (m 25163120 (v 30)) (a (m (-4035740944) (v 31)) (a (m (-2472530182) (v 32)) (a (m 4644487010 (v 33)) (m (-25163120) (v 34))))))))))))))))))))
def F808 (z:Site74) : Prop := holds (coords z) R808
def R809 : R := (q (a (k 850767617612800) (a (m (-55813552) (v 1)) (a (m (-55662460) (v 4)) (a (m 3926847788 (v 5)) (a (m 6894541064 (v 6)) (a (m 2746893698 (v 7)) (a (m (-10000) (v 11)) (a (m (-97313834) (v 13)) (a (m (-9580906) (v 15)) (a (m (-337863939) (v 18)) (a (m (-504226212) (v 22)) (a (m 675695878 (v 23)) (a (m (-2071165820) (v 25)) (a (m 811300405 (v 26)) (a (m (-4233857981) (v 27)) (a (m (-3280757892) (v 31)) (a (m (-2413845130) (v 32)) (m 3466196002 (v 33))))))))))))))))))))
def F809 (z:Site74) : Prop := holds (coords z) R809
def R810 : R := (q (a (k 856398077362176) (a (m (-50086300) (v 1)) (a (m (-255566246) (v 4)) (a (m 4296874642 (v 5)) (a (m 6042277678 (v 6)) (a (m 2753005222 (v 7)) (a (m (-20) (v 11)) (a (m (-49914638) (v 15)) (a (m (-342762827) (v 18)) (a (m (-858343766) (v 22)) (a (m 685511612 (v 23)) (a (m (-2067479568) (v 25)) (a (m 816714851 (v 26)) (a (m (-4255217643) (v 27)) (a (m (-3576452390) (v 31)) (a (m (-3547393030) (v 32)) (a (m 3331978424 (v 33)) (m (-108630066) (v 36))))))))))))))))))))
def F810 (z:Site74) : Prop := holds (coords z) R810
def R811 : R := (q (a (k 857407587614720) (a (m (-50054502) (v 1)) (a (m (-262059844) (v 4)) (a (m 4306052944 (v 5)) (a (m 6026887840 (v 6)) (a (m 2751256376 (v 7)) (a (m (-3257645070) (v 11)) (a (m (-50752822) (v 15)) (a (m (-345922992) (v 18)) (a (m (-862950584) (v 22)) (a (m 691831944 (v 23)) (a (m (-2059410392) (v 25)) (a (m 817677595 (v 26)) (a (m (-4260751875) (v 27)) (a (m (-3583188224) (v 31)) (a (m (-3545146558) (v 32)) (a (m 3329853180 (v 33)) (m (-105221734) (v 36))))))))))))))))))))
def F811 (z:Site74) : Prop := holds (coords z) R811
def R812 : R := (q (a (k 857889019126528) (a (m (-49950660) (v 1)) (a (m (-272798768) (v 4)) (a (m 4347582068 (v 5)) (a (m 5976627572 (v 6)) (a (m 2745544982 (v 7)) (a (m (-3487962892) (v 11)) (a (m (-57279334) (v 15)) (a (m (-363839649) (v 18)) (a (m (-874357788) (v 22)) (a (m 727665258 (v 23)) (a (m (-2017865684) (v 25)) (a (m 818136668 (v 26)) (a (m (-4291332868) (v 27)) (a (m (-3605186178) (v 31)) (a (m (-3537810014) (v 32)) (a (m 3487902872 (v 33)) (m (-81535618) (v 36))))))))))))))))))))
def F812 (z:Site74) : Prop := holds (coords z) R812
def R813 : R := (q (a (k 858381501049344) (a (m (-50102308) (v 1)) (a (m (-577584192) (v 4)) (a (m 3996198336 (v 5)) (a (m 6050025724 (v 6)) (a (m 2753885682 (v 7)) (a (m (-4014929686) (v 11)) (a (m (-52028378) (v 13)) (a (m (-11970460) (v 15)) (a (m (-549333572) (v 18)) (a (m (-143645510) (v 22)) (a (m 1098653102 (v 23)) (a (m (-1655218538) (v 25)) (a (m 662497803 (v 26)) (a (m (-4515022545) (v 27)) (a (m (-3573061218) (v 31)) (a (m (-3548524020) (v 32)) (a (m 3333048382 (v 33)) (m (-73718412) (v 36)))))))))))))))))))))
def F813 (z:Site74) : Prop := holds (coords z) R813
def R814 : R := (q (a (k 871683768189952) (a (m (-56460832) (v 1)) (a (m (-839978136) (v 4)) (a (m 3753995974 (v 5)) (a (m 7207975174 (v 6)) (a (m 2782519180 (v 7)) (a (m (-4855597112) (v 11)) (a (m (-69808288) (v 15)) (a (m (-485738397) (v 18)) (a (m 971444792 (v 23)) (a (m (-1811042386) (v 25)) (a (m 621851840 (v 26)) (a (m (-4375783810) (v 27)) (a (m (-3143599304) (v 31)) (a (m (-2459648068) (v 32)) (a (m 3390307912 (v 33)) (m (-65250940) (v 36)))))))))))))))))))
def F814 (z:Site74) : Prop := holds (coords z) R814
def R815 : R := (q (a (k 872976096827904) (a (m (-51805694) (v 1)) (a (m (-50272808) (v 4)) (a (m 4189713298 (v 5)) (a (m 6874118810 (v 6)) (a (m 2847551358 (v 7)) (a (m (-10000) (v 11)) (a (m (-88349726) (v 13)) (a (m (-16210584) (v 15)) (a (m (-397118013) (v 18)) (a (m (-547925914) (v 22)) (a (m 794204026 (v 23)) (a (m (-2053315332) (v 25)) (a (m 832521320 (v 26)) (a (m (-4474244704) (v 27)) (a (m (-3668750662) (v 31)) (a (m (-3668750662) (v 32)) (m 3446882022 (v 33))))))))))))))))))))
def F815 (z:Site74) : Prop := holds (coords z) R815
def R816 : R := (q (a (k 876849527933056) (a (m (-54953054) (v 1)) (a (m (-282502004) (v 4)) (a (m 4158268990 (v 5)) (a (m 6478059862 (v 6)) (a (m 2699566288 (v 7)) (a (m (-10000) (v 11)) (a (m (-69821570) (v 15)) (a (m (-360745012) (v 18)) (a (m (-737212678) (v 22)) (a (m (-4677610554) (v 23)) (a (m (-1978076264) (v 25)) (a (m 836226433 (v 26)) (a (m 6540918411 (v 27)) (a (m (-3463043712) (v 31)) (a (m (-2353050922) (v 32)) (m 3408682444 (v 33)))))))))))))))))))
def F816 (z:Site74) : Prop := holds (coords z) R816
def R817 : R := (q (a (k 880224724165120) (a (m (-50843582) (v 1)) (a (m (-307426756) (v 4)) (a (m 4613097058 (v 5)) (a (m 6415618050 (v 6)) (a (m 2794635786 (v 7)) (a (m (-3399746112) (v 11)) (a (m (-87147102) (v 15)) (a (m (-448730729) (v 18)) (a (m (-920999814) (v 22)) (a (m 897429460 (v 23)) (a (m (-1897174328) (v 25)) (a (m 839447468 (v 26)) (a (m (-4531480716) (v 27)) (a (m (-3866799778) (v 31)) (a (m (-3600773886) (v 32)) (a (m 3382582886 (v 33)) (m (-72045656) (v 36))))))))))))))))))))
def F817 (z:Site74) : Prop := holds (coords z) R817
def R818 : R := (q (a (k 881045961441280) (a (m (-52345680) (v 1)) (a (m (-446479740) (v 4)) (a (m 6218291978 (v 5)) (a (m 5335306002 (v 6)) (a (m 2967703394 (v 7)) (a (m (-760041308) (v 18)) (a (m (-1730505968) (v 22)) (a (m 954295274 (v 23)) (a (m (-1447620778) (v 25)) (a (m 840230905 (v 26)) (a (m (-4196442231) (v 27)) (a (m 7246824 (v 30)) (a (m (-4738588434) (v 31)) (a (m (-3827895998) (v 32)) (a (m 3591176004 (v 33)) (m (-7246824) (v 34)))))))))))))))))))
def F818 (z:Site74) : Prop := holds (coords z) R818
def R819 : R := (q (a (k 881540205051904) (a (m (-57068678) (v 1)) (a (m (-676885016) (v 4)) (a (m 3591180724 (v 5)) (a (m 7502171956 (v 6)) (a (m 2815950632 (v 7)) (a (m (-601700848) (v 11)) (a (m (-37604724) (v 15)) (a (m (-342288099) (v 18)) (a (m (-90653894) (v 22)) (a (m (-693509098) (v 23)) (a (m (-2131374434) (v 25)) (a (m 836195211 (v 26)) (a (m (-1580551449) (v 27)) (a (m (-3014835024) (v 31)) (a (m (-2502592290) (v 32)) (m 3430934724 (v 33)))))))))))))))))))
def F819 (z:Site74) : Prop := holds (coords z) R819
def R820 : R := (q (a (k 892919815533952) (a (m (-51758470) (v 1)) (a (m (-397490180) (v 4)) (a (m 4374892772 (v 5)) (a (m 6858424400 (v 6)) (a (m 2844954690 (v 7)) (a (m (-3314341448) (v 11)) (a (m (-38578308) (v 13)) (a (m (-13139344) (v 15)) (a (m (-610809257) (v 18)) (a (m (-308319568) (v 22)) (a (m 1221586514 (v 23)) (a (m (-1623336176) (v 25)) (a (m 735816419 (v 26)) (a (m (-4802325623) (v 27)) (a (m (-3672991948) (v 31)) (a (m (-3665410804) (v 32)) (a (m 3443731790 (v 33)) (m (-90641296) (v 36)))))))))))))))))))))
def F820 (z:Site74) : Prop := holds (coords z) R820
def R821 : R := (q (a (k 898918872339456) (a (m (-52564388) (v 1)) (a (m (-75321052) (v 4)) (a (m 4158535916 (v 5)) (a (m 7241326208 (v 6)) (a (m 2889279472 (v 7)) (a (m (-5778504944) (v 11)) (a (m (-30595160) (v 13)) (a (m (-57832526) (v 15)) (a (m (-359080969) (v 18)) (a (m (-551094506) (v 22)) (a (m 718129938 (v 23)) (a (m (-2171117534) (v 25)) (a (m 857219675 (v 26)) (a (m (-4464597085) (v 27)) (a (m (-3508031038) (v 31)) (a (m (-3722352322) (v 32)) (m 3497591164 (v 33))))))))))))))))))))
def F821 (z:Site74) : Prop := holds (coords z) R821
def R822 : R := (q (a (k 899293194301440) (a (m (-52628028) (v 1)) (a (m (-568712038) (v 4)) (a (m 4141391906 (v 5)) (a (m 7272128234 (v 6)) (a (m 2892779702 (v 7)) (a (m (-2323822352) (v 11)) (a (m (-51625448) (v 13)) (a (m (-10295934) (v 15)) (a (m (-562530500) (v 18)) (a (m (-123551204) (v 22)) (a (m 1125029000 (v 23)) (a (m (-1767718702) (v 25)) (a (m (-2631020985) (v 26)) (a (m (-1386755717) (v 27)) (a (m (-3494549586) (v 31)) (a (m (-3726848526) (v 32)) (a (m 3501844738 (v 33)) (m (-91436532) (v 36)))))))))))))))))))))
def F822 (z:Site74) : Prop := holds (coords z) R822
def R823 : R := (q (a (k 915951373960464) (a (m (-52364543) (v 1)) (a (m (-205291602) (v 4)) (a (m 4542724441 (v 5)) (a (m 6139569473 (v 6)) (a (m 2878215062 (v 7)) (a (m (-721773751) (v 11)) (a (m (-57406570) (v 15)) (a (m (-455411028) (v 18)) (a (m (-753687323) (v 22)) (a (m (-415053440) (v 23)) (a (m (-1967393006) (v 25)) (a (m 873517477 (v 26)) (a (m (-2010803603) (v 27)) (a (m (-4158180365) (v 31)) (a (m (-3708783597) (v 32)) (m 3483441227 (v 33)))))))))))))))))))
def F823 (z:Site74) : Prop := holds (coords z) R823
def R824 : R := (q (a (k 1008298718719136) (a (m (-157869042) (v 4)) (a (m 5856740848 (v 5)) (a (m 7587294352 (v 6)) (a (m 3361008800 (v 7)) (a (m (-2947171680) (v 11)) (a (m (-22450579) (v 13)) (a (m (-29457446) (v 15)) (a (m (-900454110) (v 18)) (a (m (-694823828) (v 22)) (a (m 1800908220 (v 23)) (a (m (-1560100580) (v 25)) (a (m 894233649 (v 26)) (a (m (-6056150669) (v 27)) (a (m (-2495732048) (v 31)) (a (m (-2495732048) (v 32)) (a (m 6722017600 (v 33)) (m (-68781715) (v 36))))))))))))))))))))
def F824 (z:Site74) : Prop := holds (coords z) R824
def R825 : R := (q (a (k 1042223808380928) (a (m (-55184422) (v 1)) (a (m (-636144726) (v 4)) (a (m 6768502210 (v 5)) (a (m 6590192142 (v 6)) (a (m 3339679588 (v 7)) (a (m (-5062261458) (v 11)) (a (m (-720463233) (v 18)) (a (m (-1987896156) (v 22)) (a (m 1440894464 (v 23)) (a (m (-1898753122) (v 25)) (a (m 993942078 (v 26)) (a (m (-5774484128) (v 27)) (a (m 67101218 (v 30)) (a (m (-3428825020) (v 31)) (a (m (-3167097218) (v 32)) (a (m 6679289172 (v 33)) (m (-67101218) (v 34))))))))))))))))))))
def F825 (z:Site74) : Prop := holds (coords z) R825
def R826 : R := (q (a (k 1101327033039360) (a (m (-638515140) (v 4)) (a (m 6000023999 (v 5)) (a (m 8746213685 (v 6)) (a (m 3686562421 (v 7)) (a (m (-5000) (v 11)) (a (m (-35473063) (v 15)) (a (m (-815884036) (v 18)) (a (m (-681693506) (v 22)) (a (m (-807620644) (v 23)) (a (m (-2054794349) (v 25)) (a (m 1050304549 (v 26)) (a (m (-1489857610) (v 27)) (a (m 81080829 (v 30)) (a (m (-5364728585) (v 31)) (a (m (-4681786279) (v 32)) (a (m 4504698101 (v 33)) (m (-81080829) (v 34))))))))))))))))))))
def F826 (z:Site74) : Prop := holds (coords z) R826
def R827 : R := (q (a (k 1244996177779008) (a (m (-81033752) (v 4)) (a (m 7165537734 (v 5)) (a (m 9572407626 (v 6)) (a (m 4184492340 (v 7)) (a (m (-2652741412) (v 11)) (a (m (-86626068) (v 15)) (a (m (-916938091) (v 18)) (a (m (-1147169212) (v 22)) (a (m 1833844182 (v 23)) (a (m (-2350616158) (v 25)) (a (m 1187317362 (v 26)) (a (m (-7205621884) (v 27)) (a (m (-6084099636) (v 31)) (a (m (-5314122306) (v 32)) (m 5113110978 (v 33))))))))))))))))))
def F827 (z:Site74) : Prop := holds (coords z) R827
def R828 : R := (q (a (k 2010665600073856) (a (m (-134983922) (v 1)) (a (m (-681465328) (v 4)) (a (m 10160834476 (v 5)) (a (m 15147090624 (v 6)) (a (m 6398296630 (v 7)) (a (m (-6066596250) (v 11)) (a (m (-141356074) (v 15)) (a (m (-847840659) (v 18)) (a (m (-2066856528) (v 22)) (a (m 1695649318 (v 23)) (a (m (-4702615312) (v 25)) (a (m 1917519997 (v 26)) (a (m (-10011433945) (v 27)) (a (m 25574266 (v 30)) (a (m (-8232689570) (v 31)) (a (m (-7185236874) (v 32)) (a (m 7832697130 (v 33)) (a (m (-25574266) (v 34)) (m (-163378588) (v 36))))))))))))))))))))))
def F828 (z:Site74) : Prop := holds (coords z) R828
def R829 : R := (q (a (k 2012359267167296) (a (m (-52339180) (v 1)) (a (m (-2304739433) (v 4)) (a (m 10171790293 (v 5)) (a (m 16785605739 (v 6)) (a (m 6739349108 (v 7)) (a (m (-120) (v 11)) (a (m (-184379155) (v 15)) (a (m (-1537290463) (v 18)) (a (m (-357860259) (v 22)) (a (m (-533301819) (v 23)) (a (m (-3664768182) (v 25)) (a (m 1365986974 (v 26)) (a (m (-3964151518) (v 27)) (a (m 495001128 (v 30)) (a (m (-7169639453) (v 31)) (a (m (-3000) (v 32)) (a (m 13478694416 (v 33)) (m (-495001128) (v 34)))))))))))))))))))))
def F829 (z:Site74) : Prop := holds (coords z) R829
def R830 : R := (q (a (k 2012713759115264) (a (m (-52339180) (v 1)) (a (m (-2304739433) (v 4)) (a (m 10171790293 (v 5)) (a (m 16785605739 (v 6)) (a (m 6739349108 (v 7)) (a (m (-120) (v 11)) (a (m (-184379155) (v 15)) (a (m (-1537290463) (v 18)) (a (m (-357860259) (v 22)) (a (m (-533301819) (v 23)) (a (m (-3664768182) (v 25)) (a (m 1365986974 (v 26)) (a (m (-3964151518) (v 27)) (a (m 495001128 (v 30)) (a (m (-7169639453) (v 31)) (a (m (-3000) (v 32)) (a (m 13478694416 (v 33)) (m (-495001128) (v 34)))))))))))))))))))))
def F830 (z:Site74) : Prop := holds (coords z) R830
def R831 : R := (q (a (k 2141091458987008) (a (m (-131174520) (v 4)) (a (m 12296476910 (v 5)) (a (m 16458014410 (v 6)) (a (m 7188623030 (v 7)) (a (m (-4593030528) (v 11)) (a (m (-146306444) (v 15)) (a (m (-1579597192) (v 18)) (a (m (-1948659496) (v 22)) (a (m 3159193584 (v 23)) (a (m (-4029428646) (v 25)) (a (m 2041853979 (v 26)) (a (m (-12389669793) (v 27)) (a (m (-10124562094) (v 31)) (a (m (-9061500858) (v 32)) (m 8896316606 (v 33))))))))))))))))))
def F831 (z:Site74) : Prop := holds (coords z) R831
def R832 : R := (q (a (k 2141143829604352) (a (m (-131174520) (v 4)) (a (m 12296476910 (v 5)) (a (m 16458014410 (v 6)) (a (m 7188623030 (v 7)) (a (m (-4593030528) (v 11)) (a (m (-146306444) (v 15)) (a (m (-1579597192) (v 18)) (a (m (-1948659496) (v 22)) (a (m 3159193584 (v 23)) (a (m (-4029428646) (v 25)) (a (m 2041853979 (v 26)) (a (m (-12389669793) (v 27)) (a (m (-10124562094) (v 31)) (a (m (-9061500858) (v 32)) (m 8896316606 (v 33))))))))))))))))))
def F832 (z:Site74) : Prop := holds (coords z) R832
def R833 : R := (q (a (k 2141458053308416) (a (m (-131174520) (v 4)) (a (m 12296476910 (v 5)) (a (m 16458014410 (v 6)) (a (m 7188623030 (v 7)) (a (m (-4593030528) (v 11)) (a (m (-146306444) (v 15)) (a (m (-1579597192) (v 18)) (a (m (-1948659496) (v 22)) (a (m 3159193584 (v 23)) (a (m (-4029428646) (v 25)) (a (m 2041853979 (v 26)) (a (m (-12389669793) (v 27)) (a (m (-10124562094) (v 31)) (a (m (-9061500858) (v 32)) (m 8896316606 (v 33))))))))))))))))))
def F833 (z:Site74) : Prop := holds (coords z) R833
def R834 : R := (q (a (k 2168426133661472) (a (m (-1315859082) (v 4)) (a (m 11448797270 (v 5)) (a (m 13797668082 (v 6)) (a (m 6898838042 (v 7)) (a (m (-4967150350) (v 11)) (a (m (-113316330) (v 13)) (a (m (-30663988) (v 15)) (a (m (-1772579655) (v 18)) (a (m (-1004799918) (v 22)) (a (m 3545127310 (v 23)) (a (m (-3353678732) (v 25)) (a (m 1728019010 (v 26)) (a (m (-12171952362) (v 27)) (a (m (-10000006000) (v 31)) (a (m (-8830477734) (v 32)) (a (m 8347549310 (v 33)) (m (-17206156) (v 36))))))))))))))))))))
def F834 (z:Site74) : Prop := holds (coords z) R834
def R835 : R := (q (a (k 2201943067502080) (a (m (-1285995994) (v 4)) (a (m 12000001200 (v 5)) (a (m 17486041016 (v 6)) (a (m 7371510754 (v 7)) (a (m (-240) (v 11)) (a (m (-71444222) (v 15)) (a (m (-1685645624) (v 18)) (a (m (-1257199198) (v 22)) (a (m (-1549737472) (v 23)) (a (m (-4000219506) (v 25)) (a (m 2099912147 (v 26)) (a (m (-3000656709) (v 27)) (a (m (-10755048710) (v 31)) (a (m (-9376604196) (v 32)) (m 8989580710 (v 33))))))))))))))))))
def F835 (z:Site74) : Prop := holds (coords z) R835
def R836 : R := (q (a (k 2201968645065728) (a (m (-1285995994) (v 4)) (a (m 12000001200 (v 5)) (a (m 17486041016 (v 6)) (a (m 7371510754 (v 7)) (a (m (-240) (v 11)) (a (m (-71444222) (v 15)) (a (m (-1685645624) (v 18)) (a (m (-1257199198) (v 22)) (a (m (-1549737472) (v 23)) (a (m (-4000219506) (v 25)) (a (m 2099912147 (v 26)) (a (m (-3000656709) (v 27)) (a (m (-10755048710) (v 31)) (a (m (-9376604196) (v 32)) (m 8989580710 (v 33))))))))))))))))))
def F836 (z:Site74) : Prop := holds (coords z) R836
def R837 : R := (q (a (k 2202019800193024) (a (m (-1285995994) (v 4)) (a (m 12000001200 (v 5)) (a (m 17486041016 (v 6)) (a (m 7371510754 (v 7)) (a (m (-240) (v 11)) (a (m (-71444222) (v 15)) (a (m (-1685645624) (v 18)) (a (m (-1257199198) (v 22)) (a (m (-1549737472) (v 23)) (a (m (-4000219506) (v 25)) (a (m 2099912147 (v 26)) (a (m (-3000656709) (v 27)) (a (m (-10755048710) (v 31)) (a (m (-9376604196) (v 32)) (m 8989580710 (v 33))))))))))))))))))
def F837 (z:Site74) : Prop := holds (coords z) R837
def R838 : R := (q (a (k 2248897735803520) (a (m (-2413473994) (v 4)) (a (m 12000048002 (v 5)) (a (m 18070009102 (v 6)) (a (m 7517520276 (v 7)) (a (m (-10000) (v 11)) (a (m (-193077920) (v 15)) (a (m (-1879380069) (v 18)) (a (m (-723767588) (v 22)) (a (m (-586542006) (v 23)) (a (m (-3758760138) (v 25)) (a (m 1565477045 (v 26)) (a (m (-4151153171) (v 27)) (a (m 322010298 (v 30)) (a (m (-11096256728) (v 31)) (a (m (-9546949638) (v 32)) (a (m 9185837290 (v 33)) (m (-322010298) (v 34))))))))))))))))))))
def F838 (z:Site74) : Prop := holds (coords z) R838
def R839 : R := (q (a (k 2548352260505600) (a (m (-1192652084) (v 4)) (a (m 18340710928 (v 5)) (a (m (-7184953556156) (v 6)) (a (m 8164993072 (v 7)) (a (m (-10000) (v 11)) (a (m (-2475753207) (v 18)) (a (m (-4860608200) (v 22)) (a (m (-2407378958) (v 23)) (a (m (-3577089900) (v 25)) (a (m 2430298100 (v 26)) (a (m (-1192630084) (v 27)) (a (m (-363603242) (v 30)) (a (m (-18341890468) (v 31)) (a (m (-8260482606) (v 32)) (a (m 12310337786 (v 33)) (m 363603242 (v 34)))))))))))))))))))
def F839 (z:Site74) : Prop := holds (coords z) R839
def R840 : R := (q (a (k 2620647220969472) (a (m (-1246265840) (v 4)) (a (m 18748999984 (v 5)) (a (m 16254039816 (v 6)) (a (m 8750765950 (v 7)) (a (m (-10000) (v 11)) (a (m (-2499867070) (v 18)) (a (m (-4998499894) (v 22)) (a (m 2504733970 (v 23)) (a (m (-3751031810) (v 25)) (a (m 2499243947 (v 26)) (a (m (-11259743697) (v 27)) (a (m (-14229001038) (v 31)) (a (m (-11113127932) (v 32)) (m 10692776988 (v 33)))))))))))))))))
def F840 (z:Site74) : Prop := holds (coords z) R840
def R841 : R := (q (a (k 2627929505792000) (a (m (-1258703206) (v 4)) (a (m 18816787584 (v 5)) (a (m 16247427192 (v 6)) (a (m 8766053894 (v 7)) (a (m (-240) (v 11)) (a (m (-2519177770) (v 18)) (a (m (-5012378150) (v 22)) (a (m (-2443018160) (v 23)) (a (m (-3727698354) (v 25)) (a (m 2506188875 (v 26)) (a (m (-1347850909) (v 27)) (a (m (-14267915394) (v 31)) (a (m (-11132582702) (v 32)) (m 10711495906 (v 33)))))))))))))))))
def F841 (z:Site74) : Prop := holds (coords z) R841
def R842 : R := (q (a (k 2854122357984288) (a (m (-73905548) (v 1)) (a (m (-666492052) (v 4)) (a (m 15453530264 (v 5)) (a (m 19785706848 (v 6)) (a (m 9061865406 (v 7)) (a (m (-10000) (v 11)) (a (m (-271909488) (v 15)) (a (m (-1905129942) (v 18)) (a (m (-2581404974) (v 22)) (a (m (-2424765270) (v 23)) (a (m (-5251605522) (v 25)) (a (m 2721898393 (v 26)) (a (m (-3123973375) (v 27)) (a (m 454659936 (v 30)) (a (m (-11888679658) (v 31)) (a (m (-11888679658) (v 32)) (a (m 10791040188 (v 33)) (m (-454659936) (v 34)))))))))))))))))))))
def F842 (z:Site74) : Prop := holds (coords z) R842
def R843 : R := (q (a (k 3042194771299712) (a (m (-633071294) (v 4)) (a (m 18801891136 (v 5)) (a (m (-177958006880) (v 6)) (a (m 10210971264 (v 7)) (a (m (-14804005678) (v 11)) (a (m (-269616170) (v 15)) (a (m (-2498004044) (v 18)) (a (m (-3594911784) (v 22)) (a (m 4996007288 (v 23)) (a (m (-5214963176) (v 25)) (a (m 2799597551 (v 26)) (a (m (-18006575303) (v 27)) (a (m (-23139246506) (v 31)) (a (m (-1569626254) (v 32)) (a (m 20421934928 (v 33)) (m (-146373884) (v 36)))))))))))))))))))
def F843 (z:Site74) : Prop := holds (coords z) R843
def R844 : R := (q (a (k 3051175570588672) (a (m (-1769494220) (v 4)) (a (m 16943087612 (v 5)) (a (m (-176099203356) (v 6)) (a (m 10210971264 (v 7)) (a (m (-13334520704) (v 11)) (a (m (-98305234) (v 15)) (a (m (-2379629865) (v 18)) (a (m (-1972856618) (v 22)) (a (m 4759258930 (v 23)) (a (m (-5451711534) (v 25)) (a (m 2909814070 (v 26)) (a (m (-17880043464) (v 27)) (a (m (-23139246506) (v 31)) (a (m (-1569626254) (v 32)) (m 20421934928 (v 33))))))))))))))))))
def F844 (z:Site74) : Prop := holds (coords z) R844
def R845 : R := (q (a (k 3087727779602816) (a (m (-637184068) (v 4)) (a (m 18827606442 (v 5)) (a (m (-57983722186) (v 6)) (a (m 10210971264 (v 7)) (a (m (-13993465322) (v 11)) (a (m (-275523040) (v 15)) (a (m (-2589478744) (v 18)) (a (m (-3437677690) (v 22)) (a (m 5178956688 (v 23)) (a (m (-5032013776) (v 25)) (a (m 2627971899 (v 26)) (a (m (-18017899051) (v 27)) (a (m (-23206757054) (v 31)) (a (m (-1603381528) (v 32)) (a (m 20421934928 (v 33)) (m (-39495150) (v 36)))))))))))))))))))
def F845 (z:Site74) : Prop := holds (coords z) R845
def R846 : R := (q (a (k 3171059454967808) (a (m (-411447546) (v 1)) (a (m (-2346015690) (v 4)) (a (m 18584098460 (v 5)) (a (m 19565816556 (v 6)) (a (m 9750617742 (v 7)) (a (m (-80000000240) (v 11)) (a (m (-1392582201) (v 18)) (a (m (-6048316316) (v 22)) (a (m 2785163602 (v 23)) (a (m (-6965453340) (v 25)) (a (m 3024157958 (v 26)) (a (m (-15559938502) (v 27)) (a (m (-10732412830) (v 31)) (a (m (-6000) (v 32)) (m 12665079200 (v 33))))))))))))))))))
def F846 (z:Site74) : Prop := holds (coords z) R846
def R847 : R := (q (a (k 3185145598253952) (a (m (-1365321160) (v 4)) (a (m 17376694160 (v 5)) (a (m 23191526504 (v 6)) (a (m 10142055366 (v 7)) (a (m (-240) (v 11)) (a (m (-75851176) (v 15)) (a (m (-2499618374) (v 18)) (a (m (-2235402046) (v 22)) (a (m (-18428656448) (v 23)) (a (m (-5142818618) (v 25)) (a (m 3037579607 (v 26)) (a (m 28676914671 (v 27)) (a (m 1571891632 (v 30)) (a (m (-23203213784) (v 31)) (a (m (-1599670738) (v 32)) (a (m 20284103134 (v 33)) (m (-1571891632) (v 34))))))))))))))))))))
def F847 (z:Site74) : Prop := holds (coords z) R847
def R848 : R := (q (a (k 3455386994378016) (a (m (-2476788654) (v 4)) (a (m 18110587112 (v 5)) (a (m 25594214808 (v 6)) (a (m 10926200480 (v 7)) (a (m (-13793751774) (v 11)) (a (m (-211257656) (v 13)) (a (m (-54644012) (v 15)) (a (m (-2576237525) (v 18)) (a (m (-2031911582) (v 22)) (a (m 4278212514 (v 23)) (a (m (-5773725430) (v 25)) (a (m 2661537436 (v 26)) (a (m (-16991687894) (v 27)) (a (m (-7184387192) (v 31)) (a (m (-7184387192) (v 32)) (m 19999999400 (v 33)))))))))))))))))))
def F848 (z:Site74) : Prop := holds (coords z) R848
def R849 : R := (q (a (k 3455713397440512) (a (m (-38243561) (v 1)) (a (m (-1701811832) (v 4)) (a (m 24523310567 (v 5)) (a (m 21674434921 (v 6)) (a (m 11549436852 (v 7)) (a (m (-3132121037) (v 18)) (a (m (-6709631641) (v 22)) (a (m (-3439504119) (v 23)) (a (m (-5285194778) (v 25)) (a (m 3295625112 (v 26)) (a (m (-1701811652) (v 27)) (a (m 193488184 (v 30)) (a (m (-13178993633) (v 31)) (a (m (-9279409746) (v 32)) (a (m 23098862985 (v 33)) (m (-193488184) (v 34)))))))))))))))))))
def F849 (z:Site74) : Prop := holds (coords z) R849
def R850 : R := (q (a (k 3777379195243296) (a (m (-218259938) (v 1)) (a (m (-1977927156) (v 4)) (a (m 18933130190 (v 5)) (a (m 25591493842 (v 6)) (a (m 11996625574 (v 7)) (a (m (-7696007398) (v 11)) (a (m (-109884842) (v 15)) (a (m (-2234746599) (v 18)) (a (m (-2467011418) (v 22)) (a (m 4469461196 (v 23)) (a (m (-7527132376) (v 25)) (a (m 3602383924 (v 26)) (a (m (-20068438692) (v 27)) (a (m (-17331973618) (v 31)) (a (m (-15458453836) (v 32)) (m 14519226340 (v 33)))))))))))))))))))
def F850 (z:Site74) : Prop := holds (coords z) R850
def R851 : R := (q (a (k 3927517069146880) (a (m (-104026482) (v 1)) (a (m (-461740962) (v 4)) (a (m 23453515356 (v 5)) (a (m 30461222940 (v 6)) (a (m 13478684774 (v 7)) (a (m (-240) (v 11)) (a (m (-440233434) (v 15)) (a (m (-2862786722) (v 18)) (a (m (-4249257138) (v 22)) (a (m 5725572644 (v 23)) (a (m (-7753111330) (v 25)) (a (m (-15462156459) (v 26)) (a (m (-3742100159) (v 27)) (a (m 339711450 (v 30)) (a (m (-14569489618) (v 31)) (a (m (-6000) (v 32)) (a (m 26291590108 (v 33)) (a (m (-339711450) (v 34)) (m (-132483844) (v 36))))))))))))))))))))))
def F851 (z:Site74) : Prop := holds (coords z) R851
def R852 : R := (q (a (k 3965430723152896) (a (m (-154930316) (v 4)) (a (m 23067230550 (v 5)) (a (m (-369131008614) (v 6)) (a (m 13484061484 (v 7)) (a (m (-10000) (v 11)) (a (m (-275169244) (v 15)) (a (m (-2997079796) (v 18)) (a (m (-3589009474) (v 22)) (a (m 5994127592 (v 23)) (a (m (-7489901892) (v 25)) (a (m 3781685337 (v 26)) (a (m (-23259842413) (v 27)) (a (m (-54889440890) (v 31)) (a (m (-17444723444) (v 32)) (a (m 26968052968 (v 33)) (m (-18717096) (v 36)))))))))))))))))))
def F852 (z:Site74) : Prop := holds (coords z) R852
def R853 : R := (q (a (k 3998565463072256) (a (m (-199371850) (v 4)) (a (m 23136668338 (v 5)) (a (m (-369200446402) (v 6)) (a (m 13484061484 (v 7)) (a (m (-10286722144) (v 11)) (a (m (-275963594) (v 15)) (a (m (-3006147007) (v 18)) (a (m (-3640312840) (v 22)) (a (m 6012262014 (v 23)) (a (m (-7471767470) (v 25)) (a (m 3813284955 (v 26)) (a (m (-23309576453) (v 27)) (a (m (-54889440890) (v 31)) (a (m (-17444723444) (v 32)) (a (m 26968052968 (v 33)) (m (-18852716) (v 36)))))))))))))))))))
def F853 (z:Site74) : Prop := holds (coords z) R853
def R854 : R := (q (a (k 4028026010370304) (a (m (-2351865608) (v 4)) (a (m 21950746872 (v 5)) (a (m 30312935700 (v 6)) (a (m 13484030284 (v 7)) (a (m (-18187760940) (v 11)) (a (m (-130659200) (v 15)) (a (m (-3083557330) (v 18)) (a (m (-2299601928) (v 22)) (a (m 6167113860 (v 23)) (a (m (-7316915624) (v 25)) (a (m 3841380283 (v 26)) (a (m (-23492523627) (v 27)) (a (m (-8466722188) (v 31)) (a (m (-17385755386) (v 32)) (m 26968052968 (v 33))))))))))))))))))
def F854 (z:Site74) : Prop := holds (coords z) R854
def R855 : R := (q (a (k 4028072838627840) (a (m (-2351865608) (v 4)) (a (m 21950746872 (v 5)) (a (m 30312935700 (v 6)) (a (m 13484030284 (v 7)) (a (m (-18187760940) (v 11)) (a (m (-130659200) (v 15)) (a (m (-3083557330) (v 18)) (a (m (-2299601928) (v 22)) (a (m 6167113860 (v 23)) (a (m (-7316915624) (v 25)) (a (m 3841380283 (v 26)) (a (m (-23492523627) (v 27)) (a (m (-8466722188) (v 31)) (a (m (-17385755386) (v 32)) (m 26968052968 (v 33))))))))))))))))))
def F855 (z:Site74) : Prop := holds (coords z) R855
def R856 : R := (q (a (k 4028353808173056) (a (m (-2351865608) (v 4)) (a (m 21950746872 (v 5)) (a (m 30312935700 (v 6)) (a (m 13484030284 (v 7)) (a (m (-18187760940) (v 11)) (a (m (-130659200) (v 15)) (a (m (-3083557330) (v 18)) (a (m (-2299601928) (v 22)) (a (m 6167113860 (v 23)) (a (m (-7316915624) (v 25)) (a (m 3841380283 (v 26)) (a (m (-23492523627) (v 27)) (a (m (-8466722188) (v 31)) (a (m (-17385755386) (v 32)) (m 26968052968 (v 33))))))))))))))))))
def F856 (z:Site74) : Prop := holds (coords z) R856
def R857 : R := (q (a (k 4135285955756032) (a (m (-1918493000) (v 4)) (a (m 29649798214 (v 5)) (a (m (-74224311302) (v 6)) (a (m 13856371828 (v 7)) (a (m (-1498204654) (v 11)) (a (m (-3952997086) (v 18)) (a (m (-7887432214) (v 22)) (a (m 4031884256 (v 23)) (a (m (-5950377656) (v 25)) (a (m 3943716007 (v 26)) (a (m (-17957862175) (v 27)) (a (m (-43166142909) (v 31)) (a (m (-15793429186) (v 32)) (m 21165737236 (v 33)))))))))))))))))
def F857 (z:Site74) : Prop := holds (coords z) R857
def R858 : R := (q (a (k 4359351279026176) (a (m (-95707496) (v 1)) (a (m (-1875403068) (v 4)) (a (m 31753899614 (v 5)) (a (m 27416080674 (v 6)) (a (m 14792495272 (v 7)) (a (m (-240) (v 11)) (a (m (-4285009282) (v 18)) (a (m (-8391385778) (v 22)) (a (m (-4252237794) (v 23)) (a (m (-6222476708) (v 25)) (a (m 4157401351 (v 26)) (a (m (-1875402471) (v 27)) (a (m 1324658106 (v 30)) (a (m (-20884649892) (v 31)) (a (m (-1688508726) (v 32)) (a (m 27873171674 (v 33)) (m (-1324658106) (v 34))))))))))))))))))))
def F858 (z:Site74) : Prop := holds (coords z) R858
def R859 : R := (q (a (k 4461408776193536) (a (m (-2579062004) (v 4)) (a (m 24483132576 (v 5)) (a (m 35764389288 (v 6)) (a (m 15061883426 (v 7)) (a (m (-6625911864) (v 11)) (a (m (-145455590) (v 15)) (a (m (-3383300220) (v 18)) (a (m (-2654648710) (v 22)) (a (m 3385927636 (v 23)) (a (m (-8295282986) (v 25)) (a (m 4254682147 (v 26)) (a (m (-19321820405) (v 27)) (a (m (-12607258736) (v 31)) (a (m (-9466843764) (v 32)) (m 30078187760 (v 33))))))))))))))))))
def F859 (z:Site74) : Prop := holds (coords z) R859
def R860 : R := (q (a (k 4461457742433280) (a (m (-2579062004) (v 4)) (a (m 24483132576 (v 5)) (a (m 35764389288 (v 6)) (a (m 15061883426 (v 7)) (a (m (-6625911864) (v 11)) (a (m (-145455590) (v 15)) (a (m (-3383300220) (v 18)) (a (m (-2654648710) (v 22)) (a (m 3385927636 (v 23)) (a (m (-8295282986) (v 25)) (a (m 4254682147 (v 26)) (a (m (-19321820405) (v 27)) (a (m (-12607258736) (v 31)) (a (m (-9466843764) (v 32)) (m 30078187760 (v 33))))))))))))))))))
def F860 (z:Site74) : Prop := holds (coords z) R860
def R861 : R := (q (a (k 4461555674912768) (a (m (-2579062004) (v 4)) (a (m 24483132576 (v 5)) (a (m 35764389288 (v 6)) (a (m 15061883426 (v 7)) (a (m (-6625911864) (v 11)) (a (m (-145455590) (v 15)) (a (m (-3383300220) (v 18)) (a (m (-2654648710) (v 22)) (a (m 3385927636 (v 23)) (a (m (-8295282986) (v 25)) (a (m 4254682147 (v 26)) (a (m (-19321820405) (v 27)) (a (m (-12607258736) (v 31)) (a (m (-9466843764) (v 32)) (m 30078187760 (v 33))))))))))))))))))
def F861 (z:Site74) : Prop := holds (coords z) R861
def R862 : R := (q (a (k 4461751539871744) (a (m (-2579062004) (v 4)) (a (m 24483132576 (v 5)) (a (m 35764389288 (v 6)) (a (m 15061883426 (v 7)) (a (m (-6625911864) (v 11)) (a (m (-145455590) (v 15)) (a (m (-3383300220) (v 18)) (a (m (-2654648710) (v 22)) (a (m 3385927636 (v 23)) (a (m (-8295282986) (v 25)) (a (m 4254682147 (v 26)) (a (m (-19321820405) (v 27)) (a (m (-12607258736) (v 31)) (a (m (-9466843764) (v 32)) (m 30078187760 (v 33))))))))))))))))))
def F862 (z:Site74) : Prop := holds (coords z) R862
def R863 : R := (q (a (k 4462143269789696) (a (m (-2579062004) (v 4)) (a (m 24483132576 (v 5)) (a (m 35764389288 (v 6)) (a (m 15061883426 (v 7)) (a (m (-6625911864) (v 11)) (a (m (-145455590) (v 15)) (a (m (-3383300220) (v 18)) (a (m (-2654648710) (v 22)) (a (m 3385927636 (v 23)) (a (m (-8295282986) (v 25)) (a (m 4254682147 (v 26)) (a (m (-19321820405) (v 27)) (a (m (-12607258736) (v 31)) (a (m (-9466843764) (v 32)) (m 30078187760 (v 33))))))))))))))))))
def F863 (z:Site74) : Prop := holds (coords z) R863
def R864 : R := (q (a (k 4567282282012672) (a (m (-4598273182) (v 4)) (a (m 24412297284 (v 5)) (a (m 35675259736 (v 6)) (a (m 15334587436 (v 7)) (a (m (-367861856) (v 15)) (a (m (-3741669314) (v 18)) (a (m (-1594371220) (v 22)) (a (m (-1596775744) (v 23)) (a (m (-7851248808) (v 25)) (a (m 3251332073 (v 26)) (a (m (-7909029393) (v 27)) (a (m (-18548378248) (v 31)) (a (m (-17755252852) (v 32)) (m 18417666788 (v 33)))))))))))))))))
def F864 (z:Site74) : Prop := holds (coords z) R864
def R865 : R := (q (a (k 4613212831379712) (a (m (-2554418936) (v 4)) (a (m 25257484936 (v 5)) (a (m 35621342456 (v 6)) (a (m 15499554700 (v 7)) (a (m (-6057106888) (v 11)) (a (m (-146390988) (v 15)) (a (m (-3424335887) (v 18)) (a (m (-2909258462) (v 22)) (a (m 2565828758 (v 23)) (a (m (-8650882926) (v 25)) (a (m 4399476386 (v 26)) (a (m (-18182016828) (v 27)) (a (m (-16373971126) (v 31)) (a (m (-11278791498) (v 32)) (m 30999087962 (v 33))))))))))))))))))
def F865 (z:Site74) : Prop := holds (coords z) R865
def R866 : R := (q (a (k 4632383984056320) (a (m (-2641981318) (v 4)) (a (m 25679009722 (v 5)) (a (m (-163081198250) (v 6)) (a (m 15649453068 (v 7)) (a (m (-10564888754) (v 11)) (a (m (-146776740) (v 15)) (a (m (-3613606071) (v 18)) (a (m (-2802344512) (v 22)) (a (m 7227211344 (v 23)) (a (m (-8422240926) (v 25)) (a (m 4417735881 (v 26)) (a (m (-27294399495) (v 27)) (a (m (-11622358598) (v 31)) (a (m (-6000) (v 32)) (m 18935831246 (v 33))))))))))))))))))
def F866 (z:Site74) : Prop := holds (coords z) R866
def R867 : R := (q (a (k 4632436138471424) (a (m (-2641981318) (v 4)) (a (m 25679009722 (v 5)) (a (m (-163081198250) (v 6)) (a (m 15649453068 (v 7)) (a (m (-10564888754) (v 11)) (a (m (-146776740) (v 15)) (a (m (-3613606071) (v 18)) (a (m (-2802344512) (v 22)) (a (m 7227211344 (v 23)) (a (m (-8422240926) (v 25)) (a (m 4417735881 (v 26)) (a (m (-27294399495) (v 27)) (a (m (-11622358598) (v 31)) (a (m (-6000) (v 32)) (m 18935831246 (v 33))))))))))))))))))
def F867 (z:Site74) : Prop := holds (coords z) R867
def R868 : R := (q (a (k 4664481572658432) (a (m (-288017304) (v 4)) (a (m 26870674262 (v 5)) (a (m 35568492742 (v 6)) (a (m 15661255606 (v 7)) (a (m (-2644510902) (v 11)) (a (m (-315212006) (v 15)) (a (m (-3485367945) (v 18)) (a (m (-4238682766) (v 22)) (a (m (-455248632) (v 23)) (a (m (-8690519716) (v 25)) (a (m 4448340525 (v 26)) (a (m (-12228362977) (v 27)) (a (m (-20855151050) (v 31)) (a (m (-20174785122) (v 32)) (a (m 18810012906 (v 33)) (m (-21248172) (v 36)))))))))))))))))))
def F868 (z:Site74) : Prop := holds (coords z) R868
def R869 : R := (q (a (k 4763104020791296) (a (m (-279134692) (v 1)) (a (m (-2819276464) (v 4)) (a (m 31209918492 (v 5)) (a (m 29564180600 (v 6)) (a (m 15352408338 (v 7)) (a (m (-240) (v 11)) (a (m (-3384421588) (v 18)) (a (m (-9088666978) (v 22)) (a (m 5758637942 (v 23)) (a (m (-8583565162) (v 25)) (a (m 4542449971 (v 26)) (a (m (-24643291017) (v 27)) (a (m (-20000006000) (v 31)) (a (m (-19581303976) (v 32)) (m 18796225682 (v 33))))))))))))))))))
def F869 (z:Site74) : Prop := holds (coords z) R869
def R870 : R := (q (a (k 4772268992364544) (a (m (-279134692) (v 1)) (a (m (-2852354742) (v 4)) (a (m 31950316354 (v 5)) (a (m 27575715974 (v 6)) (a (m 15352408338 (v 7)) (a (m (-17786154352) (v 11)) (a (m (-3747763439) (v 18)) (a (m (-9102381138) (v 22)) (a (m 5004525918 (v 23)) (a (m (-7856881460) (v 25)) (a (m 4551190369 (v 26)) (a (m (-22417123665) (v 27)) (a (m (-16597913616) (v 31)) (a (m (-19581303976) (v 32)) (m 30704809074 (v 33))))))))))))))))))
def F870 (z:Site74) : Prop := holds (coords z) R870
def R871 : R := (q (a (k 4786876953233920) (a (m (-281964922) (v 1)) (a (m (-395177232) (v 4)) (a (m 22605414772 (v 5)) (a (m (-120851026404) (v 6)) (a (m 15438597292 (v 7)) (a (m (-18388977742) (v 11)) (a (m (-465769310) (v 13)) (a (m (-98871878) (v 15)) (a (m (-2058638848) (v 18)) (a (m (-3049539784) (v 22)) (a (m 4117276896 (v 23)) (a (m (-11321319596) (v 25)) (a (m 4564975359 (v 26)) (a (m (-24120848747) (v 27)) (a (m (-17317559920) (v 31)) (a (m (-19578953368) (v 32)) (m 25555788580 (v 33))))))))))))))))))))
def F871 (z:Site74) : Prop := holds (coords z) R871
def R872 : R := (q (a (k 4821804491994752) (a (m (-766384302) (v 4)) (a (m 29355456888 (v 5)) (a (m 35396348528 (v 6)) (a (m 16187954314 (v 7)) (a (m (-5388802092) (v 11)) (a (m (-395271228) (v 15)) (a (m (-3979864386) (v 18)) (a (m (-5207773802) (v 22)) (a (m 1232471122 (v 23)) (a (m (-8228225542) (v 25)) (a (m 4097426187 (v 26)) (a (m (-14790593973) (v 27)) (a (m (-21790692870) (v 31)) (a (m (-18102268404) (v 32)) (a (m 19442606504 (v 33)) (m (-319804924) (v 36)))))))))))))))))))
def F872 (z:Site74) : Prop := holds (coords z) R872
def R873 : R := (q (a (k 4821815020481792) (a (m (-766384302) (v 4)) (a (m 29355456888 (v 5)) (a (m 35396348528 (v 6)) (a (m 16187954314 (v 7)) (a (m (-5388802092) (v 11)) (a (m (-395271228) (v 15)) (a (m (-3979864386) (v 18)) (a (m (-5207773802) (v 22)) (a (m 1232471122 (v 23)) (a (m (-8228225542) (v 25)) (a (m 4097426187 (v 26)) (a (m (-14790593973) (v 27)) (a (m (-21790692870) (v 31)) (a (m (-18102268404) (v 32)) (a (m 19442606504 (v 33)) (m (-319804924) (v 36)))))))))))))))))))
def F873 (z:Site74) : Prop := holds (coords z) R873
def R874 : R := (q (a (k 4821878191404032) (a (m (-766384302) (v 4)) (a (m 29355456888 (v 5)) (a (m 35396348528 (v 6)) (a (m 16187954314 (v 7)) (a (m (-5388802092) (v 11)) (a (m (-395271228) (v 15)) (a (m (-3979864386) (v 18)) (a (m (-5207773802) (v 22)) (a (m 1232471122 (v 23)) (a (m (-8228225542) (v 25)) (a (m 4097426187 (v 26)) (a (m (-14790593973) (v 27)) (a (m (-21790692870) (v 31)) (a (m (-18102268404) (v 32)) (a (m 19442606504 (v 33)) (m (-319804924) (v 36)))))))))))))))))))
def F874 (z:Site74) : Prop := holds (coords z) R874
def R875 : R := (q (a (k 4821962419300352) (a (m (-766384302) (v 4)) (a (m 29355456888 (v 5)) (a (m 35396348528 (v 6)) (a (m 16187954314 (v 7)) (a (m (-5388802092) (v 11)) (a (m (-395271228) (v 15)) (a (m (-3979864386) (v 18)) (a (m (-5207773802) (v 22)) (a (m 1232471122 (v 23)) (a (m (-8228225542) (v 25)) (a (m 4097426187 (v 26)) (a (m (-14790593973) (v 27)) (a (m (-21790692870) (v 31)) (a (m (-18102268404) (v 32)) (a (m 19442606504 (v 33)) (m (-319804924) (v 36)))))))))))))))))))
def F875 (z:Site74) : Prop := holds (coords z) R875
def R876 : R := (q (a (k 4897243179981632) (a (m (-279134692) (v 1)) (a (m (-865117754) (v 4)) (a (m 23234390596 (v 5)) (a (m 37372729736 (v 6)) (a (m 15352408336 (v 7)) (a (m (-24653607752) (v 11)) (a (m (-374802426) (v 15)) (a (m (-2296733890) (v 18)) (a (m (-3288514480) (v 22)) (a (m 4593466980 (v 23)) (a (m (-10758940556) (v 25)) (a (m 4670354593 (v 26)) (a (m (-24616229109) (v 27)) (a (m (-20000006000) (v 31)) (a (m (-16535163018) (v 32)) (m 18796225682 (v 33)))))))))))))))))))
def F876 (z:Site74) : Prop := holds (coords z) R876
def R877 : R := (q (a (k 4897505283145728) (a (m (-632476585) (v 1)) (a (m (-20000000000) (v 4)) (a (m 29089477666 (v 5)) (a (m 31510811646 (v 6)) (a (m 15150072428 (v 7)) (a (m (-20000000120) (v 11)) (a (m (-2299077516) (v 18)) (a (m (-9341250206) (v 22)) (a (m 4598154632 (v 23)) (a (m (-10551917396) (v 25)) (a (m 4670625003 (v 26)) (a (m (-24418851663) (v 27)) (a (m 444348993 (v 30)) (a (m (-20000003000) (v 31)) (a (m (-3000) (v 32)) (a (m 19999997000 (v 33)) (m (-444348993) (v 34))))))))))))))))))))
def F877 (z:Site74) : Prop := holds (coords z) R877
def R878 : R := (q (a (k 5113959853064192) (a (m (-279134692) (v 1)) (a (m (-3124403652) (v 4)) (a (m 33137305052 (v 5)) (a (m 32416375308 (v 6)) (a (m 16388420290 (v 7)) (a (m (-240) (v 11)) (a (m (-3496721552) (v 18)) (a (m (-9755441658) (v 22)) (a (m 6993442304 (v 23)) (a (m (-9394977186) (v 25)) (a (m 4877052167 (v 26)) (a (m (-28258913961) (v 27)) (a (m 345337318 (v 30)) (a (m (-21795187082) (v 31)) (a (m (-21376485058) (v 32)) (a (m 19486900318 (v 33)) (m (-345337318) (v 34))))))))))))))))))))
def F878 (z:Site74) : Prop := holds (coords z) R878
def R879 : R := (q (a (k 5257664589416704) (a (m (-492551390) (v 1)) (a (m (-1462099460) (v 4)) (a (m 23383045394 (v 5)) (a (m 40687172406 (v 6)) (a (m 16617034604 (v 7)) (a (m (-6561211418) (v 11)) (a (m (-407019404) (v 15)) (a (m (-1196261098) (v 18)) (a (m (-4373488594) (v 22)) (a (m 2392490196 (v 23)) (a (m (-14224512408) (v 25)) (a (m 5014082477 (v 26)) (a (m (-24023575277) (v 27)) (a (m (-20000006000) (v 31)) (a (m (-6000) (v 32)) (a (m 19999994000 (v 33)) (m (-477525912) (v 36))))))))))))))))))))
def F879 (z:Site74) : Prop := holds (coords z) R879
def R880 : R := (q (a (k 6448498116395008) (a (m (-2966606424) (v 4)) (a (m 46160419330 (v 5)) (a (m 36470304158 (v 6)) (a (m 21036219866 (v 7)) (a (m (-12204618682) (v 11)) (a (m (-6114180757) (v 18)) (a (m (-12299550066) (v 22)) (a (m 2859804514 (v 23)) (a (m (-9404146236) (v 25)) (a (m 6149767033 (v 26)) (a (m (-21273522297) (v 27)) (a (m (-596287884) (v 30)) (a (m (-66659318528) (v 31)) (a (m (-21961030310) (v 32)) (a (m 43264927498 (v 33)) (m 596287884 (v 34)))))))))))))))))))
def F880 (z:Site74) : Prop := holds (coords z) R880
def R881 : R := (q (a (k 6842937989072000) (a (m (-390442744) (v 4)) (a (m 39376710568 (v 5)) (a (m 52864195456 (v 6)) (a (m 23060227466 (v 7)) (a (m (-2304070548) (v 11)) (a (m (-432865522) (v 15)) (a (m (-5091863207) (v 18)) (a (m (-6132756688) (v 22)) (a (m (-2601141602) (v 23)) (a (m (-12876501052) (v 25)) (a (m 6525910097 (v 26)) (a (m (-14200127945) (v 27)) (a (m 188141170 (v 30)) (a (m (-24549534960) (v 31)) (a (m (-16316520062) (v 32)) (a (m 46120433492 (v 33)) (a (m (-188141170) (v 34)) (m (-46918310) (v 36)))))))))))))))))))))
def F881 (z:Site74) : Prop := holds (coords z) R881
def R882 : R := (q (a (k 6956468192274240) (a (m (-3580377198) (v 4)) (a (m 37882772164 (v 5)) (a (m 52814603196 (v 6)) (a (m 23420938920 (v 7)) (a (m (-6343043322) (v 11)) (a (m (-198909846) (v 15)) (a (m (-5035204393) (v 18)) (a (m (-4391424458) (v 22)) (a (m 658475384 (v 23)) (a (m (-13350530134) (v 25)) (a (m 6634180729 (v 26)) (a (m (-21301661631) (v 27)) (a (m (-24089083562) (v 31)) (a (m (-15901455958) (v 32)) (m 46554397938 (v 33))))))))))))))))))
def F882 (z:Site74) : Prop := holds (coords z) R882
def R883 : R := (q (a (k 7030986710473856) (a (m (-476659045) (v 1)) (a (m (-1346192221) (v 4)) (a (m 35011775145 (v 5)) (a (m 54274780555 (v 6)) (a (m 22674841613 (v 7)) (a (m (-5000) (v 11)) (a (m (-809860763) (v 15)) (a (m (-3339450633) (v 18)) (a (m (-5658032266) (v 22)) (a (m 6678885266 (v 23)) (a (m (-15995940347) (v 25)) (a (m 6705231885 (v 26)) (a (m (-36058942764) (v 27)) (a (m (-30000003000) (v 31)) (a (m (-17654439558) (v 32)) (a (m 27686573758 (v 33)) (m (-532872265) (v 36))))))))))))))))))))
def F883 (z:Site74) : Prop := holds (coords z) R883
def R884 : R := (q (a (k 7267061140770240) (a (m (-729735046) (v 4)) (a (m 43318332514 (v 5)) (a (m 52579285514 (v 6)) (a (m 24437455686 (v 7)) (a (m (-427159894) (v 11)) (a (m (-649850186) (v 15)) (a (m (-5840446282) (v 18)) (a (m (-7199984264) (v 22)) (a (m (-5888009632) (v 23)) (a (m (-12756563122) (v 25)) (a (m 6930391507 (v 26)) (a (m (-7910935365) (v 27)) (a (m (-28145618624) (v 31)) (a (m (-19981374296) (v 32)) (a (m 47774429422 (v 33)) (m (-224195998) (v 36)))))))))))))))))))
def F884 (z:Site74) : Prop := holds (coords z) R884
def R885 : R := (q (a (k 7274367041344192) (a (m (-643144284) (v 4)) (a (m 44089720278 (v 5)) (a (m 54190482002 (v 6)) (a (m 24570056570 (v 7)) (a (m (-10000) (v 11)) (a (m (-681854540) (v 15)) (a (m (-6091435566) (v 18)) (a (m (-7336792576) (v 22)) (a (m (-6136967438) (v 23)) (a (m (-12387185438) (v 25)) (a (m 5455307421 (v 26)) (a (m (-5568557983) (v 27)) (a (m (-42309588310) (v 31)) (a (m (-11154797154) (v 32)) (a (m 49140043140 (v 33)) (m (-101636010) (v 36)))))))))))))))))))
def F885 (z:Site74) : Prop := holds (coords z) R885
def R886 : R := (q (a (k 7317835578167296) (a (m (-461057854) (v 4)) (a (m 42010887112 (v 5)) (a (m (-343730684832) (v 6)) (a (m 24570056570 (v 7)) (a (m (-16168031164) (v 11)) (a (m (-497640106) (v 15)) (a (m (-5381490481) (v 18)) (a (m (-6677849580) (v 22)) (a (m 10762948962 (v 23)) (a (m (-13807075608) (v 25)) (a (m 6978644888 (v 26)) (a (m (-42311618420) (v 27)) (a (m (-62407868408) (v 31)) (a (m (-31203937204) (v 32)) (m 49140043140 (v 33))))))))))))))))))
def F886 (z:Site74) : Prop := holds (coords z) R886
def R887 : R := (q (a (k 7370636674718208) (a (m (-601222604) (v 4)) (a (m 42110080604 (v 5)) (a (m (-343829878324) (v 6)) (a (m 24570056570 (v 7)) (a (m (-33431636082) (v 11)) (a (m (-497399944) (v 15)) (a (m (-5432177391) (v 18)) (a (m (-6675669252) (v 22)) (a (m (-4844100276) (v 23)) (a (m (-13705701788) (v 25)) (a (m 7029098110 (v 26)) (a (m (-11046599346) (v 27)) (a (m (-62407868408) (v 31)) (a (m (-31203937204) (v 32)) (m 49140043140 (v 33))))))))))))))))))
def F887 (z:Site74) : Prop := holds (coords z) R887
def R888 : R := (q (a (k 7443110105401856) (a (m (-485465306) (v 4)) (a (m 42940687698 (v 5)) (a (m 57059314702 (v 6)) (a (m 25000000800 (v 7)) (a (m (-32823725640) (v 11)) (a (m (-507813780) (v 15)) (a (m (-5541254825) (v 18)) (a (m (-6858177248) (v 22)) (a (m 11082508850 (v 23)) (a (m (-13917491150) (v 25)) (a (m 7098218461 (v 26)) (a (m (-43180727311) (v 27)) (a (m (-43750006000) (v 31)) (a (m (-11875006000) (v 32)) (m 49999994000 (v 33))))))))))))))))))
def F888 (z:Site74) : Prop := holds (coords z) R888
def R889 : R := (q (a (k 7444438714720256) (a (m (-485465306) (v 4)) (a (m 42940687698 (v 5)) (a (m 57059314702 (v 6)) (a (m 25000000800 (v 7)) (a (m (-32823725640) (v 11)) (a (m (-507813780) (v 15)) (a (m (-5541254825) (v 18)) (a (m (-6858177248) (v 22)) (a (m 11082508850 (v 23)) (a (m (-13917491150) (v 25)) (a (m 7098218461 (v 26)) (a (m (-43180727311) (v 27)) (a (m (-43750006000) (v 31)) (a (m (-11875006000) (v 32)) (m 49999994000 (v 33))))))))))))))))))
def F889 (z:Site74) : Prop := holds (coords z) R889
def R890 : R := (q (a (k 7474907946950400) (a (m (-2772245274) (v 4)) (a (m 42771832230 (v 5)) (a (m (-147723318830) (v 6)) (a (m 23762134350 (v 7)) (a (m (-23550328908) (v 11)) (a (m (-396035040) (v 15)) (a (m (-5148463509) (v 18)) (a (m (-8712770862) (v 22)) (a (m 5332691106 (v 23)) (a (m (-13465207332) (v 25)) (a (m 7128624605 (v 26)) (a (m (-31259214149) (v 27)) (a (m (-58019369762) (v 31)) (a (m (-19009687882) (v 32)) (a (m 36818804512 (v 33)) (m (-396035040) (v 36)))))))))))))))))))
def F890 (z:Site74) : Prop := holds (coords z) R890
def R891 : R := (q (a (k 7509257862066176) (a (m (-817711642) (v 1)) (a (m (-2138195444) (v 4)) (a (m 30374115800 (v 5)) (a (m 59217499048 (v 6)) (a (m 23349452090 (v 7)) (a (m (-10000) (v 11)) (a (m (-637519982) (v 15)) (a (m (-834826163) (v 18)) (a (m (-5355011384) (v 22)) (a (m 1669620328 (v 23)) (a (m (-21679799764) (v 25)) (a (m 7160835787 (v 26)) (a (m (-32179876207) (v 27)) (a (m (-24000006000) (v 31)) (a (m (-6000) (v 32)) (a (m 23999994000 (v 33)) (m (-705115766) (v 36))))))))))))))))))))
def F891 (z:Site74) : Prop := holds (coords z) R891
def R892 : R := (q (a (k 7561963113106560) (a (m (-798963576) (v 1)) (a (m (-3273111490) (v 4)) (a (m 31340885219 (v 5)) (a (m 54087932475 (v 6)) (a (m 23660077368 (v 7)) (a (m (-30000005000) (v 11)) (a (m (-326579925) (v 13)) (a (m (-14393263) (v 15)) (a (m (-3754044574) (v 18)) (a (m (-172718703) (v 22)) (a (m 7508073148 (v 23)) (a (m (-16151988220) (v 25)) (a (m 6118971058 (v 26)) (a (m (-37287105574) (v 27)) (a (m (-30000003000) (v 31)) (a (m (-30000003000) (v 32)) (a (m 29999997000 (v 33)) (m (-1531915571) (v 36)))))))))))))))))))))
def F892 (z:Site74) : Prop := holds (coords z) R892
def R893 : R := (q (a (k 7624939094089216) (a (m (-908615435) (v 1)) (a (m (-3558134681) (v 4)) (a (m 29233399259 (v 5)) (a (m 62872924197 (v 6)) (a (m 23702852980 (v 7)) (a (m (-5000) (v 11)) (a (m (-352309526) (v 15)) (a (m (-3156323769) (v 18)) (a (m 782101259 (v 22)) (a (m 6312631538 (v 23)) (a (m (-17390205442) (v 25)) (a (m (-7728897583) (v 26)) (a (m (-22286570935) (v 27)) (a (m (-27843561767) (v 31)) (a (m (-30000003000) (v 32)) (a (m 29999997000 (v 33)) (m (-1691468797) (v 36))))))))))))))))))))
def F893 (z:Site74) : Prop := holds (coords z) R893
def R894 : R := (q (a (k 7664870869363712) (a (m (-545261953) (v 1)) (a (m (-30000000000) (v 4)) (a (m 33719009868 (v 5)) (a (m 62557643612 (v 6)) (a (m 24476119545 (v 7)) (a (m (-30000005000) (v 11)) (a (m (-371717383) (v 13)) (a (m (-458371876) (v 15)) (a (m (-2507649411) (v 18)) (a (m (-4227591501) (v 22)) (a (m 5015282822 (v 23)) (a (m (-19460820723) (v 25)) (a (m 7308805482 (v 26)) (a (m (-36800191849) (v 27)) (a (m (-27946993183) (v 31)) (a (m (-26847897382) (v 32)) (m 29999997000 (v 33))))))))))))))))))))
def F894 (z:Site74) : Prop := holds (coords z) R894
def R895 : R := (q (a (k 7686338104162816) (a (m (-598568751) (v 1)) (a (m (-40000000000) (v 4)) (a (m 33758556227 (v 5)) (a (m 61087197567 (v 6)) (a (m 24404059836 (v 7)) (a (m (-40000000120) (v 11)) (a (m (-391859546) (v 13)) (a (m (-54060014) (v 15)) (a (m (-4352888114) (v 18)) (a (m (-648720163) (v 22)) (a (m 8705775828 (v 23)) (a (m (-15698283608) (v 25)) (a (m (-12670255068) (v 26)) (a (m (-20439580196) (v 27)) (a (m (-28483374605) (v 31)) (a (m (-24370909273) (v 32)) (a (m 39999997000 (v 33)) (m (-1133473909) (v 36)))))))))))))))))))))
def F895 (z:Site74) : Prop := holds (coords z) R895
def R896 : R := (q (a (k 7876795913074048) (a (m (-548192364) (v 1)) (a (m (-4885921767) (v 4)) (a (m 33493286699 (v 5)) (a (m 63939955349 (v 6)) (a (m 24855314699 (v 7)) (a (m (-40000000120) (v 11)) (a (m (-279376785) (v 15)) (a (m (-3201478862) (v 18)) (a (m (-2235014276) (v 22)) (a (m 6402957324 (v 23)) (a (m (-18452356975) (v 25)) (a (m 7511843781 (v 26)) (a (m (-38770115404) (v 27)) (a (m (-28091377886) (v 31)) (a (m (-26704594742) (v 32)) (a (m 30444914684 (v 33)) (m (-285720709) (v 36))))))))))))))))))))
def F896 (z:Site74) : Prop := holds (coords z) R896
def R897 : R := (q (a (k 8273835149520896) (a (m (-5534756257) (v 4)) (a (m 46372370432 (v 5)) (a (m 58480278016 (v 6)) (a (m 27852955648 (v 7)) (a (m (-15037795328) (v 11)) (a (m (-485929500) (v 13)) (a (m (-156999218) (v 15)) (a (m (-7374450584) (v 18)) (a (m (-3770513616) (v 22)) (a (m 11974534448 (v 23)) (a (m (-13104054480) (v 25)) (a (m 6432667132 (v 26)) (a (m (-43485790508) (v 27)) (a (m (-21293781504) (v 31)) (a (m (-3481619456) (v 32)) (a (m 55705911296 (v 33)) (m (-136729678) (v 36))))))))))))))))))))
def F897 (z:Site74) : Prop := holds (coords z) R897
def R898 : R := (q (a (k 8649593022553088) (a (m (-818312003) (v 1)) (a (m (-3728324814) (v 4)) (a (m 36791548358 (v 5)) (a (m 69299096412 (v 6)) (a (m 27334728027 (v 7)) (a (m (-5000) (v 11)) (a (m (-373305664) (v 13)) (a (m (-32145581) (v 15)) (a (m (-4535536719) (v 18)) (a (m (-385746893) (v 22)) (a (m 9071057438 (v 23)) (a (m (-18263654589) (v 25)) (a (m (-6751736750) (v 26)) (a (m (-29654032715) (v 27)) (a (m (-30000003000) (v 31)) (a (m (-30000003000) (v 32)) (a (m 29766848874 (v 33)) (m (-1683118477) (v 36)))))))))))))))))))))
def F898 (z:Site74) : Prop := holds (coords z) R898
def R899 : R := (q (a (k 8673110887996928) (a (m (-1296757304) (v 1)) (a (m (-919057829) (v 4)) (a (m 26196643579 (v 5)) (a (m 74769441691 (v 6)) (a (m 26196635579 (v 7)) (a (m (-30000005000) (v 11)) (a (m (-1003477568) (v 13)) (a (m (-334531139) (v 15)) (a (m 787378342 (v 18)) (a (m (-1574764684) (v 22)) (a (m (-1574772684) (v 23)) (a (m (-27771392263) (v 25)) (a (m 8270960772 (v 26)) (a (m (-32892807667) (v 27)) (a (m (-30000003000) (v 31)) (a (m (-30000003000) (v 32)) (m 29999997000 (v 33))))))))))))))))))))
def F899 (z:Site74) : Prop := holds (coords z) R899
def R900 : R := (q (a (k 9628750007238656) (a (m (-4497211400) (v 4)) (a (m 69342599990 (v 5)) (a (m (-143215957374) (v 6)) (a (m 30818933462 (v 7)) (a (m (-237465822) (v 11)) (a (m (-9355582271) (v 18)) (a (m (-18387047602) (v 22)) (a (m (-8871885922) (v 23)) (a (m (-13533223304) (v 25)) (a (m 9182691581 (v 26)) (a (m (-4972143041) (v 27)) (a (m (-1425454384) (v 30)) (a (m (-46594380416) (v 31)) (a (m (-36056177672) (v 32)) (a (m 38727251558 (v 33)) (m 1425454384 (v 34)))))))))))))))))))
def F900 (z:Site74) : Prop := holds (coords z) R900
def R901 : R := (q (a (k 10397966575450112) (a (m (-1467349263) (v 1)) (a (m (-3097632815) (v 4)) (a (m 39720661272 (v 5)) (a (m 83273546164 (v 6)) (a (m 31745614342 (v 7)) (a (m (-30000005000) (v 11)) (a (m (-1561771521) (v 15)) (a (m (-872803171) (v 18)) (a (m (-6229440588) (v 22)) (a (m (-8000) (v 23)) (a (m (-30000008000) (v 25)) (a (m (-5084568469) (v 26)) (a (m (-24915423531) (v 27)) (a (m (-30000003000) (v 31)) (a (m (-3000) (v 32)) (a (m 29547674549 (v 33)) (m (-835403219) (v 36))))))))))))))))))))
def F901 (z:Site74) : Prop := holds (coords z) R901
def R902 : R := (q (a (k 11521226710882304) (a (m (-1731496871) (v 1)) (a (m (-7047605905) (v 4)) (a (m 34629951420 (v 5)) (a (m 98695321148 (v 6)) (a (m 34629943420 (v 7)) (a (m (-5000) (v 11)) (a (m (-701803591) (v 13)) (a (m (-250324856) (v 15)) (a (m (-2314967710) (v 18)) (a (m 4629927420 (v 22)) (a (m (-8000) (v 23)) (a (m (-30000008000) (v 25)) (a (m 8880132890 (v 26)) (a (m (-38880124890) (v 27)) (a (m (-30000003000) (v 31)) (a (m (-3000) (v 32)) (a (m 29999997000 (v 33)) (m (-1940062516) (v 36)))))))))))))))))))))
def F902 (z:Site74) : Prop := holds (coords z) R902
def R903 : R := (q (a (k 11762937052777984) (a (m (-2789806370) (v 1)) (a (m (-5303817516) (v 4)) (a (m 35065818702 (v 5)) (a (m 97044936858 (v 6)) (a (m 35065802702 (v 7)) (a (m (-60000010000) (v 11)) (a (m (-553389586) (v 13)) (a (m 56999867 (v 18)) (a (m (-114015734) (v 22)) (a (m (-114031734) (v 23)) (a (m (-35179802436) (v 25)) (a (m 9557577245 (v 26)) (a (m (-44509316213) (v 27)) (a (m (-60000006000) (v 31)) (a (m (-10131547404) (v 32)) (a (m 59999994000 (v 33)) (m (-3227104606) (v 36))))))))))))))))))))
def F903 (z:Site74) : Prop := holds (coords z) R903
def R904 : R := (q (a (k 11949028007119616) (a (m (-6976744186) (v 4)) (a (m 65116280270 (v 5)) (a (m (-65116277870) (v 6)) (a (m 40000000800 (v 7)) (a (m (-53953488612) (v 11)) (a (m (-387596900) (v 15)) (a (m (-9147287022) (v 18)) (a (m (-6821705426) (v 22)) (a (m 18294573244 (v 23)) (a (m (-21705426756) (v 25)) (a (m 11395348627 (v 26)) (a (m (-69689921871) (v 27)) (a (m (-80000006000) (v 31)) (a (m (-25116285070) (v 32)) (m 79999994000 (v 33))))))))))))))))))
def F904 (z:Site74) : Prop := holds (coords z) R904
def R905 : R := (q (a (k 11949444751305728) (a (m (-6976744186) (v 4)) (a (m 65116280270 (v 5)) (a (m (-65116277870) (v 6)) (a (m 40000000800 (v 7)) (a (m (-53953488612) (v 11)) (a (m (-387596900) (v 15)) (a (m (-9147287022) (v 18)) (a (m (-6821705426) (v 22)) (a (m 18294573244 (v 23)) (a (m (-21705426756) (v 25)) (a (m 11395348627 (v 26)) (a (m (-69689921871) (v 27)) (a (m (-80000006000) (v 31)) (a (m (-25116285070) (v 32)) (m 79999994000 (v 33))))))))))))))))))
def F905 (z:Site74) : Prop := holds (coords z) R905
def R906 : R := (q (a (k 11950000410220544) (a (m (-6976744186) (v 4)) (a (m 65116280270 (v 5)) (a (m (-65116277870) (v 6)) (a (m 40000000800 (v 7)) (a (m (-53953488612) (v 11)) (a (m (-387596900) (v 15)) (a (m (-9147287022) (v 18)) (a (m (-6821705426) (v 22)) (a (m 18294573244 (v 23)) (a (m (-21705426756) (v 25)) (a (m 11395348627 (v 26)) (a (m (-69689921871) (v 27)) (a (m (-80000006000) (v 31)) (a (m (-25116285070) (v 32)) (m 79999994000 (v 33))))))))))))))))))
def F906 (z:Site74) : Prop := holds (coords z) R906
def R907 : R := (q (a (k 11951111728050176) (a (m (-6976744186) (v 4)) (a (m 65116280270 (v 5)) (a (m (-65116277870) (v 6)) (a (m 40000000800 (v 7)) (a (m (-53953488612) (v 11)) (a (m (-387596900) (v 15)) (a (m (-9147287022) (v 18)) (a (m (-6821705426) (v 22)) (a (m 18294573244 (v 23)) (a (m (-21705426756) (v 25)) (a (m 11395348627 (v 26)) (a (m (-69689921871) (v 27)) (a (m (-80000006000) (v 31)) (a (m (-25116285070) (v 32)) (m 79999994000 (v 33))))))))))))))))))
def F907 (z:Site74) : Prop := holds (coords z) R907
def R908 : R := (q (a (k 12325225688242176) (a (m (-2155979515) (v 1)) (a (m (-1767988613) (v 4)) (a (m 37274510100 (v 5)) (a (m 105742415778 (v 6)) (a (m 37274509900 (v 7)) (a (m (-120) (v 11)) (a (m (-1068955042) (v 15)) (a (m 1362745150 (v 18)) (a (m (-2725490500) (v 22)) (a (m (-2725490700) (v 23)) (a (m (-40000000200) (v 25)) (a (m 11750563058 (v 26)) (a (m (-46299581858) (v 27)) (a (m (-29479599510) (v 31)) (a (m (-3000) (v 32)) (a (m 39999997000 (v 33)) (m (-1201708367) (v 36))))))))))))))))))))
def F908 (z:Site74) : Prop := holds (coords z) R908
def R909 : R := (q (a (k 13902608909092864) (a (m (-310980602) (v 1)) (a (m (-11199890730) (v 4)) (a (m 69675196402 (v 5)) (a (m 101946717286 (v 6)) (a (m 45686688784 (v 7)) (a (m (-240) (v 11)) (a (m (-968345860) (v 13)) (a (m (-281275576) (v 15)) (a (m (-10306600117) (v 18)) (a (m (-3375307384) (v 22)) (a (m 20613199434 (v 23)) (a (m (-25073488550) (v 25)) (a (m 10352824931 (v 26)) (a (m (-76652712349) (v 27)) (a (m (-69905394544) (v 31)) (a (m (-27559460486) (v 32)) (a (m 79999994000 (v 33)) (m (-120583396) (v 36)))))))))))))))))))))
def F909 (z:Site74) : Prop := holds (coords z) R909
def R910 : R := (q (a (k 14368334437665792) (a (m (-2647240914) (v 1)) (a (m (-2908824016) (v 4)) (a (m 43911699724 (v 5)) (a (m 123853799772 (v 6)) (a (m 43911683724 (v 7)) (a (m (-10000) (v 11)) (a (m (-223755694) (v 15)) (a (m 895016211 (v 18)) (a (m (-1790048422) (v 22)) (a (m (-1790064422) (v 23)) (a (m (-45701716146) (v 25)) (a (m 13701646107 (v 26)) (a (m (-55823233409) (v 27)) (a (m (-27563877160) (v 31)) (a (m (-60000006000) (v 32)) (a (m 59999994000 (v 33)) (m (-3391172888) (v 36))))))))))))))))))))
def F910 (z:Site74) : Prop := holds (coords z) R910
def R911 : R := (q (a (k 14653270231797760) (a (m (-2109966962) (v 1)) (a (m (-3217979182) (v 4)) (a (m 53958647240 (v 5)) (a (m 123200165276 (v 6)) (a (m 45649556088 (v 7)) (a (m (-60000010000) (v 11)) (a (m (-357553242) (v 15)) (a (m (-4154545576) (v 18)) (a (m 8309059152 (v 23)) (a (m (-37340464936) (v 25)) (a (m (-16031190275) (v 26)) (a (m (-37927392965) (v 27)) (a (m (-60000006000) (v 31)) (a (m (-6000) (v 32)) (a (m 59999994000 (v 33)) (m (-3676144378) (v 36)))))))))))))))))))
def F911 (z:Site74) : Prop := holds (coords z) R911
def R912 : R := (q (a (k 14838512423096576) (a (m (-2257745182) (v 1)) (a (m (-10797055400) (v 4)) (a (m 45154931640 (v 5)) (a (m 127336827864 (v 6)) (a (m 45154915640 (v 7)) (a (m (-10000) (v 11)) (a (m (-1028653704) (v 13)) (a (m (-353590276) (v 15)) (a (m (-3190796784) (v 18)) (a (m 6381577568 (v 22)) (a (m 6381561568 (v 23)) (a (m (-38773322072) (v 25)) (a (m 11064839697 (v 26)) (a (m (-62601284905) (v 27)) (a (m (-60000006000) (v 31)) (a (m (-60000006000) (v 32)) (a (m 59999994000 (v 33)) (m (-2000690154) (v 36)))))))))))))))))))))
def F912 (z:Site74) : Prop := holds (coords z) R912
def R913 : R := (q (a (k 14933553263896576) (a (m (-2196235262) (v 1)) (a (m (-1387066302) (v 4)) (a (m 45364347956 (v 5)) (a (m 129554535376 (v 6)) (a (m 45364347556 (v 7)) (a (m (-240) (v 11)) (a (m (-1757650250) (v 13)) (a (m (-553394270) (v 15)) (a (m 1313537963 (v 18)) (a (m (-2627076326) (v 22)) (a (m (-2627076726) (v 23)) (a (m (-47991423482) (v 25)) (a (m 14240485516 (v 26)) (a (m (-56977755546) (v 27)) (a (m (-31440174676) (v 31)) (a (m (-31440174676) (v 32)) (m 59999994000 (v 33))))))))))))))))))))
def F913 (z:Site74) : Prop := holds (coords z) R913
def R914 : R := (q (a (k 15016673421395584) (a (m (-1709270448) (v 1)) (a (m (-16048858360) (v 4)) (a (m 60385092324 (v 5)) (a (m 116279301488 (v 6)) (a (m 46954898284 (v 7)) (a (m (-54510659342) (v 11)) (a (m (-1303908570) (v 15)) (a (m (-7484816471) (v 18)) (a (m 1539438902 (v 22)) (a (m 14969600942 (v 23)) (a (m (-31985265342) (v 25)) (a (m 10409220346 (v 26)) (a (m (-72333687572) (v 27)) (a (m (-60000006000) (v 31)) (a (m (-21200795222) (v 32)) (a (m 59999994000 (v 33)) (m (-499997552) (v 36))))))))))))))))))))
def F914 (z:Site74) : Prop := holds (coords z) R914
def R915 : R := (q (a (k 15104488052456192) (a (m (-1636343034) (v 1)) (a (m (-7054163018) (v 4)) (a (m 61818026922 (v 5)) (a (m 121106903514 (v 6)) (a (m 47196335844 (v 7)) (a (m (-60000010000) (v 11)) (a (m (-687460904) (v 15)) (a (m (-7310845539) (v 18)) (a (m 14621659080 (v 23)) (a (m (-32574644766) (v 25)) (a (m 12177920365 (v 26)) (a (m (-73995883291) (v 27)) (a (m (-60000006000) (v 31)) (a (m (-60000006000) (v 32)) (a (m 59999994000 (v 33)) (m (-3078196562) (v 36)))))))))))))))))))
def F915 (z:Site74) : Prop := holds (coords z) R915
def R916 : R := (q (a (k 15358062790684160) (a (m (-1090789054) (v 1)) (a (m (-1420676464) (v 4)) (a (m 67904246724 (v 5)) (a (m 124692254804 (v 6)) (a (m 48951658298 (v 7)) (a (m (-60000010000) (v 11)) (a (m (-687385106) (v 13)) (a (m (-945562040) (v 15)) (a (m (-5148042627) (v 18)) (a (m (-8656503172) (v 22)) (a (m 10296053254 (v 23)) (a (m (-38655573044) (v 25)) (a (m 14646101570 (v 26)) (a (m (-73893781122) (v 27)) (a (m (-56230419956) (v 31)) (a (m (-53682663652) (v 32)) (m 59999994000 (v 33))))))))))))))))))))
def F916 (z:Site74) : Prop := holds (coords z) R916
def R917 : R := (q (a (k 15378003473327744) (a (m (-1094065774) (v 1)) (a (m (-15715816674) (v 4)) (a (m 64833437956 (v 5)) (a (m 122371002208 (v 6)) (a (m 48277813052 (v 7)) (a (m (-80000000240) (v 11)) (a (m (-1296220674) (v 15)) (a (m (-8308083378) (v 18)) (a (m 60541852 (v 22)) (a (m 16616165956 (v 23)) (a (m (-31661646296) (v 25)) (a (m 10776837701 (v 26)) (a (m (-75670815909) (v 27)) (a (m (-57313659828) (v 31)) (a (m (-50471669216) (v 32)) (a (m 79999994000 (v 33)) (m (-973883504) (v 36))))))))))))))))))))
def F917 (z:Site74) : Prop := holds (coords z) R917
def R918 : R := (q (a (k 15487116634002432) (a (m (-1163585894) (v 1)) (a (m (-1132582132) (v 4)) (a (m 69141125710 (v 5)) (a (m 120528865530 (v 6)) (a (m 49702773238 (v 7)) (a (m (-10000) (v 11)) (a (m (-2009661734) (v 13)) (a (m (-47424084) (v 15)) (a (m (-5415308308) (v 18)) (a (m (-8607735856) (v 22)) (a (m 10830584616 (v 23)) (a (m (-38872156622) (v 25)) (a (m 14769149779 (v 26)) (a (m (-75302475633) (v 27)) (a (m (-60000006000) (v 31)) (a (m (-60000006000) (v 32)) (m 59999994000 (v 33))))))))))))))))))))
def F918 (z:Site74) : Prop := holds (coords z) R918
def R919 : R := (q (a (k 16739756176392192) (a (m (-1178873530) (v 1)) (a (m (-14197241786) (v 4)) (a (m 71850954874 (v 5)) (a (m 135037610302 (v 6)) (a (m 53346340420 (v 7)) (a (m (-80000000240) (v 11)) (a (m (-1204222654) (v 15)) (a (m (-9252307227) (v 18)) (a (m 18504613652 (v 23)) (a (m (-34841725966) (v 25)) (a (m 4816890403 (v 26)) (a (m (-76667843673) (v 27)) (a (m (-62040377754) (v 31)) (a (m (-57343396736) (v 32)) (a (m 65349989042 (v 33)) (m (-1711082762) (v 36)))))))))))))))))))
def F919 (z:Site74) : Prop := holds (coords z) R919
def R920 : R := (q (a (k 16793213016593856) (a (m (-1378012884) (v 1)) (a (m (-2906074010) (v 4)) (a (m 77319228744 (v 5)) (a (m 128477956700 (v 6)) (a (m 52439743314 (v 7)) (a (m (-80000000240) (v 11)) (a (m (-2027071600) (v 13)) (a (m (-7166552869) (v 18)) (a (m (-10546379692) (v 22)) (a (m 14333104940 (v 23)) (a (m (-38106637576) (v 25)) (a (m 16015184816 (v 26)) (a (m (-82788032272) (v 27)) (a (m (-60876900854) (v 31)) (a (m (-60876900854) (v 32)) (m 64208286756 (v 33)))))))))))))))))))
def F920 (z:Site74) : Prop := holds (coords z) R920
def R921 : R := (q (a (k 17030592123330560) (a (m (-782614826) (v 1)) (a (m (-11384641226) (v 4)) (a (m 77693211234 (v 5)) (a (m 136016682574 (v 6)) (a (m 54960612876 (v 7)) (a (m (-80000000240) (v 11)) (a (m (-638155140) (v 15)) (a (m (-8813678525) (v 18)) (a (m (-5105241308) (v 22)) (a (m 17627356248 (v 23)) (a (m (-37333255826) (v 25)) (a (m 16241405747 (v 26)) (a (m (-88829374069) (v 27)) (a (m (-55632245706) (v 31)) (a (m (-50269215364) (v 32)) (a (m 79999994000 (v 33)) (m (-204302574) (v 36))))))))))))))))))))
def F921 (z:Site74) : Prop := holds (coords z) R921
def R922 : R := (q (a (k 18010128929816064) (a (m (-10588783112) (v 4)) (a (m 97880795902 (v 5)) (a (m (-97880793502) (v 6)) (a (m 60000000800 (v 7)) (a (m (-104635761830) (v 11)) (a (m (-588265728) (v 15)) (a (m (-13823468743) (v 18)) (a (m (-10233857616) (v 22)) (a (m 27646936686 (v 23)) (a (m (-32353063314) (v 25)) (a (m 17175599956 (v 26)) (a (m (-104822536642) (v 27)) (a (m (-120000006000) (v 31)) (a (m (-78521058632) (v 32)) (m 119999994000 (v 33))))))))))))))))))
def F922 (z:Site74) : Prop := holds (coords z) R922
def R923 : R := (q (a (k 19001432655330432) (a (m (-578919590) (v 1)) (a (m (-98779794) (v 4)) (a (m 105052857808 (v 5)) (a (m 153620432780 (v 6)) (a (m 65038661108 (v 7)) (a (m (-240) (v 11)) (a (m (-1969995974) (v 13)) (a (m (-59814864) (v 15)) (a (m (-12708981370) (v 18)) (a (m (-14596233960) (v 22)) (a (m 25417961940 (v 23)) (a (m (-39620698368) (v 25)) (a (m 18121107429 (v 26)) (a (m (-108577729677) (v 27)) (a (m (-80000006000) (v 31)) (a (m (-57960709300) (v 32)) (m 79999994000 (v 33))))))))))))))))))))
def F923 (z:Site74) : Prop := holds (coords z) R923
def R924 : R := (q (a (k 19314648912031360) (a (m (-1727995620) (v 1)) (a (m (-7768675878) (v 4)) (a (m 87424185622 (v 5)) (a (m 139368518638 (v 6)) (a (m 60992049102 (v 7)) (a (m (-71180344872) (v 11)) (a (m (-781617902) (v 13)) (a (m (-56021580) (v 15)) (a (m (-11492019193) (v 18)) (a (m (-3448098134) (v 22)) (a (m 22984037584 (v 23)) (a (m (-38008010716) (v 25)) (a (m 15804628458 (v 26)) (a (m (-99780714342) (v 27)) (a (m (-80000006000) (v 31)) (a (m (-80000006000) (v 32)) (a (m 68191711656 (v 33)) (m (-3666966334) (v 36)))))))))))))))))))))
def F924 (z:Site74) : Prop := holds (coords z) R924
def R925 : R := (q (a (k 19333663366840320) (a (m (-1550317264) (v 1)) (a (m (-9763427674) (v 4)) (a (m 90893801422 (v 5)) (a (m 144920741450 (v 6)) (a (m 58953635918 (v 7)) (a (m (-240) (v 11)) (a (m (-929691972) (v 15)) (a (m (-5084580538) (v 18)) (a (m (-21771004428) (v 22)) (a (m (-110932410024) (v 23)) (a (m (-48784474842) (v 25)) (a (m 18438018185 (v 26)) (a (m 154642327021 (v 27)) (a (m 1597150032 (v 30)) (a (m (-80000006000) (v 31)) (a (m (-80000006000) (v 32)) (a (m 61723783492 (v 33)) (a (m (-1597150032) (v 34)) (m (-2245934874) (v 36))))))))))))))))))))))
def F925 (z:Site74) : Prop := holds (coords z) R925
def R926 : R := (q (a (k 19452390414483456) (a (m (-2019024548) (v 1)) (a (m (-13980826816) (v 4)) (a (m 115368192442 (v 5)) (a (m 125528427990 (v 6)) (a (m 60224155308 (v 7)) (a (m (-80000000240) (v 11)) (a (m (-9020773236) (v 18)) (a (m (-37102490662) (v 22)) (a (m 18041545672 (v 23)) (a (m (-42182608836) (v 25)) (a (m 18551245131 (v 26)) (a (m (-96816945311) (v 27)) (a (m 4747365606 (v 30)) (a (m (-55144042734) (v 31)) (a (m (-6000) (v 32)) (a (m 79999994000 (v 33)) (m (-4747365606) (v 34))))))))))))))))))))
def F926 (z:Site74) : Prop := holds (coords z) R926
def R927 : R := (q (a (k 19928695916685824) (a (m (-1448353560) (v 1)) (a (m (-1333082588) (v 4)) (a (m 94138542006 (v 5)) (a (m 160874504402 (v 6)) (a (m 65291275258 (v 7)) (a (m (-240) (v 11)) (a (m (-2651869268) (v 13)) (a (m (-8284590393) (v 18)) (a (m (-12278085962) (v 22)) (a (m 16569179986 (v 23)) (a (m (-48722094472) (v 25)) (a (m 19005335583 (v 26)) (a (m (-100865790027) (v 27)) (a (m (-79429821264) (v 31)) (a (m (-73746232418) (v 32)) (m 79999994000 (v 33)))))))))))))))))))
def F927 (z:Site74) : Prop := holds (coords z) R927
def R928 : R := (q (a (k 20357605206388736) (a (m (-2263470596) (v 1)) (a (m (-24000000000) (v 4)) (a (m 62646570124 (v 5)) (a (m 181161433240 (v 6)) (a (m 62646569724 (v 7)) (a (m (-240) (v 11)) (a (m (-1043614418) (v 15)) (a (m (-2093377763) (v 18)) (a (m 4186755126 (v 22)) (a (m 4186754726 (v 23)) (a (m (-58459814198) (v 25)) (a (m (-20591185695) (v 26)) (a (m (-46242137955) (v 27)) (a (m (-76465193794) (v 31)) (a (m (-80000006000) (v 32)) (m 79999994000 (v 33)))))))))))))))))))
def F928 (z:Site74) : Prop := holds (coords z) R928
def R929 : R := (q (a (k 20375777442791424) (a (m (-1033796068) (v 1)) (a (m (-11920031864) (v 4)) (a (m 134071202082 (v 5)) (a (m 129250234470 (v 6)) (a (m 65830359338 (v 7)) (a (m (-240) (v 11)) (a (m (-14665598443) (v 18)) (a (m (-38909645858) (v 22)) (a (m 29331196086 (v 23)) (a (m (-36499162452) (v 25)) (a (m 19431855624 (v 26)) (a (m (-114593410248) (v 27)) (a (m 1205241904 (v 30)) (a (m (-80000006000) (v 31)) (a (m (-80000006000) (v 32)) (a (m 79999994000 (v 33)) (m (-1205241904) (v 34))))))))))))))))))))
def F929 (z:Site74) : Prop := holds (coords z) R929
def R930 : R := (q (a (k 20613283822243456) (a (m (-1464519288) (v 1)) (a (m (-16174915612) (v 4)) (a (m 84866934646 (v 5)) (a (m 164124980402 (v 6)) (a (m 65513343006 (v 7)) (a (m (-61990484638) (v 11)) (a (m (-898606422) (v 15)) (a (m (-8026177800) (v 18)) (a (m (-3301236040) (v 22)) (a (m 16052354800 (v 23)) (a (m (-49460987406) (v 25)) (a (m 19658221149 (v 26)) (a (m (-101223918155) (v 27)) (a (m (-77434375672) (v 31)) (a (m (-72076291282) (v 32)) (m 79999994000 (v 33)))))))))))))))))))
def F930 (z:Site74) : Prop := holds (coords z) R930
def R931 : R := (q (a (k 20854030007072640) (a (m (-2195080710) (v 1)) (a (m (-18953112068) (v 4)) (a (m 81833213058 (v 5)) (a (m 160856118274 (v 6)) (a (m 62867413734 (v 7)) (a (m (-240) (v 11)) (a (m (-1615216692) (v 13)) (a (m (-412365524) (v 15)) (a (m (-9689104149) (v 18)) (a (m 412408974 (v 22)) (a (m (-106356618370) (v 23)) (a (m (-43489205436) (v 25)) (a (m 15042209278 (v 26)) (a (m 154181822026 (v 27)) (a (m (-80000006000) (v 31)) (a (m (-32682429144) (v 32)) (m 79999994000 (v 33))))))))))))))))))))
def F931 (z:Site74) : Prop := holds (coords z) R931
def R932 : R := (q (a (k 23033226534286336) (a (m (-9415880646) (v 4)) (a (m 130838646856 (v 5)) (a (m (-18621614568) (v 6)) (a (m 78054264072 (v 7)) (a (m (-10000) (v 11)) (a (m (-884177056) (v 13)) (a (m (-365019376) (v 15)) (a (m (-20573774918) (v 18)) (a (m (-11636832948) (v 22)) (a (m 41147517836 (v 23)) (a (m (-36906714236) (v 25)) (a (m 19313617617 (v 26)) (a (m (-138515367525) (v 27)) (a (m (-100000006000) (v 31)) (a (m (-100000006000) (v 32)) (a (m 94428337572 (v 33)) (m (-1082548866) (v 36))))))))))))))))))))
def F932 (z:Site74) : Prop := holds (coords z) R932
def R933 : R := (q (a (k 23066287332463616) (a (m (-3392946534) (v 1)) (a (m (-15284165260) (v 4)) (a (m 69462449198 (v 5)) (a (m 197744437806 (v 6)) (a (m 69462433198 (v 7)) (a (m (-10000) (v 11)) (a (m (-1492064410) (v 13)) (a (m (-559774802) (v 15)) (a (m (-4731208599) (v 18)) (a (m 9462401198 (v 22)) (a (m (-16000) (v 23)) (a (m (-60000016000) (v 25)) (a (m (-8004216575) (v 26)) (a (m (-51995767425) (v 27)) (a (m (-48365793736) (v 31)) (a (m (-60000006000) (v 32)) (a (m 51857224462 (v 33)) (m (-3374630938) (v 36)))))))))))))))))))))
def F933 (z:Site74) : Prop := holds (coords z) R933
def R934 : R := (q (a (k 25982905572466688) (a (m (-5394749368) (v 1)) (a (m (-6053521350) (v 4)) (a (m 93371182516 (v 5)) (a (m 211187455188 (v 6)) (a (m 80177869026 (v 7)) (a (m (-240) (v 11)) (a (m (-88934313) (v 18)) (a (m (-13015444864) (v 22)) (a (m (-400) (v 23)) (a (m (-80000000400) (v 25)) (a (m 24774120987 (v 26)) (a (m (-104774120587) (v 27)) (a (m (-80000006000) (v 31)) (a (m (-6000) (v 32)) (a (m 79999994000 (v 33)) (m (-8692169454) (v 36)))))))))))))))))))
def F934 (z:Site74) : Prop := holds (coords z) R934
def R935 : R := (q (a (k 62559729199153152) (a (m (-4073727925) (v 4)) (a (m 359512019968 (v 5)) (a (m 480235011072 (v 6)) (a (m 209936757760 (v 7)) (a (m (-144985747456) (v 11)) (a (m (-4237923718) (v 15)) (a (m (-46193992920) (v 18)) (a (m (-57187276368) (v 22)) (a (m 92387985840 (v 23)) (a (m (-117548771920) (v 25)) (a (m 59660164226 (v 26)) (a (m (-361984907826) (v 27)) (a (m (-149575262208) (v 31)) (a (m (-149575262208) (v 32)) (a (m 419873515520 (v 33)) (m (-117893546) (v 36)))))))))))))))))))
def F935 (z:Site74) : Prop := holds (coords z) R935
def R936 : R := (q (a (k 148934623997460480) (a (m (-70739495672) (v 4)) (a (m 1066168067474 (v 5)) (a (m 923436113518 (v 6)) (a (m 497401051248 (v 7)) (a (m (-4000) (v 11)) (a (m (-142348376383) (v 18)) (a (m (-284070263460) (v 22)) (a (m 6315437040 (v 23)) (a (m (-212704298482) (v 25)) (a (m 142035125730 (v 26)) (a (m (-367370298292) (v 27)) (a (m (-808974286044) (v 31)) (a (m (-631681682420) (v 32)) (m 754594782682 (v 33)))))))))))))))))
def F936 (z:Site74) : Prop := holds (coords z) R936
def R937 : R := (q (a (k 148977463552114688) (a (m (-71037993356) (v 4)) (a (m 1065569932348 (v 5)) (a (m 923493937636 (v 6)) (a (m 497265973496 (v 7)) (a (m (-4000) (v 11)) (a (m (-142075992713) (v 18)) (a (m (-284151973426) (v 22)) (a (m (-142075994714) (v 23)) (a (m (-213113988070) (v 25)) (a (m 142075980713 (v 26)) (a (m (-71037979355) (v 27)) (a (m (-808631155660) (v 31)) (a (m (-631510138462) (v 32)) (m 607624107940 (v 33)))))))))))))))))
def F937 (z:Site74) : Prop := holds (coords z) R937
def R938 : R := (q (a (k 286497045338690960) (a (m (-10368723011) (v 4)) (a (m 1658020564384 (v 5)) (a (m 2273108932832 (v 6)) (a (m 982782374304 (v 7)) (a (m (-21464940858) (v 13)) (a (m (-207616317966) (v 18)) (a (m (-260005554148) (v 22)) (a (m 415232635932 (v 23)) (a (m (-567549738372) (v 25)) (a (m 273224272466 (v 26)) (a (m (-1671239282702) (v 27)) (a (m 69611097696 (v 30)) (a (m (-1261226765088) (v 31)) (a (m (-1261226765088) (v 32)) (a (m 1186755644160 (v 33)) (m (-69611097696) (v 34)))))))))))))))))))
def F938 (z:Site74) : Prop := holds (coords z) R938
def R939 : R := (q (a (k 13212396391630570656) (a (m (-743952391168) (v 1)) (a (m (-4561084674908) (v 4)) (a (m 66425308429824 (v 5)) (a (m 94950890487424 (v 6)) (a (m 40892050374592 (v 7)) (a (m (-81784100749184) (v 11)) (a (m (-1242646893238) (v 15)) (a (m (-6732740467862) (v 18)) (a (m (-12067777119508) (v 22)) (a (m 13465480935724 (v 23)) (a (m (-27426569438868) (v 25)) (a (m 12600296983873 (v 26)) (a (m (-66957828294189) (v 27)) (a (m (-48595782181440) (v 31)) (a (m (-48595782181440) (v 32)) (a (m 81784100749184 (v 33)) (m (-751417289778) (v 36))))))))))))))))))))
def F939 (z:Site74) : Prop := holds (coords z) R939
def R940 : R := (q (a (k 212112206920020007968) (a (m (-14548323296192) (v 1)) (a (m (-175427333388497) (v 4)) (a (m 914409412949056 (v 5)) (a (m 1617882815977728 (v 6)) (a (m 650997504727360 (v 7)) (a (m (-1301995009454720) (v 11)) (a (m (-14491147211758) (v 15)) (a (m (-120981082647094) (v 18)) (a (m (-21449742927508) (v 22)) (a (m 241962165294188 (v 23)) (a (m (-409035339433172) (v 25)) (a (m 158811519180709 (v 26)) (a (m (-1051771189202257) (v 27)) (a (m (-714409930403648) (v 31)) (a (m (-714409930403648) (v 32)) (a (m 1301995009454720 (v 33)) (m (-11424013516956) (v 36))))))))))))))))))))
def F940 (z:Site74) : Prop := holds (coords z) R940
def R941 : R := (q (a (k 563143714723457112288) (a (m (-140851345063102) (v 4)) (a (m 3354615367463520 (v 5)) (a (m 3745934364586432 (v 6)) (a (m 1872967182293216 (v 7)) (a (m (-2028185468637632) (v 11)) (a (m (-14413125506730) (v 15)) (a (m (-546867243115350) (v 18)) (a (m (-387913698939604) (v 22)) (a (m 1093734486230700 (v 23)) (a (m (-779232696062516) (v 25)) (a (m 483328061698919 (v 26)) (a (m (-3450029730222835) (v 27)) (a (m (-1481648185170304) (v 31)) (a (m (-1481648185170304) (v 32)) (a (m 3745934364586432 (v 33)) (m (-78625447542046) (v 36)))))))))))))))))))
def F941 (z:Site74) : Prop := holds (coords z) R941
def R942 : R := (q (a (k 5182329812927703356416) (a (m (-5271797243564984) (v 4)) (a (m 27782515993267200 (v 5)) (a (m 34746883931990016 (v 6)) (a (m 17373441965995008 (v 7)) (a (m 46323430400 (v 11)) (a (m (-423370204539996) (v 15)) (a (m (-4363690714208268) (v 18)) (a (m (-1681692598855656) (v 22)) (a (m 8727381428416536 (v 23)) (a (m (-8646060537578472) (v 25)) (a (m 3671915695734595 (v 26)) (a (m (-29772739090146139) (v 27)) (a (m (-10409074027272192) (v 31)) (m 34746883931990016 (v 33)))))))))))))))))
def F942 (z:Site74) : Prop := holds (coords z) R942
def R943 : R := (q (a (k 5224808264713754796544) (a (m (-822823355635462) (v 4)) (a (m 31987988048071912 (v 5)) (a (m 36195807409365496 (v 6)) (a (m 17597903676845376 (v 7)) (a (m (-13190346467295608) (v 11)) (a (m (-435305513273248) (v 15)) (a (m (-4337927195513870) (v 18)) (a (m (-5714229980198796) (v 22)) (a (m 8675854391027740 (v 23)) (a (m (-8922049285817636) (v 25)) (a (m 4982684168466101 (v 26)) (a (m (-31256442236339217) (v 27)) (a (m (-14803956828292252) (v 31)) (a (m (-2199737959605672) (v 32)) (a (m 35195807353690752 (v 33)) (m (-324481758394654) (v 36)))))))))))))))))))
def F943 (z:Site74) : Prop := holds (coords z) R943
def R944 : R := (q (a (k 5224893494793999270912) (a (m (-822823355635462) (v 4)) (a (m 31987988048071912 (v 5)) (a (m 36195807409365496 (v 6)) (a (m 17597903676845376 (v 7)) (a (m (-13190346467295608) (v 11)) (a (m (-435305513273248) (v 15)) (a (m (-4337927195513870) (v 18)) (a (m (-5714229980198796) (v 22)) (a (m 8675854391027740 (v 23)) (a (m (-8922049285817636) (v 25)) (a (m 4982684168466101 (v 26)) (a (m (-31256442236339217) (v 27)) (a (m (-14803956828292252) (v 31)) (a (m (-2199737959605672) (v 32)) (a (m 35195807353690752 (v 33)) (m (-324481758394654) (v 36)))))))))))))))))))
def F944 (z:Site74) : Prop := holds (coords z) R944
def R945 : R := (q (a (k 5225063954954488219648) (a (m (-822823355635462) (v 4)) (a (m 31987988048071912 (v 5)) (a (m 36195807409365496 (v 6)) (a (m 17597903676845376 (v 7)) (a (m (-13190346467295608) (v 11)) (a (m (-435305513273248) (v 15)) (a (m (-4337927195513870) (v 18)) (a (m (-5714229980198796) (v 22)) (a (m 8675854391027740 (v 23)) (a (m (-8922049285817636) (v 25)) (a (m 4982684168466101 (v 26)) (a (m (-31256442236339217) (v 27)) (a (m (-14803956828292252) (v 31)) (a (m (-2199737959605672) (v 32)) (a (m 35195807353690752 (v 33)) (m (-324481758394654) (v 36)))))))))))))))))))
def F945 (z:Site74) : Prop := holds (coords z) R945
def R946 : R := (q (a (k 5611033588406510022880) (a (m (-268317721613152) (v 1)) (a (m (-730538206539231) (v 4)) (a (m 28154559366661648 (v 5)) (a (m 43443221992804304 (v 6)) (a (m 18094850637128240 (v 7)) (a (m (-26129992544723072) (v 11)) (a (m (-667139667373477) (v 13)) (a (m (-2924787109553070) (v 18)) (a (m (-4210134510427268) (v 22)) (a (m 5849574219106140 (v 23)) (a (m (-12245276418022100) (v 25)) (a (m 5351060640360120 (v 26)) (a (m (-29295485496594500) (v 27)) (a (m (-20119417459066816) (v 31)) (a (m (-18377558099541120) (v 32)) (m 26129992544723072 (v 33)))))))))))))))))))
def F946 (z:Site74) : Prop := holds (coords z) R946
def R947 : R := (q (a (k 5734948073272545223760) (a (m (-1917646124325648) (v 4)) (a (m 33752469929216280 (v 5)) (a (m 39658399379550472 (v 6)) (a (m 18352717327191688 (v 7)) (a (m (-19567155240625296) (v 11)) (a (m (-336562757531819) (v 15)) (a (m (-4418067215300156) (v 18)) (a (m (-6563618171424280) (v 22)) (a (m 8836134430600312 (v 23)) (a (m (-9516582896591376) (v 25)) (a (m 5469269286639289 (v 26)) (a (m (-32658121044431289) (v 27)) (a (m (-17138279413758080) (v 31)) (a (m (-17138279413758080) (v 32)) (a (m 34966907842649888 (v 33)) (m (-488367496711020) (v 36)))))))))))))))))))
def F947 (z:Site74) : Prop := holds (coords z) R947
def R948 : R := (q (a (k 44800473288333889442816) (a (m (-2699205161424491) (v 4)) (a (m 258168096130892800 (v 5)) (a (m 301280646565324800 (v 6)) (a (m 150640323282662400 (v 7)) (a (m (-74777351141520384) (v 11)) (a (m (-3025407376533900) (v 15)) (a (m (-33279481141872900) (v 18)) (a (m (-40968810564484600) (v 22)) (a (m 66558962283745800 (v 23)) (a (m (-84081360998916600) (v 25)) (a (m 42722947409860191 (v 26)) (a (m (-259922232976268391) (v 27)) (a (m (-107527772848230400) (v 31)) (m 301280646565324800 (v 33)))))))))))))))))
def F948 (z:Site74) : Prop := holds (coords z) R948
def R949 : R := (q (a (k 439188848557084275464704) (a (m (-27210266616899116) (v 4)) (a (m 2522051811443325440 (v 5)) (a (m 3376291696922312192 (v 6)) (a (m 1474585877091409408 (v 7)) (a (m (-676598290887556096) (v 11)) (a (m (-29980208836475812) (v 15)) (a (m (-323581672243635661) (v 18)) (a (m (-400302589864644710) (v 22)) (a (m 647163344487271322 (v 23)) (a (m (-827422532604138086) (v 25)) (a (m 418802236248292674 (v 26)) (a (m (-2540551457826973404) (v 27)) (a (m (-1047465934351916032) (v 31)) (a (m (-1047465934351916032) (v 32)) (m 2949171754182818816 (v 33))))))))))))))))))
def F949 (z:Site74) : Prop := holds (coords z) R949
def R950 : R := (q (a (k 657530734282995268178944) (a (m (-681286822934907713) (v 4)) (a (m 3536669475433248000 (v 5)) (a (m 4414364780906764800 (v 6)) (a (m 2207182390453382400 (v 7)) (a (m (-54510170947544250) (v 15)) (a (m (-556988906539048200) (v 18)) (a (m (-215509271901769200) (v 22)) (a (m (-192388911096543728) (v 23)) (a (m (-1093204577375286000) (v 25)) (a (m 463526169367425019 (v 26)) (a (m (-1171952924549623563) (v 27)) (a (m (-1329487084979865600) (v 31)) (m 4414364780906764800 (v 33))))))))))))))))
def F950 (z:Site74) : Prop := holds (coords z) R950
def R951 : R := (q (a (k 781154570938717126580224) (a (m (-47620012528588093) (v 4)) (a (m 4497733790220223488 (v 5)) (a (m 5251474460037371904 (v 6)) (a (m 2625737230018685952 (v 7)) (a (m (-1223886272522319872) (v 11)) (a (m (-53465871993417936) (v 15)) (a (m (-578893914841571160) (v 18)) (a (m (-714208730518395216) (v 22)) (a (m 1157787829683142320 (v 23)) (a (m (-1467949400335543632) (v 25)) (a (m 744895024740756496 (v 26)) (a (m (-4528420084442584768) (v 27)) (a (m (-1871996560201537536) (v 31)) (m 5251474460037371904 (v 33)))))))))))))))))
def F951 (z:Site74) : Prop := holds (coords z) R951
def R952 : R := (q (a (k 972019656623874770475348191726848) (a (m (-80029327682241932560054272) (v 1)) (a (m (-333228165618609309934891216) (v 4)) (a (m 4297724131462789951696266624 (v 5)) (a (m 7263096541117290131376849024 (v 6)) (a (m 2949155342553814301448676032 (v 7)) (a (m (-5898310685107628602897352064) (v 11)) (a (m (-83421336565093654988348899) (v 15)) (a (m (-299455486862832407315060104) (v 18)) (a (m (-749657815183310835617470384) (v 22)) (a (m 598910973725664814630120208 (v 23)) (a (m (-2350244368828149486818555824) (v 25)) (a (m 926987551211386005472611528 (v 26)) (a (m (-4475053867490865121551407768) (v 27)) (a (m (-3297687331909360588969451136) (v 31)) (a (m (-3297687331909360588969451136) (v 32)) (a (m 5898310685107628602897352064 (v 33)) (m (-2919884197939389348948247) (v 36))))))))))))))))))))
def F952 (z:Site74) : Prop := holds (coords z) R952
def R953 : R := (q (a (k 2721032697679343912164902644382304) (a (m (-205038065615215661757011264) (v 1)) (a (m (-2462058979786485117516686032) (v 4)) (a (m 12261809348652191362472156672 (v 5)) (a (m 22182437455320010131077478016 (v 6)) (a (m 8863852696665465821208999680 (v 7)) (a (m (-1202175702918460935544683008) (v 11)) (a (m (-206199119939791537228948025) (v 15)) (a (m (-1658708148379699451114066435) (v 18)) (a (m (-80540355227326639035024122) (v 22)) (a (m 3317416296759398902228132870 (v 23)) (a (m (-5546436399906066918980866810) (v 25)) (a (m 1976361438316517300861463098 (v 26)) (a (m (-14157630431741382024298595648) (v 27)) (a (m (-3397956651986725541263156992) (v 31)) (a (m (-4154107262420353458643616560) (v 32)) (a (m 17727705393330931642417999360 (v 33)) (m (-230860038921818195690328561) (v 36))))))))))))))))))))
def F953 (z:Site74) : Prop := holds (coords z) R953
def R954 : R := (q (a (k 75654534373224442892046748277923840) (a (m (-11667518102208095012941873152) (v 1)) (a (m (-10577876933961377272133276743) (v 4)) (a (m 229783792884532502079572705280 (v 5)) (a (m 654584872401064136416917331968 (v 6)) (a (m 229783792884532502079572705280 (v 7)) (a (m 5614472067418659020800000 (v 11)) (a (m (-5900654049915956050569720834) (v 15)) (a (m 6531189917127093410567667912 (v 18)) (a (m (-13062379834254186821135335824) (v 22)) (a (m (-13062379834254186821135335824) (v 23)) (a (m (-242846172718786688900708041104) (v 25)) (a (m 72136964469532739458287445618 (v 26)) (a (m (-288858377519811054716724815074) (v 27)) (a (m (-157342055800228050187422318592) (v 31)) (a (m (-157342055800228050187422318592) (v 32)) (a (m 302225529968836953971723091968 (v 33)) (m (-8529079978857113355537686198) (v 36))))))))))))))))))))
def F954 (z:Site74) : Prop := holds (coords z) R954
def R955 : R := (q (a (k 224789301247370366399459744684454912) (a (m (-5366300649314266319516547072) (v 1)) (a (m (-483417301470452965487436526556) (v 4)) (a (m 1188212699455335564322518434304 (v 5)) (a (m 1752454503760706556346963897856 (v 6)) (a (m 739160685482666837571838358016 (v 7)) (a (m (-1478321370965333675143676716032) (v 11)) (a (m (-17000974931566132376266924887) (v 15)) (a (m (-135585453845011206304210092036) (v 18)) (a (m (-177881106282646314142259892216) (v 22)) (a (m 271170907690022412608420184072 (v 23)) (a (m (-467989777792644424963418173944) (v 25)) (a (m 214369994953521178502696092275 (v 26)) (a (m (-1224701588126210428682954634363) (v 27)) (a (m (-615407334101410982655693035520) (v 31)) (a (m (-615407334101410982655693035520) (v 32)) (a (m 1018536755694036415753963545600 (v 33)) (m (-1005145856438149363665035781) (v 36))))))))))))))))))))
def F955 (z:Site74) : Prop := holds (coords z) R955
def R956 : R := (q (a (k 543559310613164284989539374307737600) (a (m (-255501858021392816807757501315) (v 4)) (a (m 3893589439543484482496897824000 (v 5)) (a (m 19192440680666490820683031920736 (v 6)) (a (m 1819540821015930797186355178240 (v 7)) (a (m 56614021042290260517632000 (v 11)) (a (m (-517117347439369032831619242250) (v 18)) (a (m (-1039813923648815619647304161260) (v 22)) (a (m 1034234694878738065663238484500 (v 23)) (a (m (-785306126137192731523116693740) (v 25)) (a (m 518378553975261960019626020725 (v 26)) (a (m (-3372154069869930822869219683465) (v 27)) (a (m 4015593658414468750639674124824 (v 30)) (a (m (-2074048618527553685310542645760) (v 31)) (a (m (-2074048618527553685310542645760) (v 32)) (a (m 3639081642031861594372710356480 (v 33)) (m (-4015593658414468750639674124824) (v 34)))))))))))))))))))
def F956 (z:Site74) : Prop := holds (coords z) R956
def R957 : R := (q (a (k 6123969303026910518908746418146508800) (a (m (-2882909425395613552122563011125) (v 4)) (a (m 43931084615307139516083378086400 (v 5)) (a (m 88442240595317168653303762803776 (v 6)) (a (m 20512568691972205221517530624000 (v 7)) (a (m 314828639564355806689728000 (v 11)) (a (m (-5834597175470479466979823652100) (v 18)) (a (m (-11749321572393975360606200158200) (v 22)) (a (m 11669194350940958933959647304200 (v 23)) (a (m (-8843374341031246287557883319800) (v 25)) (a (m 5840272238757048148068186205050 (v 26)) (a (m (-38022035281670212303545364133250) (v 27)) (a (m 22270918116252854814343583001012 (v 30)) (a (m (-23418515923334934294565847462400) (v 31)) (a (m (-23418515923334934294565847462400) (v 32)) (a (m 41025137383944410443035061248000 (v 33)) (m (-22270918116252854814343583001012) (v 34)))))))))))))))))))
def F957 (z:Site74) : Prop := holds (coords z) R957
def R958 : R := (q (a (k 225903030292558872561863956033013022720) (a (m (-107508662309134986174867574915660) (v 4)) (a (m 1617362868043477246834754941122560 (v 5)) (a (m 15319146804036803276536788832751640 (v 6)) (a (m 754558641417450303237513907558400 (v 7)) (a (m 50407610803582058666408704000 (v 11)) (a (m (-215648588164588801282347571314680) (v 18)) (a (m (-431507050296849341032545890934800) (v 22)) (a (m 431297176329177602564695142629360 (v 23)) (a (m (-323261465088272700672818764929040) (v 25)) (a (m 215437917988356468736518817933095 (v 26)) (a (m (-1401293735734984374538727868120855) (v 27)) (a (m 3579985336732252505244990755351724 (v 30)) (a (m (-1905224558497294881893685775986720) (v 31)) (a (m (-862804226626026943597241033564160) (v 32)) (a (m 1509117282834900606475027815116800 (v 33)) (m (-3579985336732252505244990755351724) (v 34)))))))))))))))))))
def F958 (z:Site74) : Prop := holds (coords z) R958
def R959 : R := (q (a (k 38411248055952052556372626277547973725184) (a (m (-4181956879543295131176120455321088) (v 1)) (a (m (-16667744711099026186152191033516045) (v 4)) (a (m 158658974742978448869811592846914560 (v 5)) (a (m 313391379286080368723328049693794816 (v 6)) (a (m 121149056166922175746667000976668160 (v 7)) (a (m 10112828540025129987189766113280 (v 11)) (a (m (-1670363561590005912515032606721910) (v 15)) (a (m (-18754959288028136561572295935123200) (v 18)) (a (m 37509918576056273123144591870246400 (v 23)) (a (m (-83639137590865902623522409106421760) (v 25)) (a (m 30851202424288546697423246064464905 (v 26)) (a (m (-189510177167266995567234838911379465) (v 27)) (a (m (-37509918576056273123144591870246400) (v 31)) (a (m (-37509918576056273123144591870246400) (v 32)) (a (m 242298112333844351493334001953336320 (v 33)) (m (-8260162920471966528181840975681920) (v 36)))))))))))))))))))
def F959 (z:Site74) : Prop := holds (coords z) R959
def R960 : R := (q (a (k 38705209811368536791848033172400191734734848) (a (m (-5584010972536644167126105811048175616) (v 1)) (a (m (-334051747177041949322399329332628364340) (v 4)) (a (m 123996569783787213151925320112040595456 (v 5)) (a (m 330653673537752378534723148834291536640 (v 6)) (a (m 117838394617260048247223718166502053888 (v 7)) (a (m (-380861074520472844839726187420256673792) (v 11)) (a (m (-3015318746645052780319536891072534823) (v 15)) (a (m 1244221362445290608472882354733228348 (v 18)) (a (m (-8646617891417746121647366655004998264) (v 22)) (a (m (-2488442724890581216945764709466456696) (v 23)) (a (m (-120326837342150629464169482875968510584) (v 25)) (a (m 36908960002893177954192370152930523389 (v 26)) (a (m (-152258911895262644984470323609966120581) (v 27)) (a (m (-6158175166527164904701601945538541568) (v 31)) (a (m 235676789234520096494447436333004107776 (v 33)) (m (-3927375259594416398332891687184303393) (v 36)))))))))))))))))))
def F960 (z:Site74) : Prop := holds (coords z) R960
def R961 : R := (q (a (k 101699402956773056622901122245849128543486272) (a (m (-8443098114895627523117787107796363392) (v 1)) (a (m (-102336495606992044503218396440750646621) (v 4)) (a (m 389460559786548255252467432476903399296 (v 5)) (a (m 841846450430650532343270718932075557376 (v 6)) (a (m 313975530529278034334248578463357308160 (v 7)) (a (m (-552466031801285847750278302913168525184) (v 11)) (a (m (-8833145236188722122662649734497936386) (v 13)) (a (m (-2692606615122327343354908413491186068) (v 15)) (a (m (-42768425746688996622029969646614621734) (v 18)) (a (m 10051822236107772325841085279683152332 (v 22)) (a (m 85536851493377993244059939293229243468 (v 23)) (a (m (-228438679035900041090188639170128064692) (v 25)) (a (m 70487951206111713075036318140673387591 (v 26)) (a (m (-470000333228767740653344835897259939219) (v 27)) (a (m (-351421925962677513622203242999396598848) (v 31)) (a (m (-351421925962677513622203242999396598848) (v 32)) (m 504995637974850924960315395794441008448 (v 33))))))))))))))))))))
def F961 (z:Site74) : Prop := holds (coords z) R961
def R962 : R := (q (a (k 54776026395971918731961506314873301690178718308352) (a (m (-8430246024649266614168944438816100216265728) (v 1)) (a (m (-33414598861862890066504135867614514935827532) (v 4)) (a (m 166497358986823015629836652666617979271248128 (v 5)) (a (m 474488733637361562954304338698365276945047168 (v 6)) (a (m 166497358986823015629836652666617979271248128 (v 7)) (a (m (-349855210022944564488011194210868158975027712) (v 11)) (a (m (-4670576657787957253388172536838572543324161) (v 15)) (a (m 7009672889484293722108707932775054150239052 (v 18)) (a (m (-14019345778968587444217415865550108300478104) (v 22)) (a (m (-14019345778968587444217415865550108300478104) (v 23)) (a (m (-180516704765791603074054068532168087571726232) (v 25)) (a (m 52237380048771397717636824608364815777157663 (v 26)) (a (m (-204715393256625825903256061409432686747927687) (v 27)) (a (m (-303488856887373598110081999797379607785566208) (v 31)) (a (m (-303488856887373598110081999797379607785566208) (v 32)) (a (m 332994717973646031259673305333235958542496256 (v 33)) (m (-4021596139060876812319702542412646060424607) (v 36))))))))))))))))))))
def F962 (z:Site74) : Prop := holds (coords z) R962
def R963 : R := (q (a (k 683657119593757981935303974224281562915659029760807936) (a (m (-73487338245333981576322316518442636669416163840) (v 1)) (a (m (-297988373568568793144666034815220549097436543261) (v 4)) (a (m 2795449929102506653456890049933159090017910626304 (v 5)) (a (m 5470389041232663582835022371204471064784658990080 (v 6)) (a (m 2132598347004593142491668190151005911703116951552 (v 7)) (a (m (-5269161013738823471952116864054944071459153255936) (v 11)) (a (m (-30079321057193024698394900337448493593296744752) (v 13)) (a (m (-2471924035835413150601515722017928824769133466) (v 15)) (a (m (-328214130600399155290540910898360981167213158920) (v 18)) (a (m (-6423320897115200384140037985431215980367356912) (v 22)) (a (m 656428261200798310581081821796721962334426317840 (v 23)) (a (m (-1476170085803794831910586368354283949368690633712) (v 25)) (a (m 551295100633236807106937234606994280358499446503 (v 26)) (a (m (-3340321708838628260179687246554722154396042715895) (v 27)) (a (m (-1274143165875716241897211328318789488698981726208) (v 31)) (a (m (-1274143165875716241897211328318789488698981726208) (v 32)) (a (m 4265196694009186284983336380302011823406233903104 (v 33)) (m (-141174735077675552266931344473663668688930731482) (v 36)))))))))))))))))))))
def F963 (z:Site74) : Prop := holds (coords z) R963
def R964 : R := (q (k 0))
def F964 (z:Site74) : Prop := holds (coords z) R964
def F965 (z:Site74) : Prop := (F15 z∧F240 z)∨(F14 z∧F15 z)∨(F15 z∧F16 z)
def F966 (z:Site74) : Prop := F324 z∨F325 z∨F324 z
def F967 (z:Site74) : Prop := (F70 z∧(F145 z∧F176 z))∨(F88 z∧(F101 z∧F171 z))∨F216 z∨(F61 z∧F206 z)∨((F113 z∧F292 z)∧(F343 z∧F351 z))∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))
def F968 (z:Site74) : Prop := (F85 z∧(F107 z∧F176 z))∨(F183 z∧(F184 z∧F193 z))∨(F70 z∧(F183 z∧F193 z))∨F220 z∨F95 z∨((F80 z∧F99 z)∧(F172 z∧F187 z))∨((F88 z∧F110 z)∧(F154 z∧F171 z))∨(F81 z∧(F100 z∧F186 z))∨((F66 z∧F77 z)∧(F93 z∧F191 z))∨((F83 z∧F105 z)∧(F164 z∧F180 z))
def F969 (z:Site74) : Prop := (F81 z∧(F186 z∧F343 z))∨(F77 z∧(F191 z∧F343 z))∨(F92 z∧F343 z)∨(F72 z∧(F84 z∧F343 z))∨(F91 z∧(F202 z∧F343 z))∨F88 z∨F40 z∨F206 z
def F970 (z:Site74) : Prop := F233 z∨F64 z∨(F205 z∧F229 z)∨F33 z
def F971 (z:Site74) : Prop := (F70 z∧F176 z)∨(F101 z∧F171 z)∨F216 z∨F206 z∨((F113 z∧F292 z)∧(F343 z∧F351 z))∨((F95 z∧F101 z)∧(F292 z∧F343 z))
def F972 (z:Site74) : Prop := (F107 z∧F176 z)∨(F183 z∧F184 z)∨(F70 z∧F183 z)∨F220 z∨F95 z∨(F99 z∧(F172 z∧F187 z))∨(F110 z∧(F154 z∧F171 z))∨(F100 z∧F186 z)∨(F66 z∧(F93 z∧F191 z))∨(F105 z∧(F164 z∧F180 z))
def F973 (z:Site74) : Prop := (F90 z∧F201 z)∨(F90 z∧F206 z)∨F210 z∨(F102 z∧F191 z)∨(F109 z∧F186 z)∨(F112 z∧(F176 z∧F292 z))∨((F113 z∧F162 z)∧(F292 z∧F351 z))
def F974 (z:Site74) : Prop := F59 z∨F254 z∨(F42 z∧F309 z)∨(F48 z∧F309 z)
def F975 (z:Site74) : Prop := F79 z∨F292 z∨F342 z∨F344 z∨F192 z∨F78 z
def F976 (z:Site74) : Prop := F67 z∨(F77 z∧(F191 z∧F343 z))∨F82 z∨F218 z
def F977 (z:Site74) : Prop := ((F113 z∧F176 z)∧(F292 z∧(F343 z∧F351 z)))∨((F111 z∧F191 z)∧(F292 z∧F343 z))∨(F68 z∧F206 z)∨(F108 z∧F201 z)∨F210 z
def F978 (z:Site74) : Prop := F964 z∨F964 z∨F964 z
def F979 (z:Site74) : Prop := (F15 z∧(F240 z∧F300 z))∨(F14 z∧(F15 z∧F300 z))∨(F15 z∧(F16 z∧F300 z))
def F980 (z:Site74) : Prop := F124 z∨F128 z
def F981 (z:Site74) : Prop := F123 z∨F119 z
def F982 (z:Site74) : Prop := F321 z∨F321 z∨F328 z
def F983 (z:Site74) : Prop := F206 z∨(F113 z∧F292 z)
def F984 (z:Site74) : Prop := (F70 z∧(F145 z∧F176 z))∨(F88 z∧(F101 z∧F171 z))∨F216 z∨(F61 z∧F206 z)∨(F113 z∧(F153 z∧F343 z))∨((F95 z∧F101 z)∧(F162 z∧F343 z))
def F985 (z:Site74) : Prop := (F81 z∧(F186 z∧F343 z))∨(F77 z∧(F191 z∧F343 z))∨(F92 z∧(F197 z∧F343 z))∨(F72 z∧(F84 z∧F343 z))∨(F91 z∧(F202 z∧F343 z))∨F88 z∨F40 z∨F206 z
def F986 (z:Site74) : Prop := (F321 z∧F323 z)∨(F321 z∧F323 z)∨F328 z
def F987 (z:Site74) : Prop := (F334 z∧(F339 z∧F340 z))∨(F339 z∧F340 z)∨(F334 z∧F336 z)
def F988 (z:Site74) : Prop := (F70 z∧F176 z)∨(F88 z∧(F101 z∧F171 z))∨F216 z∨F206 z∨((F113 z∧F153 z)∧(F292 z∧F343 z))∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))
def F989 (z:Site74) : Prop := (F107 z∧F176 z)∨(F183 z∧(F184 z∧F193 z))∨(F70 z∧(F183 z∧F193 z))∨F220 z∨F95 z∨(F99 z∧(F172 z∧F187 z))∨((F88 z∧F110 z)∧(F154 z∧F171 z))∨(F81 z∧(F100 z∧F186 z))∨((F66 z∧F77 z)∧(F93 z∧F191 z))∨(F105 z∧(F164 z∧F180 z))
def F990 (z:Site74) : Prop := (F81 z∧(F186 z∧F343 z))∨(F77 z∧(F191 z∧F343 z))∨(F92 z∧F343 z)∨(F72 z∧F343 z)∨(F91 z∧(F202 z∧F343 z))∨F88 z∨F40 z∨F206 z
def F991 (z:Site74) : Prop := F323 z∨F323 z∨F328 z
def F992 (z:Site74) : Prop := (F90 z∧F201 z)∨(F90 z∧F206 z)∨F210 z∨(F102 z∧F191 z)∨(F109 z∧F186 z)∨(F112 z∧(F176 z∧F292 z))∨(F113 z∧(F162 z∧F292 z))
def F993 (z:Site74) : Prop := F254 z∨(F26 z∧F251 z)∨F26 z∨F44 z
def F994 (z:Site74) : Prop := (F339 z∧F340 z)∨(F339 z∧F340 z)∨F336 z
def F995 (z:Site74) : Prop := (F321 z∧F323 z)∨(F321 z∧(F323 z∧F325 z))∨F328 z
def F996 (z:Site74) : Prop := ((F113 z∧F176 z)∧(F292 z∧F343 z))∨((F111 z∧F191 z)∧(F292 z∧F343 z))∨(F68 z∧F206 z)∨(F108 z∧F201 z)∨F210 z
def F997 (z:Site74) : Prop := F339 z∨F339 z∨F336 z
def F998 (z:Site74) : Prop := (F113 z∧(F176 z∧F292 z))∨(F111 z∧(F191 z∧F292 z))∨(F68 z∧F206 z)∨(F108 z∧F201 z)∨F210 z
def F999 (z:Site74) : Prop := (F70 z∧F176 z)∨(F88 z∧(F101 z∧F171 z))∨F216 z∨(F61 z∧F206 z)∨((F113 z∧F153 z)∧(F292 z∧(F343 z∧F351 z)))∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))
def F1000 (z:Site74) : Prop := (F81 z∧(F186 z∧F343 z))∨(F77 z∧(F191 z∧F343 z))∨(F92 z∧(F197 z∧F343 z))∨(F84 z∧(F201 z∧F343 z))∨(F91 z∧(F202 z∧F343 z))∨F88 z∨F40 z∨F206 z
def F1001 (z:Site74) : Prop := F324 z∨F325 z∨(F324 z∧F329 z)
def F1002 (z:Site74) : Prop := (F70 z∧F145 z)∨(F88 z∧(F101 z∧F171 z))∨F216 z∨(F61 z∧(F73 z∧F206 z))∨((F113 z∧F153 z)∧(F292 z∧F351 z))∨((F95 z∧F101 z)∧(F162 z∧F292 z))
def F1003 (z:Site74) : Prop := F85 z∨F184 z∨F70 z∨F220 z∨F95 z∨F80 z∨(F88 z∧F171 z)∨F81 z∨F77 z∨F83 z
def F1004 (z:Site74) : Prop := (F107 z∧F176 z)∨(F183 z∧F184 z)∨(F70 z∧F183 z)∨F220 z∨F95 z∨(F99 z∧(F172 z∧F187 z))∨(F110 z∧(F154 z∧F171 z))∨(F100 z∧F186 z)∨(F93 z∧F191 z)∨(F105 z∧(F164 z∧F180 z))
def F1005 (z:Site74) : Prop := F255 z∨(F22 z∧F25 z)∨F22 z
def F1006 (z:Site74) : Prop := F15 z∨F15 z∨F15 z
def F1007 (z:Site74) : Prop := (F90 z∧F201 z)∨(F90 z∧F206 z)∨F210 z∨(F102 z∧F191 z)∨(F109 z∧F186 z)∨((F112 z∧F176 z)∧(F292 z∧F343 z))∨((F113 z∧F162 z)∧(F292 z∧F343 z))
def F1008 (z:Site74) : Prop := F339 z∨F339 z∨F338 z
def F1009 (z:Site74) : Prop := ((F113 z∧F176 z)∧(F292 z∧F343 z))∨((F111 z∧F191 z)∧(F292 z∧F343 z))∨(F68 z∧(F86 z∧F206 z))∨(F108 z∧F201 z)∨F210 z
def F1010 (z:Site74) : Prop := (F323 z∧F324 z)∨(F323 z∧F325 z)∨(F324 z∧F328 z)
def F1011 (z:Site74) : Prop := (F339 z∧F340 z)∨(F335 z∧(F339 z∧F340 z))∨F338 z
def F1012 (z:Site74) : Prop := F206 z∨(F113 z∧F191 z)
def F1013 (z:Site74) : Prop := (F321 z∧(F323 z∧F324 z))∨(F321 z∧(F323 z∧F325 z))∨(F324 z∧(F328 z∧F329 z))
def F1014 (z:Site74) : Prop := (F321 z∧F323 z)∨(F321 z∧F323 z)∨(F328 z∧F329 z)
def F1015 (z:Site74) : Prop := (F70 z∧(F145 z∧F176 z))∨(F88 z∧(F101 z∧F171 z))∨F216 z∨(F61 z∧(F106 z∧F206 z))∨((F113 z∧F153 z)∧(F292 z∧(F343 z∧F351 z)))∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))
def F1016 (z:Site74) : Prop := ((F85 z∧F104 z)∧(F107 z∧F176 z))∨(F183 z∧(F184 z∧F193 z))∨(F70 z∧(F183 z∧F193 z))∨F220 z∨F95 z∨((F80 z∧F99 z)∧(F172 z∧F187 z))∨((F88 z∧F104 z)∧(F110 z∧(F154 z∧F171 z)))∨((F81 z∧F97 z)∧(F100 z∧F186 z))∨(F66 z∧(F77 z∧F191 z))∨((F83 z∧F97 z)∧(F105 z∧(F164 z∧F180 z)))
def F1017 (z:Site74) : Prop := (F81 z∧(F186 z∧F343 z))∨(F77 z∧(F191 z∧F343 z))∨(F92 z∧F343 z)∨(F84 z∧F343 z)∨(F91 z∧F343 z)∨F88 z∨F40 z∨F206 z
def F1018 (z:Site74) : Prop := (F70 z∧F176 z)∨(F101 z∧F171 z)∨F216 z∨F206 z∨((F113 z∧F292 z)∧(F343 z∧F351 z))∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))
def F1019 (z:Site74) : Prop := (F104 z∧(F107 z∧F176 z))∨(F183 z∧F184 z)∨(F70 z∧F183 z)∨F220 z∨F95 z∨((F89 z∧F99 z)∧(F172 z∧F187 z))∨((F104 z∧F110 z)∧(F154 z∧F171 z))∨(F100 z∧F186 z)∨(F66 z∧(F89 z∧F191 z))∨(F105 z∧(F164 z∧F180 z))
def F1020 (z:Site74) : Prop := (F70 z∧F145 z)∨(F101 z∧F171 z)∨F216 z∨F106 z∨((F113 z∧F153 z)∧(F292 z∧F351 z))∨(F101 z∧(F162 z∧F292 z))
def F1021 (z:Site74) : Prop := (F70 z∧(F145 z∧F176 z))∨(F88 z∧(F101 z∧F171 z))∨F216 z∨(F61 z∧F206 z)∨((F113 z∧F153 z)∧(F292 z∧(F343 z∧F351 z)))∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))
def F1022 (z:Site74) : Prop := ((F85 z∧F104 z)∧(F107 z∧F176 z))∨(F183 z∧(F184 z∧F193 z))∨(F70 z∧(F183 z∧F193 z))∨F220 z∨F95 z∨((F80 z∧F89 z)∧(F99 z∧F187 z))∨((F88 z∧F104 z)∧(F110 z∧F171 z))∨((F81 z∧F97 z)∧(F100 z∧F186 z))∨((F66 z∧F77 z)∧(F89 z∧F191 z))∨((F83 z∧F97 z)∧(F105 z∧F180 z))
def F1023 (z:Site74) : Prop := (F70 z∧(F145 z∧F176 z))∨(F88 z∧(F101 z∧F171 z))∨F216 z∨(F61 z∧(F73 z∧F206 z))∨((F113 z∧F153 z)∧(F292 z∧(F343 z∧F351 z)))∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))
def F1024 (z:Site74) : Prop := ((F85 z∧F104 z)∧(F107 z∧F176 z))∨(F183 z∧(F184 z∧F193 z))∨(F70 z∧(F183 z∧F193 z))∨F220 z∨F95 z∨((F80 z∧F89 z)∧(F99 z∧F187 z))∨((F88 z∧F104 z)∧(F110 z∧F171 z))∨((F81 z∧F97 z)∧(F100 z∧F186 z))∨((F66 z∧F77 z)∧(F89 z∧(F93 z∧F191 z)))∨((F83 z∧F97 z)∧(F105 z∧F180 z))
def F1025 (z:Site74) : Prop := F163 z∨F96 z∨F112 z
def F1026 (z:Site74) : Prop := F233 z∨F64 z∨F229 z∨F33 z
def F1027 (z:Site74) : Prop := ((F113 z∧F153 z)∧(F292 z∧(F343 z∧F351 z)))∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))∨(F88 z∧(F101 z∧F171 z))∨F206 z∨F216 z∨(F70 z∧F176 z)
def F1028 (z:Site74) : Prop := ((F66 z∧F77 z)∧(F89 z∧F191 z))∨(F97 z∧(F105 z∧F180 z))∨(F89 z∧(F99 z∧F187 z))∨((F81 z∧F97 z)∧(F100 z∧F186 z))∨(F104 z∧(F107 z∧F176 z))∨F95 z∨(F70 z∧(F183 z∧F193 z))∨(F183 z∧(F184 z∧F193 z))∨F220 z∨((F88 z∧F104 z)∧(F110 z∧F171 z))
def F1029 (z:Site74) : Prop := F206 z∨(F81 z∧(F186 z∧F343 z))∨(F77 z∧(F191 z∧F343 z))∨(F197 z∧F343 z)∨(F201 z∧F343 z)∨(F91 z∧(F202 z∧F343 z))∨F40 z∨F88 z
def F1030 (z:Site74) : Prop := F33 z∨(F205 z∧F229 z)∨F233 z∨F64 z
def F1031 (z:Site74) : Prop := F64 z∨F233 z∨F32 z∨(F203 z∧F232 z)∨(F203 z∧(F221 z∧F229 z))
def F1032 (z:Site74) : Prop := ((F113 z∧F153 z)∧(F292 z∧F351 z))∨((F95 z∧F101 z)∧(F162 z∧F292 z))∨(F101 z∧F171 z)∨F206 z∨F216 z∨(F70 z∧F176 z)
def F1033 (z:Site74) : Prop := (F66 z∧(F93 z∧F191 z))∨(F105 z∧(F164 z∧F180 z))∨(F99 z∧(F172 z∧F187 z))∨(F100 z∧F186 z)∨(F107 z∧F176 z)∨F95 z∨(F70 z∧F183 z)∨(F183 z∧F184 z)∨F220 z∨(F110 z∧(F154 z∧F171 z))
def F1034 (z:Site74) : Prop := (F113 z∧(F292 z∧F343 z))∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))∨(F88 z∧(F101 z∧F171 z))∨(F61 z∧F206 z)∨F216 z∨(F70 z∧F176 z)
def F1035 (z:Site74) : Prop := ((F66 z∧F77 z)∧(F89 z∧F191 z))∨((F83 z∧F97 z)∧(F105 z∧F180 z))∨((F80 z∧F89 z)∧(F99 z∧F187 z))∨((F81 z∧F97 z)∧(F100 z∧F186 z))∨((F85 z∧F104 z)∧(F107 z∧F176 z))∨F95 z∨(F70 z∧(F183 z∧F193 z))∨(F183 z∧(F184 z∧F193 z))∨F220 z∨((F88 z∧F104 z)∧(F110 z∧F171 z))
def F1036 (z:Site74) : Prop := F283 z∨F964 z∨F280 z
def F1037 (z:Site74) : Prop := F64 z∨F233 z∨F32 z∨(F203 z∧F232 z)∨(F203 z∧F229 z)
def F1038 (z:Site74) : Prop := (F113 z∧(F292 z∧F343 z))∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))∨(F101 z∧F171 z)∨F206 z∨F216 z∨(F70 z∧F176 z)
def F1039 (z:Site74) : Prop := (F66 z∧(F93 z∧F191 z))∨(F97 z∧(F105 z∧F180 z))∨(F99 z∧F187 z)∨(F97 z∧(F100 z∧F186 z))∨(F104 z∧(F107 z∧F176 z))∨F95 z∨(F70 z∧F183 z)∨(F183 z∧F184 z)∨F220 z∨(F104 z∧(F110 z∧F171 z))
def F1040 (z:Site74) : Prop := (F70 z∧F176 z)∨(F88 z∧(F101 z∧F171 z))∨F216 z∨F206 z∨((F113 z∧F153 z)∧(F292 z∧(F343 z∧F351 z)))∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))
def F1041 (z:Site74) : Prop := (F104 z∧(F107 z∧F176 z))∨(F183 z∧(F184 z∧F193 z))∨(F70 z∧(F183 z∧F193 z))∨F220 z∨F95 z∨(F89 z∧(F99 z∧F187 z))∨((F88 z∧F104 z)∧(F110 z∧F171 z))∨((F81 z∧F97 z)∧(F100 z∧F186 z))∨((F66 z∧F77 z)∧(F89 z∧F191 z))∨(F97 z∧(F105 z∧F180 z))
def F1042 (z:Site74) : Prop := ((F85 z∧F104 z)∧(F107 z∧F176 z))∨(F183 z∧(F184 z∧F193 z))∨(F70 z∧(F183 z∧F193 z))∨F220 z∨F95 z∨(F80 z∧(F99 z∧F187 z))∨((F88 z∧F104 z)∧(F110 z∧F171 z))∨((F81 z∧F97 z)∧(F100 z∧F186 z))∨((F66 z∧F77 z)∧(F93 z∧F191 z))∨((F83 z∧F97 z)∧(F105 z∧F180 z))
def F1043 (z:Site74) : Prop := (F70 z∧F145 z)∨(F101 z∧F171 z)∨F216 z∨(F61 z∧F106 z)∨((F113 z∧F153 z)∧(F292 z∧(F343 z∧F351 z)))∨((F101 z∧F162 z)∧(F292 z∧F343 z))
def F1044 (z:Site74) : Prop := (F104 z∧(F107 z∧F176 z))∨(F183 z∧F184 z)∨(F70 z∧F183 z)∨F220 z∨F95 z∨(F99 z∧F187 z)∨(F104 z∧(F110 z∧F171 z))∨(F97 z∧(F100 z∧F186 z))∨(F66 z∧F191 z)∨(F97 z∧(F105 z∧F180 z))
def F1045 (z:Site74) : Prop := F255 z∨(F22 z∧F25 z)∨(F22 z∧F47 z)
def F1046 (z:Site74) : Prop := F324 z∨F964 z∨F324 z
def F1047 (z:Site74) : Prop := (F334 z∧F339 z)∨F339 z∨F334 z
def F1048 (z:Site74) : Prop := F253 z∨(F22 z∧F25 z)∨F22 z
def F1049 (z:Site74) : Prop := (F321 z∧F324 z)∨(F321 z∧F325 z)∨F324 z
def F1050 (z:Site74) : Prop := (F90 z∧F201 z)∨(F90 z∧F206 z)∨F210 z∨(F102 z∧F191 z)∨(F109 z∧F186 z)∨((F112 z∧F176 z)∧(F292 z∧F343 z))∨((F113 z∧F162 z)∧(F292 z∧(F343 z∧F351 z)))
def F1051 (z:Site74) : Prop := (F339 z∧F340 z)∨(F339 z∧F340 z)∨F338 z
def F1052 (z:Site74) : Prop := (F90 z∧F201 z)∨(F90 z∧F206 z)∨F210 z∨(F74 z∧(F102 z∧F191 z))∨(F81 z∧F109 z)∨((F112 z∧F176 z)∧(F292 z∧F343 z))∨((F113 z∧F162 z)∧(F292 z∧(F343 z∧F351 z)))
def F1053 (z:Site74) : Prop := F339 z∨F339 z∨F964 z
def F1054 (z:Site74) : Prop := (F71 z∧(F90 z∧F201 z))∨(F64 z∧(F90 z∧F206 z))∨F210 z∨(F102 z∧F191 z)∨(F81 z∧F109 z)∨((F112 z∧F176 z)∧(F292 z∧F343 z))∨((F113 z∧F162 z)∧(F292 z∧(F343 z∧F351 z)))
def F1055 (z:Site74) : Prop := F51 z∨F241 z∨(F23 z∧(F49 z∧F58 z))∨F239 z∨(F48 z∧F57 z)∨F50 z
def F1056 (z:Site74) : Prop := F254 z∨(F26 z∧F251 z)∨(F23 z∧F26 z)∨F44 z
def F1057 (z:Site74) : Prop := F59 z∨F254 z∨(F48 z∧F309 z)∨(F42 z∧F309 z)
def F1058 (z:Site74) : Prop := (F77 z∧F343 z)∨F67 z∨F82 z∨F218 z
def F1059 (z:Site74) : Prop := F254 z∨(F23 z∧F26 z)∨(F26 z∧F251 z)∨F44 z
def F1060 (z:Site74) : Prop := F51 z∨F241 z∨(F49 z∧F58 z)∨F239 z∨(F48 z∧F57 z)∨F50 z
def F1061 (z:Site74) : Prop := ((F113 z∧F176 z)∧(F292 z∧(F343 z∧F351 z)))∨((F111 z∧F191 z)∧(F292 z∧F343 z))∨(F68 z∧(F86 z∧F206 z))∨(F72 z∧(F108 z∧F201 z))∨F210 z
def F1062 (z:Site74) : Prop := ((F113 z∧F176 z)∧(F292 z∧(F343 z∧F351 z)))∨((F111 z∧F191 z)∧(F292 z∧F343 z))∨(F68 z∧(F86 z∧F206 z))∨(F108 z∧F201 z)∨F210 z
def F1063 (z:Site74) : Prop := ((F113 z∧F292 z)∧(F343 z∧F351 z))∨((F111 z∧F191 z)∧(F292 z∧F343 z))∨(F68 z∧(F86 z∧F206 z))∨(F108 z∧F201 z)∨F210 z
def F1064 (z:Site74) : Prop := (F113 z∧(F176 z∧F351 z))∨(F111 z∧F191 z)∨(F68 z∧F206 z)∨(F108 z∧F201 z)∨F210 z
def F1065 (z:Site74) : Prop := ((F113 z∧F176 z)∧(F292 z∧(F343 z∧F351 z)))∨((F111 z∧F191 z)∧(F292 z∧F343 z))∨((F68 z∧F69 z)∧(F86 z∧F206 z))∨(F72 z∧(F108 z∧F201 z))∨F210 z
def F1066 (z:Site74) : Prop := (F321 z∧(F323 z∧F324 z))∨(F321 z∧F323 z)∨(F324 z∧(F328 z∧F329 z))
def F1067 (z:Site74) : Prop := F254 z∨F76 z∨(F63 z∧F310 z)∨(F53 z∧F63 z)
def F1068 (z:Site74) : Prop := F237 z∨F52 z∨(F41 z∧F190 z)∨(F41 z∧F205 z)∨F55 z∨F221 z
def F1069 (z:Site74) : Prop := F60 z∨F236 z∨F45 z∨(F203 z∧F221 z)∨(F56 z∧F205 z)∨((F36 z∧F54 z)∧(F173 z∧F205 z))∨(F36 z∧(F173 z∧F205 z))∨(F36 z∧(F205 z∧F225 z))∨(F37 z∧(F205 z∧F229 z))
def F1070 (z:Site74) : Prop := F60 z∨F236 z∨F45 z∨(F203 z∧F221 z)∨(F56 z∧F205 z)∨((F36 z∧F54 z)∧(F173 z∧F205 z))∨(F36 z∧(F173 z∧F205 z))∨(F36 z∧F205 z)∨(F37 z∧(F205 z∧F229 z))
def F1071 (z:Site74) : Prop := (F104 z∧(F107 z∧F176 z))∨(F183 z∧(F184 z∧F193 z))∨(F70 z∧(F183 z∧F193 z))∨F220 z∨F95 z∨(F99 z∧F187 z)∨((F88 z∧F104 z)∧(F110 z∧F171 z))∨((F81 z∧F97 z)∧(F100 z∧F186 z))∨((F66 z∧F77 z)∧(F93 z∧F191 z))∨(F97 z∧(F105 z∧F180 z))
def F1072 (z:Site74) : Prop := (F81 z∧(F186 z∧F343 z))∨(F77 z∧(F191 z∧F343 z))∨(F92 z∧(F197 z∧F343 z))∨(F201 z∧F343 z)∨(F91 z∧(F202 z∧F343 z))∨F88 z∨F40 z∨F206 z
def F1073 (z:Site74) : Prop := (F70 z∧F176 z)∨(F88 z∧(F101 z∧F171 z))∨F216 z∨F206 z∨((F113 z∧F153 z)∧(F292 z∧F351 z))∨((F95 z∧F101 z)∧(F162 z∧F292 z))
def F1074 (z:Site74) : Prop := (F107 z∧F176 z)∨(F183 z∧(F184 z∧F193 z))∨(F70 z∧(F183 z∧F193 z))∨F220 z∨F95 z∨(F99 z∧(F172 z∧F187 z))∨((F88 z∧F110 z)∧(F154 z∧F171 z))∨(F81 z∧(F100 z∧F186 z))∨(F77 z∧(F93 z∧F191 z))∨(F105 z∧(F164 z∧F180 z))
def F1075 (z:Site74) : Prop := (F81 z∧F186 z)∨(F77 z∧F191 z)∨F92 z∨(F72 z∧F84 z)∨(F91 z∧F202 z)∨F88 z∨F40 z∨F206 z
def F1076 (z:Site74) : Prop := (F104 z∧(F107 z∧F176 z))∨(F183 z∧F184 z)∨(F70 z∧F183 z)∨F220 z∨F95 z∨(F99 z∧F187 z)∨(F104 z∧(F110 z∧F171 z))∨(F97 z∧(F100 z∧F186 z))∨(F66 z∧(F93 z∧F191 z))∨(F97 z∧(F105 z∧F180 z))
def F1077 (z:Site74) : Prop := F235 z∨F24 z
def F1078 (z:Site74) : Prop := F216 z∨((F61 z∧F73 z)∧(F106 z∧F206 z))∨((F113 z∧F153 z)∧(F292 z∧F343 z))∨(F70 z∧F145 z)∨((F101 z∧F162 z)∧(F292 z∧F343 z))∨(F101 z∧F171 z)
def F1079 (z:Site74) : Prop := F61 z∨F222 z∨(F188 z∧F216 z)
def F1080 (z:Site74) : Prop := F224 z∨F98 z∨F70 z
def F1081 (z:Site74) : Prop := F61 z∨F39 z∨F223 z
def F1082 (z:Site74) : Prop := F216 z∨F106 z∨(F113 z∧F153 z)∨(F70 z∧F145 z)∨(F101 z∧F162 z)∨(F101 z∧F171 z)
def F1083 (z:Site74) : Prop := F216 z∨F206 z∨(F113 z∧(F153 z∧F292 z))∨(F70 z∧(F145 z∧F176 z))∨(F101 z∧(F162 z∧F292 z))∨(F101 z∧F171 z)
def F1084 (z:Site74) : Prop := F216 z∨(F61 z∧F206 z)∨(F113 z∧(F153 z∧F292 z))∨(F70 z∧F145 z)∨(F101 z∧(F162 z∧F292 z))∨(F101 z∧F171 z)
def F1085 (z:Site74) : Prop := F321 z∨F329 z
def F1086 (z:Site74) : Prop := (F90 z∧F201 z)∨(F109 z∧F186 z)∨((F112 z∧F176 z)∧(F292 z∧F343 z))∨((F113 z∧F162 z)∧(F292 z∧F343 z))∨(F90 z∧F206 z)∨(F102 z∧F191 z)∨F210 z
def F1087 (z:Site74) : Prop := F343 z∨F211 z∨F38 z
def F1088 (z:Site74) : Prop := (F339 z∧F340 z)∨(F339 z∧F340 z)∨(F336 z∧F338 z)
def F1089 (z:Site74) : Prop := F59 z∨(F42 z∧F309 z)∨F309 z∨F254 z
def F1090 (z:Site74) : Prop := F59 z∨(F42 z∧F309 z)∨(F48 z∧F309 z)∨F254 z
def F1091 (z:Site74) : Prop := ((F113 z∧F176 z)∧(F292 z∧F343 z))∨(F191 z∧(F292 z∧F343 z))∨F210 z∨(F86 z∧F206 z)∨F201 z
def F1092 (z:Site74) : Prop := F206 z∨(F113 z∧(F191 z∧F292 z))
def F1093 (z:Site74) : Prop := F216 z∨F206 z∨((F113 z∧F153 z)∧(F292 z∧F343 z))∨(F70 z∧(F145 z∧F176 z))∨((F101 z∧F162 z)∧(F292 z∧F343 z))∨(F101 z∧F171 z)
def F1094 (z:Site74) : Prop := F59 z∨F309 z∨F309 z∨F254 z
def F1095 (z:Site74) : Prop := (F321 z∧(F323 z∧F324 z))∨(F321 z∧F323 z)∨(F324 z∧F328 z)
def F1096 (z:Site74) : Prop := F219 z∨F62 z∨F214 z
def F1097 (z:Site74) : Prop := F75 z∨F217 z∨(F59 z∧F308 z)
def F1098 (z:Site74) : Prop := F216 z∨(F106 z∧F206 z)∨((F113 z∧F153 z)∧(F292 z∧F343 z))∨(F70 z∧F145 z)∨((F101 z∧F162 z)∧(F292 z∧F343 z))∨(F101 z∧F171 z)
def F1099 (z:Site74) : Prop := (F323 z∧F324 z)∨(F323 z∧F325 z)∨(F324 z∧(F328 z∧F329 z))
def F1100 (z:Site74) : Prop := F216 z∨(F61 z∧(F106 z∧F206 z))∨(F113 z∧(F153 z∧F292 z))∨(F70 z∧F145 z)∨(F101 z∧(F162 z∧F292 z))∨(F101 z∧F171 z)
def F1101 (z:Site74) : Prop := F216 z∨(F106 z∧F206 z)∨((F103 z∧F113 z)∧(F292 z∧F343 z))∨(F70 z∧F145 z)∨((F95 z∧F101 z)∧(F292 z∧F343 z))∨F101 z
def F1102 (z:Site74) : Prop := F216 z∨(F106 z∧F206 z)∨(F103 z∧(F113 z∧F292 z))∨(F70 z∧F145 z)∨(F95 z∧(F101 z∧F292 z))∨F101 z
def F1103 (z:Site74) : Prop := F216 z∨(F61 z∧(F73 z∧F206 z))∨((F103 z∧F113 z)∧(F292 z∧F343 z))∨(F70 z∧F176 z)∨((F95 z∧F101 z)∧(F292 z∧F343 z))∨(F88 z∧(F101 z∧F171 z))
def F1104 (z:Site74) : Prop := (F183 z∧(F184 z∧F193 z))∨(F70 z∧(F183 z∧F193 z))∨F220 z∨((F66 z∧F77 z)∧(F89 z∧F191 z))∨((F85 z∧F104 z)∧(F107 z∧F176 z))∨((F88 z∧F104 z)∧(F110 z∧F171 z))∨((F81 z∧F97 z)∧(F100 z∧F186 z))∨((F83 z∧F97 z)∧(F105 z∧F180 z))∨((F80 z∧F89 z)∧(F99 z∧F187 z))∨F95 z
def F1105 (z:Site74) : Prop := F88 z∨F40 z∨((F81 z∧F94 z)∧(F186 z∧F343 z))∨((F77 z∧F87 z)∧(F191 z∧F343 z))∨(F92 z∧(F197 z∧F343 z))∨(F84 z∧(F201 z∧F343 z))∨(F91 z∧(F202 z∧F343 z))∨F206 z
def F1106 (z:Site74) : Prop := F216 z∨(F61 z∧F206 z)∨((F103 z∧F113 z)∧(F292 z∧F343 z))∨(F70 z∧F176 z)∨((F95 z∧F101 z)∧(F292 z∧F343 z))∨(F88 z∧(F101 z∧F171 z))
def F1107 (z:Site74) : Prop := (F183 z∧(F184 z∧F193 z))∨(F70 z∧(F183 z∧F193 z))∨F220 z∨((F66 z∧F77 z)∧(F93 z∧F191 z))∨(F85 z∧(F107 z∧F176 z))∨((F88 z∧F110 z)∧(F154 z∧F171 z))∨(F81 z∧(F100 z∧F186 z))∨((F83 z∧F105 z)∧(F164 z∧F180 z))∨((F80 z∧F99 z)∧(F172 z∧F187 z))∨F95 z
def F1108 (z:Site74) : Prop := F88 z∨F40 z∨(F81 z∧(F186 z∧F343 z))∨(F77 z∧(F191 z∧F343 z))∨(F92 z∧(F197 z∧F343 z))∨(F72 z∧(F201 z∧F343 z))∨(F91 z∧(F202 z∧F343 z))∨F206 z
def F1109 (z:Site74) : Prop := F216 z∨(F61 z∧F206 z)∨((F113 z∧F153 z)∧(F292 z∧F343 z))∨(F70 z∧F145 z)∨((F101 z∧F162 z)∧(F292 z∧F343 z))∨(F101 z∧F171 z)
def F1110 (z:Site74) : Prop := (F90 z∧F201 z)∨(F109 z∧F186 z)∨((F112 z∧F176 z)∧(F292 z∧F343 z))∨(F113 z∧(F292 z∧F343 z))∨(F90 z∧F206 z)∨(F102 z∧F191 z)∨F210 z
def F1111 (z:Site74) : Prop := F340 z∨(F335 z∧F340 z)∨F338 z
def F1112 (z:Site74) : Prop := ((F113 z∧F176 z)∧(F292 z∧F343 z))∨((F111 z∧F191 z)∧(F292 z∧F343 z))∨F210 z∨(F68 z∧(F86 z∧F206 z))∨(F108 z∧F201 z)
def F1113 (z:Site74) : Prop := (F113 z∧(F176 z∧F292 z))∨(F111 z∧(F191 z∧F292 z))∨F210 z∨(F68 z∧F206 z)∨(F108 z∧F201 z)
def F1114 (z:Site74) : Prop := F206 z∨(F113 z∧(F191 z∧F351 z))
def F1115 (z:Site74) : Prop := F206 z∨(F113 z∧(F292 z∧F351 z))
def F1116 (z:Site74) : Prop := F216 z∨(F61 z∧(F73 z∧F106 z))∨((F113 z∧F153 z)∧(F292 z∧(F343 z∧F351 z)))∨(F70 z∧F145 z)∨((F101 z∧F162 z)∧(F292 z∧F343 z))∨(F101 z∧F171 z)
def F1117 (z:Site74) : Prop := (F321 z∧F324 z)∨(F321 z∧F325 z)∨(F324 z∧F329 z)
def F1118 (z:Site74) : Prop := F216 z∨((F61 z∧F73 z)∧(F106 z∧F206 z))∨((F113 z∧F153 z)∧(F292 z∧F343 z))∨(F70 z∧F176 z)∨((F101 z∧F162 z)∧(F292 z∧F343 z))∨(F88 z∧(F101 z∧F171 z))
def F1119 (z:Site74) : Prop := F88 z∨F40 z∨(F94 z∧(F186 z∧F343 z))∨(F87 z∧(F191 z∧F343 z))∨(F92 z∧(F197 z∧F343 z))∨(F84 z∧(F201 z∧F343 z))∨(F91 z∧(F202 z∧F343 z))∨F206 z
def F1120 (z:Site74) : Prop := F33 z∨F229 z∨F233 z∨F64 z
def F1121 (z:Site74) : Prop := F216 z∨(F61 z∧F206 z)∨((F113 z∧F153 z)∧(F292 z∧F343 z))∨(F70 z∧F176 z)∨((F95 z∧F101 z)∧(F162 z∧(F292 z∧F343 z)))∨(F88 z∧(F101 z∧F171 z))
def F1122 (z:Site74) : Prop := F184 z∨F70 z∨F220 z∨(F77 z∧F191 z)∨(F85 z∧F176 z)∨(F88 z∧F171 z)∨(F81 z∧F186 z)∨F83 z∨F80 z∨F95 z
def F1123 (z:Site74) : Prop := F216 z∨F106 z∨((F113 z∧F153 z)∧(F292 z∧F343 z))∨(F70 z∧F145 z)∨((F101 z∧F162 z)∧(F292 z∧F343 z))∨(F101 z∧F171 z)
def F1124 (z:Site74) : Prop := F216 z∨F206 z∨((F113 z∧F153 z)∧(F292 z∧F343 z))∨(F70 z∧F145 z)∨((F101 z∧F162 z)∧(F292 z∧F343 z))∨(F101 z∧F171 z)
def F1125 (z:Site74) : Prop := F216 z∨(F61 z∧(F106 z∧F206 z))∨((F113 z∧F153 z)∧(F292 z∧(F343 z∧F351 z)))∨(F70 z∧F145 z)∨((F101 z∧F162 z)∧(F292 z∧F343 z))∨(F101 z∧F171 z)
def F1126 (z:Site74) : Prop := F216 z∨F106 z∨(F113 z∧(F153 z∧F351 z))∨(F70 z∧F145 z)∨(F101 z∧F162 z)∨(F101 z∧F171 z)
def F1127 (z:Site74) : Prop := F253 z∨(F22 z∧F25 z)∨(F22 z∧F47 z)
def F1128 (z:Site74) : Prop := (F90 z∧F201 z)∨(F109 z∧F186 z)∨((F112 z∧F176 z)∧(F292 z∧F343 z))∨((F113 z∧F162 z)∧(F292 z∧(F343 z∧F351 z)))∨(F90 z∧F206 z)∨(F102 z∧F191 z)∨F210 z
def F1129 (z:Site74) : Prop := ((F113 z∧F292 z)∧(F343 z∧F351 z))∨((F111 z∧F191 z)∧(F292 z∧F343 z))∨F210 z∨(F68 z∧(F86 z∧F206 z))∨(F108 z∧F201 z)
def F1130 (z:Site74) : Prop := ((F113 z∧F292 z)∧(F343 z∧F351 z))∨((F111 z∧F191 z)∧(F292 z∧F343 z))∨F210 z∨(F68 z∧F206 z)∨(F108 z∧F201 z)
def F1131 (z:Site74) : Prop := F216 z∨(F106 z∧F206 z)∨((F113 z∧F153 z)∧(F292 z∧(F343 z∧F351 z)))∨(F70 z∧F145 z)∨((F101 z∧F162 z)∧(F292 z∧F343 z))∨(F101 z∧F171 z)
def F1132 (z:Site74) : Prop := F216 z∨(F106 z∧F206 z)∨((F113 z∧F153 z)∧(F292 z∧(F343 z∧F351 z)))∨F145 z∨((F101 z∧F162 z)∧(F292 z∧F343 z))∨(F101 z∧F171 z)
def F1133 (z:Site74) : Prop := F216 z∨(F106 z∧F206 z)∨(F113 z∧(F153 z∧F292 z))∨(F70 z∧F145 z)∨(F101 z∧(F162 z∧F292 z))∨(F101 z∧F171 z)
def F1134 (z:Site74) : Prop := F216 z∨F206 z∨((F113 z∧F153 z)∧(F292 z∧F351 z))∨(F70 z∧F145 z)∨(F101 z∧(F162 z∧F292 z))∨(F101 z∧F171 z)
def F1135 (z:Site74) : Prop := (F90 z∧F201 z)∨(F109 z∧F186 z)∨(F112 z∧(F176 z∧F292 z))∨((F113 z∧F162 z)∧(F292 z∧F351 z))∨(F90 z∧F206 z)∨(F102 z∧F191 z)∨F210 z
end ProximityPrize.SubmissionBinaryLower.uga.Frame
-- === BEGIN WAVE8A LIFT85 ===
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame.Lift85
open FQ RationalRows ProximityPrize.SubmissionBinaryLower.uga.Frame

private structure ScanRes where
  ok : Bool
  mask : Nat

private def ieq (a b : Int) : Bool :=
  @Int.casesOn (fun _ => Bool) a
    (fun x => @Int.casesOn (fun _ => Bool) b (fun y => Nat.beq x y) (fun _ => false))
    (fun x => @Int.casesOn (fun _ => Bool) b (fun _ => false) (fun y => Nat.beq x y))

private def scanE (mR : Int) (t : Nat → Int) : E → ScanRes
  | .k c => ⟨ieq (Int.mul mR c) (Int.neg (t 0)), 1⟩
  | .v i => ⟨Bool.and (Nat.ble i 36) (ieq mR (Int.neg (t (Nat.succ i)))), Nat.shiftLeft 1 (Nat.succ i)⟩
  | .mul c (.v i) =>
    ⟨Bool.and (Nat.ble i 36) (ieq (Int.mul mR c) (Int.neg (t (Nat.succ i)))), Nat.shiftLeft 1 (Nat.succ i)⟩
  | .add a b =>
    @ScanRes.casesOn (fun _ => ScanRes) (scanE mR t a) fun oka ma =>
      @Bool.casesOn (fun _ => ScanRes) oka ⟨false, 0⟩
        (@ScanRes.casesOn (fun _ => ScanRes) (scanE mR t b) fun okb mb =>
          @Bool.casesOn (fun _ => ScanRes) okb ⟨false, 0⟩
            ⟨Nat.beq (Nat.land ma mb) 0, Nat.lor ma mb⟩)
  | _ => ⟨false, 0⟩

private def checkZero (t : Nat → Int) (mask : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    @Bool.casesOn (fun _ => Bool)
      (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 0)
        true (ieq (t j) 0))
      false (checkZero t mask j)

private def checkR (mR : Nat) (t : Nat → Int) (r : R) : Bool :=
  @Bool.casesOn (fun _ => Bool) (Nat.beq mR 0)
    (@R.casesOn (fun _ => Bool) r
      (fun a b =>
        @E.casesOn (fun _ => Bool) b
          (fun _ => false)
          (fun cb =>
            @Bool.casesOn (fun _ => Bool) (ieq cb 0) false
              (@ScanRes.casesOn (fun _ => Bool) (scanE (Int.ofNat mR) t a) fun oka ma =>
                @Bool.casesOn (fun _ => Bool) oka false (checkZero t ma 38)))
          (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ => false))
      (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false))
    false

private def l53Vec (dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz : Int)
    (boost useX20 : Bool) : Nat → Int :=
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
  checkR mR (l53Vec dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz boost useX20) r

-- Definitionally identical to Line53.total!
def l53Sum (dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds doff P : Int)
    (zdb zdt zback zδ zR zz zK zU zy zlow zb zv za zj zc zx zS : ℚ) : ℚ :=
  dn*(zlow-zb)+db*zb+dv*zv+dk*(zK/2-2*zdb-zdt)+dr*(zU-zdb-zdt-zδ)+de*zy+
  dw*(524288+zz-zR+zdb-zδ)+da*(za-doff*zdt)+dc*zc+dj*zj+dp*zback+dt*(2*zδ)+
  dg*(524288+zz)+dz*zz+dl*(-(P:ℚ))+dx*zx+ds*zS

section Soundness

private noncomputable def basis (xs : List ℚ) : Nat → ℚ
  | 0 => 1
  | j + 1 => coord xs j

private noncomputable def fullSum (xs : List ℚ) (t : Nat → Int) : Nat → ℚ
  | 0 => 0
  | j + 1 => fullSum xs t j + (t j : ℚ) * basis xs j

private noncomputable def maskSum (xs : List ℚ) (t : Nat → Int) (mask : Nat) : Nat → ℚ
  | 0 => 0
  | j + 1 =>
    maskSum xs t mask j +
      if Nat.land (Nat.shiftRight mask j) 1 = 1 then (t j : ℚ) * basis xs j else 0

private theorem ieq_eq {a b : Int} (h : ieq a b = true) : a = b := by
  cases a <;> cases b <;> simp [ieq] at h <;> rw [h]

private theorem bit_eq_testBit (m j : Nat) :
    (Nat.land (Nat.shiftRight m j) 1 = 1) ↔ m.testBit j = true := by
  change ((m >>> j) &&& 1 = 1) ↔ m.testBit j = true
  rw [Nat.testBit, Nat.and_one_is_mod]
  constructor
  · intro h; simp [h]
  · intro h; simp at h; omega

private theorem maskSum_single (xs : List ℚ) (t : Nat → Int) (k : Nat) :
    ∀ n : Nat, maskSum xs t (Nat.shiftLeft 1 k) n = if k < n then (t k : ℚ) * basis xs k else 0 := by
  intro n
  induction n with
  | zero => simp [maskSum]
  | succ j ih =>
    simp only [maskSum, ih, bit_eq_testBit]
    have htb : (Nat.shiftLeft 1 k).testBit j = decide (k = j) := by
      change (1 <<< k).testBit j = decide (k = j)
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    rw [htb]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hlt : (k < j + 1) ↔ (k < j) := by omega
      simp [hkj, hlt]

private theorem maskSum_lor (xs : List ℚ) (t : Nat → Int) {m1 m2 : Nat}
    (hdisj : Nat.land m1 m2 = 0) :
    ∀ n : Nat, maskSum xs t (Nat.lor m1 m2) n = maskSum xs t m1 n + maskSum xs t m2 n := by
  intro n
  induction n with
  | zero => simp [maskSum]
  | succ j ih =>
    simp only [maskSum, ih, bit_eq_testBit]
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

private theorem maskSum_checkZero (xs : List ℚ) (t : Nat → Int) (mask : Nat) :
    ∀ n : Nat, checkZero t mask n = true → maskSum xs t mask n = fullSum xs t n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    unfold checkZero at h
    cases hb : Nat.beq (Nat.land (Nat.shiftRight mask j) 1) 0
    · rw [hb] at h; dsimp only at h
      have h1 : Nat.land (Nat.shiftRight mask j) 1 = 1 := by
        have hlt : Nat.land (Nat.shiftRight mask j) 1 ≤ 1 := by
          change (mask >>> j) &&& 1 ≤ 1; rw [Nat.and_one_is_mod]; omega
        have hne : Nat.land (Nat.shiftRight mask j) 1 ≠ 0 := by
          intro hz; rw [hz] at hb; cases hb
        omega
      simp only [maskSum, fullSum, h1, ↓reduceIte, ih h]
    · rw [hb] at h; dsimp only at h
      cases hz : ieq (t j) 0
      · rw [hz] at h; cases h
      · rw [hz] at h; dsimp only at h
        have ht0 : t j = 0 := ieq_eq hz
        have h0 : Nat.land (Nat.shiftRight mask j) 1 = 0 := Nat.beq_eq.mp hb
        simp only [maskSum, fullSum, h0, ht0, Int.cast_zero, zero_mul, ih h]
        split <;> simp_all

private theorem scanE_sound (xs : List ℚ) (mR : Int) (t : Nat → Int) :
    ∀ e : E, (scanE mR t e).ok = true →
      (mR : ℚ) * qval xs e + maskSum xs t (scanE mR t e).mask 38 = 0 := by
  intro e
  induction e with
  | k c =>
    intro h
    have heq : Int.mul mR c = Int.neg (t 0) := ieq_eq h
    change (mR : ℚ) * (c : ℚ) + maskSum xs t (Nat.shiftLeft 1 0) 38 = 0
    rw [maskSum_single]
    simp only [Nat.zero_lt_succ, ↓reduceIte, basis, mul_one]
    have hq : ((Int.mul mR c : Int) : ℚ) = ((Int.neg (t 0) : Int) : ℚ) := by rw [heq]
    change ((mR * c : Int) : ℚ) = ((-t 0 : Int) : ℚ) at hq
    push_cast at hq; linarith
  | v i =>
    intro h
    simp only [scanE, Bool.and_eq_true, Nat.ble_eq] at h
    have hi : i + 1 < 38 := by omega
    have heq : mR = Int.neg (t (i + 1)) := ieq_eq h.2
    change (mR : ℚ) * coord xs i + maskSum xs t (Nat.shiftLeft 1 (i + 1)) 38 = 0
    rw [maskSum_single, if_pos hi]
    simp only [basis]
    have hq : (mR : ℚ) = ((Int.neg (t (i + 1)) : Int) : ℚ) := by rw [heq]
    change (mR : ℚ) = ((-t (i + 1) : Int) : ℚ) at hq
    push_cast at hq; rw [hq]; ring
  | mul c a _ =>
    cases a with
    | v i =>
      intro h
      simp only [scanE, Bool.and_eq_true, Nat.ble_eq] at h
      have hi : i + 1 < 38 := by omega
      have heq : Int.mul mR c = Int.neg (t (i + 1)) := ieq_eq h.2
      change (mR : ℚ) * ((c : ℚ) * coord xs i) + maskSum xs t (Nat.shiftLeft 1 (i + 1)) 38 = 0
      rw [maskSum_single, if_pos hi]
      simp only [basis]
      have hq : ((Int.mul mR c : Int) : ℚ) = ((Int.neg (t (i + 1)) : Int) : ℚ) := by rw [heq]
      change ((mR * c : Int) : ℚ) = ((-t (i + 1) : Int) : ℚ) at hq
      push_cast at hq; rw [← mul_assoc, hq]; ring
    | k _ => intro h; cases h
    | add _ _ => intro h; cases h
    | sub _ _ => intro h; cases h
    | mul _ _ => intro h; cases h
    | mulr _ _ => intro h; cases h
    | neg _ => intro h; cases h
  | add a b iha ihb =>
    intro h
    unfold scanE at h
    cases ha : scanE mR t a with
    | mk oka ma =>
      rw [ha] at h; dsimp only at h
      cases oka
      · cases h
      · dsimp only at h
        cases hb : scanE mR t b with
        | mk okb mb =>
          rw [hb] at h; dsimp only at h
          cases okb
          · cases h
          · dsimp only at h
            have hdisj : Nat.land ma mb = 0 := Nat.beq_eq.mp h
            have hA := iha (by rw [ha])
            have hB := ihb (by rw [hb])
            rw [ha] at hA; rw [hb] at hB; dsimp only at hA hB
            have hmask : (scanE mR t (.add a b)).mask = Nat.lor ma mb := by
              unfold scanE; rw [ha, hb]
            rw [hmask, maskSum_lor xs t hdisj]
            change (mR : ℚ) * (qval xs a + qval xs b) + (maskSum xs t ma 38 + maskSum xs t mb 38) = 0
            linarith
  | sub _ _ _ _ => intro h; cases h
  | mulr _ _ _ => intro h; cases h
  | neg _ _ => intro h; cases h

private theorem holds_of_checkR (xs : List ℚ) (mR : Nat) (t : Nat → Int) (r : R)
    (hc : checkR mR t r = true) (hs : 0 ≤ fullSum xs t 38) : holds xs r := by
  unfold checkR at hc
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
          have hcb0 : cb = 0 := ieq_eq hcb
          subst hcb0
          cases hsc : scanE (Int.ofNat mR) t a with
          | mk oka ma =>
            rw [hsc] at hc; dsimp only at hc
            cases oka
            · cases hc
            · dsimp only at hc
              have hse := scanE_sound xs (Int.ofNat mR) t a (by rw [hsc])
              rw [hsc] at hse; dsimp only at hse
              rw [maskSum_checkZero xs t ma 38 hc] at hse
              change qval xs a ≤ (0 : ℚ)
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

private theorem l53_fullSum_eq (z : Site74)
    (dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz : Int)
    (boost useX20 : Bool) :
    fullSum (coords z) (l53Vec dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz boost useX20) 38 =
      2 * (l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds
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
  dsimp only [fullSum, basis, coords, coord, l53Vec, l53Sum]
  simp only [hadd, hsub, hmul, hneg, hoff]
  cases boost <;> cases useX20 <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_mul, add_zero, zero_add]
    push_cast
    ring)

private theorem liftGen {z : Site74} {r : R} {mR : Nat}
    {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz : Int}
    {boost useX20 : Bool}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C eJ eX eT cz boost useX20 = true)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds
            (if da < 0 then 1 else 0) P
            z.db (2*z.dt+z.du) (if boost then z.back+z.boost else z.back)
            z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
            (z.x4+z.x5) z.x5 z.x6 (if useX20 then z.x20 else z.x8-z.x27)
            z.joint z.cr z.xr z.sr
          + C*z.mix + eJ*z.JB + eX*z.x23 + eT*z.trial)
    (hcz : cz * (2*z.dt+z.du) = 0) : holds (coords z) r := by
  apply holds_of_checkR (coords z) mR _ r hc
  rw [l53_fullSum_eq, hcz, sub_zero]
  linarith

end Soundness

-- Exact zero-rewrite corollaries matching ALL 626/626 PriceLift85x0..11 theorems!
theorem lf0 {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P 0 0 0 0 0 false false = true)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) : holds (coords z) r :=
  liftGen hc (by simpa using h) (by simp)

theorem lfC {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C 0 0 0 0 false false = true)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix) : holds (coords z) r :=
  liftGen hc (by simpa using h) (by simp)

theorem lfB {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C E : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C E 0 0 0 true false = true)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix + E*z.JB) : holds (coords z) r :=
  liftGen hc (by simpa using h) (by simp)

theorem lfCX {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C E : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C 0 E 0 0 false false = true)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix + E*z.x23) : holds (coords z) r :=
  liftGen hc (by simpa using h) (by simp)

theorem lfX {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P E : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P 0 0 E 0 0 false false = true)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + E*z.x23) : holds (coords z) r :=
  liftGen hc (by simpa using h) (by simp)

theorem lfCT {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C E : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C 0 0 E 0 false false = true)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix + E*z.trial) : holds (coords z) r :=
  liftGen hc (by simpa using h) (by simp)

theorem lf0a {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P 0 0 0 0 0 false true = true)
    (ha : z.x20 = z.x8 - z.x27)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) : holds (coords z) r :=
  liftGen hc (by simpa [ha] using h) (by simp)

theorem lfCa {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C 0 0 0 0 false true = true)
    (ha : z.x20 = z.x8 - z.x27)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix) : holds (coords z) r :=
  liftGen hc (by simpa [ha] using h) (by simp)

theorem lfXa {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P E : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P 0 0 E 0 0 false true = true)
    (ha : z.x20 = z.x8 - z.x27)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + E*z.x23) : holds (coords z) r :=
  liftGen hc (by simpa [ha] using h) (by simp)

theorem lfCXa {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C E : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C 0 E 0 0 false true = true)
    (ha : z.x20 = z.x8 - z.x27)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix + E*z.x23) : holds (coords z) r :=
  liftGen hc (by simpa [ha] using h) (by simp)

theorem lf0az {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P cz : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P 0 0 0 0 cz false true = true)
    (ha : z.x20 = z.x8 - z.x27) (hz : 2*z.dt+z.du = 0)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) : holds (coords z) r :=
  liftGen hc (by simpa [ha] using h) (by rw [hz, mul_zero])

theorem lfCaz {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C cz : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C 0 0 0 cz false true = true)
    (ha : z.x20 = z.x8 - z.x27) (hz : 2*z.dt+z.du = 0)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix) : holds (coords z) r :=
  liftGen hc (by simpa [ha] using h) (by rw [hz, mul_zero])

theorem lfCXaz {z : Site74} {r : R} {mR : Nat} {dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C E cz : Int}
    (hc : chk r mR dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds P C 0 E 0 cz false true = true)
    (ha : z.x20 = z.x8 - z.x27) (hz : 2*z.dt+z.du = 0)
    (h : 0 ≤ l53Sum dn db dv dk dr de dw da dc dj dp dt dg dz dl dx ds (if da < 0 then 1 else 0) P
      z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19)
      (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr + C*z.mix + E*z.x23) : holds (coords z) r :=
  liftGen hc (by simpa [ha] using h) (by rw [hz, mul_zero])

end ProximityPrize.SubmissionBinaryLower.uga.Frame.Lift85
-- === END WAVE8A LIFT85 ===
