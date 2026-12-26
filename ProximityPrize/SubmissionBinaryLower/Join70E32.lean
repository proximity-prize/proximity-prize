import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FC478
abbrev a:=FQ.E.add
abbrev s:=FQ.E.sub
abbrev m:=FQ.E.mul
abbrev u:=FQ.E.mulr
abbrev n:=FQ.E.neg
abbrev v:=FQ.E.v
abbrev k:=FQ.E.k
abbrev L:=FQ.R.le
abbrev T:=FQ.R.lt
abbrev G:=FQ.R.ge
abbrev H:=FQ.R.gt
abbrev E:=FQ.R.eq
abbrev p:=FQ.C.mk
abbrev v0:=FQ.E.v 0
abbrev v1:=FQ.E.v 1
abbrev v2:=FQ.E.v 2
abbrev v3:=FQ.E.v 3
abbrev v4:=FQ.E.v 4
abbrev v5:=FQ.E.v 5
abbrev v6:=FQ.E.v 6
abbrev v7:=FQ.E.v 7
abbrev v8:=FQ.E.v 8
abbrev v9:=FQ.E.v 9
abbrev v10:=FQ.E.v 10
abbrev v11:=FQ.E.v 11
abbrev v12:=FQ.E.v 12
abbrev z0:=FQ.E.k 0
abbrev z1:=FQ.E.k 1
def r0:=T (a (a (a (a (a (a (a (a (m 150000450 (s v0 v1)) (m 11728999 v1)) (m 29228822 v2)) (m 18326214 v3)) (m 10995958 (s v4 v5))) (m (-17592923) v6)) (m (-16859933) (s v7 v5))) (m 4398293 v8)) (m 5000000000 v9)) z0
def r1:=L z0 v8
def r2:=L z0 v2
def r3:=L (a v0 v2) z1
def r4:=L v1 v0
def r5:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def r6:=L v6 v4
def r7:=L z0 v5
def r8:=L (a (a v6 v0) v2) z1
def r9:=E (a (s v3 v4) v7) z0
def r10:=L (k 2) v9
def r11:=L z0 v4
def r12:=L z0 v9
def r13:=L v3 (n z1)
def r14:=L z0 v0
def r15:=L (a (n z1) z1) v3
def r16:=L v4 z0
def r17:=L v10 (a z1 (s v10 v11))
def r18:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def r19:=L v3 (s v10 (m 2 v7))
def r20:=L (s v10 v11) (m 2 z0)
def r21:=L (a z0 z1) v4
def r22:=L (s v10 v11) (a (m 2 v4) (m 2 v0))
def r23:=L (m 2 (a z0 z1)) (s v10 v11)
def r24:=L v6 z0
def r25:=L (a z0 z1) v6
def r26:=L (a (s v10 (m 2 v7)) z1) v3
def r27:=L (a v4 (m 2 v7)) (m 2 v10)
def r28:=L v3 z0
def r29:=L v6 z1
def r30:=L (a z0 z1) v3
def r31:=L z0 v6
def r32:=L (m 2 v5) v9
def r33:=L (k 32) (m 2 (a (s v3 v4) v7))
def r34:=L (n v0) v3
def r35:=L (m 2 (a (s v3 v4) v7)) (n (k 32))
def r36:=T (a (a (a (a (a (a (a (a (a (a (m 150000450 (s v0 v1)) (m 11728999 v1)) (m 29228822 v2)) (m 18326214 v3)) (m 10995958 (s v4 v5))) (m (-17592923) v6)) (m (-16859933) (s v7 v5))) (m 4398293 v8)) (m 35185996 v6)) (m 5000000000 v9)) (m 50 v10)) z0
def r37:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def r38:=L (k 32) v10
def r39:=L (a v0 v2) v6
def r40:=L v7 (a v4 v0)
def r41:=L (s v10 (k 32)) v8
def r42:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v11) v0)
def r43:=L (a v4 z1) v7
def r44:=E v7 (s (a (m 2 v10) v11) v4)
def r45:=L (m 2 (a (s v3 v4) v7)) (m 32 z1)
def r46:=L z0 v11
def r47:=L v7 (k 38)
def r48:=L (m 32 (a z1 z1)) (m 2 (a (s v3 v4) v7))
def r49:=L (m 2 (a (s v3 v4) v7)) (m 32 (k 2))
def r50:=L (a (k 38) z1) v7
def r51:=L (s v4 v6) (m 2 (k 12))
def r52:=L (m 2 (a (k 12) z1)) (s v4 v6)
def r53:=L z0 v1
def r54:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def r55:=L (a v2 v0) v5
def r56:=E v4 (s (a (m 2 v6) v7) v8)
def r57:=L (m 2 (a (s v3 v8) v4)) (m 32 (k 2))
def r58:=L (a (k 38) z1) v4
def r59:=L (m 2 (a (k 12) z1)) (s v8 v5)
def r60:=L v7 z1
def r61:=E v6 (k 32)
def r62:=E v10 (m 2 (k 32))
def r63:=E v8 v10
def r64:=L (a v1 v0) z1
def r65:=L z0 v3
def r66:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def r67:=L (a v6 z1) v5
def r68:=E v5 (s (a (m 2 v7) v2) v6)
def r69:=L (m 2 (a (s v4 v6) v5)) (m 32 (k 2))
def r70:=E v7 (m 3 (k 32))
def r71:=L (m 4 (k 32)) v7
def r72:=L v0 (a z1 (s v0 v1))
def r73:=L (k 2) v0
def r74:=L (s v0 v1) (m 2 z0)
def r75:=L (k 2) v11
def r76:=L (s v4 v6) (m 2 (k 13))
def r77:=L v7 (k 39)
def r78:=L (a (k 39) z1) v7
def r79:=L (m 2 (a (k 13) z1)) (s v4 v6)
def r80:=L (s (a (a (s (m 2 v4) v7) z1) v6) v11) (s (a (m 3 v6) v2) (m 2 v0))
def r81:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v11 v0)) v6)
def r82:=L (m 5 v7) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def r83:=L (m 32 (a (k 2) z1)) (m 2 (a (s v3 v4) v7))
def r84:=E v10 (k 32)
def r85:=L v11 z1
def r86:=L v0 z0
def r87:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v11)
def r88:=L z0 (s (a (s (m 2 v4) v7) v6) v11)
def r89:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def r90:=L (a v1 v0) v2
def r91:=E v3 (s (a (m 2 v4) v5) v6)
def r92:=L (m 32 (a (k 2) z1)) (m 2 (a (s v7 v6) v3))
def r93:=E v4 (k 32)
def r94:=L (k 2) v5
def r95:=L (s (a (m 3 v2) v0) (m 2 v1)) (s (a (a (s (m 2 v6) v3) z1) v2) v5)
def r96:=L v7 (k 26)
def r97:=L (s v11 v12) v11
def r98:=L (m 2 (a z0 z1)) (s v11 v12)
def r99:=L (a (k 26) z1) v3
def r100:=L (s v4 v6) (m 2 (k 11))
def r101:=L v1 (a z1 (s v1 v2))
def r102:=E v3 (s (a (m 2 v4) v1) v5)
def r103:=L (s (a (a (s (m 2 v5) v3) z1) v0) v1) z0
def r104:=L (s v1 v2) (m 2 z1)
def r105:=L (m 2 (a (k 11) z1)) (s v5 v0)
def r106:=L (m 2 (a z1 z1)) (s v11 v12)
def r107:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v2)) (m 5 v1)) (k 2))
def r108:=L (m 32 (a (k 2) z1)) (m 2 (a (s v6 v5) v3))
def r109:=L (m 2 (a (k 11) z1)) (s v5 v2)
def r110:=L v6 (k 26)
def r111:=L (m 2 (a (k 11) z1)) (s v4 v6)
def r112:=L v7 (k 45)
def r113:=L (a (k 45) z1) v7
def r114:=L v3 (k 27)
def r115:=L (a (k 27) z1) v3
def r116:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def r117:=E v10 (m 3 (k 32))
def r118:=L (m 2 v10) (m 3 v8)
def r119:=L (m 4 (k 32)) v8
@[reducible] def c0:List FQ.C:=[p [r86,r73] [1,1]]
@[reducible] def c1:List FQ.C:=[p [r72,r73,r74] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [r14,r101,r102,r93,r103,r104,r105] [4,2,1,2,1,2,3]]
@[reducible] def c3:List FQ.C:=[p [r14,r64,r90,r107,r108,r93,r109,r110] [10,4,6,2,5,8,2,10]]
@[reducible] def c4:List FQ.C:=[p [r14,r64,r2,r65,r66,r67,r68,r69,r70] [14,6,1,2,2,5,(-1),2,(-2)],p [r14,r64,r2,r65,r66,r67,r68,r69,r71] [14,6,1,2,2,5,(-1),2,2],p [r14,r90,r91,r92,r93,r94,r95,r96] [12,8,2,3,4,2,4,6]]
@[reducible] def c5:List FQ.C:=[p [r14,r53,r54,r55,r56,r57,r58,r59,r60,r61] [7,1,1,3,5,1,8,3,5,10]]
@[reducible] def c6:List FQ.C:=[p [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10] [3,13194879,263616351,750,379628206,35186147,17594222,17591925,35184547,15393652,15000000000],p [r0,r1,r2,r3,r11,r5,r12,r7,r8,r9,r13] [1,4398293,847128529,247220980,132407476,138271451,5000000000,5863975,17592923,(-121411518),379628206],p [r0,r1,r14,r2,r4,r12,r6,r7,r9,r15,r16] [1,4398293,11728999,29228822,138271451,5000000000,17592923,5863975,16859933,35186147,23456898],p [r0,r1,r2,r4,r5,r12,r7,r8,r18,r9,r25] [1,4398293,105466339,132407476,5863975,5000000000,5863975,17593173,17594222,(-6598264),17594472],p [r0,r1,r29,r14,r2,r4,r5,r12,r7,r9,r30] [1,4398293,17592923,1049,52684722,132407476,5863975,5000000000,5863975,10995958,17594222],p [r0,r1,r31,r2,r3,r4,r5,r7,r32,r18,r33] [1,4398293,1299,105466339,17593173,132407476,5863975,10005863975,5000000000,17594222,3299132],p [r0,r1,r2,r3,r34,r4,r5,r7,r32,r8,r35] [1,4398293,70277895,250,17594222,132407476,5863975,10005863975,5000000000,17592923,5497979]]
@[reducible] def c7:List FQ.C:=[p [r0,r1,r2,r4,r5,r12,r7,r8,r9,r26,r27,r28] [1,4398293,105465589,123610490,14660961,5000000000,5863975,17592923,19792944,17593972,8796986,8796736],p [r36,r1,r2,r37,r4,r5,r6,r7,r32,r38,r39,r40] [1,4398293,66978963,2199388,133507120,4764331,1099744,10005863975,5000000000,50,18692817,7696826],p [r36,r29,r2,r5,r7,r32,r41,r38,r39,r49,r50,r51] [1,494441560,847128529,138271451,10005863975,5000000000,4398293,4398343,264813903,129108344,379628206,247220730],p [r36,r2,r4,r5,r7,r41,r38,r39,r49,r50,r52,r10] [1,105466189,123610390,14661061,5863975,4398293,4398343,17593123,5497954,8797036,50,5000000000],p [r36,r2,r4,r5,r12,r7,r41,r38,r39,r49,r52,r78] [1,105466189,123610390,14661061,5000000000,5863975,4398293,4398343,17593123,5497954,50,8797036],p [r36,r31,r2,r4,r5,r12,r7,r41,r38,r39,r49,r79] [3,35188144,263616351,379628206,35186147,15000000000,17591925,13194879,13195029,35185297,7696826,17594222],p [r36,r1,r31,r14,r2,r4,r12,r7,r38,r111,r99,r112] [1,4398293,28589031,11728999,29228822,138271451,5000000000,5863975,50,10995958,18326214,16859933],p [r36,r1,r2,r4,r12,r7,r39,r82,r84,r99,r51,r113] [7,30788051,324088911,967900157,35000000000,41047825,119487157,40318030,161271770,128283498,84300414,83570619],p [r36,r1,r2,r4,r12,r7,r39,r82,r83,r84,r52,r114] [4,17593172,304580262,553085804,20000000000,23455900,187664974,46916194,83570619,187664576,23460294,93836382],p [r36,r1,r31,r2,r4,r12,r7,r39,r82,r83,r84,r115] [1,4398293,11730147,46819698,138271451,5000000000,5863975,17590876,5863975,6229971,23455850,5866272]]
@[reducible] def c8:List FQ.C:=[p [r0,r1,r2,r4,r12,r7,r17,r8,r18,r9,r19,r20,r21] [1,4398293,61482706,138271451,5000000000,5863975,20525186,2931962,14660961,(-38851400),20525186,20525186,35186397],p [r0,r1,r2,r4,r5,r12,r22,r7,r9,r15,r23,r24] [6,26389758,316116724,794442758,35185948,30000000000,1049,35183850,65973650,105559038,1049,105557538],p [r36,r29,r2,r5,r7,r32,r41,r38,r39,r42,r43,r44,r45] [3,344440062,1746940731,149999401,30017591925,15000000000,13194879,278009981,529626757,132407476,609254714,(-132407476),254917556],p [r36,r31,r14,r2,r46,r4,r7,r32,r41,r38,r44,r47,r48] [1,17593073,11728999,29228822,29322172,138271451,10005863975,5000000000,4398293,63042687,(-29322172),64508319,9163107],p [r36,r29,r2,r5,r7,r32,r39,r42,r43,r44,r49,r62,r63] [3,344440062,1746940731,149999401,30017591925,15000000000,529626757,132407476,609254714,(-132407476),254917556,(-278009981),(-13194879)],p [r36,r2,r4,r5,r12,r7,r41,r38,r39,r44,r75,r76,r77] [1,72478465,129108344,9163107,5000000000,5863975,4398293,48381975,6597215,(-21991816),21991816,10995858,29688642],p [r36,r29,r2,r53,r4,r5,r12,r7,r41,r38,r44,r49,r80] [1,17595371,105467388,1049,114814303,23458197,5000000000,5863975,4398293,39586787,(-17594222),14295090,17594222],p [r36,r1,r31,r2,r4,r7,r39,r81,r44,r82,r83,r84,r10] [1,4398293,7819299,52685970,138271451,5863975,23457148,1955424,5866272,5863975,9163107,27366698,5000000000],p [r36,r1,r31,r2,r4,r7,r32,r39,r81,r44,r83,r84,r85] [2,8796586,15638598,99507965,276542902,20011727950,10000000000,41050321,21502773,70372294,18326214,54733396,5863975],p [r36,r1,r14,r2,r4,r12,r7,r44,r83,r84,r75,r87,r88] [3,13194879,27367597,91596166,414814353,15000000000,17591925,41050122,27489321,82100094,23458197,3909700,60598619],p [r36,r1,r14,r2,r4,r12,r7,r44,r83,r84,r75,r87,r89] [3,13194879,27367597,91596166,414814353,15000000000,17591925,41050122,27489321,82100094,23458197,64508319,60598619],p [r36,r1,r14,r2,r4,r12,r7,r44,r83,r84,r75,r88,r87] [3,13194879,27367597,91596166,414814353,15000000000,17591925,41050122,27489321,82100094,23458197,60598619,3909700],p [r36,r1,r29,r2,r4,r12,r7,r81,r44,r82,r83,r84,r89] [1,4398293,3909275,17500248,138271451,5000000000,5863975,1955424,5866272,5863975,9163107,27366698,11728574],p [r36,r1,r2,r4,r12,r7,r39,r81,r44,r83,r84,r75,r100] [8,35186344,421489757,1106171608,40000000000,46911800,187659181,93830391,281489176,73304856,187656388,1997,46915794],p [r36,r31,r2,r4,r5,r7,r32,r39,r81,r44,r116,r62,r63] [1,4764930,93371819,129108344,9163107,10005863975,5000000000,14294041,1465898,4397694,3299132,(-1466547),(-4398293)],p [r36,r31,r2,r4,r5,r7,r32,r39,r81,r44,r116,r117,r118] [3,14294790,280115457,387325032,27489321,30017591925,15000000000,42882123,4397694,13193082,9897396,(-1348),4398293],p [r36,r31,r2,r4,r5,r7,r32,r41,r39,r81,r44,r116,r119] [1,4764930,93371819,129108344,9163107,10005863975,5000000000,2931746,14294041,1465898,4397694,3299132,1466547]]
@[reducible] def c9:List FQ.C:=[p [r36,r1,r31,r2,r4,r12,r7,r97,r39,r44,r84,r87,r98,r99] [1,4398293,29322072,45355714,138271451,5000000000,5863975,1710661,6841595,7574636,15149222,9285297,1710661,18326214],p [r36,r1,r2,r4,r12,r7,r97,r39,r44,r82,r83,r84,r106,r100] [4,17593172,226383277,553085804,20000000000,23455900,15639397,109467989,(-15639397),31276797,36652428,93828194,15639397,23457897]]
end _FC478
private theorem _k0:FQ.allOk 1 _FC478.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC478.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 6 _FC478.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 7 _FC478.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 8 _FC478.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 9 _FC478.c5=true:=by decide +kernel
private theorem _k6:FQ.allOkB 281474976710656 10 _FC478.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 11 _FC478.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 12 _FC478.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 13 _FC478.c9=true:=by decide +kernel
private theorem _P{a b:Int}(h:b<a→False):a≤b:=Int.not_lt.mp h
end _FQCerts

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70E32u553cv:EvenRules53 32 ⟨150000450,11728999,29228822,18326214,10995958,-17592923,-16859933,0,4398293,35185996,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact _P fun z=>FQ.fB10 _k6 0 z h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so re un ez d0x0 d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact _P fun z=>FQ.fB10 _k6 1 z h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pole.1 un ez d0x0 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact _P fun z=>FQ.fB10 _k6 2 z h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 re un d0x0 d2x0 d4x0
      ·exact _P fun z=>FQ.f12 _k8 0 z h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ay ez erz d0x0 d1x1 d3x0 d4x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact _P fun z=>FQ.f12 _k8 1 z h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 h.oddLimit un d0x0 d2x0 d3x0 d4x0
      ·exact _P fun z=>FQ.fB10 _k6 3 z h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ez erz d0x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>FQ.f11 _k7 0 z h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>FQ.fB10 _k6 4 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un d0x0 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>FQ.f11 _k7 0 z h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>FQ.fB10 _k6 4 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un d0x0 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>FQ.f11 _k7 0 z h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>FQ.fB10 _k6 4 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un d0x0 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>FQ.f11 _k7 0 z h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>FQ.fB10 _k6 4 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un d0x0 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>FQ.f11 _k7 0 z h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>FQ.fB10 _k6 4 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un d0x0 d2x0
  ·exact _P fun z=>FQ.fB10 _k6 5 z h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so un ut erz d0x0
  ·exact _P fun z=>FQ.fB10 _k6 6 z h.q.hc h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.so un ut ez d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact _P fun z=>FQ.f11 _k7 1 z h.q.hc h.q.hv.1 h.q.hs h.bi h.so re un ut hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·exact _P fun z=>FQ.f12 _k8 2 z h.q.he.2 h.q.hv.1 h.so un ut cm hg ie la hw high.eq d2x0
    ·exact _P fun z=>FQ.f12 _k8 3 z h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi un ut cm hg high.eq d1x0 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (12) with d2x0|d2x0
    ·exact _P fun z=>FQ.f11 _k7 2 z h.q.he.2 h.q.hv.1 h.so un ut cm hg ie d0x0 d1x0 d2x0
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact _P fun z=>FQ.f11 _k7 3 z h.q.hv.1 h.bi h.so un cm hg ie d0x0 d1x0 d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact False.elim (FQ.f9 _k5 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0)
      ·exact _P fun z=>FQ.f12 _k8 4 z h.q.he.2 h.q.hv.1 h.so un ut ie la hw high.eq d0x0 d4x0 d4x1
      ·exact False.elim (FQ.f8 _k4 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d4x0)
      ·exact False.elim (FQ.f8 _k4 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d4x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 _k1 0 ay d3x1 d4x0)
      ·rcases splitGap53 h.q.hp (by decide) (13) with d5x0|d5x0
       ·rcases step53 w (39) with d6x0|d6x0
        ·exact _P fun z=>FQ.f12 _k8 5 z h.q.hv.1 h.bi h.so h.pay.pole.1 un cm hg ie high.eq d3x1 d5x0 d6x0
        ·exact _P fun z=>FQ.f11 _k7 4 z h.q.hv.1 h.bi h.so h.pay.pole.1 un cm hg ie d0x0 d2x0 d6x0
       ·exact _P fun z=>FQ.f11 _k7 5 z h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pole.1 un cm hg ie d0x0 d5x0
     ·exact _P fun z=>FQ.f12 _k8 6 z h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un cm hg high.eq d0x0 d3x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact _P fun z=>FQ.f12 _k8 7 z h.q.hc h.q.he.1 h.q.hv.1 h.bi un ie lm high.eq high.w5 d0x0 d1x0 d2x0
    ·exact _P fun z=>FQ.f12 _k8 8 z h.q.hc h.q.he.1 h.q.hv.1 h.bi un ut ie lm high.eq d0x0 d1x0 d2x0
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact False.elim (FQ.f1 _k0 0 d2x0 d3x0)
     ·exact _P fun z=>FQ.f12 _k8 9 z h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x1 d2x2 d3x1
     ·exact _P fun z=>FQ.f12 _k8 10 z h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x1 d2x2 d3x1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 _k1 0 ay d2x1 d4x0)
      ·rcases step53 k (26) with d5x0|d5x0
       ·exact False.elim (FQ.f8 _k4 2 h.q.hv.1 ie high.eq d0x0 d1x0 d2x1 d2x2 d5x0)
       ·exact _P fun z=>FQ.f13 _k9 0 z h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq d1x0 d2x2 d4x0 d5x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 _k1 0 ay d2x1 d4x0)
      ·rcases step53 k (26) with d5x0|d5x0
       ·exact False.elim (FQ.f8 _k4 2 h.q.hv.1 ie high.eq d0x0 d1x0 d2x1 d2x2 d5x0)
       ·exact _P fun z=>FQ.f13 _k9 0 z h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq d1x0 d2x2 d4x0 d5x0
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact False.elim (FQ.f1 _k0 0 d2x0 d3x0)
     ·exact _P fun z=>FQ.f12 _k8 11 z h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x1 d3x1 d3x2
     ·exact _P fun z=>FQ.f12 _k8 12 z h.q.hc h.q.he.2 h.q.hv.1 h.bi h.pay.pole.1 un lm high.eq high.w5 d0x0 d1x0 d3x1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·exact _P fun z=>FQ.f12 _k8 13 z h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ie lm high.eq d0x0 d1x0 d2x1 d5x0
       ·exact False.elim (FQ.f6 _k2 0 h.q.he.1 ay high.eq d1x0 d3x1 d4x0 d5x0)
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·exact _P fun z=>FQ.f13 _k9 1 z h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d4x0 d5x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact False.elim (FQ.f7 _k3 0 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d5x0 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (12) with d7x0|d7x0
         ·rcases step53 w (45) with d8x0|d8x0
          ·exact _P fun z=>FQ.f11 _k7 6 z h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un hg d5x0 d6x0 d8x0
          ·exact _P fun z=>FQ.f11 _k7 7 z h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ie high.w5 d1x0 d6x0 d7x0 d8x0
         ·rcases step53 k (27) with d8x0|d8x0
          ·exact _P fun z=>FQ.f11 _k7 8 z h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ie high.w5 d0x0 d1x0 d7x0 d8x0
          ·exact _P fun z=>FQ.f11 _k7 9 z h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 un ie high.w5 d0x0 d1x0 d8x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·exact _P fun z=>FQ.f12 _k8 13 z h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ie lm high.eq d0x0 d1x0 d2x1 d5x0
       ·exact False.elim (FQ.f6 _k2 0 h.q.he.1 ay high.eq d1x0 d3x1 d4x0 d5x0)
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·exact _P fun z=>FQ.f13 _k9 1 z h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d4x0 d5x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact False.elim (FQ.f7 _k3 0 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d5x0 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (12) with d7x0|d7x0
         ·rcases step53 w (45) with d8x0|d8x0
          ·exact _P fun z=>FQ.f11 _k7 6 z h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un hg d5x0 d6x0 d8x0
          ·exact _P fun z=>FQ.f11 _k7 7 z h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ie high.w5 d1x0 d6x0 d7x0 d8x0
         ·rcases step53 k (27) with d8x0|d8x0
          ·exact _P fun z=>FQ.f11 _k7 8 z h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ie high.w5 d0x0 d1x0 d7x0 d8x0
          ·exact _P fun z=>FQ.f11 _k7 9 z h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 un ie high.w5 d0x0 d1x0 d8x0
   ·exact _P fun z=>FQ.f12 _k8 14 z h.q.he.1 h.q.hv.1 h.bi h.so un ut ie lm high.eq high.w2 d1x0 d1x1
   ·exact _P fun z=>FQ.f12 _k8 15 z h.q.he.1 h.q.hv.1 h.bi h.so un ut ie lm high.eq high.w2 d1x0 d1x1
   ·exact _P fun z=>FQ.f12 _k8 16 z h.q.he.1 h.q.hv.1 h.bi h.so un ut cm ie lm high.eq high.w2 d1x1

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
