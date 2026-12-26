import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FC821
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
abbrev z0:=FQ.E.k 0
abbrev z1:=FQ.E.k 1
def r0:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 24 v0) (m 23 v1)) (m (-14) v2)) (m (-5) v3)) (m (-23) v4)) (m 50 v5)) (m (-64) v6)) (m 23 v7)))
def r1:=L z0 v5
def r2:=L z0 (n v4)
def r3:=L z0 v8
def r4:=L z0 (s (a v1 v5) v3)
def r5:=L z0 (n v6)
def r6:=L z0 (a (s (a v7 v0) v1) v3)
def r7:=L z0 (s v1 v2)
def r8:=L z0 (s v1 (m 2 v6))
def r9:=L z0 (s (a (s (s (m 2 v0) v3) (m 4 v6)) (m 3 v5)) v8)
def r10:=L z0 (s v1 (k 2))
def r11:=L z0 (n v3)
def r12:=L z0 (s z1 v2)
def r13:=L z0 (n v5)
def r14:=L z0 (s (a (s v7 v0) v1) v3)
def r15:=L z0 (s (a (a v3 (m 2 v0)) (m 3 v5)) v2)
def r16:=L z0 (s (a (a v3 (m 2 v0)) (m 3 v5)) (m 3 v6))
def r17:=L z0 (n v2)
def r18:=T v5 z1
def r19:=L z0 (s (a (a v0 v3) v5) v6)
def r20:=L z0 (s (s z1 v5) v6)
def r21:=L z0 (a v0 v5)
def r22:=L z1 v5
def r23:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 24 v0) (m 23 v1)) (m (-12) v2)) (m (-5) v3)) (m (-23) v4)) (m 50 v5)) (m (-64) v6)) (m 23 v7)))
def r24:=L z0 (a v4 (m 8 v7))
def r25:=L z0 (s v4 (k 32))
def r26:=L z0 (s v1 v4)
def r27:=L z0 (s (a v3 v1) (m 2 v4))
def r28:=L z0 (s (a v1 v5) (m 2 v4))
def r29:=L z0 (a (s v0 v1) v3)
def r30:=L z0 (s (s (a (a v7 v1) (m 2 v5)) v4) v2)
def r31:=L z0 (s v1 z1)
def r32:=L z0 (a (s v7 v4) v1)
def r33:=T v6 z1
def r34:=L z0 (s (a v0 v5) (m 3 v6))
def r35:=L z0 (a (s (a v1 v5) v4) v7)
def r36:=L z0 (s v1 (k 3))
def r37:=T v3 (k 3)
def r38:=L z0 (s (a v0 v1) (m 3 v2))
def r39:=L z0 (s (s z1 v1) v2)
def r40:=T v0 (k 3)
def r41:=L z1 v2
def r42:=L z0 (n (s (s v1 v2) (m 2 v8)))
def r43:=L z0 (n (a (s v0 v1) v3))
def r44:=T v8 (k 3)
def r45:=L (k 3) v0
def r46:=L z0 (s (s v0 v1) (m 2 v2))
def r47:=L z0 v1
def r48:=T v0 (k 6)
def r49:=L (k 3) v2
def r50:=L (k 3) v3
def r51:=L (k 6) v1
def r52:=L z0 v9
def r53:=L z0 (a (s (s v3 (m 2 v4)) v8) v1)
def r54:=L z0 (s (s (a (m 2 v1) v5) (m 4 v6)) v3)
def r55:=L z0 (s (a (a (s (a (m 4 v4) (m 4 v1)) (m 2 v2)) (m 5 v5)) (k 2)) (m 5 v3))
def r56:=L z0 (a v4 (m 24 v7))
def r57:=L z0 (s (a (s (s (m 2 v0) v3) (m 4 v6)) (m 3 v5)) v9)
def r58:=L z0 (s v0 (k 32))
def r59:=L z0 (s (m (-8) v1) v0)
def r60:=L z0 (a v0 (m 24 v1))
def r61:=L z0 (s (m (-8) v0) v1)
def r62:=L z0 (s (a (m 8 v0) v1) z1)
def r63:=L z0 (a v0 (m 8 v1))
def r64:=L z0 (s (s (m (-8) v1) v0) z1)
def r65:=L z0 (s (m 9 v4) (m 8 (a (s v0 v1) v3)))
def r66:=T v2 z1
def r67:=L z0 v0
def r68:=L z0 (n (s (s v1 v2) (m 2 v3)))
def r69:=L z0 (a (s (s v6 (m 2 v4)) v0) v1)
def r70:=L z0 (s (m 9 v4) (m 8 (a (s v7 v1) v6)))
def r71:=L z0 (s (s z1 v9) v8)
def r72:=L z0 (s (a (s (s (m 2 v7) v6) (m 4 v8)) (m 3 v9)) v5)
def r73:=T v3 (k 12)
def r74:=L z0 v4
def r75:=L z0 (a (s (s v5 (m 2 v6)) v0) v1)
def r76:=L z0 (s (m 9 v6) (m 8 (a (s v7 v1) v5)))
def r77:=L z0 (s v6 (k 64))
def r78:=L z0 (s (a (s (s (m 2 v7) v5) (m 4 v8)) (m 3 v9)) v4)
def r79:=T v3 (k 24)
def r80:=L z0 (s (s v1 v2) (m 2 v9))
def r81:=L z0 (a v7 (k 8))
def r82:=L z0 v10
def r83:=L z0 (s (m (-8) v7) v4)
def r84:=L z0 (s (a (s (s (m 2 v0) v3) (m 4 v6)) (m 3 v5)) v10)
def r85:=L (k 24) v9
def r86:=L z0 (s (k 32) v4)
def r87:=L (k 12) v9
def r88:=L z0 (a (s (s v1 (m 2 v2)) v0) v3)
def r89:=L z0 (s (m 8 (a (s v4 v3) v1)) (m 11 v2))
def r90:=L z0 (s v2 (k 64))
def r91:=T v4 (k 46)
def r92:=T v1 (k 86)
def r93:=L z0 (n (s (s v0 v1) (m 2 v2)))
def r94:=L z0 (n (a (s (s v3 (m 2 v4)) v5) v0))
def r95:=L z0 (s (a (a (s (a (m 4 v4) (m 4 v0)) (m 2 v1)) (m 5 v6)) (k 2)) (m 5 v3))
def r96:=L z0 (s (m 8 (a (s v7 v0) v3)) (m 11 v4))
def r97:=L z0 (s (s (a (s (s (m 3 v0) (m 2 v4)) v5) (m 2 v6)) (m 3 v8)) z1)
def r98:=T v7 (k 46)
def r99:=L (k 86) v3
def r100:=T v2 (k 22)
def r101:=L z0 (s (m 8 (a (s v0 v1) v3)) (m 11 v4))
def r102:=L z0 v6
def r103:=L z0 (s v4 (k 64))
def r104:=T v0 (k 45)
def r105:=L z0 (s (s (a (s (s (m 3 v1) (m 2 v4)) v8) (m 2 v5)) (m 3 v6)) z1)
def r106:=L (k 45) v0
def r107:=T v0 (k 44)
def r108:=L (k 22) v2
def r109:=L z0 (n (a (s (s v3 (m 2 v4)) v8) v1))
def r110:=T v1 (k 44)
def r111:=L (k 46) v0
def r112:=L (k 44) v1
def r113:=L z0 (s v2 z1)
def r114:=L z0 (s (s (a (s (s (m 3 v2) (m 2 v3)) v0) (m 2 v4)) (m 3 v1)) z1)
def r115:=L z0 (s v3 (k 64))
def r116:=L z0 (s (s z1 v4) v1)
def r117:=T v2 (k 43)
def r118:=L z0 (s v0 z1)
def r119:=L z0 (n (a (s (s v1 (m 2 v2)) v3) v4))
def r120:=L z0 (s (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2)) (m 5 v1))
def r121:=L z0 (s (m 8 (a (s v6 v4) v1)) (m 11 v2))
def r122:=L z0 v7
def r123:=L z0 (s (s (a (s (s (m 3 v4) (m 2 v2)) v3) (m 2 v5)) (m 3 v7)) z1)
def r124:=T v6 (k 46)
def r125:=L (k 43) v1
def r126:=L z0 (a (s (s v3 (m 2 v4)) v9) v1)
def r127:=L z0 (s v9 z1)
def r128:=L z0 (a (s (s v1 (m 2 v2)) v3) v4)
def r129:=L z0 (s v3 z1)
def r130:=L z0 (s (s z1 v5) v7)
def r131:=T v6 (k 45)
def r132:=T v2 (k 44)
def r133:=T v4 z1
def r134:=L z0 (s v8 z1)
def r135:=L z0 (s z1 v8)
def r136:=L z0 (s (s v0 (m 3 v1)) z1)
def r137:=L z0 (s (m 3 v1) v0)
def r138:=L z0 (a (m 16 v7) v4)
def r139:=T (a (a (s (a (s (s (s (a (m 24 v0) (m 23 v1)) (m 14 v2)) (m 5 v3)) (m 23 v4)) (m 50 v5)) (m 64 v6)) (m 23 v7)) (m 2 v2)) z0
def r140:=L z0 (a (s (a (s (s (s (a (m 24 v0) (m 23 v1)) (m 12 v2)) (m 5 v3)) (m 23 v4)) (m 50 v5)) (m 64 v6)) (m 23 v7))
def r141:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 31 v0) (m 31 v1)) (m (-14) v2)) (m (-6) v3)) (m (-31) v4)) (m 63 v5)) (m (-75) v6)) (m 31 v7)))
def r142:=L z0 (n v0)
def r143:=L z1 v0
def r144:=T v0 (k 46)
def r145:=L z0 (s (m (-16) v1) v0)
def r146:=L z0 (s (m (-16) v0) v1)
def r147:=L z0 (s (a (m 16 v0) v1) z1)
def r148:=L z0 (a (m 16 v0) v1)
def r149:=L z0 (s (s (m (-16) v0) v1) z1)
def r150:=L z0 (s (m 21 v4) (m 16 (a (s v0 v1) v3)))
def r151:=L z0 (s (m 16 (a (s v0 v1) v3)) (m 23 v4))
def r152:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 16 v0) (m 16 v1)) (m (-17) v2)) (m (-3) v3)) (m (-16) v4)) (m 40 v5)) (m (-64) v6)) (m 16 v7)))
def r153:=L z0 (s v4 (k 1024))
def r154:=L z0 (s v7 v4)
def r155:=L z0 (s (s (s (a (m 3 v0) (m 3 v5)) v1) (m 4 v6)) v8)
def r156:=L z0 (s v1 (m 3 v6))
def r157:=L z0 (s v1 (k 15))
def r158:=L z0 (s v0 (k 1024))
def r159:=T v0 (k 726)
def r160:=L z0 (a v7 (k 128))
def r161:=L (k 726) v0
def r162:=L z0 (n (a (s (s v3 (m 2 v4)) v9) v1))
def r163:=L z0 (s (s (a (s (s (m 3 v1) (m 2 v4)) v9) (m 2 v5)) (m 3 v6)) z1)
def r164:=T v8 (k 342)
def r165:=L z0 (s (s v1 v2) (m 2 v8))
def r166:=L z0 (s z1 v9)
def r167:=L (k 342) v8
def r168:=T (a (a (s (a (s (s (s (a (m 16 v0) (m 16 v1)) (m 32 v2)) (m 3 v3)) (m 16 v4)) (m 40 v5)) (m 64 v6)) (m 16 v7)) (m 15 v2)) z0
def r169:=L z0 (a (s (a (s (s (s (a (m 16 v0) (m 16 v1)) (m 17 v2)) (m 3 v3)) (m 16 v4)) (m 40 v5)) (m 64 v6)) (m 16 v7))
def r170:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 13 v0) (m 13 v1)) (m 11 v2)) (m (-2) v3)) (m (-13) v4)) (m 15 v5)) (m (-31) v6)) (m 13 v7)))
def r171:=L z0 v2
def r172:=T (a (a (s (a (s (s (s (a (m 13 v0) (m 13 v1)) (m 26 v2)) (m 2 v3)) (m 13 v4)) (m 15 v5)) (m 31 v6)) (m 13 v7)) (m 37 v2)) z0
def r173:=L z0 (a (s (a (s (s (a (a (m 13 v0) (m 13 v1)) (m 11 v2)) (m 2 v3)) (m 13 v4)) (m 15 v5)) (m 31 v6)) (m 13 v7))
@[reducible] def c0:List FQ.C:=[p [r142,r143] [1,1]]
@[reducible] def c1:List FQ.C:=[p [r58,r59,r60] [2,3,1],p [r61,r62] [1,1],p [r63,r64] [1,1],p [r136,r137] [1,1],p [r58,r145,r60] [1,3,2],p [r146,r147] [1,1],p [r148,r149] [1,1],p [r158,r59,r60] [2,3,1]]
@[reducible] def c2:List FQ.C:=[p [r38,r39,r40,r41] [1,1,1,4],p [r46,r47,r48,r49] [1,1,1,2],p [r46,r47,r107,r108] [1,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [r67,r88,r89,r90,r91,r92] [8,8,1,27,8,16],p [r67,r47,r114,r115,r116,r117] [1,5,1,2,2,3],p [r118,r47,r114,r115,r132,r133] [1,3,1,2,3,2]]
@[reducible] def c4:List FQ.C:=[p [r0,r17,r2,r14,r19,r20,r21,r22] [1,14,23,23,18,46,29,49],p [r23,r24,r54,r55,r101,r102,r103,r20,r104] [8,23,192,48,49,288,140,32,200],p [r23,r1,r81,r5,r55,r83,r101,r12,r112] [5,105,643,320,29,66,15,2,119],p [r118,r119,r120,r121,r122,r123,r90,r18,r124] [8,4,4,3,12,4,17,28,24],p [r23,r81,r55,r5,r83,r101,r12,r22,r125] [5,643,29,320,66,15,2,105,119],p [r23,r1,r81,r55,r5,r83,r101,r12,r112] [5,105,643,29,320,66,15,2,119],p [r118,r128,r120,r129,r121,r122,r90,r130,r131] [32,8,16,8,9,80,51,80,72],p [r139,r140] [1,1],p [r141,r1,r2,r4,r5,r6,r7,r8] [1,26,31,37,53,31,14,11],p [r141,r1,r2,r10,r11,r6,r8,r12] [2,126,62,49,74,62,75,28],p [r141,r17,r2,r14,r19,r20,r21,r22] [1,14,31,31,25,50,37,51],p [r141,r81,r54,r55,r83,r101,r20,r125,r22] [8,1296,16,56,131,31,536,240,744],p [r152,r1,r43,r10,r156,r34,r154,r12] [3,63,9,32,7,57,48,51],p [r168,r169] [1,1],p [r172,r173] [1,1]]
@[reducible] def c5:List FQ.C:=[p [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9] [2,42,46,1,55,106,46,28,9,1],p [r0,r1,r2,r3,r10,r11,r6,r8,r12,r9] [2,97,46,1,30,55,46,62,28,1],p [r0,r13,r5,r2,r3,r14,r15,r16,r9] [4,82,131,92,11,92,56,27,11],p [r0,r13,r17,r2,r3,r14,r15,r16,r9] [12,246,131,276,33,276,37,212,33],p [r0,r17,r2,r3,r14,r15,r16,r9,r18] [12,131,276,33,276,37,212,33,246],p [r23,r1,r24,r25,r3,r26,r27,r20,r12,r9] [8,240,23,33,96,128,56,128,96,96],p [r23,r1,r24,r25,r3,r28,r20,r12,r21,r9] [8,336,23,161,40,184,352,96,112,40],p [r23,r3,r29,r30,r31,r32,r12,r9,r33] [6,58,28,63,28,75,9,58,152],p [r23,r3,r30,r34,r17,r32,r9,r33] [2,10,21,28,3,25,10,4],p [r23,r3,r35,r30,r34,r13,r9,r33] [1,5,11,12,14,14,5,2],p [r23,r3,r29,r35,r30,r36,r9,r37,r33] [1,5,14,11,12,14,5,14,44],p [r23,r42,r43,r35,r30,r34,r20,r44,r45] [2,10,10,12,34,37,17,20,21],p [r23,r3,r35,r30,r20,r12,r9,r50] [1,12,16,7,16,5,12,7],p [r23,r1,r3,r29,r35,r30,r20,r9,r51] [3,34,29,14,33,36,76,29,14],p [r93,r94,r95,r96,r3,r97,r33,r98,r99,r100] [22,5,11,4,15,5,65,32,28,44],p [r23,r3,r81,r5,r54,r83,r105,r12,r22,r106] [3,13,413,93,15,43,13,36,109,72],p [r23,r1,r24,r109,r101,r102,r105,r12,r110,r111] [88,208,253,2096,207,656,2096,1056,512,456],p [r23,r1,r24,r5,r109,r55,r101,r105,r86,r12] [24,28,69,108,476,44,72,476,5,200],p [r23,r1,r24,r109,r55,r5,r101,r105,r86,r12] [24,28,69,476,44,108,72,476,5,200],p [r23,r81,r53,r54,r134,r83,r20,r12,r106,r22] [3,413,13,28,13,43,80,36,72,202],p [r23,r1,r81,r109,r135,r83,r101,r105,r12,r112] [3,22,197,87,23,16,9,64,36,36],p [r23,r24,r109,r55,r135,r101,r102,r105,r86,r12] [24,69,616,16,56,72,144,560,5,256],p [r141,r13,r5,r2,r3,r14,r15,r16,r9] [1,30,21,31,3,31,14,14,3],p [r141,r13,r17,r2,r3,r14,r15,r16,r9] [1,30,7,31,3,31,7,21,3],p [r141,r17,r2,r3,r14,r15,r16,r9,r18] [1,7,31,3,31,7,21,3,30],p [r141,r1,r24,r25,r3,r26,r27,r20,r12,r9] [8,236,31,45,124,172,76,104,112,124],p [r141,r1,r24,r25,r3,r28,r20,r12,r21,r9] [8,368,31,217,48,248,408,112,152,48],p [r141,r3,r35,r30,r34,r21,r9,r18] [1,6,17,14,17,2,6,19],p [r141,r3,r34,r32,r12,r21,r9,r22] [1,6,17,31,14,2,6,26],p [r141,r3,r29,r35,r30,r36,r20,r9,r22] [3,37,19,51,42,19,77,37,20],p [r141,r24,r109,r55,r101,r102,r105,r103,r18,r144] [8,31,256,56,61,168,256,168,288,240],p [r141,r1,r81,r109,r83,r101,r105,r12,r111] [8,104,560,200,39,19,200,112,96]]
@[reducible] def c6:List FQ.C:=[p [r141,r24,r109,r54,r55,r101,r102,r105,r86,r12] [8,31,208,8,16,31,56,208,2,80],p [r141,r1,r3,r25,r53,r54,r55,r138,r151,r12] [16,328,88,58,88,300,76,31,31,72],p [r152,r1,r24,r153,r3,r26,r27,r20,r12,r9] [1,48,2,3,8,11,5,32,17,8],p [r152,r1,r24,r153,r3,r28,r20,r12,r21,r9] [1,57,2,14,3,16,52,17,10,3],p [r152,r3,r5,r30,r31,r154,r155,r12,r9] [6,38,232,63,53,33,20,39,18],p [r152,r3,r43,r30,r156,r34,r17,r154,r9] [4,1,11,42,11,73,26,22,1],p [r152,r1,r3,r30,r157,r155,r20,r12,r9] [3,83,19,48,10,10,116,3,9],p [r152,r24,r153,r109,r55,r5,r101,r105,r12,r159] [4,8,17,60,8,76,11,60,52,24],p [r152,r1,r160,r109,r5,r83,r101,r105,r12,r161] [4,56,136,52,100,9,5,52,68,24],p [r152,r1,r24,r109,r54,r135,r101,r105,r66] [1,19,2,6,13,2,2,4,17],p [r170,r1,r24,r153,r3,r26,r27,r20,r171,r9] [8,4,13,23,52,68,36,40,88,52],p [r170,r1,r24,r153,r3,r28,r20,r171,r21,r9] [8,80,13,91,16,104,184,88,72,16],p [r170,r3,r156,r154,r171,r47,r21,r9] [3,6,23,39,33,16,27,6],p [r170,r3,r35,r102,r157,r155,r20,r171,r9] [1,5,13,2,3,3,13,11,2]]
@[reducible] def c7:List FQ.C:=[p [r23,r1,r3,r25,r52,r53,r54,r55,r56,r12,r57] [72,560,952,51,864,952,288,32,69,800,864],p [r23,r1,r3,r24,r25,r5,r52,r53,r65,r57,r66] [40,176,664,115,5,128,608,664,32,608,480],p [r67,r68,r25,r1,r69,r70,r3,r71,r12,r72,r73] [12,20,15,4,12,1,28,12,20,4,40],p [r67,r68,r74,r75,r76,r3,r77,r71,r12,r78,r79] [12,20,4,12,1,28,15,12,20,4,40],p [r23,r1,r24,r25,r3,r126,r127,r65,r20,r12,r9] [40,304,115,5,608,664,664,32,128,480,608],p [r23,r1,r3,r25,r52,r53,r138,r105,r12,r57] [48,160,592,11,576,336,69,256,576,576],p [r23,r1,r3,r25,r52,r53,r54,r138,r17,r102,r57] [48,416,592,11,576,592,256,69,576,256,576],p [r141,r1,r3,r25,r52,r53,r54,r55,r56,r12,r57] [72,484,1388,75,1116,1388,234,94,93,820,1116],p [r141,r1,r3,r24,r25,r52,r53,r65,r102,r57,r66] [40,144,896,155,10,792,896,43,168,792,560],p [r141,r1,r3,r24,r52,r53,r65,r102,r103,r12,r57] [40,144,896,155,792,896,43,168,10,560,792],p [r141,r1,r3,r25,r52,r53,r138,r150,r102,r12,r57] [80,288,1792,46,1584,1792,155,43,336,1120,1584],p [r152,r1,r3,r153,r52,r53,r54,r56,r20,r12,r57] [3,89,26,2,24,26,11,2,52,51,24],p [r152,r1,r3,r24,r153,r52,r53,r65,r20,r12,r57] [20,652,232,40,5,204,232,11,464,340,204],p [r152,r42,r24,r153,r162,r54,r127,r101,r163,r12,r164] [5,57,10,38,87,8,9,10,96,142,114],p [r152,r1,r165,r160,r162,r166,r83,r101,r20,r41,r167] [1,104,51,272,19,19,32,2,64,34,102],p [r152,r1,r3,r153,r52,r53,r54,r138,r20,r12,r57] [3,89,26,1,24,26,11,3,52,51,24],p [r170,r3,r24,r153,r52,r53,r54,r102,r20,r171,r57] [24,176,39,1,156,176,68,328,176,264,156]]
@[reducible] def c8:List FQ.C:=[p [r23,r1,r3,r80,r81,r5,r82,r53,r83,r84,r41,r85] [1,14,7,16,95,16,12,7,9,12,4,32],p [r23,r1,r3,r80,r24,r5,r82,r53,r86,r84,r41,r87] [8,112,56,128,23,128,96,56,95,96,32,256],p [r23,r1,r3,r80,r81,r113,r82,r53,r5,r83,r84,r85] [1,14,7,16,95,4,12,7,16,9,12,32],p [r23,r1,r3,r80,r24,r113,r82,r53,r5,r86,r84,r87] [8,112,56,128,23,32,96,56,128,95,96,256],p [r141,r1,r3,r80,r24,r82,r53,r86,r20,r84,r41,r87] [8,236,76,172,31,124,76,127,104,124,60,344]]
end _FC821
private theorem _k0:FQ.allOk 1 _FC821.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC821.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC821.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _FC821.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 8 _FC821.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 9 _FC821.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _FC821.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 10 _FC821.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 11 _FC821.c8=true:=by decide +kernel
private theorem _P{a b:Int}(h:b<a→False):a≤b:=Int.not_lt.mp h
end _FQCerts



section
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long69short0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (db:-8≤d) :
  0≤24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 ∧ v≠1 ∨ e=0:=by by_cases h:i=1 ∨ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h17 : 0 ≤ -i ∨ 0 ≤ -e := by omega
 have h18 : 0 ≤ -v ∨ 0 ≤ -e := by omega
 have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
 have h20 : 0 ≤ r+i-w := by omega
 have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
 have h24 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by omega
 have h25 : 0 ≤ w+2*k+3*i-e := by omega
 have h26 : 0 ≤ w+2*k+3*i-3*v := by omega
 have h27 : 0 ≤ r-e := by omega
 have h28 : 0 ≤ r-2*v := by omega
 have h31 : 0 ≤ k+w+i-v := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((24)*k+(23)*r+(-14)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d) := by clear * - bad65;omega
 rcases h24 with h24|h24
 ·rcases h22 with h22|h22
  ·exact FQ.f9 _k5 0 bad h0 h19.2 h2 h20 h22 h24 h27 h28 h9
  ·exact FQ.f9 _k5 1 bad h0 h19.2 h2 h22.1 h22.2 h24 h28 h6 h9
 ·rcases h17 with h17|h17
  ·rcases h18 with h18|h18
   ·exact FQ.f9 _k5 2 bad h17 h18 h19.2 h2 h24 h25 h26 h9
   ·exact FQ.f9 _k5 3 bad h17 h18 h19.2 h2 h24 h25 h26 h9
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·exact FQ.f9 _k5 4 bad h17 h19.2 h2 h24 h25 h26 h9 hh2
   ·exact FQ.f8 _k4 0 bad h17 h19.2 h24 h31 h4 h8 hh2
private theorem long69short1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-8≤d) :
  0≤24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k5 5 bad h0 h16 h18 h2 h20 h21 h4 h6 h9
 ·exact FQ.f9 _k5 6 bad h0 h16 h18 h2 h21 h4 h6 h8 h9
private theorem long69short2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-8≤d) :
  0≤24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h20 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h22 : 0 ≤ r+i-g+d := by omega
 have h23 : 0 ≤ d+r+2*i-g-e := by omega
 have h25 : 0 ≤ k+i-3*v := by omega
 have h30 : 0 ≤ r-1 ∨ 0 ≤ -e := by omega
 have h33 : 0 ≤ d-g+r ∨ 0 ≤ -i ∨ 0 ≤ r-3 := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d) := by clear * - bad65;omega
 rcases lt_or_ge r (6) with hh0|hh0
 ·rcases lt_or_ge w (3) with hh1|hh1
  ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
   ·rcases lt_or_ge k (3) with hh3|hh3
    ·rcases lt_or_ge v (1) with hh4|hh4
     ·rcases h33 with h33|h33|h33
      ·rcases h30 with h30|h30
       ·exact FQ.f9 _k5 7 bad h2 h20.1 h23 h30 h33 h6 h9 hh4
       ·exact FQ.f9 _k5 8 bad h2 h23 h25 h30 h33 h9 hh4
      ·exact FQ.f9 _k5 9 bad h2 h22 h23 h25 h33 h9 hh4
      ·exact FQ.f9 _k5 10 bad h2 h20.1 h22 h23 h33 h9 hh1 hh4
     ·exact FQ.f3 _k2 0 h25 h4 hh3 hh4
    ·exact FQ.f9 _k5 11 bad h11.2 h20.2 h22 h23 h25 h4 hh2 hh3
   ·exact FQ.f3 _k2 1 h11.1 h5 hh0 hh2
  ·exact FQ.f9 _k5 12 bad h2 h22 h23 h4 h6 h9 hh1
 ·exact FQ.f9 _k5 13 bad h0 h2 h20.1 h22 h23 h4 h9 hh0
private theorem long69short3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-8≤d) :
  0≤24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ d+8 := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by omega
 have h28 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ -e := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right; clear * - ze;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 have h33 : 0 ≤ g-64 ∨ 0 ≤ 32-g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·exact FQ.f10 _k7 0 bad h0 h10 h18 h2 h20.1 h21 h22 h25 h6 h9
 ·rcases h31 with h31|h31
  ·rcases h19 with h19|h19
   ·rcases h26 with h26|h26|h26|h26|h26
    ·exact FQ.f2 _k1 0 h18 h25.2.1 h26
    ·exact FQ.f2 _k1 1 h25.2.1 h26
    ·exact FQ.f2 _k1 2 h16 h26
    ·rcases lt_or_ge e (1) with hh4|hh4
     ·exact FQ.f10 _k7 1 bad h0 h10 h16 h18 h19 h2 h20.1 h26 h9 hh4
     ·rcases lt_or_ge ((r-e)/2) (12) with hh5|hh5
      ·exact FQ.f10 _k7 2 h10 h11.2 h18 h2 h20.1 h26 h3 h4 h6 h9 hh5
      ·rcases h33 with h33|h33
       ·rcases lt_or_ge ((r-e)/2) (24) with hh7|hh7
        ·exact FQ.f10 _k7 3 h10 h11.2 h2 h20.1 h26 h3 h33 h4 h6 h9 hh7
        ·exact FQ.f11 _k8 0 bad h0 h10 h11.1 h17 h19 h2 h20.1 h25.2.1 h9 hh4 hh7
       ·exact FQ.f11 _k8 1 bad h0 h10 h11.1 h16 h19 h2 h20.1 h33 h9 hh4 hh5
    ·rcases h33 with h33|h33
     ·rcases lt_or_ge r (44) with hh6|hh6
      ·rcases lt_or_ge k (46) with hh7|hh7
       ·rcases lt_or_ge w (86) with hh8|hh8
        ·exact FQ.f5 _k3 0 h10 h20.1 h26 h33 hh7 hh8
        ·rcases lt_or_ge ((r-e)/2) (22) with hh9|hh9
         ·rcases lt_or_ge i (1) with hh10|hh10
          ·exact FQ.f9 _k5 14 h11.2 h20.2 h22 h26 h3 h31 hh10 hh7 hh8 hh9
          ·rcases lt_or_ge k (45) with hh11|hh11
           ·exact FQ.f8 _k4 1 bad h16 h21 h22 h26 h3 h33 h4 hh11
           ·exact FQ.f9 _k5 15 bad h10 h17 h19 h21 h25.2.1 h31 h6 hh10 hh11
         ·exact FQ.f3 _k2 2 h11.1 h5 hh6 hh9
       ·exact FQ.f9 _k5 16 bad h0 h16 h20.2 h26 h3 h31 h6 hh6 hh7
      ·exact FQ.f8 _k4 2 bad h0 h17 h19 h22 h25.2.1 h26 h6 hh6
     ·exact FQ.f9 _k5 17 bad h0 h16 h19 h20.2 h22 h26 h31 h33 h6
   ·rcases h23 with h23|h23
    ·rcases h26 with h26|h26|h26|h26|h26
     ·exact FQ.f2 _k1 0 h18 h25.2.1 h26
     ·exact FQ.f2 _k1 1 h25.2.1 h26
     ·exact FQ.f2 _k1 2 h16 h26
     ·rcases lt_or_ge ((r-e)/2) (12) with hh5|hh5
      ·exact FQ.f10 _k7 2 h10 h11.2 h18 h2 h20.1 h26 h3 h4 h6 h9 hh5
      ·rcases h33 with h33|h33
       ·rcases lt_or_ge ((r-e)/2) (24) with hh7|hh7
        ·exact FQ.f10 _k7 3 h10 h11.2 h2 h20.1 h26 h3 h33 h4 h6 h9 hh7
        ·exact FQ.f11 _k8 2 bad h0 h10 h11.1 h17 h19 h2 h20.1 h23 h25.2.1 h9 hh7
       ·exact FQ.f11 _k8 3 bad h0 h10 h11.1 h16 h19 h2 h20.1 h23 h33 h9 hh5
     ·rcases h33 with h33|h33
      ·rcases lt_or_ge r (44) with hh7|hh7
       ·rcases lt_or_ge k (46) with hh8|hh8
        ·rcases lt_or_ge r (43) with hh9|hh9
         ·exact FQ.f5 _k3 1 h10 h3 h31 h33 h4 hh9
         ·rcases lt_or_ge i (1) with hh10|hh10
          ·exact FQ.f8 _k4 3 h19 h20.2 h22 h26 h3 h31 h33 hh10 hh8
          ·exact FQ.f8 _k4 4 bad h17 h22 h23 h25.2.1 h26 h6 hh10 hh9
        ·exact FQ.f9 _k5 16 bad h0 h16 h20.2 h26 h3 h31 h6 hh7 hh8
       ·exact FQ.f8 _k4 5 bad h0 h17 h22 h23 h25.2.1 h26 h6 hh7
      ·exact FQ.f9 _k5 18 bad h0 h16 h20.2 h22 h23 h26 h31 h33 h6
    ·rcases h26 with h26|h26|h26|h26|h26
     ·exact FQ.f2 _k1 0 h18 h25.2.1 h26
     ·exact FQ.f2 _k1 1 h25.2.1 h26
     ·exact FQ.f2 _k1 2 h16 h26
     ·exact FQ.f10 _k7 4 bad h0 h16 h18 h2 h20.1 h23.1 h26 h4 h6 h9
     ·rcases h33 with h33|h33
      ·rcases lt_or_ge r (44) with hh7|hh7
       ·rcases lt_or_ge k (45) with hh8|hh8
        ·exact FQ.f8 _k4 6 h19 h20.1 h22 h23.1 h26 h3 h33 h4 hh8
        ·rcases lt_or_ge i (1) with hh9|hh9
         ·exact FQ.f5 _k3 2 h23.1 h3 h31 h33 hh7 hh9
         ·exact FQ.f9 _k5 19 bad h17 h20.1 h21 h23.1 h25.2.1 h4 h6 hh8 hh9
       ·exact FQ.f9 _k5 20 bad h0 h17 h20.2 h23.2 h25.2.1 h26 h31 h6 hh7
      ·exact FQ.f9 _k5 21 bad h16 h20.2 h22 h23.2 h26 h3 h31 h33 h6
  ·exact FQ.f2 _k1 3 h25.2.2 h31
 ·rcases h28 with h28|h28
  ·exact FQ.f10 _k7 5 bad h0 h10 h18 h2 h20.1 h25.1 h28 h6 h9
  ·exact FQ.f10 _k7 6 bad h0 h10 h18 h2 h20.1 h21 h25.1 h28 h3 h9
theorem frllshort69 (node:g=0 → (i=1 ∨ v=1) → e=0) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (small:l≤3) :
  0≤24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*((2:ℤ)^l*D)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have db:-8≤(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l≤2^3:=pow_le_pow_right₀ (by decide) small
  have w:=mul_le_mul_of_nonneg_left (show -1≤D by omega) (show 0≤(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long69short0 st an dv16 te par dp g0 wi zero z3 zl (node g0) db
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long69short1 st an dv16 te par dp ge ve gr far fd wf wc db
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k4 7 z pay
 ·have pay:=long69short2 st an dv16 te par dp ge ve kn vr lg db
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k4 7 z pay
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long69short3 st an dv16 te par dp ge ve wm wv va wp bl db
 rw[if_pos (by omega : 0<g)]
 exact _P fun z=>FQ.f8 _k4 7 z pay
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long71short0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (db:-8≤d) :
  0≤31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1 ∧ v≠1 ∨ e=0:=by by_cases h:i=1 ∨ v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h17 : 0 ≤ -i ∨ 0 ≤ -e := by omega
 have h18 : 0 ≤ -v ∨ 0 ≤ -e := by omega
 have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
 have h20 : 0 ≤ r+i-w := by omega
 have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
 have h24 : 0 ≤ d+k-r+w ∨ 0 ≤ d-k+r-w := by omega
 have h25 : 0 ≤ w+2*k+3*i-e := by omega
 have h26 : 0 ≤ w+2*k+3*i-3*v := by omega
 have h27 : 0 ≤ r-e := by omega
 have h28 : 0 ≤ r-2*v := by omega
 have h31 : 0 ≤ k+w+i-v := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d) := by clear * - bad65;omega
 rcases h24 with h24|h24
 ·rcases h22 with h22|h22
  ·exact FQ.f8 _k4 8 bad h0 h19.2 h20 h22 h24 h27 h28
  ·exact FQ.f8 _k4 9 bad h0 h19.2 h22.1 h22.2 h24 h28 h6
 ·rcases h17 with h17|h17
  ·rcases h18 with h18|h18
   ·exact FQ.f9 _k5 22 bad h17 h18 h19.2 h2 h24 h25 h26 h9
   ·exact FQ.f9 _k5 23 bad h17 h18 h19.2 h2 h24 h25 h26 h9
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·exact FQ.f9 _k5 24 bad h17 h19.2 h2 h24 h25 h26 h9 hh2
   ·exact FQ.f8 _k4 10 bad h17 h19.2 h24 h31 h4 h8 hh2
private theorem long71short1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-8≤d) :
  0≤31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k5 25 bad h0 h16 h18 h2 h20 h21 h4 h6 h9
 ·exact FQ.f9 _k5 26 bad h0 h16 h18 h2 h21 h4 h6 h8 h9
private theorem long71short2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-8≤d) :
  0≤31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h20 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
 have h22 : 0 ≤ r+i-g+d := by omega
 have h23 : 0 ≤ d+r+2*i-g-e := by omega
 have h25 : 0 ≤ k+i-3*v := by omega
 have h33 : 0 ≤ d-g+r ∨ 0 ≤ -i ∨ 0 ≤ r-3 := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d) := by clear * - bad65;omega
 rcases lt_or_ge i (1) with hh0|hh0
 ·exact FQ.f9 _k5 27 bad h2 h22 h23 h25 h8 h9 hh0
 ·rcases h33 with h33|h33|h33
  ·exact FQ.f9 _k5 28 bad h2 h25 h33 h6 h8 h9 hh0
  ·exact FQ.f1 _k0 0 h33 hh0
  ·exact FQ.f9 _k5 29 bad h2 h20.1 h22 h23 h33 h4 h9 hh0
private theorem long71short3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-8≤d) :
  0≤31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ g+8*d := by omega
 have h17 : 0 ≤ d+8 := by omega
 have h18 : 0 ≤ g-32 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by omega
 have h27 : 0 ≤ g+24*d ∨ 0 ≤ 16*d+g-1 ∨ 0 ≤ -16*d-g-1 ∨ 0 ≤ 21*g-16*(k-r+w) ∨ 0 ≤ 16*(k-r+w)-23*g := by omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 have h33 : 0 ≤ g-64 ∨ 0 ≤ 32-g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·exact FQ.f10 _k7 7 bad h0 h10 h18 h2 h20.1 h21 h22 h25 h6 h9
 ·rcases h31 with h31|h31
  ·rcases h26 with h26|h26|h26|h26|h26
   ·exact FQ.f2 _k1 0 h18 h25.2.1 h26
   ·exact FQ.f2 _k1 1 h25.2.1 h26
   ·exact FQ.f2 _k1 2 h16 h26
   ·rcases lt_or_ge e (1) with hh3|hh3
    ·exact FQ.f10 _k7 8 bad h0 h10 h16 h18 h2 h20.1 h26 h3 h9 hh3
    ·rcases lt_or_ge ((r-e)/2) (12) with hh4|hh4
     ·exact FQ.f10 _k7 2 h10 h11.2 h18 h2 h20.1 h26 h3 h4 h6 h9 hh4
     ·rcases h33 with h33|h33
      ·exact FQ.f10 _k7 9 bad h0 h10 h16 h2 h20.1 h26 h3 h33 h6 h9
      ·exact FQ.f11 _k8 4 bad h0 h10 h11.1 h16 h2 h20.1 h33 h4 h9 hh3 hh4
   ·rcases h33 with h33|h33
    ·rcases lt_or_ge r (43) with hh5|hh5
     ·exact FQ.f5 _k3 1 h10 h3 h31 h33 h4 hh5
     ·rcases lt_or_ge i (1) with hh6|hh6
      ·rcases lt_or_ge k (46) with hh7|hh7
       ·exact FQ.f9 _k5 30 bad h16 h20.2 h22 h26 h3 h31 h33 hh6 hh7
       ·exact FQ.f9 _k5 31 bad h0 h17 h20.2 h25.2.1 h26 h31 h6 hh7
      ·exact FQ.f8 _k4 11 bad h17 h21 h22 h25.2.1 h26 h4 hh5 hh6
    ·exact FQ.f9 _k6 0 bad h16 h20.2 h21 h22 h26 h3 h31 h33 h6
  ·exact FQ.f2 _k1 3 h25.2.2 h31
 ·rcases h27 with h27|h27|h27|h27|h27
  ·exact FQ.f2 _k1 4 h18 h25.2.1 h27
  ·exact FQ.f2 _k1 5 h25.2.1 h27
  ·exact FQ.f2 _k1 6 h25.1 h27
  ·exact FQ.f10 _k7 10 bad h0 h10 h18 h2 h20.1 h25.1 h27 h3 h6 h9
  ·exact FQ.f9 _k6 1 bad h0 h10 h18 h20.1 h21 h22 h25.1 h27 h6
theorem frllshort71 (node:g=0 → (i=1 ∨ v=1) → e=0) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (small:l≤3) :
  0≤31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have db:-8≤(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l≤2^3:=pow_le_pow_right₀ (by decide) small
  have w:=mul_le_mul_of_nonneg_left (show -1≤D by omega) (show 0≤(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact long71short0 st an dv16 te par dp g0 wi zero z3 zl (node g0) db
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact long71short1 st an dv16 te par dp ge ve gr far fd wf wc db
 ·exact long71short2 st an dv16 te par dp ge ve kn vr lg db
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact long71short3 st an dv16 te par dp ge ve wm wv va wp bl db
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long69wide0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long69wide1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-1024 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k6 2 bad h0 h16 h18 h2 h20 h21 h4 h6 h9
 ·exact FQ.f9 _k6 3 bad h0 h16 h18 h2 h21 h4 h6 h8 h9
private theorem long69wide2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h20 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h21 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h30 : 0 ≤ r-1 ∨ 0 ≤ -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·rcases h21 with h21|h21
  ·rcases h30 with h30|h30
   ·exact FQ.f9 _k6 4 bad h2 h21 h23 h30 h34 h36 h6 h9
   ·exact FQ.f9 _k6 5 bad h2 h20.2 h23 h24 h25 h30 h34 h9
  ·exact FQ.f8 _k4 12 bad h0 h20.2 h21 h24 h25 h34 h6
 ·exact FQ.f9 _k6 6 bad h0 h2 h23 h34 h36 h4 h6 h9
private theorem long69wide3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+128 := by omega
 have h18 : 0 ≤ g-1024 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·exact FQ.f10 _k7 11 bad h0 h10 h18 h2 h20.1 h21 h25 h4 h6 h9
 ·rcases h31 with h31|h31
  ·rcases h26 with h26|h26|h26|h26|h26
   ·exact FQ.f2 _k1 7 h18 h25.2.1 h26
   ·exact FQ.f2 _k1 1 h25.2.1 h26
   ·exact FQ.f2 _k1 2 h16 h26
   ·exact FQ.f10 _k7 12 bad h0 h10 h16 h18 h2 h20.1 h26 h4 h6 h9
   ·rcases h23 with h23|h23
    ·rcases lt_or_ge k (726) with hh5|hh5
     ·exact FQ.f9 _k6 7 bad h16 h18 h20.2 h22 h23 h26 h31 h6 hh5
     ·exact FQ.f9 _k6 8 bad h0 h17 h20.2 h23 h25.2.1 h26 h31 h6 hh5
    ·rcases lt_or_ge e (1) with hh5|hh5
     ·exact FQ.f9 _k6 9 bad h0 h16 h20.2 h21 h23.2 h26 h31 hh5
     ·rcases lt_or_ge ((r-e)/2) (342) with hh6|hh6
      ·exact FQ.f10 _k7 13 bad h11.2 h16 h18 h20.2 h21 h23.1 h26 h31 h6 hh6
      ·exact FQ.f10 _k7 14 bad h0 h11.1 h17 h20.2 h23.2 h25.2.1 h26 h4 hh5 hh6
  ·exact FQ.f2 _k1 3 h25.2.2 h31
 ·exact FQ.f10 _k7 15 bad h0 h10 h18 h2 h20.1 h21 h25.1 h4 h6 h9
theorem frllwide69 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=7) :
  0≤16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*((2:ℤ)^l*D)+15*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-128≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long69wide0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long69wide1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k4 13 z pay
 ·have pay:=long69wide2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k4 13 z pay
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long69wide3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 exact _P fun z=>FQ.f8 _k4 13 z pay
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long71wide0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long71wide1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-1024 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k6 10 bad h0 h16 h18 h2 h20 h21 h4 h5 h9
 ·exact FQ.f9 _k6 11 bad h0 h16 h18 h2 h21 h4 h5 h8 h9
private theorem long71wide2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·exact FQ.f9 _k6 12 bad h2 h24 h34 h5 h7 h8 h9
 ·exact FQ.f9 _k6 13 bad h2 h22 h3 h34 h36 h4 h5 h9
private theorem long71wide3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-128≤d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w) :
  0≤13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-1024 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d) := by clear * - bad65;omega
 exact FQ.f10 _k7 16 bad h10 h16 h18 h2 h20.1 h21 h3 h4 h5 h9
theorem frllwide71 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=7) :
  0≤13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*((2:ℤ)^l*D)+37*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-128≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long71wide0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long71wide1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k4 14 z pay
 ·have pay:=long71wide2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k4 14 z pay
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long71wide3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 exact _P fun z=>FQ.f8 _k4 14 z pay
end ProximityPrize.SubmissionBinaryLower.T60
end
