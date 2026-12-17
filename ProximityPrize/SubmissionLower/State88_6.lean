import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_6_17_:Plan:=pref 17 6 81 43 13 206213050978967200
private theorem uack95_6_17_1:Covers ack95_6_17_ 1 3 11 5:=
  checked 14 3761238634635949 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_2:Covers ack95_6_17_ 1 6 11 8:=
  checked 14 16490391744644814 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_3:Covers ack95_6_17_ 1 3 11 8:=
  byIndex 5 uack95_6_17_1 uack95_6_17_2
private theorem uack95_6_17_4:Covers ack95_6_17_ 12 3 21 5:=
  checked 14 7293152597804749 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_5:Covers ack95_6_17_ 12 6 21 8:=
  checked 63 5624623027987451 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_6:Covers ack95_6_17_ 12 3 21 8:=
  byIndex 5 uack95_6_17_4 uack95_6_17_5
private theorem uack95_6_17_7:Covers ack95_6_17_ 1 3 21 8:=
  byTotal 11 uack95_6_17_3 uack95_6_17_6
private theorem uack95_6_17_8:Covers ack95_6_17_ 1 9 6 10:=
  checked 81 4421552241468214 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_9:Covers ack95_6_17_ 1 11 6 11:=
  checked 114 3298562766307599 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_10:Covers ack95_6_17_ 1 9 6 11:=
  byIndex 10 uack95_6_17_8 uack95_6_17_9
private theorem uack95_6_17_11:Covers ack95_6_17_ 7 9 11 10:=
  checked 103 3895194260534681 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_12:Covers ack95_6_17_ 7 11 11 11:=
  checked 129 3263881860909465 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_13:Covers ack95_6_17_ 7 9 11 11:=
  byIndex 10 uack95_6_17_11 uack95_6_17_12
private theorem uack95_6_17_14:Covers ack95_6_17_ 1 9 11 11:=
  byTotal 6 uack95_6_17_10 uack95_6_17_13
private theorem uack95_6_17_15:Covers ack95_6_17_ 1 12 11 13:=
  checked 127 6518111437105234 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_16:Covers ack95_6_17_ 1 9 11 13:=
  byIndex 11 uack95_6_17_14 uack95_6_17_15
private theorem uack95_6_17_17:Covers ack95_6_17_ 12 9 16 10:=
  checked 117 4509699576755227 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_18:Covers ack95_6_17_ 12 11 16 11:=
  checked 140 3961586618066904 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_19:Covers ack95_6_17_ 12 9 16 11:=
  byIndex 10 uack95_6_17_17 uack95_6_17_18
private theorem uack95_6_17_20:Covers ack95_6_17_ 17 9 21 10:=
  checked 129 5279975907729188 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_21:Covers ack95_6_17_ 17 11 21 11:=
  checked 149 4819035443330799 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_22:Covers ack95_6_17_ 17 9 21 11:=
  byIndex 10 uack95_6_17_20 uack95_6_17_21
private theorem uack95_6_17_23:Covers ack95_6_17_ 12 9 21 11:=
  byTotal 16 uack95_6_17_19 uack95_6_17_22
private theorem uack95_6_17_24:Covers ack95_6_17_ 12 12 21 13:=
  checked 149 8053512554432583 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_25:Covers ack95_6_17_ 12 9 21 13:=
  byIndex 11 uack95_6_17_23 uack95_6_17_24
private theorem uack95_6_17_26:Covers ack95_6_17_ 1 9 21 13:=
  byTotal 11 uack95_6_17_16 uack95_6_17_25
private theorem uack95_6_17_27:Covers ack95_6_17_ 1 3 21 13:=
  byIndex 8 uack95_6_17_7 uack95_6_17_26
private theorem uack95_6_17_28:Covers ack95_6_17_ 22 3 31 5:=
  checked 35 3689413669058880 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_29:Covers ack95_6_17_ 22 6 31 8:=
  checked 103 4889053506866003 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_30:Covers ack95_6_17_ 22 3 31 8:=
  byIndex 5 uack95_6_17_28 uack95_6_17_29
private theorem uack95_6_17_31:Covers ack95_6_17_ 32 3 41 8:=
  checked 85 7945815613458403 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_32:Covers ack95_6_17_ 22 3 41 8:=
  byTotal 31 uack95_6_17_30 uack95_6_17_31
private theorem uack95_6_17_33:Covers ack95_6_17_ 22 9 26 10:=
  checked 140 5950255942575974 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_34:Covers ack95_6_17_ 22 11 26 11:=
  checked 157 5607270882375907 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_35:Covers ack95_6_17_ 22 9 26 11:=
  byIndex 10 uack95_6_17_33 uack95_6_17_34
private theorem uack95_6_17_36:Covers ack95_6_17_ 27 9 31 10:=
  checked 149 6606142432774721 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_37:Covers ack95_6_17_ 27 11 31 11:=
  checked 163 6395427370724579 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_38:Covers ack95_6_17_ 27 9 31 11:=
  byIndex 10 uack95_6_17_36 uack95_6_17_37
private theorem uack95_6_17_39:Covers ack95_6_17_ 22 9 31 11:=
  byTotal 26 uack95_6_17_35 uack95_6_17_38
private theorem uack95_6_17_40:Covers ack95_6_17_ 22 12 31 13:=
  checked 163 10613744699965337 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_41:Covers ack95_6_17_ 22 9 31 13:=
  byIndex 11 uack95_6_17_39 uack95_6_17_40
private theorem uack95_6_17_42:Covers ack95_6_17_ 32 9 36 10:=
  checked 157 7227901305800795 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_43:Covers ack95_6_17_ 32 11 36 11:=
  checked 169 7121316283616965 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_44:Covers ack95_6_17_ 32 9 36 11:=
  byIndex 10 uack95_6_17_42 uack95_6_17_43
private theorem uack95_6_17_45:Covers ack95_6_17_ 37 9 41 10:=
  checked 163 7886185455910375 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_46:Covers ack95_6_17_ 37 11 41 11:=
  checked 175 7791453995228724 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_47:Covers ack95_6_17_ 37 9 41 11:=
  byIndex 10 uack95_6_17_45 uack95_6_17_46
private theorem uack95_6_17_48:Covers ack95_6_17_ 32 9 41 11:=
  byTotal 36 uack95_6_17_44 uack95_6_17_47
private theorem uack95_6_17_49:Covers ack95_6_17_ 32 12 41 13:=
  checked 175 12883428583155931 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_50:Covers ack95_6_17_ 32 9 41 13:=
  byIndex 11 uack95_6_17_48 uack95_6_17_49
private theorem uack95_6_17_51:Covers ack95_6_17_ 22 9 41 13:=
  byTotal 31 uack95_6_17_41 uack95_6_17_50
private theorem uack95_6_17_52:Covers ack95_6_17_ 22 3 41 13:=
  byIndex 8 uack95_6_17_32 uack95_6_17_51
private theorem uack95_6_17_53:Covers ack95_6_17_ 1 3 41 13:=
  byTotal 21 uack95_6_17_27 uack95_6_17_52
private theorem uack95_6_17_54:Covers ack95_6_17_ 1 14 41 23:=
  checked 147 49706817174697431 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_55:Covers ack95_6_17_ 1 3 41 23:=
  byIndex 13 uack95_6_17_53 uack95_6_17_54
private theorem uack95_6_17_56:Covers ack95_6_17_ 42 3 61 8:=
  checked 117 8381268768740489 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_57:Covers ack95_6_17_ 42 9 46 10:=
  checked 169 8491900380824413 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_58:Covers ack95_6_17_ 42 11 46 11:=
  checked 180 8463008591947419 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_59:Covers ack95_6_17_ 42 9 46 11:=
  byIndex 10 uack95_6_17_57 uack95_6_17_58
private theorem uack95_6_17_60:Covers ack95_6_17_ 47 9 51 10:=
  checked 175 9050547511086626 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_61:Covers ack95_6_17_ 47 11 51 11:=
  checked 184 9148206844104220 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_62:Covers ack95_6_17_ 47 9 51 11:=
  byIndex 10 uack95_6_17_60 uack95_6_17_61
private theorem uack95_6_17_63:Covers ack95_6_17_ 42 9 51 11:=
  byTotal 46 uack95_6_17_59 uack95_6_17_62
private theorem uack95_6_17_64:Covers ack95_6_17_ 42 12 51 13:=
  checked 184 15093019008447564 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_65:Covers ack95_6_17_ 42 9 51 13:=
  byIndex 11 uack95_6_17_63 uack95_6_17_64
private theorem uack95_6_17_66:Covers ack95_6_17_ 52 9 56 10:=
  checked 180 9625482429965614 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_67:Covers ack95_6_17_ 52 11 56 11:=
  checked 188 9800608992868442 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_68:Covers ack95_6_17_ 52 9 56 11:=
  byIndex 10 uack95_6_17_66 uack95_6_17_67
private theorem uack95_6_17_69:Covers ack95_6_17_ 57 9 61 10:=
  checked 184 10226027006647408 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_70:Covers ack95_6_17_ 57 11 61 11:=
  checked 192 10422297330518978 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_71:Covers ack95_6_17_ 57 9 61 11:=
  byIndex 10 uack95_6_17_69 uack95_6_17_70
private theorem uack95_6_17_72:Covers ack95_6_17_ 52 9 61 11:=
  byTotal 56 uack95_6_17_68 uack95_6_17_71
private theorem uack95_6_17_73:Covers ack95_6_17_ 52 12 61 13:=
  checked 192 17168891774010570 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_74:Covers ack95_6_17_ 52 9 61 13:=
  byIndex 11 uack95_6_17_72 uack95_6_17_73
private theorem uack95_6_17_75:Covers ack95_6_17_ 42 9 61 13:=
  byTotal 51 uack95_6_17_65 uack95_6_17_74
private theorem uack95_6_17_76:Covers ack95_6_17_ 42 3 61 13:=
  byIndex 8 uack95_6_17_56 uack95_6_17_75
private theorem uack95_6_17_77:Covers ack95_6_17_ 62 3 81 8:=
  checked 157 8092581658928745 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_78:Covers ack95_6_17_ 62 9 66 10:=
  checked 188 10797621613955051 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_79:Covers ack95_6_17_ 62 11 66 11:=
  checked 195 11077772238866214 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_80:Covers ack95_6_17_ 62 9 66 11:=
  byIndex 10 uack95_6_17_78 uack95_6_17_79
private theorem uack95_6_17_81:Covers ack95_6_17_ 67 9 71 10:=
  checked 192 11342104345182141 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_82:Covers ack95_6_17_ 67 11 71 11:=
  checked 198 11710826022685946 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_83:Covers ack95_6_17_ 67 9 71 11:=
  byIndex 10 uack95_6_17_81 uack95_6_17_82
private theorem uack95_6_17_84:Covers ack95_6_17_ 62 9 71 11:=
  byTotal 66 uack95_6_17_80 uack95_6_17_83
private theorem uack95_6_17_85:Covers ack95_6_17_ 62 12 71 13:=
  checked 198 19270418329167547 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_86:Covers ack95_6_17_ 62 9 71 13:=
  byIndex 11 uack95_6_17_84 uack95_6_17_85
private theorem uack95_6_17_87:Covers ack95_6_17_ 72 9 76 10:=
  checked 195 11928564276692161 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_88:Covers ack95_6_17_ 72 11 76 11:=
  checked 201 12322477824002154 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_89:Covers ack95_6_17_ 72 9 76 11:=
  byIndex 10 uack95_6_17_87 uack95_6_17_88
private theorem uack95_6_17_90:Covers ack95_6_17_ 77 9 81 10:=
  checked 198 12494858565229706 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_91:Covers ack95_6_17_ 77 11 81 11:=
  checked 203 12984363723409388 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_92:Covers ack95_6_17_ 77 9 81 11:=
  byIndex 10 uack95_6_17_90 uack95_6_17_91
private theorem uack95_6_17_93:Covers ack95_6_17_ 72 9 81 11:=
  byTotal 76 uack95_6_17_89 uack95_6_17_92
private theorem uack95_6_17_94:Covers ack95_6_17_ 72 12 81 13:=
  checked 203 21348394760055428 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_95:Covers ack95_6_17_ 72 9 81 13:=
  byIndex 11 uack95_6_17_93 uack95_6_17_94
private theorem uack95_6_17_96:Covers ack95_6_17_ 62 9 81 13:=
  byTotal 71 uack95_6_17_86 uack95_6_17_95
private theorem uack95_6_17_97:Covers ack95_6_17_ 62 3 81 13:=
  byIndex 8 uack95_6_17_77 uack95_6_17_96
private theorem uack95_6_17_98:Covers ack95_6_17_ 42 3 81 13:=
  byTotal 61 uack95_6_17_76 uack95_6_17_97
private theorem uack95_6_17_99:Covers ack95_6_17_ 42 14 61 23:=
  checked 192 54117014624440756 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_100:Covers ack95_6_17_ 62 14 81 23:=
  checked 203 66932999788871318 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_101:Covers ack95_6_17_ 42 14 81 23:=
  byTotal 61 uack95_6_17_99 uack95_6_17_100
private theorem uack95_6_17_102:Covers ack95_6_17_ 42 3 81 23:=
  byIndex 13 uack95_6_17_98 uack95_6_17_101
private theorem uack95_6_17_103:Covers ack95_6_17_ 1 3 81 23:=
  byTotal 41 uack95_6_17_55 uack95_6_17_102
private theorem uack95_6_17_104:Covers ack95_6_17_ 1 24 41 33:=
  checked 197 86768788328776473 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_105:Covers ack95_6_17_ 1 34 41 43:=
  checked 218 126556150790273051 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_106:Covers ack95_6_17_ 1 24 41 43:=
  byIndex 33 uack95_6_17_104 uack95_6_17_105
private theorem uack95_6_17_107:Covers ack95_6_17_ 42 24 61 33:=
  checked 216 113057468579609501 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_108:Covers ack95_6_17_ 62 24 81 28:=
  checked 221 97911111181952880 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_109:Covers ack95_6_17_ 62 29 71 33:=
  checked 227 123366431034764125 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_110:Covers ack95_6_17_ 72 29 81 33:=
  checked 229 138460765665579083 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_111:Covers ack95_6_17_ 62 29 81 33:=
  byTotal 71 uack95_6_17_109 uack95_6_17_110
private theorem uack95_6_17_112:Covers ack95_6_17_ 62 24 81 33:=
  byIndex 28 uack95_6_17_108 uack95_6_17_111
private theorem uack95_6_17_113:Covers ack95_6_17_ 42 24 81 33:=
  byTotal 61 uack95_6_17_107 uack95_6_17_112
private theorem uack95_6_17_114:Covers ack95_6_17_ 42 34 61 38:=
  checked 228 132266742525763310 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_115:Covers ack95_6_17_ 42 39 61 43:=
  checked 232 163561181294270851 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_116:Covers ack95_6_17_ 42 34 61 43:=
  byIndex 38 uack95_6_17_114 uack95_6_17_115
private theorem uack95_6_17_117:Covers ack95_6_17_ 62 34 71 38:=
  checked 232 149521512007712037 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_118:Covers ack95_6_17_ 72 34 81 36:=
  checked 233 162385822746834251 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_119:Covers ack95_6_17_ 72 37 81 38:=
  checked 235 166911740790429017 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_120:Covers ack95_6_17_ 72 34 81 38:=
  byIndex 36 uack95_6_17_118 uack95_6_17_119
private theorem uack95_6_17_121:Covers ack95_6_17_ 62 34 81 38:=
  byTotal 71 uack95_6_17_117 uack95_6_17_120
private theorem uack95_6_17_122:Covers ack95_6_17_ 62 39 71 43:=
  checked 235 185628540729866074 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_123:Covers ack95_6_17_ 72 39 76 41:=
  checked 237 183106659365069014 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_124:Covers ack95_6_17_ 77 39 79 40:=
  checked 237 186689790053284188 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_125:Covers ack95_6_17_ 80 39 80 39:=
  checked 237 185664416205977880 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_126:Covers ack95_6_17_ 81 39 81 39:=
  checked 238 186960008724002453 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_127:Covers ack95_6_17_ 80 39 81 39:=
  byTotal 80 uack95_6_17_125 uack95_6_17_126
private theorem uack95_6_17_128:Covers ack95_6_17_ 80 40 81 40:=
  checked 238 190236467257360999 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_129:Covers ack95_6_17_ 80 39 81 40:=
  byIndex 39 uack95_6_17_127 uack95_6_17_128
private theorem uack95_6_17_130:Covers ack95_6_17_ 77 39 81 40:=
  byTotal 79 uack95_6_17_124 uack95_6_17_129
private theorem uack95_6_17_131:Covers ack95_6_17_ 77 41 81 41:=
  checked 238 193512925790719546 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_132:Covers ack95_6_17_ 77 39 81 41:=
  byIndex 40 uack95_6_17_130 uack95_6_17_131
private theorem uack95_6_17_133:Covers ack95_6_17_ 72 39 81 41:=
  byTotal 76 uack95_6_17_123 uack95_6_17_132
private theorem uack95_6_17_134:Covers ack95_6_17_ 72 42 76 43:=
  checked 238 195017010735257037 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_135:Covers ack95_6_17_ 77 42 79 43:=
  checked 239 201283175759490946 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_136:Covers ack95_6_17_ 80 42 81 42:=
  checked 239 195853759148016202 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_137:Covers ack95_6_17_ 80 43 81 43:=
  checked 240 205102905891166231 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_17_138:Covers ack95_6_17_ 80 42 81 43:=
  byIndex 42 uack95_6_17_136 uack95_6_17_137
private theorem uack95_6_17_139:Covers ack95_6_17_ 77 42 81 43:=
  byTotal 79 uack95_6_17_135 uack95_6_17_138
private theorem uack95_6_17_140:Covers ack95_6_17_ 72 42 81 43:=
  byTotal 76 uack95_6_17_134 uack95_6_17_139
private theorem uack95_6_17_141:Covers ack95_6_17_ 72 39 81 43:=
  byIndex 41 uack95_6_17_133 uack95_6_17_140
private theorem uack95_6_17_142:Covers ack95_6_17_ 62 39 81 43:=
  byTotal 71 uack95_6_17_122 uack95_6_17_141
private theorem uack95_6_17_143:Covers ack95_6_17_ 62 34 81 43:=
  byIndex 38 uack95_6_17_121 uack95_6_17_142
private theorem uack95_6_17_144:Covers ack95_6_17_ 42 34 81 43:=
  byTotal 61 uack95_6_17_116 uack95_6_17_143
private theorem uack95_6_17_145:Covers ack95_6_17_ 42 24 81 43:=
  byIndex 33 uack95_6_17_113 uack95_6_17_144
private theorem uack95_6_17_146:Covers ack95_6_17_ 1 24 81 43:=
  byTotal 41 uack95_6_17_106 uack95_6_17_145
private theorem uack95_6_17_147:Covers ack95_6_17_ 1 3 81 43:=
  byIndex 23 uack95_6_17_103 uack95_6_17_146
private theorem lack95_6_17_1:LowCovers ack95_6_17_ 1 2 81 22:=
  checkedLow 3657477051509248 rfl (by unfold Allows; decide)
private theorem lack95_6_17_2:LowCovers ack95_6_17_ 1 23 81 43:=
  checkedLow 12614571764258551 rfl (by unfold Allows; decide)
private theorem lack95_6_17_3:LowCovers ack95_6_17_ 1 2 81 43:=
  lowIndex 22 lack95_6_17_1 lack95_6_17_2
theorem ack95_6_17__cert:Certified ack95_6_17_ ∧ LowCertified ack95_6_17_:=
  ⟨uack95_6_17_147,lack95_6_17_3⟩

def ack95_6_24_:Plan:=pref 24 6 56 46 14 165020296654718723
private theorem uack95_6_24_1:Covers ack95_6_24_ 1 3 14 5:=
  checked 14 4820812823586589 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_2:Covers ack95_6_24_ 1 6 14 8:=
  checked 47 5146054918228959 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_3:Covers ack95_6_24_ 1 3 14 8:=
  byIndex 5 uack95_6_24_1 uack95_6_24_2
private theorem uack95_6_24_4:Covers ack95_6_24_ 15 3 28 5:=
  checked 40 2870867449860929 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_5:Covers ack95_6_24_ 15 6 28 8:=
  checked 116 3869685110129704 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_6:Covers ack95_6_24_ 15 3 28 8:=
  byIndex 5 uack95_6_24_4 uack95_6_24_5
private theorem uack95_6_24_7:Covers ack95_6_24_ 1 3 28 8:=
  byTotal 14 uack95_6_24_3 uack95_6_24_6
private theorem uack95_6_24_8:Covers ack95_6_24_ 1 9 7 10:=
  checked 120 2925676398851371 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_9:Covers ack95_6_24_ 1 11 7 11:=
  checked 146 2533501056882570 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_10:Covers ack95_6_24_ 1 9 7 11:=
  byIndex 10 uack95_6_24_8 uack95_6_24_9
private theorem uack95_6_24_11:Covers ack95_6_24_ 1 12 7 13:=
  checked 156 4654452620710058 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_12:Covers ack95_6_24_ 1 9 7 13:=
  byIndex 11 uack95_6_24_10 uack95_6_24_11
private theorem uack95_6_24_13:Covers ack95_6_24_ 8 9 14 10:=
  checked 139 3241199731932144 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_14:Covers ack95_6_24_ 8 11 14 11:=
  checked 160 2957060887904451 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_15:Covers ack95_6_24_ 8 9 14 11:=
  byIndex 10 uack95_6_24_13 uack95_6_24_14
private theorem uack95_6_24_16:Covers ack95_6_24_ 8 12 14 13:=
  checked 168 4989226655061814 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_17:Covers ack95_6_24_ 8 9 14 13:=
  byIndex 11 uack95_6_24_15 uack95_6_24_16
private theorem uack95_6_24_18:Covers ack95_6_24_ 1 9 14 13:=
  byTotal 7 uack95_6_24_12 uack95_6_24_17
private theorem uack95_6_24_19:Covers ack95_6_24_ 15 9 21 10:=
  checked 154 4305569358786326 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_20:Covers ack95_6_24_ 15 11 21 11:=
  checked 171 4091232256314256 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_21:Covers ack95_6_24_ 15 9 21 11:=
  byIndex 10 uack95_6_24_19 uack95_6_24_20
private theorem uack95_6_24_22:Covers ack95_6_24_ 15 12 21 13:=
  checked 177 6552843541158640 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_23:Covers ack95_6_24_ 15 9 21 13:=
  byIndex 11 uack95_6_24_21 uack95_6_24_22
private theorem uack95_6_24_24:Covers ack95_6_24_ 22 9 28 10:=
  checked 166 5263752337729948 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_25:Covers ack95_6_24_ 22 11 28 11:=
  checked 180 5136401290714857 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_26:Covers ack95_6_24_ 22 9 28 11:=
  byIndex 10 uack95_6_24_24 uack95_6_24_25
private theorem uack95_6_24_27:Covers ack95_6_24_ 22 12 28 13:=
  checked 185 8254171336672746 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_28:Covers ack95_6_24_ 22 9 28 13:=
  byIndex 11 uack95_6_24_26 uack95_6_24_27
private theorem uack95_6_24_29:Covers ack95_6_24_ 15 9 28 13:=
  byTotal 21 uack95_6_24_23 uack95_6_24_28
private theorem uack95_6_24_30:Covers ack95_6_24_ 1 9 28 13:=
  byTotal 14 uack95_6_24_18 uack95_6_24_29
private theorem uack95_6_24_31:Covers ack95_6_24_ 1 3 28 13:=
  byIndex 8 uack95_6_24_7 uack95_6_24_30
private theorem uack95_6_24_32:Covers ack95_6_24_ 29 3 56 8:=
  checked 113 7972731160337893 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_33:Covers ack95_6_24_ 29 9 35 10:=
  checked 176 6154091726669454 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_34:Covers ack95_6_24_ 29 11 35 11:=
  checked 187 6143051985620079 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_35:Covers ack95_6_24_ 29 9 35 11:=
  byIndex 10 uack95_6_24_33 uack95_6_24_34
private theorem uack95_6_24_36:Covers ack95_6_24_ 29 12 35 13:=
  checked 192 9855322732844423 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_37:Covers ack95_6_24_ 29 9 35 13:=
  byIndex 11 uack95_6_24_35 uack95_6_24_36
private theorem uack95_6_24_38:Covers ack95_6_24_ 36 9 42 10:=
  checked 184 7020544990469829 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_39:Covers ack95_6_24_ 36 11 42 11:=
  checked 193 7109323056975333 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_40:Covers ack95_6_24_ 36 9 42 11:=
  byIndex 10 uack95_6_24_38 uack95_6_24_39
private theorem uack95_6_24_41:Covers ack95_6_24_ 36 12 42 13:=
  checked 197 11459334106523391 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_42:Covers ack95_6_24_ 36 9 42 13:=
  byIndex 11 uack95_6_24_40 uack95_6_24_41
private theorem uack95_6_24_43:Covers ack95_6_24_ 29 9 42 13:=
  byTotal 35 uack95_6_24_37 uack95_6_24_42
private theorem uack95_6_24_44:Covers ack95_6_24_ 43 9 49 10:=
  checked 191 7851033095900475 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_45:Covers ack95_6_24_ 43 11 49 11:=
  checked 199 8010159391656882 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_46:Covers ack95_6_24_ 43 9 49 11:=
  byIndex 10 uack95_6_24_44 uack95_6_24_45
private theorem uack95_6_24_47:Covers ack95_6_24_ 43 12 49 13:=
  checked 202 12974216278801040 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_48:Covers ack95_6_24_ 43 9 49 13:=
  byIndex 11 uack95_6_24_46 uack95_6_24_47
private theorem uack95_6_24_49:Covers ack95_6_24_ 50 9 56 10:=
  checked 197 8663783935721479 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_50:Covers ack95_6_24_ 50 11 56 11:=
  checked 203 8949017918688989 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_51:Covers ack95_6_24_ 50 9 56 11:=
  byIndex 10 uack95_6_24_49 uack95_6_24_50
private theorem uack95_6_24_52:Covers ack95_6_24_ 50 12 56 13:=
  checked 206 14485155694706706 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_53:Covers ack95_6_24_ 50 9 56 13:=
  byIndex 11 uack95_6_24_51 uack95_6_24_52
private theorem uack95_6_24_54:Covers ack95_6_24_ 43 9 56 13:=
  byTotal 49 uack95_6_24_48 uack95_6_24_53
private theorem uack95_6_24_55:Covers ack95_6_24_ 29 9 56 13:=
  byTotal 42 uack95_6_24_43 uack95_6_24_54
private theorem uack95_6_24_56:Covers ack95_6_24_ 29 3 56 13:=
  byIndex 8 uack95_6_24_32 uack95_6_24_55
private theorem uack95_6_24_57:Covers ack95_6_24_ 1 3 56 13:=
  byTotal 28 uack95_6_24_31 uack95_6_24_56
private theorem uack95_6_24_58:Covers ack95_6_24_ 1 14 28 24:=
  checked 172 35613973859949101 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_59:Covers ack95_6_24_ 29 14 56 19:=
  checked 200 33491498099070108 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_60:Covers ack95_6_24_ 29 20 56 24:=
  checked 216 53196674571357450 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_61:Covers ack95_6_24_ 29 14 56 24:=
  byIndex 19 uack95_6_24_59 uack95_6_24_60
private theorem uack95_6_24_62:Covers ack95_6_24_ 1 14 56 24:=
  byTotal 28 uack95_6_24_58 uack95_6_24_61
private theorem uack95_6_24_63:Covers ack95_6_24_ 1 3 56 24:=
  byIndex 13 uack95_6_24_57 uack95_6_24_62
private theorem uack95_6_24_64:Covers ack95_6_24_ 1 25 28 35:=
  checked 214 66673526931250388 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_65:Covers ack95_6_24_ 29 25 56 30:=
  checked 224 80580440930356954 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_66:Covers ack95_6_24_ 29 31 56 35:=
  checked 232 97982336550714229 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_67:Covers ack95_6_24_ 29 25 56 35:=
  byIndex 30 uack95_6_24_65 uack95_6_24_66
private theorem uack95_6_24_68:Covers ack95_6_24_ 1 25 56 35:=
  byTotal 28 uack95_6_24_64 uack95_6_24_67
private theorem uack95_6_24_69:Covers ack95_6_24_ 1 36 28 46:=
  checked 231 126612880901975257 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_70:Covers ack95_6_24_ 29 36 42 41:=
  checked 236 103333908674029506 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_71:Covers ack95_6_24_ 43 36 56 38:=
  checked 238 113398803523833810 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_72:Covers ack95_6_24_ 43 39 56 41:=
  checked 240 132088148970946299 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_73:Covers ack95_6_24_ 43 36 56 41:=
  byIndex 38 uack95_6_24_71 uack95_6_24_72
private theorem uack95_6_24_74:Covers ack95_6_24_ 29 36 56 41:=
  byTotal 42 uack95_6_24_70 uack95_6_24_73
private theorem uack95_6_24_75:Covers ack95_6_24_ 29 42 42 46:=
  checked 240 133222091041572009 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_76:Covers ack95_6_24_ 43 42 49 46:=
  checked 242 142946325535397405 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_77:Covers ack95_6_24_ 50 42 56 43:=
  checked 242 149700405100254452 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_78:Covers ack95_6_24_ 50 44 56 44:=
  checked 243 151360038013870234 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_79:Covers ack95_6_24_ 50 42 56 44:=
  byIndex 43 uack95_6_24_77 uack95_6_24_78
private theorem uack95_6_24_80:Covers ack95_6_24_ 50 45 56 46:=
  checked 244 160441729004138857 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_24_81:Covers ack95_6_24_ 50 42 56 46:=
  byIndex 44 uack95_6_24_79 uack95_6_24_80
private theorem uack95_6_24_82:Covers ack95_6_24_ 43 42 56 46:=
  byTotal 49 uack95_6_24_76 uack95_6_24_81
private theorem uack95_6_24_83:Covers ack95_6_24_ 29 42 56 46:=
  byTotal 42 uack95_6_24_75 uack95_6_24_82
private theorem uack95_6_24_84:Covers ack95_6_24_ 29 36 56 46:=
  byIndex 41 uack95_6_24_74 uack95_6_24_83
private theorem uack95_6_24_85:Covers ack95_6_24_ 1 36 56 46:=
  byTotal 28 uack95_6_24_69 uack95_6_24_84
private theorem uack95_6_24_86:Covers ack95_6_24_ 1 25 56 46:=
  byIndex 35 uack95_6_24_68 uack95_6_24_85
private theorem uack95_6_24_87:Covers ack95_6_24_ 1 3 56 46:=
  byIndex 24 uack95_6_24_63 uack95_6_24_86
private theorem lack95_6_24_1:LowCovers ack95_6_24_ 1 2 56 24:=
  checkedLow 2776752137800680 rfl (by unfold Allows; decide)
private theorem lack95_6_24_2:LowCovers ack95_6_24_ 1 25 56 46:=
  checkedLow 8096663831757045 rfl (by unfold Allows; decide)
private theorem lack95_6_24_3:LowCovers ack95_6_24_ 1 2 56 46:=
  lowIndex 24 lack95_6_24_1 lack95_6_24_2
theorem ack95_6_24__cert:Certified ack95_6_24_ ∧ LowCertified ack95_6_24_:=
  ⟨uack95_6_24_87,lack95_6_24_3⟩


end
end Koala6979.Proof08
