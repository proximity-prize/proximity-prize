import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_6_16_:Plan:=pref 16 6 81 43 13 209733281339693499
private theorem uack95_6_16_1:Covers ack95_6_16_ 1 3 11 5:=
  checked 14 3761238634635949 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_2:Covers ack95_6_16_ 1 6 11 8:=
  checked 14 16490391744644814 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_3:Covers ack95_6_16_ 1 3 11 8:=
  byIndex 5 uack95_6_16_1 uack95_6_16_2
private theorem uack95_6_16_4:Covers ack95_6_16_ 12 3 21 5:=
  checked 14 7293152597804749 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_5:Covers ack95_6_16_ 12 6 21 8:=
  checked 57 6268424322552890 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_6:Covers ack95_6_16_ 12 3 21 8:=
  byIndex 5 uack95_6_16_4 uack95_6_16_5
private theorem uack95_6_16_7:Covers ack95_6_16_ 1 3 21 8:=
  byTotal 11 uack95_6_16_3 uack95_6_16_6
private theorem uack95_6_16_8:Covers ack95_6_16_ 1 9 6 10:=
  checked 75 4810756996959786 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_9:Covers ack95_6_16_ 1 11 6 11:=
  checked 110 3436046550923943 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_10:Covers ack95_6_16_ 1 9 6 11:=
  byIndex 10 uack95_6_16_8 uack95_6_16_9
private theorem uack95_6_16_11:Covers ack95_6_16_ 7 9 11 10:=
  checked 98 4116944690957616 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_12:Covers ack95_6_16_ 7 11 11 11:=
  checked 125 3384993668260154 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_13:Covers ack95_6_16_ 7 9 11 11:=
  byIndex 10 uack95_6_16_11 uack95_6_16_12
private theorem uack95_6_16_14:Covers ack95_6_16_ 1 9 11 11:=
  byTotal 6 uack95_6_16_10 uack95_6_16_13
private theorem uack95_6_16_15:Covers ack95_6_16_ 1 12 11 13:=
  checked 123 6764564184094020 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_16:Covers ack95_6_16_ 1 9 11 13:=
  byIndex 11 uack95_6_16_14 uack95_6_16_15
private theorem uack95_6_16_17:Covers ack95_6_16_ 12 9 16 10:=
  checked 113 4689400678416684 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_18:Covers ack95_6_16_ 12 11 16 11:=
  checked 136 4096116587330056 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_19:Covers ack95_6_16_ 12 9 16 11:=
  byIndex 10 uack95_6_16_17 uack95_6_16_18
private theorem uack95_6_16_20:Covers ack95_6_16_ 17 9 21 10:=
  checked 125 5470227127236795 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_21:Covers ack95_6_16_ 17 11 21 11:=
  checked 145 4971756324584062 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_22:Covers ack95_6_16_ 17 9 21 11:=
  byIndex 10 uack95_6_16_20 uack95_6_16_21
private theorem uack95_6_16_23:Covers ack95_6_16_ 12 9 21 11:=
  byTotal 16 uack95_6_16_19 uack95_6_16_22
private theorem uack95_6_16_24:Covers ack95_6_16_ 12 12 21 13:=
  checked 145 8312436355717105 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_25:Covers ack95_6_16_ 12 9 21 13:=
  byIndex 11 uack95_6_16_23 uack95_6_16_24
private theorem uack95_6_16_26:Covers ack95_6_16_ 1 9 21 13:=
  byTotal 11 uack95_6_16_16 uack95_6_16_25
private theorem uack95_6_16_27:Covers ack95_6_16_ 1 3 21 13:=
  byIndex 8 uack95_6_16_7 uack95_6_16_26
private theorem uack95_6_16_28:Covers ack95_6_16_ 22 3 31 5:=
  checked 28 4736166204267769 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_29:Covers ack95_6_16_ 22 6 31 8:=
  checked 98 5160134540153146 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_30:Covers ack95_6_16_ 22 3 31 8:=
  byIndex 5 uack95_6_16_28 uack95_6_16_29
private theorem uack95_6_16_31:Covers ack95_6_16_ 32 3 41 8:=
  checked 79 8597912824871117 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_32:Covers ack95_6_16_ 22 3 41 8:=
  byTotal 31 uack95_6_16_30 uack95_6_16_31
private theorem uack95_6_16_33:Covers ack95_6_16_ 22 9 26 10:=
  checked 136 6147601535243992 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_34:Covers ack95_6_16_ 22 11 26 11:=
  checked 153 5775240719414240 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_35:Covers ack95_6_16_ 22 9 26 11:=
  byIndex 10 uack95_6_16_33 uack95_6_16_34
private theorem uack95_6_16_36:Covers ack95_6_16_ 27 9 31 10:=
  checked 145 6811855460631699 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_37:Covers ack95_6_16_ 27 11 31 11:=
  checked 160 6534352041368693 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_38:Covers ack95_6_16_ 27 9 31 11:=
  byIndex 10 uack95_6_16_36 uack95_6_16_37
private theorem uack95_6_16_39:Covers ack95_6_16_ 22 9 31 11:=
  byTotal 26 uack95_6_16_35 uack95_6_16_38
private theorem uack95_6_16_40:Covers ack95_6_16_ 22 12 31 13:=
  checked 160 10848023425073367 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_41:Covers ack95_6_16_ 22 9 31 13:=
  byIndex 11 uack95_6_16_39 uack95_6_16_40
private theorem uack95_6_16_42:Covers ack95_6_16_ 32 9 36 10:=
  checked 153 7441446627468154 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_43:Covers ack95_6_16_ 32 11 36 11:=
  checked 167 7222411403259031 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_44:Covers ack95_6_16_ 32 9 36 11:=
  byIndex 10 uack95_6_16_42 uack95_6_16_43
private theorem uack95_6_16_45:Covers ack95_6_16_ 37 9 41 10:=
  checked 160 8055021214740782 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_46:Covers ack95_6_16_ 37 11 41 11:=
  checked 172 7948456990240839 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_47:Covers ack95_6_16_ 37 9 41 11:=
  byIndex 10 uack95_6_16_45 uack95_6_16_46
private theorem uack95_6_16_48:Covers ack95_6_16_ 32 9 41 11:=
  byTotal 36 uack95_6_16_44 uack95_6_16_47
private theorem uack95_6_16_49:Covers ack95_6_16_ 32 12 41 13:=
  checked 172 13146852318282106 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_50:Covers ack95_6_16_ 32 9 41 13:=
  byIndex 11 uack95_6_16_48 uack95_6_16_49
private theorem uack95_6_16_51:Covers ack95_6_16_ 22 9 41 13:=
  byTotal 31 uack95_6_16_41 uack95_6_16_50
private theorem uack95_6_16_52:Covers ack95_6_16_ 22 3 41 13:=
  byIndex 8 uack95_6_16_32 uack95_6_16_51
private theorem uack95_6_16_53:Covers ack95_6_16_ 1 3 41 13:=
  byTotal 21 uack95_6_16_27 uack95_6_16_52
private theorem uack95_6_16_54:Covers ack95_6_16_ 1 14 41 23:=
  checked 144 50923788624935096 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_55:Covers ack95_6_16_ 1 3 41 23:=
  byIndex 13 uack95_6_16_53 uack95_6_16_54
private theorem uack95_6_16_56:Covers ack95_6_16_ 42 3 61 8:=
  checked 113 8703656691101873 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_57:Covers ack95_6_16_ 42 9 46 10:=
  checked 167 8610333773152723 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_58:Covers ack95_6_16_ 42 11 46 11:=
  checked 177 8628568253902049 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_59:Covers ack95_6_16_ 42 9 46 11:=
  byIndex 10 uack95_6_16_57 uack95_6_16_58
private theorem uack95_6_16_60:Covers ack95_6_16_ 47 9 51 10:=
  checked 172 9231024253721926 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_61:Covers ack95_6_16_ 47 11 51 11:=
  checked 182 9266594439213661 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_62:Covers ack95_6_16_ 47 9 51 11:=
  byIndex 10 uack95_6_16_60 uack95_6_16_61
private theorem uack95_6_16_63:Covers ack95_6_16_ 42 9 51 11:=
  byTotal 46 uack95_6_16_59 uack95_6_16_62
private theorem uack95_6_16_64:Covers ack95_6_16_ 42 12 51 13:=
  checked 182 15292075025870074 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_65:Covers ack95_6_16_ 42 9 51 13:=
  byIndex 11 uack95_6_16_63 uack95_6_16_64
private theorem uack95_6_16_66:Covers ack95_6_16_ 52 9 56 10:=
  checked 177 9812081748908104 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_67:Covers ack95_6_16_ 52 11 56 11:=
  checked 186 9924512097529214 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_68:Covers ack95_6_16_ 52 9 56 11:=
  byIndex 10 uack95_6_16_66 uack95_6_16_67
private theorem uack95_6_16_69:Covers ack95_6_16_ 57 9 61 10:=
  checked 182 10356827458603689 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_70:Covers ack95_6_16_ 57 11 61 11:=
  checked 189 10612830316027684 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_71:Covers ack95_6_16_ 57 9 61 11:=
  byIndex 10 uack95_6_16_69 uack95_6_16_70
private theorem uack95_6_16_72:Covers ack95_6_16_ 52 9 61 11:=
  byTotal 56 uack95_6_16_68 uack95_6_16_71
private theorem uack95_6_16_73:Covers ack95_6_16_ 52 12 61 13:=
  checked 189 17486706468183651 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_74:Covers ack95_6_16_ 52 9 61 13:=
  byIndex 11 uack95_6_16_72 uack95_6_16_73
private theorem uack95_6_16_75:Covers ack95_6_16_ 42 9 61 13:=
  byTotal 51 uack95_6_16_65 uack95_6_16_74
private theorem uack95_6_16_76:Covers ack95_6_16_ 42 3 61 13:=
  byIndex 8 uack95_6_16_56 uack95_6_16_75
private theorem uack95_6_16_77:Covers ack95_6_16_ 62 3 81 8:=
  checked 153 8325579796461639 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_78:Covers ack95_6_16_ 62 9 66 10:=
  checked 186 10932721212402832 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_79:Covers ack95_6_16_ 62 11 66 11:=
  checked 193 11212387228567374 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_80:Covers ack95_6_16_ 62 9 66 11:=
  byIndex 10 uack95_6_16_78 uack95_6_16_79
private theorem uack95_6_16_81:Covers ack95_6_16_ 67 9 71 10:=
  checked 189 11548153736797151 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_82:Covers ack95_6_16_ 67 11 71 11:=
  checked 196 11850790399257763 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_83:Covers ack95_6_16_ 67 9 71 11:=
  byIndex 10 uack95_6_16_81 uack95_6_16_82
private theorem uack95_6_16_84:Covers ack95_6_16_ 62 9 71 11:=
  byTotal 66 uack95_6_16_80 uack95_6_16_83
private theorem uack95_6_16_85:Covers ack95_6_16_ 62 12 71 13:=
  checked 196 19504560527717250 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_86:Covers ack95_6_16_ 62 9 71 13:=
  byIndex 11 uack95_6_16_84 uack95_6_16_85
private theorem uack95_6_16_87:Covers ack95_6_16_ 72 9 76 10:=
  checked 193 12072308472881561 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_88:Covers ack95_6_16_ 72 11 76 11:=
  checked 199 12467409443127121 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_89:Covers ack95_6_16_ 72 9 76 11:=
  byIndex 10 uack95_6_16_87 uack95_6_16_88
private theorem uack95_6_16_90:Covers ack95_6_16_ 77 9 81 10:=
  checked 196 12643063305574133 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_91:Covers ack95_6_16_ 77 11 81 11:=
  checked 201 13135336566598813 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_92:Covers ack95_6_16_ 77 9 81 11:=
  byIndex 10 uack95_6_16_90 uack95_6_16_91
private theorem uack95_6_16_93:Covers ack95_6_16_ 72 9 81 11:=
  byTotal 76 uack95_6_16_89 uack95_6_16_92
private theorem uack95_6_16_94:Covers ack95_6_16_ 72 12 81 13:=
  checked 201 21600484450436819 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_95:Covers ack95_6_16_ 72 9 81 13:=
  byIndex 11 uack95_6_16_93 uack95_6_16_94
private theorem uack95_6_16_96:Covers ack95_6_16_ 62 9 81 13:=
  byTotal 71 uack95_6_16_86 uack95_6_16_95
private theorem uack95_6_16_97:Covers ack95_6_16_ 62 3 81 13:=
  byIndex 8 uack95_6_16_77 uack95_6_16_96
private theorem uack95_6_16_98:Covers ack95_6_16_ 42 3 81 13:=
  byTotal 61 uack95_6_16_76 uack95_6_16_97
private theorem uack95_6_16_99:Covers ack95_6_16_ 42 14 61 23:=
  checked 189 55156837974685444 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_100:Covers ack95_6_16_ 62 14 81 23:=
  checked 201 67761014288644770 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_101:Covers ack95_6_16_ 42 14 81 23:=
  byTotal 61 uack95_6_16_99 uack95_6_16_100
private theorem uack95_6_16_102:Covers ack95_6_16_ 42 3 81 23:=
  byIndex 13 uack95_6_16_98 uack95_6_16_101
private theorem uack95_6_16_103:Covers ack95_6_16_ 1 3 81 23:=
  byTotal 41 uack95_6_16_55 uack95_6_16_102
private theorem uack95_6_16_104:Covers ack95_6_16_ 1 24 41 33:=
  checked 195 88068793207658776 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_105:Covers ack95_6_16_ 1 34 41 43:=
  checked 217 127800241278741627 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_106:Covers ack95_6_16_ 1 24 41 43:=
  byIndex 33 uack95_6_16_104 uack95_6_16_105
private theorem uack95_6_16_107:Covers ack95_6_16_ 42 24 61 33:=
  checked 214 114551690868649917 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_108:Covers ack95_6_16_ 62 24 81 28:=
  checked 220 98584845322753107 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_109:Covers ack95_6_16_ 62 29 81 33:=
  checked 226 140843597046942841 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_110:Covers ack95_6_16_ 62 24 81 33:=
  byIndex 28 uack95_6_16_108 uack95_6_16_109
private theorem uack95_6_16_111:Covers ack95_6_16_ 42 24 81 33:=
  byTotal 61 uack95_6_16_107 uack95_6_16_110
private theorem uack95_6_16_112:Covers ack95_6_16_ 42 34 61 38:=
  checked 227 133345422105995702 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_113:Covers ack95_6_16_ 42 39 61 43:=
  checked 231 164950658554043746 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_114:Covers ack95_6_16_ 42 34 61 43:=
  byIndex 38 uack95_6_16_112 uack95_6_16_113
private theorem uack95_6_16_115:Covers ack95_6_16_ 62 34 71 38:=
  checked 231 150674130922439950 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_116:Covers ack95_6_16_ 72 34 81 36:=
  checked 232 163575724138272382 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_117:Covers ack95_6_16_ 72 37 81 38:=
  checked 234 168139729780038461 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_118:Covers ack95_6_16_ 72 34 81 38:=
  byIndex 36 uack95_6_16_116 uack95_6_16_117
private theorem uack95_6_16_119:Covers ack95_6_16_ 62 34 81 38:=
  byTotal 71 uack95_6_16_115 uack95_6_16_118
private theorem uack95_6_16_120:Covers ack95_6_16_ 62 39 71 43:=
  checked 234 187115139263058824 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_121:Covers ack95_6_16_ 72 39 76 41:=
  checked 236 184519290584589935 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_122:Covers ack95_6_16_ 77 39 79 40:=
  checked 236 188106425037449288 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_123:Covers ack95_6_16_ 80 39 81 39:=
  checked 237 188361534532437990 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_124:Covers ack95_6_16_ 80 40 81 40:=
  checked 237 191666652547790319 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_125:Covers ack95_6_16_ 80 39 81 40:=
  byIndex 39 uack95_6_16_123 uack95_6_16_124
private theorem uack95_6_16_126:Covers ack95_6_16_ 77 39 81 40:=
  byTotal 79 uack95_6_16_122 uack95_6_16_125
private theorem uack95_6_16_127:Covers ack95_6_16_ 77 41 81 41:=
  checked 237 194971770563142649 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_128:Covers ack95_6_16_ 77 39 81 41:=
  byIndex 40 uack95_6_16_126 uack95_6_16_127
private theorem uack95_6_16_129:Covers ack95_6_16_ 72 39 81 41:=
  byTotal 76 uack95_6_16_121 uack95_6_16_128
private theorem uack95_6_16_130:Covers ack95_6_16_ 72 42 76 43:=
  checked 237 196538303138765697 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_131:Covers ack95_6_16_ 77 42 79 43:=
  checked 238 202830711319474450 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_132:Covers ack95_6_16_ 80 42 81 42:=
  checked 238 197333380768924572 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_133:Covers ack95_6_16_ 80 43 81 43:=
  checked 239 206664954945520224 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_16_134:Covers ack95_6_16_ 80 42 81 43:=
  byIndex 42 uack95_6_16_132 uack95_6_16_133
private theorem uack95_6_16_135:Covers ack95_6_16_ 77 42 81 43:=
  byTotal 79 uack95_6_16_131 uack95_6_16_134
private theorem uack95_6_16_136:Covers ack95_6_16_ 72 42 81 43:=
  byTotal 76 uack95_6_16_130 uack95_6_16_135
private theorem uack95_6_16_137:Covers ack95_6_16_ 72 39 81 43:=
  byIndex 41 uack95_6_16_129 uack95_6_16_136
private theorem uack95_6_16_138:Covers ack95_6_16_ 62 39 81 43:=
  byTotal 71 uack95_6_16_120 uack95_6_16_137
private theorem uack95_6_16_139:Covers ack95_6_16_ 62 34 81 43:=
  byIndex 38 uack95_6_16_119 uack95_6_16_138
private theorem uack95_6_16_140:Covers ack95_6_16_ 42 34 81 43:=
  byTotal 61 uack95_6_16_114 uack95_6_16_139
private theorem uack95_6_16_141:Covers ack95_6_16_ 42 24 81 43:=
  byIndex 33 uack95_6_16_111 uack95_6_16_140
private theorem uack95_6_16_142:Covers ack95_6_16_ 1 24 81 43:=
  byTotal 41 uack95_6_16_106 uack95_6_16_141
private theorem uack95_6_16_143:Covers ack95_6_16_ 1 3 81 43:=
  byIndex 23 uack95_6_16_103 uack95_6_16_142
private theorem lack95_6_16_1:LowCovers ack95_6_16_ 1 2 81 22:=
  checkedLow 3657477051509248 rfl (by unfold Allows; decide)
private theorem lack95_6_16_2:LowCovers ack95_6_16_ 1 23 81 43:=
  checkedLow 12614571764258551 rfl (by unfold Allows; decide)
private theorem lack95_6_16_3:LowCovers ack95_6_16_ 1 2 81 43:=
  lowIndex 22 lack95_6_16_1 lack95_6_16_2
theorem ack95_6_16__cert:Certified ack95_6_16_ ∧ LowCertified ack95_6_16_:=
  ⟨uack95_6_16_143,lack95_6_16_3⟩

def ack95_6_22_:Plan:=pref 22 6 81 43 13 200380408393313393
private theorem uack95_6_22_1:Covers ack95_6_22_ 1 3 11 5:=
  checked 14 3761238634635949 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_2:Covers ack95_6_22_ 1 6 11 8:=
  checked 31 6419777706106302 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_3:Covers ack95_6_22_ 1 3 11 8:=
  byIndex 5 uack95_6_22_1 uack95_6_22_2
private theorem uack95_6_22_4:Covers ack95_6_22_ 12 3 21 5:=
  checked 14 7293152597804749 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_5:Covers ack95_6_22_ 12 6 21 8:=
  checked 93 3688180525020800 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_6:Covers ack95_6_22_ 12 3 21 8:=
  byIndex 5 uack95_6_22_4 uack95_6_22_5
private theorem uack95_6_22_7:Covers ack95_6_22_ 1 3 21 8:=
  byTotal 11 uack95_6_22_3 uack95_6_22_6
private theorem uack95_6_22_8:Covers ack95_6_22_ 1 9 6 10:=
  checked 109 3174869158086025 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_9:Covers ack95_6_22_ 1 11 6 11:=
  checked 137 2663595900089239 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_10:Covers ack95_6_22_ 1 9 6 11:=
  byIndex 10 uack95_6_22_8 uack95_6_22_9
private theorem uack95_6_22_11:Covers ack95_6_22_ 7 9 11 10:=
  checked 127 3070294386556215 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_12:Covers ack95_6_22_ 7 11 11 11:=
  checked 150 2730943956390554 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_13:Covers ack95_6_22_ 7 9 11 11:=
  byIndex 10 uack95_6_22_11 uack95_6_22_12
private theorem uack95_6_22_14:Covers ack95_6_22_ 1 9 11 11:=
  byTotal 6 uack95_6_22_10 uack95_6_22_13
private theorem uack95_6_22_15:Covers ack95_6_22_ 1 12 11 13:=
  checked 148 5436042539284464 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_16:Covers ack95_6_22_ 1 9 11 13:=
  byIndex 11 uack95_6_22_14 uack95_6_22_15
private theorem uack95_6_22_17:Covers ack95_6_22_ 12 9 16 10:=
  checked 139 3706015976694049 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_18:Covers ack95_6_22_ 12 11 16 11:=
  checked 159 3409400855935466 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_19:Covers ack95_6_22_ 12 9 16 11:=
  byIndex 10 uack95_6_22_17 uack95_6_22_18
private theorem uack95_6_22_20:Covers ack95_6_22_ 17 9 21 10:=
  checked 150 4446242794753534 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_21:Covers ack95_6_22_ 17 11 21 11:=
  checked 166 4243723608345712 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_22:Covers ack95_6_22_ 17 9 21 11:=
  byIndex 10 uack95_6_22_20 uack95_6_22_21
private theorem uack95_6_22_23:Covers ack95_6_22_ 12 9 21 11:=
  byTotal 16 uack95_6_22_19 uack95_6_22_22
private theorem uack95_6_22_24:Covers ack95_6_22_ 12 12 21 13:=
  checked 166 7074005540125675 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_25:Covers ack95_6_22_ 12 9 21 13:=
  byIndex 11 uack95_6_22_23 uack95_6_22_24
private theorem uack95_6_22_26:Covers ack95_6_22_ 1 9 21 13:=
  byTotal 11 uack95_6_22_16 uack95_6_22_25
private theorem uack95_6_22_27:Covers ack95_6_22_ 1 3 21 13:=
  byIndex 8 uack95_6_22_7 uack95_6_22_26
private theorem uack95_6_22_28:Covers ack95_6_22_ 22 3 41 8:=
  checked 70 9778407787411452 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_29:Covers ack95_6_22_ 22 9 26 10:=
  checked 159 5144328633766257 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_30:Covers ack95_6_22_ 22 11 26 11:=
  checked 173 5003308234421276 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_31:Covers ack95_6_22_ 22 9 26 11:=
  byIndex 10 uack95_6_22_29 uack95_6_22_30
private theorem uack95_6_22_32:Covers ack95_6_22_ 27 9 31 10:=
  checked 166 5835487372621246 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_33:Covers ack95_6_22_ 27 11 31 11:=
  checked 179 5732398972510457 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_34:Covers ack95_6_22_ 27 9 31 11:=
  byIndex 10 uack95_6_22_32 uack95_6_22_33
private theorem uack95_6_22_35:Covers ack95_6_22_ 22 9 31 11:=
  byTotal 26 uack95_6_22_31 uack95_6_22_34
private theorem uack95_6_22_36:Covers ack95_6_22_ 22 12 31 13:=
  checked 179 9494743227931775 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_37:Covers ack95_6_22_ 22 9 31 13:=
  byIndex 11 uack95_6_22_35 uack95_6_22_36
private theorem uack95_6_22_38:Covers ack95_6_22_ 32 9 36 10:=
  checked 173 6464051106445024 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_39:Covers ack95_6_22_ 32 11 36 11:=
  checked 184 6447326193411112 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_40:Covers ack95_6_22_ 32 9 36 11:=
  byIndex 10 uack95_6_22_38 uack95_6_22_39
private theorem uack95_6_22_41:Covers ack95_6_22_ 37 9 41 10:=
  checked 179 7081033883376357 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_42:Covers ack95_6_22_ 37 11 41 11:=
  checked 189 7119880357338795 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_43:Covers ack95_6_22_ 37 9 41 11:=
  byIndex 10 uack95_6_22_41 uack95_6_22_42
private theorem uack95_6_22_44:Covers ack95_6_22_ 32 9 41 11:=
  byTotal 36 uack95_6_22_40 uack95_6_22_43
private theorem uack95_6_22_45:Covers ack95_6_22_ 32 12 41 13:=
  checked 189 11754096108132904 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_46:Covers ack95_6_22_ 32 9 41 13:=
  byIndex 11 uack95_6_22_44 uack95_6_22_45
private theorem uack95_6_22_47:Covers ack95_6_22_ 22 9 41 13:=
  byTotal 31 uack95_6_22_37 uack95_6_22_46
private theorem uack95_6_22_48:Covers ack95_6_22_ 22 3 41 13:=
  byIndex 8 uack95_6_22_28 uack95_6_22_47
private theorem uack95_6_22_49:Covers ack95_6_22_ 1 3 41 13:=
  byTotal 21 uack95_6_22_27 uack95_6_22_48
private theorem uack95_6_22_50:Covers ack95_6_22_ 1 14 41 23:=
  checked 165 43365504150466649 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_51:Covers ack95_6_22_ 1 3 41 23:=
  byIndex 13 uack95_6_22_49 uack95_6_22_50
private theorem uack95_6_22_52:Covers ack95_6_22_ 42 3 61 8:=
  checked 139 6945625405106162 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_53:Covers ack95_6_22_ 42 9 46 10:=
  checked 184 7698956012532066 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_54:Covers ack95_6_22_ 42 11 46 11:=
  checked 193 7798138426385024 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_55:Covers ack95_6_22_ 42 9 46 11:=
  byIndex 10 uack95_6_22_53 uack95_6_22_54
private theorem uack95_6_22_56:Covers ack95_6_22_ 47 9 51 10:=
  checked 189 8279950959201154 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_57:Covers ack95_6_22_ 47 11 51 11:=
  checked 197 8445408053870723 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_58:Covers ack95_6_22_ 47 9 51 11:=
  byIndex 10 uack95_6_22_56 uack95_6_22_57
private theorem uack95_6_22_59:Covers ack95_6_22_ 42 9 51 11:=
  byTotal 46 uack95_6_22_55 uack95_6_22_58
private theorem uack95_6_22_60:Covers ack95_6_22_ 42 12 51 13:=
  checked 197 13914454323149570 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_61:Covers ack95_6_22_ 42 9 51 13:=
  byIndex 11 uack95_6_22_59 uack95_6_22_60
private theorem uack95_6_22_62:Covers ack95_6_22_ 52 9 56 10:=
  checked 193 8877801114896775 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_63:Covers ack95_6_22_ 52 11 56 11:=
  checked 200 9114120403727950 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_64:Covers ack95_6_22_ 52 9 56 11:=
  byIndex 10 uack95_6_22_62 uack95_6_22_63
private theorem uack95_6_22_65:Covers ack95_6_22_ 57 9 61 10:=
  checked 197 9448155451178333 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_66:Covers ack95_6_22_ 57 11 61 11:=
  checked 203 9760575033925562 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_67:Covers ack95_6_22_ 57 9 61 11:=
  byIndex 10 uack95_6_22_65 uack95_6_22_66
private theorem uack95_6_22_68:Covers ack95_6_22_ 52 9 61 11:=
  byTotal 56 uack95_6_22_64 uack95_6_22_67
private theorem uack95_6_22_69:Covers ack95_6_22_ 52 12 61 13:=
  checked 203 16059779110720436 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_70:Covers ack95_6_22_ 52 9 61 13:=
  byIndex 11 uack95_6_22_68 uack95_6_22_69
private theorem uack95_6_22_71:Covers ack95_6_22_ 42 9 61 13:=
  byTotal 51 uack95_6_22_61 uack95_6_22_70
private theorem uack95_6_22_72:Covers ack95_6_22_ 42 3 61 13:=
  byIndex 8 uack95_6_22_52 uack95_6_22_71
private theorem uack95_6_22_73:Covers ack95_6_22_ 62 3 81 8:=
  checked 173 7266693438207913 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_74:Covers ack95_6_22_ 62 9 66 10:=
  checked 200 10048372032299743 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_75:Covers ack95_6_22_ 62 11 66 11:=
  checked 206 10385758739916449 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_76:Covers ack95_6_22_ 62 9 66 11:=
  byIndex 10 uack95_6_22_74 uack95_6_22_75
private theorem uack95_6_22_77:Covers ack95_6_22_ 67 9 71 10:=
  checked 203 10628514412034649 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_78:Covers ack95_6_22_ 67 11 71 11:=
  checked 208 11049652660783751 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_79:Covers ack95_6_22_ 67 9 71 11:=
  byIndex 10 uack95_6_22_77 uack95_6_22_78
private theorem uack95_6_22_80:Covers ack95_6_22_ 62 9 71 11:=
  byTotal 66 uack95_6_22_76 uack95_6_22_79
private theorem uack95_6_22_81:Covers ack95_6_22_ 62 12 71 13:=
  checked 208 18163341965307034 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_82:Covers ack95_6_22_ 62 9 71 13:=
  byIndex 11 uack95_6_22_80 uack95_6_22_81
private theorem uack95_6_22_83:Covers ack95_6_22_ 72 9 76 10:=
  checked 206 11189472579607081 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_84:Covers ack95_6_22_ 72 11 76 11:=
  checked 211 11637343677172274 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_85:Covers ack95_6_22_ 72 9 76 11:=
  byIndex 10 uack95_6_22_83 uack95_6_22_84
private theorem uack95_6_22_86:Covers ack95_6_22_ 77 9 81 10:=
  checked 208 11795096533537883 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_87:Covers ack95_6_22_ 77 11 81 11:=
  checked 213 12270373101715683 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_88:Covers ack95_6_22_ 77 9 81 11:=
  byIndex 10 uack95_6_22_86 uack95_6_22_87
private theorem uack95_6_22_89:Covers ack95_6_22_ 72 9 81 11:=
  byTotal 76 uack95_6_22_85 uack95_6_22_88
private theorem uack95_6_22_90:Covers ack95_6_22_ 72 12 81 13:=
  checked 213 20155193681633910 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_91:Covers ack95_6_22_ 72 9 81 13:=
  byIndex 11 uack95_6_22_89 uack95_6_22_90
private theorem uack95_6_22_92:Covers ack95_6_22_ 62 9 81 13:=
  byTotal 71 uack95_6_22_82 uack95_6_22_91
private theorem uack95_6_22_93:Covers ack95_6_22_ 62 3 81 13:=
  byIndex 8 uack95_6_22_73 uack95_6_22_92
private theorem uack95_6_22_94:Covers ack95_6_22_ 42 3 81 13:=
  byTotal 61 uack95_6_22_72 uack95_6_22_93
private theorem uack95_6_22_95:Covers ack95_6_22_ 42 14 61 23:=
  checked 203 50433798690248582 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_96:Covers ack95_6_22_ 62 14 81 23:=
  checked 213 63003615581645868 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_97:Covers ack95_6_22_ 42 14 81 23:=
  byTotal 61 uack95_6_22_95 uack95_6_22_96
private theorem uack95_6_22_98:Covers ack95_6_22_ 42 3 81 23:=
  byIndex 13 uack95_6_22_94 uack95_6_22_97
private theorem uack95_6_22_99:Covers ack95_6_22_ 1 3 81 23:=
  byTotal 41 uack95_6_22_51 uack95_6_22_98
private theorem uack95_6_22_100:Covers ack95_6_22_ 1 24 41 33:=
  checked 208 80112125524052540 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_101:Covers ack95_6_22_ 1 34 41 43:=
  checked 226 118559095769347931 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_102:Covers ack95_6_22_ 1 24 41 43:=
  byIndex 33 uack95_6_22_100 uack95_6_22_101
private theorem uack95_6_22_103:Covers ack95_6_22_ 42 24 61 33:=
  checked 223 107538017384968228 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_104:Covers ack95_6_22_ 62 24 81 28:=
  checked 228 93664223628774210 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_105:Covers ack95_6_22_ 62 29 81 33:=
  checked 233 134246093828722392 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_106:Covers ack95_6_22_ 62 24 81 33:=
  byIndex 28 uack95_6_22_104 uack95_6_22_105
private theorem uack95_6_22_107:Covers ack95_6_22_ 42 24 81 33:=
  byTotal 61 uack95_6_22_103 uack95_6_22_106
private theorem uack95_6_22_108:Covers ack95_6_22_ 42 34 61 38:=
  checked 234 126329837645038573 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_109:Covers ack95_6_22_ 42 39 61 43:=
  checked 238 155948507814169970 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_110:Covers ack95_6_22_ 42 34 61 43:=
  byIndex 38 uack95_6_22_108 uack95_6_22_109
private theorem uack95_6_22_111:Covers ack95_6_22_ 62 34 71 38:=
  checked 237 143849778596876164 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_112:Covers ack95_6_22_ 72 34 81 36:=
  checked 238 156534994622217131 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_113:Covers ack95_6_22_ 72 37 81 38:=
  checked 240 160871541050578040 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_114:Covers ack95_6_22_ 72 34 81 38:=
  byIndex 36 uack95_6_22_112 uack95_6_22_113
private theorem uack95_6_22_115:Covers ack95_6_22_ 62 34 81 38:=
  byTotal 71 uack95_6_22_111 uack95_6_22_114
private theorem uack95_6_22_116:Covers ack95_6_22_ 62 39 71 43:=
  checked 240 178305948891204775 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_117:Covers ack95_6_22_ 72 39 76 41:=
  checked 241 176996615830213030 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_118:Covers ack95_6_22_ 77 39 79 40:=
  checked 242 179716200391048322 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_119:Covers ack95_6_22_ 80 39 81 39:=
  checked 242 180921174458280073 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_120:Covers ack95_6_22_ 80 40 81 40:=
  checked 243 183196363246842938 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_121:Covers ack95_6_22_ 80 39 81 40:=
  byIndex 39 uack95_6_22_119 uack95_6_22_120
private theorem uack95_6_22_122:Covers ack95_6_22_ 77 39 81 40:=
  byTotal 79 uack95_6_22_118 uack95_6_22_121
private theorem uack95_6_22_123:Covers ack95_6_22_ 77 41 81 41:=
  checked 243 186331412755570770 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_124:Covers ack95_6_22_ 77 39 81 41:=
  byIndex 40 uack95_6_22_122 uack95_6_22_123
private theorem uack95_6_22_125:Covers ack95_6_22_ 72 39 81 41:=
  byTotal 76 uack95_6_22_117 uack95_6_22_124
private theorem uack95_6_22_126:Covers ack95_6_22_ 72 42 76 43:=
  checked 243 187523906268464400 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_127:Covers ack95_6_22_ 77 42 79 43:=
  checked 243 194584521618812474 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_128:Covers ack95_6_22_ 80 42 81 42:=
  checked 243 189466462264298601 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_129:Covers ack95_6_22_ 80 43 81 43:=
  checked 244 198346962709896475 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_22_130:Covers ack95_6_22_ 80 42 81 43:=
  byIndex 42 uack95_6_22_128 uack95_6_22_129
private theorem uack95_6_22_131:Covers ack95_6_22_ 77 42 81 43:=
  byTotal 79 uack95_6_22_127 uack95_6_22_130
private theorem uack95_6_22_132:Covers ack95_6_22_ 72 42 81 43:=
  byTotal 76 uack95_6_22_126 uack95_6_22_131
private theorem uack95_6_22_133:Covers ack95_6_22_ 72 39 81 43:=
  byIndex 41 uack95_6_22_125 uack95_6_22_132
private theorem uack95_6_22_134:Covers ack95_6_22_ 62 39 81 43:=
  byTotal 71 uack95_6_22_116 uack95_6_22_133
private theorem uack95_6_22_135:Covers ack95_6_22_ 62 34 81 43:=
  byIndex 38 uack95_6_22_115 uack95_6_22_134
private theorem uack95_6_22_136:Covers ack95_6_22_ 42 34 81 43:=
  byTotal 61 uack95_6_22_110 uack95_6_22_135
private theorem uack95_6_22_137:Covers ack95_6_22_ 42 24 81 43:=
  byIndex 33 uack95_6_22_107 uack95_6_22_136
private theorem uack95_6_22_138:Covers ack95_6_22_ 1 24 81 43:=
  byTotal 41 uack95_6_22_102 uack95_6_22_137
private theorem uack95_6_22_139:Covers ack95_6_22_ 1 3 81 43:=
  byIndex 23 uack95_6_22_99 uack95_6_22_138
private theorem lack95_6_22_1:LowCovers ack95_6_22_ 1 2 81 22:=
  checkedLow 3657477051509248 rfl (by unfold Allows; decide)
private theorem lack95_6_22_2:LowCovers ack95_6_22_ 1 23 81 43:=
  checkedLow 12614571764258551 rfl (by unfold Allows; decide)
private theorem lack95_6_22_3:LowCovers ack95_6_22_ 1 2 81 43:=
  lowIndex 22 lack95_6_22_1 lack95_6_22_2
theorem ack95_6_22__cert:Certified ack95_6_22_ ∧ LowCertified ack95_6_22_:=
  ⟨uack95_6_22_139,lack95_6_22_3⟩

def ack95_6_26_:Plan:=pref 26 6 56 46 14 162920654069566276
private theorem uack95_6_26_1:Covers ack95_6_26_ 1 3 14 5:=
  checked 14 4820812823586589 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_2:Covers ack95_6_26_ 1 6 14 8:=
  checked 64 3673826096893954 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_3:Covers ack95_6_26_ 1 3 14 8:=
  byIndex 5 uack95_6_26_1 uack95_6_26_2
private theorem uack95_6_26_4:Covers ack95_6_26_ 15 3 28 8:=
  checked 57 8330217686789304 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_5:Covers ack95_6_26_ 1 3 28 8:=
  byTotal 14 uack95_6_26_3 uack95_6_26_4
private theorem uack95_6_26_6:Covers ack95_6_26_ 1 9 7 10:=
  checked 131 2641250439351263 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_7:Covers ack95_6_26_ 1 11 7 11:=
  checked 155 2354073910012323 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_8:Covers ack95_6_26_ 1 9 7 11:=
  byIndex 10 uack95_6_26_6 uack95_6_26_7
private theorem uack95_6_26_9:Covers ack95_6_26_ 1 12 7 13:=
  checked 165 4336565822424373 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_10:Covers ack95_6_26_ 1 9 7 13:=
  byIndex 11 uack95_6_26_8 uack95_6_26_9
private theorem uack95_6_26_11:Covers ack95_6_26_ 8 9 14 10:=
  checked 149 2986914511628599 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_12:Covers ack95_6_26_ 8 11 14 11:=
  checked 168 2784549855572059 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_13:Covers ack95_6_26_ 8 9 14 11:=
  byIndex 10 uack95_6_26_11 uack95_6_26_12
private theorem uack95_6_26_14:Covers ack95_6_26_ 8 12 14 13:=
  checked 175 4732090651069022 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_15:Covers ack95_6_26_ 8 9 14 13:=
  byIndex 11 uack95_6_26_13 uack95_6_26_14
private theorem uack95_6_26_16:Covers ack95_6_26_ 1 9 14 13:=
  byTotal 7 uack95_6_26_10 uack95_6_26_15
private theorem uack95_6_26_17:Covers ack95_6_26_ 15 9 21 10:=
  checked 163 4028954699564306 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_18:Covers ack95_6_26_ 15 11 21 11:=
  checked 178 3896797988684208 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_19:Covers ack95_6_26_ 15 9 21 11:=
  byIndex 10 uack95_6_26_17 uack95_6_26_18
private theorem uack95_6_26_20:Covers ack95_6_26_ 15 12 21 13:=
  checked 184 6240636238038917 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_21:Covers ack95_6_26_ 15 9 21 13:=
  byIndex 11 uack95_6_26_19 uack95_6_26_20
private theorem uack95_6_26_22:Covers ack95_6_26_ 22 9 28 10:=
  checked 174 4982018615852616 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_23:Covers ack95_6_26_ 22 11 28 11:=
  checked 186 4936681821026569 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_24:Covers ack95_6_26_ 22 9 28 11:=
  byIndex 10 uack95_6_26_22 uack95_6_26_23
private theorem uack95_6_26_25:Covers ack95_6_26_ 22 12 28 13:=
  checked 191 7931250616102689 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_26:Covers ack95_6_26_ 22 9 28 13:=
  byIndex 11 uack95_6_26_24 uack95_6_26_25
private theorem uack95_6_26_27:Covers ack95_6_26_ 15 9 28 13:=
  byTotal 21 uack95_6_26_21 uack95_6_26_26
private theorem uack95_6_26_28:Covers ack95_6_26_ 1 9 28 13:=
  byTotal 14 uack95_6_26_16 uack95_6_26_27
private theorem uack95_6_26_29:Covers ack95_6_26_ 1 3 28 13:=
  byIndex 8 uack95_6_26_5 uack95_6_26_28
private theorem uack95_6_26_30:Covers ack95_6_26_ 29 3 56 8:=
  checked 124 7206459830636692 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_31:Covers ack95_6_26_ 29 9 35 10:=
  checked 183 5879194942528468 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_32:Covers ack95_6_26_ 29 11 35 11:=
  checked 193 5915081677333163 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_33:Covers ack95_6_26_ 29 9 35 11:=
  byIndex 10 uack95_6_26_31 uack95_6_26_32
private theorem uack95_6_26_34:Covers ack95_6_26_ 29 12 35 13:=
  checked 197 9542784772807557 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_35:Covers ack95_6_26_ 29 9 35 13:=
  byIndex 11 uack95_6_26_33 uack95_6_26_34
private theorem uack95_6_26_36:Covers ack95_6_26_ 36 9 42 10:=
  checked 190 6760435444224980 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_37:Covers ack95_6_26_ 36 11 42 11:=
  checked 199 6855129455301014 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_38:Covers ack95_6_26_ 36 9 42 11:=
  byIndex 10 uack95_6_26_36 uack95_6_26_37
private theorem uack95_6_26_39:Covers ack95_6_26_ 36 12 42 13:=
  checked 203 11047447296057697 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_40:Covers ack95_6_26_ 36 9 42 13:=
  byIndex 11 uack95_6_26_38 uack95_6_26_39
private theorem uack95_6_26_41:Covers ack95_6_26_ 29 9 42 13:=
  byTotal 35 uack95_6_26_35 uack95_6_26_40
private theorem uack95_6_26_42:Covers ack95_6_26_ 43 9 49 10:=
  checked 197 7571117868913133 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_43:Covers ack95_6_26_ 43 11 49 11:=
  checked 204 7775820028696025 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_44:Covers ack95_6_26_ 43 9 49 11:=
  byIndex 10 uack95_6_26_42 uack95_6_26_43
private theorem uack95_6_26_45:Covers ack95_6_26_ 43 12 49 13:=
  checked 207 12590599087709592 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_46:Covers ack95_6_26_ 43 9 49 13:=
  byIndex 11 uack95_6_26_44 uack95_6_26_45
private theorem uack95_6_26_47:Covers ack95_6_26_ 50 9 56 10:=
  checked 202 8410958190693031 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_48:Covers ack95_6_26_ 50 11 56 11:=
  checked 208 8693543244697336 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_49:Covers ack95_6_26_ 50 9 56 11:=
  byIndex 10 uack95_6_26_47 uack95_6_26_48
private theorem uack95_6_26_50:Covers ack95_6_26_ 50 12 56 13:=
  checked 211 14067873512982288 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_51:Covers ack95_6_26_ 50 9 56 13:=
  byIndex 11 uack95_6_26_49 uack95_6_26_50
private theorem uack95_6_26_52:Covers ack95_6_26_ 43 9 56 13:=
  byTotal 49 uack95_6_26_46 uack95_6_26_51
private theorem uack95_6_26_53:Covers ack95_6_26_ 29 9 56 13:=
  byTotal 42 uack95_6_26_41 uack95_6_26_52
private theorem uack95_6_26_54:Covers ack95_6_26_ 29 3 56 13:=
  byIndex 8 uack95_6_26_30 uack95_6_26_53
private theorem uack95_6_26_55:Covers ack95_6_26_ 1 3 56 13:=
  byTotal 28 uack95_6_26_29 uack95_6_26_54
private theorem uack95_6_26_56:Covers ack95_6_26_ 1 14 28 24:=
  checked 179 33801709886593562 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_57:Covers ack95_6_26_ 29 14 56 19:=
  checked 205 32467181700670164 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_58:Covers ack95_6_26_ 29 20 56 24:=
  checked 220 51857665574079385 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_59:Covers ack95_6_26_ 29 14 56 24:=
  byIndex 19 uack95_6_26_57 uack95_6_26_58
private theorem uack95_6_26_60:Covers ack95_6_26_ 1 14 56 24:=
  byTotal 28 uack95_6_26_56 uack95_6_26_59
private theorem uack95_6_26_61:Covers ack95_6_26_ 1 3 56 24:=
  byIndex 13 uack95_6_26_55 uack95_6_26_60
private theorem uack95_6_26_62:Covers ack95_6_26_ 1 25 28 35:=
  checked 218 64593241371982734 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_63:Covers ack95_6_26_ 29 25 56 30:=
  checked 228 78491124730964798 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_64:Covers ack95_6_26_ 29 31 56 35:=
  checked 234 96360076313225403 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_65:Covers ack95_6_26_ 29 25 56 35:=
  byIndex 30 uack95_6_26_63 uack95_6_26_64
private theorem uack95_6_26_66:Covers ack95_6_26_ 1 25 56 35:=
  byTotal 28 uack95_6_26_62 uack95_6_26_65
private theorem uack95_6_26_67:Covers ack95_6_26_ 1 36 28 46:=
  checked 234 123233276739671201 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_68:Covers ack95_6_26_ 29 36 42 41:=
  checked 238 101241561952901012 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_69:Covers ack95_6_26_ 43 36 56 38:=
  checked 240 111453847667251135 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_70:Covers ack95_6_26_ 43 39 56 41:=
  checked 242 129742417525540077 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_71:Covers ack95_6_26_ 43 36 56 41:=
  byIndex 38 uack95_6_26_69 uack95_6_26_70
private theorem uack95_6_26_72:Covers ack95_6_26_ 29 36 56 41:=
  byTotal 42 uack95_6_26_68 uack95_6_26_71
private theorem uack95_6_26_73:Covers ack95_6_26_ 29 42 42 46:=
  checked 242 130460519425578090 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_74:Covers ack95_6_26_ 43 42 49 46:=
  checked 244 140103928179962287 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_75:Covers ack95_6_26_ 50 42 56 43:=
  checked 244 146959401441359491 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_76:Covers ack95_6_26_ 50 44 56 44:=
  checked 245 148577335193034493 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_77:Covers ack95_6_26_ 50 42 56 44:=
  byIndex 43 uack95_6_26_75 uack95_6_26_76
private theorem uack95_6_26_78:Covers ack95_6_26_ 50 45 56 46:=
  checked 246 157448349783546458 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_6_26_79:Covers ack95_6_26_ 50 42 56 46:=
  byIndex 44 uack95_6_26_77 uack95_6_26_78
private theorem uack95_6_26_80:Covers ack95_6_26_ 43 42 56 46:=
  byTotal 49 uack95_6_26_74 uack95_6_26_79
private theorem uack95_6_26_81:Covers ack95_6_26_ 29 42 56 46:=
  byTotal 42 uack95_6_26_73 uack95_6_26_80
private theorem uack95_6_26_82:Covers ack95_6_26_ 29 36 56 46:=
  byIndex 41 uack95_6_26_72 uack95_6_26_81
private theorem uack95_6_26_83:Covers ack95_6_26_ 1 36 56 46:=
  byTotal 28 uack95_6_26_67 uack95_6_26_82
private theorem uack95_6_26_84:Covers ack95_6_26_ 1 25 56 46:=
  byIndex 35 uack95_6_26_66 uack95_6_26_83
private theorem uack95_6_26_85:Covers ack95_6_26_ 1 3 56 46:=
  byIndex 24 uack95_6_26_61 uack95_6_26_84
private theorem lack95_6_26_1:LowCovers ack95_6_26_ 1 2 56 24:=
  checkedLow 2776752137800680 rfl (by unfold Allows; decide)
private theorem lack95_6_26_2:LowCovers ack95_6_26_ 1 25 56 46:=
  checkedLow 8096663831757045 rfl (by unfold Allows; decide)
private theorem lack95_6_26_3:LowCovers ack95_6_26_ 1 2 56 46:=
  lowIndex 24 lack95_6_26_1 lack95_6_26_2
theorem ack95_6_26__cert:Certified ack95_6_26_ ∧ LowCertified ack95_6_26_:=
  ⟨uack95_6_26_85,lack95_6_26_3⟩


end
end Koala6979.Proof08
