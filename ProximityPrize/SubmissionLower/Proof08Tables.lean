import ProximityPrize.SubmissionLower.Proof08Pricing
import ProximityPrize.SubmissionLower.Proof08Prefix

/-!
Exact retained pricing tables, allocation 01. Each leaf checks one natural
price and one charge comparison. The dissection proofs need no recursion
over a coordinate range. Prefix cases specify the number of preceding
layers, allowing direct comparison to Part27.rootBox.
-/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Koala6979.Proof08
noncomputable section

private theorem checked {p:Plan} {a i b j:ℕ} (e n:ℕ)
    (eq:fee p (cap p b j) e = n)
    (h:0 < a ∧ p.v ≤ 63 ∧ 10 < e ∧ (e ≤ 11 ∨ e ≤ corner a i ∨
      allowance < (a+5*i)*(Part28.mass-(e-1)*Part28.supportSize) +
        p.v*(Part28.mass-10*Part28.supportSize)))
    (hf:Allows p a i n):Covers p a i b j:=
  tile e h (by rw [eq]; exact hf)

private theorem checkedLow {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:lowerFee b j = n) (hf:Allows p a i n):LowCovers p a i b j:=
  lowTile (by rw [eq]; exact hf)

def prefixPlan (b j n limit:ℕ):Plan:=
  let s:=Part27.rootBox b j n
  pref b j s.b s.j s.t limit

private theorem l0_1:LowCovers full 1 2 75 30:=
  checkedLow 6029476037126430 rfl (by unfold Allows; decide)
private theorem l0_2:LowCovers full 76 2 150 30:=
  checkedLow 13498313082081855 rfl (by unfold Allows; decide)
private theorem l0_3:LowCovers full 1 2 150 30:=
  lowTotal 75 l0_1 l0_2
private theorem l0_4:LowCovers full 1 31 150 59:=
  checkedLow 48665906609567598 rfl (by unfold Allows; decide)
private theorem l0_5:LowCovers full 1 2 150 59:=
  lowIndex 30 l0_3 l0_4
private theorem l0_6:LowCovers full 151 2 225 16:=
  checkedLow 5692738310998597 rfl (by unfold Allows; decide)
private theorem l0_7:LowCovers full 151 17 225 30:=
  checkedLow 20967150127037280 rfl (by unfold Allows; decide)
private theorem l0_8:LowCovers full 151 2 225 30:=
  lowIndex 16 l0_6 l0_7
private theorem l0_9:LowCovers full 226 2 299 16:=
  checkedLow 7629093219690999 rfl (by unfold Allows; decide)
private theorem l0_10:LowCovers full 226 17 299 30:=
  lowEmpty (by decide)
private theorem l0_11:LowCovers full 226 2 299 30:=
  lowIndex 16 l0_9 l0_10
private theorem l0_12:LowCovers full 151 2 299 30:=
  lowTotal 225 l0_8 l0_11
private theorem l0_13:LowCovers full 151 31 299 59:=
  lowEmpty (by decide)
private theorem l0_14:LowCovers full 151 2 299 59:=
  lowIndex 30 l0_12 l0_13
private theorem l0_15:LowCovers full 1 2 299 59:=
  lowTotal 150 l0_5 l0_14
private theorem p0_1:Covers full 1 3 10 6:=
  checked 11 17113592045410620 rfl (by decide) (by unfold Allows; decide)
private theorem p0_2:Covers full 11 3 19 4:=
  checked 11 7786832814034050 rfl (by decide) (by unfold Allows; decide)
private theorem p0_3:Covers full 11 5 19 6:=
  checked 11 32227812592905120 rfl (by decide) (by unfold Allows; decide)
private theorem p0_4:Covers full 11 3 19 6:=
  byIndex 4 p0_2 p0_3
private theorem p0_5:Covers full 1 3 19 6:=
  byTotal 10 p0_1 p0_4
private theorem p0_6:Covers full 1 7 10 8:=
  checked 11 20630435930721060 rfl (by decide) (by unfold Allows; decide)
private theorem p0_7:Covers full 1 9 10 10:=
  checked 11 49617941848456770 rfl (by decide) (by unfold Allows; decide)
private theorem p0_8:Covers full 1 7 10 10:=
  byIndex 8 p0_6 p0_7
private theorem p0_9:Covers full 11 7 19 8:=
  checked 11 39025110394211100 rfl (by decide) (by unfold Allows; decide)
private theorem p0_10:Covers full 11 9 15 10:=
  checked 11 63469816035425370 rfl (by decide) (by unfold Allows; decide)
private theorem p0_11:Covers full 16 9 17 9:=
  checked 11 66727755621935040 rfl (by decide) (by unfold Allows; decide)
private theorem p0_12:Covers full 18 9 18 9:=
  checked 11 70505636866543350 rfl (by decide) (by unfold Allows; decide)
private theorem p0_13:Covers full 19 9 19 9:=
  checked 12 66029793876579253 rfl (by decide) (by unfold Allows; decide)
private theorem p0_14:Covers full 18 9 19 9:=
  byTotal 18 p0_12 p0_13
private theorem p0_15:Covers full 16 9 19 9:=
  byTotal 17 p0_11 p0_14
private theorem p0_16:Covers full 16 10 19 10:=
  checked 21 35414844972097426 rfl (by decide) (by unfold Allows; decide)
private theorem p0_17:Covers full 16 9 19 10:=
  byIndex 9 p0_15 p0_16
private theorem p0_18:Covers full 11 9 19 10:=
  byTotal 15 p0_10 p0_17
private theorem p0_19:Covers full 11 7 19 10:=
  byIndex 8 p0_9 p0_18
private theorem p0_20:Covers full 1 7 19 10:=
  byTotal 10 p0_8 p0_19
private theorem p0_21:Covers full 1 3 19 10:=
  byIndex 6 p0_5 p0_20
private theorem p0_22:Covers full 20 3 29 4:=
  checked 11 11941023366367050 rfl (by decide) (by unfold Allows; decide)
private theorem p0_23:Covers full 20 5 24 6:=
  checked 11 40624601785957620 rfl (by decide) (by unfold Allows; decide)
private theorem p0_24:Covers full 25 5 27 5:=
  checked 11 12941913841595790 rfl (by decide) (by unfold Allows; decide)
private theorem p0_25:Covers full 25 6 27 6:=
  checked 11 45662675301789120 rfl (by decide) (by unfold Allows; decide)
private theorem p0_26:Covers full 25 5 27 6:=
  byIndex 5 p0_24 p0_25
private theorem p0_27:Covers full 28 5 29 5:=
  checked 11 13913190181467210 rfl (by decide) (by unfold Allows; decide)
private theorem p0_28:Covers full 28 6 29 6:=
  checked 11 49021390979010120 rfl (by decide) (by unfold Allows; decide)
private theorem p0_29:Covers full 28 5 29 6:=
  byIndex 5 p0_27 p0_28
private theorem p0_30:Covers full 25 5 29 6:=
  byTotal 27 p0_26 p0_29
private theorem p0_31:Covers full 20 5 29 6:=
  byTotal 24 p0_23 p0_30
private theorem p0_32:Covers full 20 3 29 6:=
  byIndex 4 p0_22 p0_31
private theorem p0_33:Covers full 30 3 38 4:=
  checked 11 15679794863466750 rfl (by decide) (by unfold Allows; decide)
private theorem p0_34:Covers full 30 5 32 5:=
  checked 11 15370104691274340 rfl (by decide) (by unfold Allows; decide)
private theorem p0_35:Covers full 30 6 32 6:=
  checked 12 48052857328748106 rfl (by decide) (by unfold Allows; decide)
private theorem p0_36:Covers full 30 5 32 6:=
  byIndex 5 p0_34 p0_35
private theorem p0_37:Covers full 33 5 34 5:=
  checked 11 16341381031145760 rfl (by decide) (by unfold Allows; decide)
private theorem p0_38:Covers full 33 6 34 6:=
  checked 13 45934544137650096 rfl (by decide) (by unfold Allows; decide)
private theorem p0_39:Covers full 33 5 34 6:=
  byIndex 5 p0_37 p0_38
private theorem p0_40:Covers full 30 5 34 6:=
  byTotal 32 p0_36 p0_39
private theorem p0_41:Covers full 35 5 38 5:=
  checked 11 18283933710888600 rfl (by decide) (by unfold Allows; decide)
private theorem p0_42:Covers full 35 6 38 6:=
  checked 16 39468068631695150 rfl (by decide) (by unfold Allows; decide)
private theorem p0_43:Covers full 35 5 38 6:=
  byIndex 5 p0_41 p0_42
private theorem p0_44:Covers full 30 5 38 6:=
  byTotal 34 p0_40 p0_43
private theorem p0_45:Covers full 30 3 38 6:=
  byIndex 4 p0_33 p0_44
private theorem p0_46:Covers full 20 3 38 6:=
  byTotal 29 p0_32 p0_45
private theorem p0_47:Covers full 20 7 24 8:=
  checked 11 49244373985038900 rfl (by decide) (by unfold Allows; decide)
private theorem p0_48:Covers full 25 7 27 8:=
  checked 11 55375932139535580 rfl (by decide) (by unfold Allows; decide)
private theorem p0_49:Covers full 28 7 29 7:=
  checked 11 54242514277438410 rfl (by decide) (by unfold Allows; decide)
private theorem p0_50:Covers full 28 8 29 8:=
  checked 30 17618855578034577 rfl (by decide) (by unfold Allows; decide)
private theorem p0_51:Covers full 28 7 29 8:=
  byIndex 7 p0_49 p0_50
private theorem p0_52:Covers full 25 7 29 8:=
  byTotal 27 p0_48 p0_51
private theorem p0_53:Covers full 20 7 29 8:=
  byTotal 24 p0_47 p0_52
private theorem p0_54:Covers full 20 9 29 10:=
  checked 16 73979916348740806 rfl (by decide) (by unfold Allows; decide)
private theorem p0_55:Covers full 20 7 29 10:=
  byIndex 8 p0_53 p0_54
private theorem p0_56:Covers full 30 7 38 8:=
  checked 16 47912807408834916 rfl (by decide) (by unfold Allows; decide)
private theorem p0_57:Covers full 30 9 38 10:=
  checked 58 22792426277562174 rfl (by decide) (by unfold Allows; decide)
private theorem p0_58:Covers full 30 7 38 10:=
  byIndex 8 p0_56 p0_57
private theorem p0_59:Covers full 20 7 38 10:=
  byTotal 29 p0_55 p0_58
private theorem p0_60:Covers full 20 3 38 10:=
  byIndex 6 p0_46 p0_59
private theorem p0_61:Covers full 1 3 38 10:=
  byTotal 19 p0_21 p0_60
private theorem p0_62:Covers full 1 11 3 12:=
  empty_tile (by decide)
private theorem p0_63:Covers full 4 11 5 11:=
  checked 11 54430347592321830 rfl (by decide) (by unfold Allows; decide)
private theorem p0_64:Covers full 4 12 5 12:=
  checked 15 68684380300274720 rfl (by decide) (by unfold Allows; decide)
private theorem p0_65:Covers full 4 11 5 12:=
  byIndex 11 p0_63 p0_64
private theorem p0_66:Covers full 1 11 5 12:=
  byTotal 3 p0_62 p0_65
private theorem p0_67:Covers full 6 11 8 11:=
  checked 11 54430347592321830 rfl (by decide) (by unfold Allows; decide)
private theorem p0_68:Covers full 6 12 8 12:=
  checked 21 45789586866849813 rfl (by decide) (by unfold Allows; decide)
private theorem p0_69:Covers full 6 11 8 12:=
  byIndex 11 p0_67 p0_68
private theorem p0_70:Covers full 9 11 10 11:=
  checked 11 54430347592321830 rfl (by decide) (by unfold Allows; decide)
private theorem p0_71:Covers full 9 12 10 12:=
  checked 34 26587502051719246 rfl (by decide) (by unfold Allows; decide)
private theorem p0_72:Covers full 9 11 10 12:=
  byIndex 11 p0_70 p0_71
private theorem p0_73:Covers full 6 11 10 12:=
  byTotal 8 p0_69 p0_72
private theorem p0_74:Covers full 1 11 10 12:=
  byTotal 5 p0_66 p0_73
private theorem p0_75:Covers full 1 13 10 14:=
  checked 21 53266017152106853 rfl (by decide) (by unfold Allows; decide)
private theorem p0_76:Covers full 1 11 10 14:=
  byIndex 12 p0_74 p0_75
private theorem p0_77:Covers full 11 11 19 14:=
  checked 21 66803535934892080 rfl (by decide) (by unfold Allows; decide)
private theorem p0_78:Covers full 1 11 19 14:=
  byTotal 10 p0_76 p0_77
private theorem p0_79:Covers full 1 15 19 17:=
  checked 62 31986487806952364 rfl (by decide) (by unfold Allows; decide)
private theorem p0_80:Covers full 1 11 19 17:=
  byIndex 14 p0_78 p0_79
private theorem p0_81:Covers full 20 11 38 17:=
  checked 58 65865915752299234 rfl (by decide) (by unfold Allows; decide)
private theorem p0_82:Covers full 1 11 38 17:=
  byTotal 19 p0_80 p0_81
private theorem p0_83:Covers full 1 3 38 17:=
  byIndex 10 p0_61 p0_82
private theorem p0_84:Covers full 39 3 48 4:=
  checked 11 19833985415799750 rfl (by decide) (by unfold Allows; decide)
private theorem p0_85:Covers full 39 5 41 5:=
  checked 11 19740848220695730 rfl (by decide) (by unfold Allows; decide)
private theorem p0_86:Covers full 39 6 41 6:=
  checked 34 17851273559312547 rfl (by decide) (by unfold Allows; decide)
private theorem p0_87:Covers full 39 5 41 6:=
  byIndex 5 p0_85 p0_86
private theorem p0_88:Covers full 42 5 43 6:=
  checked 25 26375418443475316 rfl (by decide) (by unfold Allows; decide)
private theorem p0_89:Covers full 39 5 43 6:=
  byTotal 41 p0_87 p0_88
private theorem p0_90:Covers full 44 5 48 6:=
  checked 34 20884952235512160 rfl (by decide) (by unfold Allows; decide)
private theorem p0_91:Covers full 39 5 48 6:=
  byTotal 43 p0_89 p0_90
private theorem p0_92:Covers full 39 3 48 6:=
  byIndex 4 p0_84 p0_91
private theorem p0_93:Covers full 49 3 57 4:=
  checked 11 23572756912899450 rfl (by decide) (by unfold Allows; decide)
private theorem p0_94:Covers full 49 5 57 6:=
  checked 54 15065633013349665 rfl (by decide) (by unfold Allows; decide)
private theorem p0_95:Covers full 49 3 57 6:=
  byIndex 4 p0_93 p0_94
private theorem p0_96:Covers full 39 3 57 6:=
  byTotal 48 p0_92 p0_95
private theorem p0_97:Covers full 39 7 57 10:=
  checked 54 36660778059491872 rfl (by decide) (by unfold Allows; decide)
private theorem p0_98:Covers full 39 3 57 10:=
  byIndex 6 p0_96 p0_97
private theorem p0_99:Covers full 58 3 75 6:=
  checked 51 21045308592515520 rfl (by decide) (by unfold Allows; decide)
private theorem p0_100:Covers full 58 7 75 10:=
  checked 111 22716562467580220 rfl (by decide) (by unfold Allows; decide)
private theorem p0_101:Covers full 58 3 75 10:=
  byIndex 6 p0_99 p0_100
private theorem p0_102:Covers full 39 3 75 10:=
  byTotal 57 p0_98 p0_101
private theorem p0_103:Covers full 39 11 75 17:=
  checked 114 63082274838551271 rfl (by decide) (by unfold Allows; decide)
private theorem p0_104:Covers full 39 3 75 17:=
  byIndex 10 p0_102 p0_103
private theorem p0_105:Covers full 1 3 75 17:=
  byTotal 38 p0_83 p0_104
private theorem p0_106:Covers full 1 18 38 24:=
  checked 106 85627243137738361 rfl (by decide) (by unfold Allows; decide)
private theorem p0_107:Covers full 1 25 38 31:=
  checked 169 86909072456999074 rfl (by decide) (by unfold Allows; decide)
private theorem p0_108:Covers full 1 18 38 31:=
  byIndex 24 p0_106 p0_107
private theorem p0_109:Covers full 39 18 75 24:=
  checked 173 98650864534295088 rfl (by decide) (by unfold Allows; decide)
private theorem p0_110:Covers full 39 25 75 31:=
  checked 207 132966271499248787 rfl (by decide) (by unfold Allows; decide)
private theorem p0_111:Covers full 39 18 75 31:=
  byIndex 24 p0_109 p0_110
private theorem p0_112:Covers full 1 18 75 31:=
  byTotal 38 p0_108 p0_111
private theorem p0_113:Covers full 1 3 75 31:=
  byIndex 17 p0_105 p0_112
private theorem p0_114:Covers full 76 3 94 6:=
  checked 106 12285798096209135 rfl (by decide) (by unfold Allows; decide)
private theorem p0_115:Covers full 76 7 94 10:=
  checked 147 21316006821297428 rfl (by decide) (by unfold Allows; decide)
private theorem p0_116:Covers full 76 3 94 10:=
  byIndex 6 p0_114 p0_115
private theorem p0_117:Covers full 95 3 113 6:=
  checked 146 10634262904743615 rfl (by decide) (by unfold Allows; decide)
private theorem p0_118:Covers full 95 7 113 10:=
  checked 174 21553340456345003 rfl (by decide) (by unfold Allows; decide)
private theorem p0_119:Covers full 95 3 113 10:=
  byIndex 6 p0_117 p0_118
private theorem p0_120:Covers full 76 3 113 10:=
  byTotal 94 p0_116 p0_119
private theorem p0_121:Covers full 76 11 113 17:=
  checked 176 60537443228969525 rfl (by decide) (by unfold Allows; decide)
private theorem p0_122:Covers full 76 3 113 17:=
  byIndex 10 p0_120 p0_121
private theorem p0_123:Covers full 114 3 132 6:=
  checked 173 10446835216747840 rfl (by decide) (by unfold Allows; decide)
private theorem p0_124:Covers full 114 7 132 10:=
  checked 195 22404882571891466 rfl (by decide) (by unfold Allows; decide)
private theorem p0_125:Covers full 114 3 132 10:=
  byIndex 6 p0_123 p0_124
private theorem p0_126:Covers full 133 3 150 6:=
  checked 194 10564343013649450 rfl (by decide) (by unfold Allows; decide)
private theorem p0_127:Covers full 133 7 150 10:=
  checked 210 23601094295979419 rfl (by decide) (by unfold Allows; decide)
private theorem p0_128:Covers full 133 3 150 10:=
  byIndex 6 p0_126 p0_127
private theorem p0_129:Covers full 114 3 150 10:=
  byTotal 132 p0_125 p0_128
private theorem p0_130:Covers full 114 11 150 17:=
  checked 211 66598484708242601 rfl (by decide) (by unfold Allows; decide)
private theorem p0_131:Covers full 114 3 150 17:=
  byIndex 10 p0_129 p0_130
private theorem p0_132:Covers full 76 3 150 17:=
  byTotal 113 p0_122 p0_131
private theorem p0_133:Covers full 76 18 113 24:=
  checked 209 121051363575328578 rfl (by decide) (by unfold Allows; decide)
private theorem p0_134:Covers full 76 25 113 31:=
  checked 230 176945055944726310 rfl (by decide) (by unfold Allows; decide)
private theorem p0_135:Covers full 76 18 113 31:=
  byIndex 24 p0_133 p0_134
private theorem p0_136:Covers full 114 18 150 24:=
  checked 232 143614069101138868 rfl (by decide) (by unfold Allows; decide)
private theorem p0_137:Covers full 114 25 132 31:=
  checked 247 191341114164983329 rfl (by decide) (by unfold Allows; decide)
private theorem p0_138:Covers full 133 25 150 28:=
  checked 253 171158933358133035 rfl (by decide) (by unfold Allows; decide)
private theorem p0_139:Covers full 133 29 150 31:=
  checked 259 206502894755616322 rfl (by decide) (by unfold Allows; decide)
private theorem p0_140:Covers full 133 25 150 31:=
  byIndex 28 p0_138 p0_139
private theorem p0_141:Covers full 114 25 150 31:=
  byTotal 132 p0_137 p0_140
private theorem p0_142:Covers full 114 18 150 31:=
  byIndex 24 p0_136 p0_141
private theorem p0_143:Covers full 76 18 150 31:=
  byTotal 113 p0_135 p0_142
private theorem p0_144:Covers full 76 3 150 31:=
  byIndex 17 p0_132 p0_143
private theorem p0_145:Covers full 1 3 150 31:=
  byTotal 75 p0_113 p0_144
private theorem p0_146:Covers full 1 32 38 38:=
  checked 205 109039049892466738 rfl (by decide) (by unfold Allows; decide)
private theorem p0_147:Covers full 1 39 38 45:=
  checked 228 179958671058036304 rfl (by decide) (by unfold Allows; decide)
private theorem p0_148:Covers full 1 32 38 45:=
  byIndex 38 p0_146 p0_147
private theorem p0_149:Covers full 39 32 75 38:=
  checked 229 177544911868001503 rfl (by decide) (by unfold Allows; decide)
private theorem p0_150:Covers full 39 39 75 45:=
  checked 245 254048672315973659 rfl (by decide) (by unfold Allows; decide)
private theorem p0_151:Covers full 39 32 75 45:=
  byIndex 38 p0_149 p0_150
private theorem p0_152:Covers full 1 32 75 45:=
  byTotal 38 p0_148 p0_151
private theorem p0_153:Covers full 1 46 38 52:=
  checked 244 248572803375672391 rfl (by decide) (by unfold Allows; decide)
private theorem p0_154:Covers full 1 53 19 56:=
  checked 255 286626376398911148 rfl (by decide) (by unfold Allows; decide)
private theorem p0_155:Covers full 1 57 19 59:=
  checked 261 328255692141424287 rfl (by decide) (by unfold Allows; decide)
private theorem p0_156:Covers full 1 53 19 59:=
  byIndex 56 p0_154 p0_155
private theorem p0_157:Covers full 20 53 38 59:=
  checked 261 328255692141424287 rfl (by decide) (by unfold Allows; decide)
private theorem p0_158:Covers full 1 53 38 59:=
  byTotal 19 p0_156 p0_157
private theorem p0_159:Covers full 1 46 38 59:=
  byIndex 52 p0_153 p0_158
private theorem p0_160:Covers full 39 46 57 52:=
  checked 256 250144071883061032 rfl (by decide) (by unfold Allows; decide)
private theorem p0_161:Covers full 58 46 75 52:=
  checked 261 313878470619977426 rfl (by decide) (by unfold Allows; decide)
private theorem p0_162:Covers full 39 46 75 52:=
  byTotal 57 p0_160 p0_161
private theorem p0_163:Covers full 39 53 75 59:=
  empty_tile (by decide)
private theorem p0_164:Covers full 39 46 75 59:=
  byIndex 52 p0_162 p0_163
private theorem p0_165:Covers full 1 46 75 59:=
  byTotal 38 p0_159 p0_164
private theorem p0_166:Covers full 1 32 75 59:=
  byIndex 45 p0_152 p0_165
private theorem p0_167:Covers full 76 32 113 38:=
  checked 246 243523320341623523 rfl (by decide) (by unfold Allows; decide)
private theorem p0_168:Covers full 76 39 94 45:=
  checked 257 298558069735164955 rfl (by decide) (by unfold Allows; decide)
private theorem p0_169:Covers full 95 39 113 42:=
  checked 262 302122628001004618 rfl (by decide) (by unfold Allows; decide)
private theorem p0_170:Covers full 95 43 113 45:=
  empty_tile (by decide)
private theorem p0_171:Covers full 95 39 113 45:=
  byIndex 42 p0_169 p0_170
private theorem p0_172:Covers full 76 39 113 45:=
  byTotal 94 p0_168 p0_171
private theorem p0_173:Covers full 76 32 113 45:=
  byIndex 38 p0_167 p0_172
private theorem p0_174:Covers full 114 32 132 35:=
  checked 258 226322156676652821 rfl (by decide) (by unfold Allows; decide)
private theorem p0_175:Covers full 114 36 132 38:=
  checked 263 264237212397836940 rfl (by decide) (by unfold Allows; decide)
private theorem p0_176:Covers full 114 32 132 38:=
  byIndex 35 p0_174 p0_175
private theorem p0_177:Covers full 133 32 150 35:=
  checked 263 251228438532259160 rfl (by decide) (by unfold Allows; decide)
private theorem p0_178:Covers full 133 36 150 38:=
  empty_tile (by decide)
private theorem p0_179:Covers full 133 32 150 38:=
  byIndex 35 p0_177 p0_178
private theorem p0_180:Covers full 114 32 150 38:=
  byTotal 132 p0_176 p0_179
private theorem p0_181:Covers full 114 39 150 45:=
  empty_tile (by decide)
private theorem p0_182:Covers full 114 32 150 45:=
  byIndex 38 p0_180 p0_181
private theorem p0_183:Covers full 76 32 150 45:=
  byTotal 113 p0_173 p0_182
private theorem p0_184:Covers full 76 46 150 59:=
  empty_tile (by decide)
private theorem p0_185:Covers full 76 32 150 59:=
  byIndex 45 p0_183 p0_184
private theorem p0_186:Covers full 1 32 150 59:=
  byTotal 75 p0_166 p0_185
private theorem p0_187:Covers full 1 3 150 59:=
  byIndex 31 p0_145 p0_186
private theorem p0_188:Covers full 151 3 169 6:=
  checked 209 11034232558620587 rfl (by decide) (by unfold Allows; decide)
private theorem p0_189:Covers full 151 7 169 10:=
  checked 222 25121199794684500 rfl (by decide) (by unfold Allows; decide)
private theorem p0_190:Covers full 151 3 169 10:=
  byIndex 6 p0_188 p0_189
private theorem p0_191:Covers full 170 3 188 6:=
  checked 221 11597772011672646 rfl (by decide) (by unfold Allows; decide)
private theorem p0_192:Covers full 170 7 188 10:=
  checked 232 26714668082113849 rfl (by decide) (by unfold Allows; decide)
private theorem p0_193:Covers full 170 3 188 10:=
  byIndex 6 p0_191 p0_192
private theorem p0_194:Covers full 151 3 188 10:=
  byTotal 169 p0_190 p0_193
private theorem p0_195:Covers full 151 11 188 17:=
  checked 233 75318826047160860 rfl (by decide) (by unfold Allows; decide)
private theorem p0_196:Covers full 151 3 188 17:=
  byIndex 10 p0_194 p0_195
private theorem p0_197:Covers full 189 3 207 6:=
  checked 232 12155356724949488 rfl (by decide) (by unfold Allows; decide)
private theorem p0_198:Covers full 189 7 207 10:=
  checked 241 28293173220891754 rfl (by decide) (by unfold Allows; decide)
private theorem p0_199:Covers full 189 3 207 10:=
  byIndex 6 p0_197 p0_198
private theorem p0_200:Covers full 208 3 225 6:=
  checked 240 12765418644613269 rfl (by decide) (by unfold Allows; decide)
private theorem p0_201:Covers full 208 7 225 10:=
  checked 248 29867201191987003 rfl (by decide) (by unfold Allows; decide)
private theorem p0_202:Covers full 208 3 225 10:=
  byIndex 6 p0_200 p0_201
private theorem p0_203:Covers full 189 3 225 10:=
  byTotal 207 p0_199 p0_202
private theorem p0_204:Covers full 189 11 225 17:=
  checked 248 84501376047141759 rfl (by decide) (by unfold Allows; decide)
private theorem p0_205:Covers full 189 3 225 17:=
  byIndex 10 p0_203 p0_204
private theorem p0_206:Covers full 151 3 225 17:=
  byTotal 188 p0_196 p0_205
private theorem p0_207:Covers full 151 18 169 21:=
  checked 247 115686001205195207 rfl (by decide) (by unfold Allows; decide)
private theorem p0_208:Covers full 151 22 169 24:=
  checked 254 147293182418344868 rfl (by decide) (by unfold Allows; decide)
private theorem p0_209:Covers full 151 18 169 24:=
  byIndex 21 p0_207 p0_208
private theorem p0_210:Covers full 170 18 188 21:=
  checked 254 124914044983392046 rfl (by decide) (by unfold Allows; decide)
private theorem p0_211:Covers full 170 22 188 24:=
  checked 259 160365452147845012 rfl (by decide) (by unfold Allows; decide)
private theorem p0_212:Covers full 170 18 188 24:=
  byIndex 21 p0_210 p0_211
private theorem p0_213:Covers full 151 18 188 24:=
  byTotal 169 p0_209 p0_212
private theorem p0_214:Covers full 151 25 169 28:=
  checked 258 188565312514382291 rfl (by decide) (by unfold Allows; decide)
private theorem p0_215:Covers full 151 29 169 31:=
  checked 263 228405558516310917 rfl (by decide) (by unfold Allows; decide)
private theorem p0_216:Covers full 151 25 169 31:=
  byIndex 28 p0_214 p0_215
private theorem p0_217:Covers full 170 25 188 28:=
  checked 263 205302215549237345 rfl (by decide) (by unfold Allows; decide)
private theorem p0_218:Covers full 170 29 188 31:=
  empty_tile (by decide)
private theorem p0_219:Covers full 170 25 188 31:=
  byIndex 28 p0_217 p0_218
private theorem p0_220:Covers full 151 25 188 31:=
  byTotal 169 p0_216 p0_219
private theorem p0_221:Covers full 151 18 188 31:=
  byIndex 24 p0_213 p0_220
private theorem p0_222:Covers full 189 18 207 21:=
  checked 259 134685415185918660 rfl (by decide) (by unfold Allows; decide)
private theorem p0_223:Covers full 189 22 207 24:=
  checked 264 172936868631004154 rfl (by decide) (by unfold Allows; decide)
private theorem p0_224:Covers full 189 18 207 24:=
  byIndex 21 p0_222 p0_223
private theorem p0_225:Covers full 208 18 225 21:=
  checked 264 143452026095191828 rfl (by decide) (by unfold Allows; decide)
private theorem p0_226:Covers full 208 22 225 24:=
  empty_tile (by decide)
private theorem p0_227:Covers full 208 18 225 24:=
  byIndex 21 p0_225 p0_226
private theorem p0_228:Covers full 189 18 225 24:=
  byTotal 207 p0_224 p0_227
private theorem p0_229:Covers full 189 25 225 31:=
  empty_tile (by decide)
private theorem p0_230:Covers full 189 18 225 31:=
  byIndex 24 p0_228 p0_229
private theorem p0_231:Covers full 151 18 225 31:=
  byTotal 188 p0_221 p0_230
private theorem p0_232:Covers full 151 3 225 31:=
  byIndex 17 p0_206 p0_231
private theorem p0_233:Covers full 226 3 244 6:=
  checked 247 13445354960008774 rfl (by decide) (by unfold Allows; decide)
private theorem p0_234:Covers full 226 7 244 10:=
  checked 254 31607890549023831 rfl (by decide) (by unfold Allows; decide)
private theorem p0_235:Covers full 226 3 244 10:=
  byIndex 6 p0_233 p0_234
private theorem p0_236:Covers full 245 3 262 6:=
  checked 254 14033841191243238 rfl (by decide) (by unfold Allows; decide)
private theorem p0_237:Covers full 245 7 262 10:=
  checked 259 33270584348709218 rfl (by decide) (by unfold Allows; decide)
private theorem p0_238:Covers full 245 3 262 10:=
  byIndex 6 p0_236 p0_237
private theorem p0_239:Covers full 226 3 262 10:=
  byTotal 244 p0_235 p0_238
private theorem p0_240:Covers full 226 11 244 17:=
  checked 260 87308403569322955 rfl (by decide) (by unfold Allows; decide)
private theorem p0_241:Covers full 245 11 262 17:=
  empty_tile (by decide)
private theorem p0_242:Covers full 226 11 262 17:=
  byTotal 244 p0_240 p0_241
private theorem p0_243:Covers full 226 3 262 17:=
  byIndex 10 p0_239 p0_242
private theorem p0_244:Covers full 263 3 281 6:=
  checked 259 14756861447151753 rfl (by decide) (by unfold Allows; decide)
private theorem p0_245:Covers full 263 7 281 10:=
  checked 264 34993815436926152 rfl (by decide) (by unfold Allows; decide)
private theorem p0_246:Covers full 263 3 281 10:=
  byIndex 6 p0_244 p0_245
private theorem p0_247:Covers full 282 3 299 6:=
  checked 263 15459938689349080 rfl (by decide) (by unfold Allows; decide)
private theorem p0_248:Covers full 282 7 299 10:=
  empty_tile (by decide)
private theorem p0_249:Covers full 282 3 299 10:=
  byIndex 6 p0_247 p0_248
private theorem p0_250:Covers full 263 3 299 10:=
  byTotal 281 p0_246 p0_249
private theorem p0_251:Covers full 263 11 299 17:=
  empty_tile (by decide)
private theorem p0_252:Covers full 263 3 299 17:=
  byIndex 10 p0_250 p0_251
private theorem p0_253:Covers full 226 3 299 17:=
  byTotal 262 p0_243 p0_252
private theorem p0_254:Covers full 226 18 299 31:=
  empty_tile (by decide)
private theorem p0_255:Covers full 226 3 299 31:=
  byIndex 17 p0_253 p0_254
private theorem p0_256:Covers full 151 3 299 31:=
  byTotal 225 p0_232 p0_255
private theorem p0_257:Covers full 151 32 299 59:=
  empty_tile (by decide)
private theorem p0_258:Covers full 151 3 299 59:=
  byIndex 31 p0_256 p0_257
private theorem p0_259:Covers full 1 3 299 59:=
  byTotal 150 p0_187 p0_258

theorem full_cert:Certified full ∧ LowCertified full:=
  ⟨p0_259,l0_15⟩

private theorem l1_1:LowCovers divided 1 2 130 26:=
  checkedLow 8673124608100667 rfl (by unfold Allows; decide)
private theorem l1_2:LowCovers divided 1 27 130 51:=
  checkedLow 31340049076794210 rfl (by unfold Allows; decide)
private theorem l1_3:LowCovers divided 1 2 130 51:=
  lowIndex 26 l1_1 l1_2
private theorem l1_4:LowCovers divided 131 2 195 14:=
  checkedLow 3684047245602150 rfl (by unfold Allows; decide)
private theorem l1_5:LowCovers divided 131 15 195 26:=
  checkedLow 13469073732135762 rfl (by unfold Allows; decide)
private theorem l1_6:LowCovers divided 131 2 195 26:=
  lowIndex 14 l1_4 l1_5
private theorem l1_7:LowCovers divided 196 2 259 14:=
  checkedLow 4934486722355750 rfl (by unfold Allows; decide)
private theorem l1_8:LowCovers divided 196 15 259 26:=
  lowEmpty (by decide)
private theorem l1_9:LowCovers divided 196 2 259 26:=
  lowIndex 14 l1_7 l1_8
private theorem l1_10:LowCovers divided 131 2 259 26:=
  lowTotal 195 l1_6 l1_9
private theorem l1_11:LowCovers divided 131 27 259 51:=
  lowEmpty (by decide)
private theorem l1_12:LowCovers divided 131 2 259 51:=
  lowIndex 26 l1_10 l1_11
private theorem l1_13:LowCovers divided 1 2 259 51:=
  lowTotal 130 l1_3 l1_12
private theorem p1_1:Covers divided 1 3 9 6:=
  checked 11 15745127924292540 rfl (by decide) (by unfold Allows; decide)
private theorem p1_2:Covers divided 10 3 17 4:=
  checked 11 6955994703567450 rfl (by decide) (by unfold Allows; decide)
private theorem p1_3:Covers divided 10 5 17 6:=
  checked 11 28869096915684120 rfl (by decide) (by unfold Allows; decide)
private theorem p1_4:Covers divided 10 3 17 6:=
  byIndex 4 p1_2 p1_3
private theorem p1_5:Covers divided 1 3 17 6:=
  byTotal 9 p1_1 p1_4
private theorem p1_6:Covers divided 1 7 5 8:=
  checked 11 18438105125635740 rfl (by decide) (by unfold Allows; decide)
private theorem p1_7:Covers divided 1 9 5 9:=
  checked 39 9956785801020380 rfl (by decide) (by unfold Allows; decide)
private theorem p1_8:Covers divided 1 7 5 9:=
  byIndex 8 p1_6 p1_7
private theorem p1_9:Covers divided 6 7 9 8:=
  checked 11 18998249395655940 rfl (by decide) (by unfold Allows; decide)
private theorem p1_10:Covers divided 6 9 9 9:=
  checked 68 5514527520565133 rfl (by decide) (by unfold Allows; decide)
private theorem p1_11:Covers divided 6 7 9 9:=
  byIndex 8 p1_9 p1_10
private theorem p1_12:Covers divided 1 7 9 9:=
  byTotal 5 p1_8 p1_11
private theorem p1_13:Covers divided 10 7 17 9:=
  checked 33 17794068165849344 rfl (by decide) (by unfold Allows; decide)
private theorem p1_14:Covers divided 1 7 17 9:=
  byTotal 9 p1_12 p1_13
private theorem p1_15:Covers divided 1 3 17 9:=
  byIndex 6 p1_5 p1_14
private theorem p1_16:Covers divided 18 3 25 4:=
  checked 11 10279347145433850 rfl (by decide) (by unfold Allows; decide)
private theorem p1_17:Covers divided 18 5 25 6:=
  checked 19 21151979812284060 rfl (by decide) (by unfold Allows; decide)
private theorem p1_18:Covers divided 18 3 25 6:=
  byIndex 4 p1_16 p1_17
private theorem p1_19:Covers divided 26 3 33 4:=
  checked 11 13602699587300250 rfl (by decide) (by unfold Allows; decide)
private theorem p1_20:Covers divided 26 5 33 6:=
  checked 68 6860162748732568 rfl (by decide) (by unfold Allows; decide)
private theorem p1_21:Covers divided 26 3 33 6:=
  byIndex 4 p1_19 p1_20
private theorem p1_22:Covers divided 18 3 33 6:=
  byTotal 25 p1_18 p1_21
private theorem p1_23:Covers divided 18 7 33 9:=
  checked 78 13565211257137920 rfl (by decide) (by unfold Allows; decide)
private theorem p1_24:Covers divided 18 3 33 9:=
  byIndex 6 p1_22 p1_23
private theorem p1_25:Covers divided 1 3 33 9:=
  byTotal 17 p1_15 p1_24
private theorem p1_26:Covers divided 1 10 33 15:=
  checked 68 44701412519467262 rfl (by decide) (by unfold Allows; decide)
private theorem p1_27:Covers divided 1 3 33 15:=
  byIndex 9 p1_25 p1_26
private theorem p1_28:Covers divided 34 3 49 6:=
  checked 57 12238303370551128 rfl (by decide) (by unfold Allows; decide)
private theorem p1_29:Covers divided 34 7 49 9:=
  checked 137 11201191370113490 rfl (by decide) (by unfold Allows; decide)
private theorem p1_30:Covers divided 34 3 49 9:=
  byIndex 6 p1_28 p1_29
private theorem p1_31:Covers divided 50 3 65 9:=
  checked 125 16266626581189109 rfl (by decide) (by unfold Allows; decide)
private theorem p1_32:Covers divided 34 3 65 9:=
  byTotal 49 p1_30 p1_31
private theorem p1_33:Covers divided 34 10 65 15:=
  checked 172 33087805160241465 rfl (by decide) (by unfold Allows; decide)
private theorem p1_34:Covers divided 34 3 65 15:=
  byIndex 9 p1_32 p1_33
private theorem p1_35:Covers divided 1 3 65 15:=
  byTotal 33 p1_27 p1_34
private theorem p1_36:Covers divided 1 16 33 27:=
  checked 166 60932695250660258 rfl (by decide) (by unfold Allows; decide)
private theorem p1_37:Covers divided 34 16 65 27:=
  checked 214 88318287236321287 rfl (by decide) (by unfold Allows; decide)
private theorem p1_38:Covers divided 1 16 65 27:=
  byTotal 33 p1_36 p1_37
private theorem p1_39:Covers divided 1 3 65 27:=
  byIndex 15 p1_35 p1_38
private theorem p1_40:Covers divided 66 3 98 9:=
  checked 166 18293798107249479 rfl (by decide) (by unfold Allows; decide)
private theorem p1_41:Covers divided 66 10 98 15:=
  checked 216 39258364118397185 rfl (by decide) (by unfold Allows; decide)
private theorem p1_42:Covers divided 66 3 98 15:=
  byIndex 9 p1_40 p1_41
private theorem p1_43:Covers divided 99 3 114 9:=
  checked 214 16423971046405350 rfl (by decide) (by unfold Allows; decide)
private theorem p1_44:Covers divided 115 3 130 9:=
  checked 229 17473569425227400 rfl (by decide) (by unfold Allows; decide)
private theorem p1_45:Covers divided 99 3 130 9:=
  byTotal 114 p1_43 p1_44
private theorem p1_46:Covers divided 99 10 130 15:=
  checked 242 46227108014786761 rfl (by decide) (by unfold Allows; decide)
private theorem p1_47:Covers divided 99 3 130 15:=
  byIndex 9 p1_45 p1_46
private theorem p1_48:Covers divided 66 3 130 15:=
  byTotal 98 p1_42 p1_47
private theorem p1_49:Covers divided 66 16 98 21:=
  checked 240 69813766559417517 rfl (by decide) (by unfold Allows; decide)
private theorem p1_50:Covers divided 66 22 98 27:=
  checked 256 109131465130045075 rfl (by decide) (by unfold Allows; decide)
private theorem p1_51:Covers divided 66 16 98 27:=
  byIndex 21 p1_49 p1_50
private theorem p1_52:Covers divided 99 16 130 21:=
  checked 257 85869188295378745 rfl (by decide) (by unfold Allows; decide)
private theorem p1_53:Covers divided 99 22 114 27:=
  checked 268 120610661578884864 rfl (by decide) (by unfold Allows; decide)
private theorem p1_54:Covers divided 115 22 130 24:=
  checked 273 105888006901009745 rfl (by decide) (by unfold Allows; decide)
private theorem p1_55:Covers divided 115 25 130 27:=
  checked 277 132530620287983845 rfl (by decide) (by unfold Allows; decide)
private theorem p1_56:Covers divided 115 22 130 27:=
  byIndex 24 p1_54 p1_55
private theorem p1_57:Covers divided 99 22 130 27:=
  byTotal 114 p1_53 p1_56
private theorem p1_58:Covers divided 99 16 130 27:=
  byIndex 21 p1_52 p1_57
private theorem p1_59:Covers divided 66 16 130 27:=
  byTotal 98 p1_51 p1_58
private theorem p1_60:Covers divided 66 3 130 27:=
  byIndex 15 p1_48 p1_59
private theorem p1_61:Covers divided 1 3 130 27:=
  byTotal 65 p1_39 p1_60
private theorem p1_62:Covers divided 1 28 33 39:=
  checked 237 113105907694159253 rfl (by decide) (by unfold Allows; decide)
private theorem p1_63:Covers divided 34 28 65 39:=
  checked 255 158581735737116503 rfl (by decide) (by unfold Allows; decide)
private theorem p1_64:Covers divided 1 28 65 39:=
  byTotal 33 p1_62 p1_63
private theorem p1_65:Covers divided 1 40 33 45:=
  checked 266 153957037977407484 rfl (by decide) (by unfold Allows; decide)
private theorem p1_66:Covers divided 1 46 33 51:=
  checked 274 216812733248146324 rfl (by decide) (by unfold Allows; decide)
private theorem p1_67:Covers divided 1 40 33 51:=
  byIndex 45 p1_65 p1_66
private theorem p1_68:Covers divided 34 40 65 45:=
  checked 275 198253886452435014 rfl (by decide) (by unfold Allows; decide)
private theorem p1_69:Covers divided 34 46 65 51:=
  empty_tile (by decide)
private theorem p1_70:Covers divided 34 40 65 51:=
  byIndex 45 p1_68 p1_69
private theorem p1_71:Covers divided 1 40 65 51:=
  byTotal 33 p1_67 p1_70
private theorem p1_72:Covers divided 1 28 65 51:=
  byIndex 39 p1_64 p1_71
private theorem p1_73:Covers divided 66 28 98 33:=
  checked 267 157697362884494859 rfl (by decide) (by unfold Allows; decide)
private theorem p1_74:Covers divided 66 34 82 39:=
  checked 276 181718520728984209 rfl (by decide) (by unfold Allows; decide)
private theorem p1_75:Covers divided 83 34 98 36:=
  checked 279 180348158447987168 rfl (by decide) (by unfold Allows; decide)
private theorem p1_76:Covers divided 83 37 98 39:=
  empty_tile (by decide)
private theorem p1_77:Covers divided 83 34 98 39:=
  byIndex 36 p1_75 p1_76
private theorem p1_78:Covers divided 66 34 98 39:=
  byTotal 82 p1_74 p1_77
private theorem p1_79:Covers divided 66 28 98 39:=
  byIndex 33 p1_73 p1_78
private theorem p1_80:Covers divided 99 28 114 30:=
  checked 276 145124477295320392 rfl (by decide) (by unfold Allows; decide)
private theorem p1_81:Covers divided 99 31 114 33:=
  checked 280 173763735102914225 rfl (by decide) (by unfold Allows; decide)
private theorem p1_82:Covers divided 99 28 114 33:=
  byIndex 30 p1_80 p1_81
private theorem p1_83:Covers divided 115 28 130 30:=
  checked 280 162423349795026134 rfl (by decide) (by unfold Allows; decide)
private theorem p1_84:Covers divided 115 31 130 33:=
  empty_tile (by decide)
private theorem p1_85:Covers divided 115 28 130 33:=
  byIndex 30 p1_83 p1_84
private theorem p1_86:Covers divided 99 28 130 33:=
  byTotal 114 p1_82 p1_85
private theorem p1_87:Covers divided 99 34 130 39:=
  empty_tile (by decide)
private theorem p1_88:Covers divided 99 28 130 39:=
  byIndex 33 p1_86 p1_87
private theorem p1_89:Covers divided 66 28 130 39:=
  byTotal 98 p1_79 p1_88
private theorem p1_90:Covers divided 66 40 130 51:=
  empty_tile (by decide)
private theorem p1_91:Covers divided 66 28 130 51:=
  byIndex 39 p1_89 p1_90
private theorem p1_92:Covers divided 1 28 130 51:=
  byTotal 65 p1_72 p1_91
private theorem p1_93:Covers divided 1 3 130 51:=
  byIndex 27 p1_61 p1_92
private theorem p1_94:Covers divided 131 3 147 6:=
  checked 240 8343818259410940 rfl (by decide) (by unfold Allows; decide)
private theorem p1_95:Covers divided 131 7 147 9:=
  checked 251 17995236045839204 rfl (by decide) (by unfold Allows; decide)
private theorem p1_96:Covers divided 131 3 147 9:=
  byIndex 6 p1_94 p1_95
private theorem p1_97:Covers divided 148 3 163 6:=
  checked 250 8876286359605412 rfl (by decide) (by unfold Allows; decide)
private theorem p1_98:Covers divided 148 7 163 9:=
  checked 259 19321825541710884 rfl (by decide) (by unfold Allows; decide)
private theorem p1_99:Covers divided 148 3 163 9:=
  byIndex 6 p1_97 p1_98
private theorem p1_100:Covers divided 131 3 163 9:=
  byTotal 147 p1_96 p1_99
private theorem p1_101:Covers divided 131 10 163 15:=
  checked 258 54190083532046387 rfl (by decide) (by unfold Allows; decide)
private theorem p1_102:Covers divided 131 3 163 15:=
  byIndex 9 p1_100 p1_101
private theorem p1_103:Covers divided 164 3 179 6:=
  checked 257 9477954858916066 rfl (by decide) (by unfold Allows; decide)
private theorem p1_104:Covers divided 164 7 179 9:=
  checked 265 20725023427434542 rfl (by decide) (by unfold Allows; decide)
private theorem p1_105:Covers divided 164 3 179 9:=
  byIndex 6 p1_103 p1_104
private theorem p1_106:Covers divided 180 3 195 6:=
  checked 264 10047349952133428 rfl (by decide) (by unfold Allows; decide)
private theorem p1_107:Covers divided 180 7 195 9:=
  checked 270 22148033473025145 rfl (by decide) (by unfold Allows; decide)
private theorem p1_108:Covers divided 180 3 195 9:=
  byIndex 6 p1_106 p1_107
private theorem p1_109:Covers divided 164 3 195 9:=
  byTotal 179 p1_105 p1_108
private theorem p1_110:Covers divided 164 10 179 15:=
  checked 270 56784999737189313 rfl (by decide) (by unfold Allows; decide)
private theorem p1_111:Covers divided 180 10 195 15:=
  checked 274 60903020512868134 rfl (by decide) (by unfold Allows; decide)
private theorem p1_112:Covers divided 164 10 195 15:=
  byTotal 179 p1_110 p1_111
private theorem p1_113:Covers divided 164 3 195 15:=
  byIndex 9 p1_109 p1_112
private theorem p1_114:Covers divided 131 3 195 15:=
  byTotal 163 p1_102 p1_113
private theorem p1_115:Covers divided 131 16 147 21:=
  checked 269 92510367957752665 rfl (by decide) (by unfold Allows; decide)
private theorem p1_116:Covers divided 148 16 163 18:=
  checked 274 73637749864917502 rfl (by decide) (by unfold Allows; decide)
private theorem p1_117:Covers divided 148 19 163 21:=
  checked 277 99416837419650853 rfl (by decide) (by unfold Allows; decide)
private theorem p1_118:Covers divided 148 16 163 21:=
  byIndex 18 p1_116 p1_117
private theorem p1_119:Covers divided 131 16 163 21:=
  byTotal 147 p1_115 p1_118
private theorem p1_120:Covers divided 131 22 147 24:=
  checked 277 117674973832217428 rfl (by decide) (by unfold Allows; decide)
private theorem p1_121:Covers divided 131 25 147 27:=
  checked 280 147786741478130329 rfl (by decide) (by unfold Allows; decide)
private theorem p1_122:Covers divided 131 22 147 27:=
  byIndex 24 p1_120 p1_121
private theorem p1_123:Covers divided 148 22 163 24:=
  checked 280 128813107576671881 rfl (by decide) (by unfold Allows; decide)
private theorem p1_124:Covers divided 148 25 163 27:=
  empty_tile (by decide)
private theorem p1_125:Covers divided 148 22 163 27:=
  byIndex 24 p1_123 p1_124
private theorem p1_126:Covers divided 131 22 163 27:=
  byTotal 147 p1_122 p1_125
private theorem p1_127:Covers divided 131 16 163 27:=
  byIndex 21 p1_119 p1_126
private theorem p1_128:Covers divided 164 16 179 18:=
  checked 277 79890137505220785 rfl (by decide) (by unfold Allows; decide)
private theorem p1_129:Covers divided 164 19 179 21:=
  checked 281 107455643989951289 rfl (by decide) (by unfold Allows; decide)
private theorem p1_130:Covers divided 164 16 179 21:=
  byIndex 18 p1_128 p1_129
private theorem p1_131:Covers divided 180 16 195 21:=
  empty_tile (by decide)
private theorem p1_132:Covers divided 164 16 195 21:=
  byTotal 179 p1_130 p1_131
private theorem p1_133:Covers divided 164 22 195 27:=
  empty_tile (by decide)
private theorem p1_134:Covers divided 164 16 195 27:=
  byIndex 21 p1_132 p1_133
private theorem p1_135:Covers divided 131 16 195 27:=
  byTotal 163 p1_127 p1_134
private theorem p1_136:Covers divided 131 3 195 27:=
  byIndex 15 p1_114 p1_135
private theorem p1_137:Covers divided 196 3 211 6:=
  checked 269 10666602033266800 rfl (by decide) (by unfold Allows; decide)
private theorem p1_138:Covers divided 196 7 211 9:=
  checked 274 23605511943201392 rfl (by decide) (by unfold Allows; decide)
private theorem p1_139:Covers divided 196 3 211 9:=
  byIndex 6 p1_137 p1_138
private theorem p1_140:Covers divided 212 3 227 6:=
  checked 273 11304718311818936 rfl (by decide) (by unfold Allows; decide)
private theorem p1_141:Covers divided 212 7 227 9:=
  checked 278 25020591039699785 rfl (by decide) (by unfold Allows; decide)
private theorem p1_142:Covers divided 212 3 227 9:=
  byIndex 6 p1_140 p1_141
private theorem p1_143:Covers divided 196 3 227 9:=
  byTotal 211 p1_139 p1_142
private theorem p1_144:Covers divided 196 10 211 12:=
  checked 278 41445087851912163 rfl (by decide) (by unfold Allows; decide)
private theorem p1_145:Covers divided 196 13 211 15:=
  empty_tile (by decide)
private theorem p1_146:Covers divided 196 10 211 15:=
  byIndex 12 p1_144 p1_145
private theorem p1_147:Covers divided 212 10 227 15:=
  empty_tile (by decide)
private theorem p1_148:Covers divided 196 10 227 15:=
  byTotal 211 p1_146 p1_147
private theorem p1_149:Covers divided 196 3 227 15:=
  byIndex 9 p1_143 p1_148
private theorem p1_150:Covers divided 228 3 243 6:=
  checked 277 11924203458150572 rfl (by decide) (by unfold Allows; decide)
private theorem p1_151:Covers divided 228 7 243 9:=
  empty_tile (by decide)
private theorem p1_152:Covers divided 228 3 243 9:=
  byIndex 6 p1_150 p1_151
private theorem p1_153:Covers divided 244 3 259 6:=
  checked 281 12525861693796406 rfl (by decide) (by unfold Allows; decide)
private theorem p1_154:Covers divided 244 7 259 9:=
  empty_tile (by decide)
private theorem p1_155:Covers divided 244 3 259 9:=
  byIndex 6 p1_153 p1_154
private theorem p1_156:Covers divided 228 3 259 9:=
  byTotal 243 p1_152 p1_155
private theorem p1_157:Covers divided 228 10 259 15:=
  empty_tile (by decide)
private theorem p1_158:Covers divided 228 3 259 15:=
  byIndex 9 p1_156 p1_157
private theorem p1_159:Covers divided 196 3 259 15:=
  byTotal 227 p1_149 p1_158
private theorem p1_160:Covers divided 196 16 259 27:=
  empty_tile (by decide)
private theorem p1_161:Covers divided 196 3 259 27:=
  byIndex 15 p1_159 p1_160
private theorem p1_162:Covers divided 131 3 259 27:=
  byTotal 195 p1_136 p1_161
private theorem p1_163:Covers divided 131 28 259 51:=
  empty_tile (by decide)
private theorem p1_164:Covers divided 131 3 259 51:=
  byIndex 27 p1_162 p1_163
private theorem p1_165:Covers divided 1 3 259 51:=
  byTotal 130 p1_93 p1_164

theorem divided_cert:Certified divided ∧ LowCertified divided:=
  ⟨p1_165,l1_13⟩


private def state01:=pref 24 6 58 33 12 156336393709527404
private theorem l2_1:LowCovers state01 1 2 58 33:=
  checkedLow 5107169050310373 rfl (by unfold Allows; decide)
private theorem p2_1:Covers state01 1 3 58 10:=
  checked 133 13796525764556354 rfl (by decide) (by unfold Allows; decide)
private theorem p2_2:Covers state01 1 11 58 18:=
  checked 276 23045613537794379 rfl (by decide) (by unfold Allows; decide)
private theorem p2_3:Covers state01 1 3 58 18:=
  byIndex 10 p2_1 p2_2
private theorem p2_4:Covers state01 1 19 58 33:=
  checked 300 71601157529719373 rfl (by decide) (by unfold Allows; decide)
private theorem p2_5:Covers state01 1 3 58 33:=
  byIndex 18 p2_3 p2_4

theorem state01_cert:Certified (prefixPlan 24 6 600 156336393709527404) ∧ LowCertified (prefixPlan 24 6 600 156336393709527404):=
  ⟨p2_5,l2_1⟩


private def state02:=pref 25 6 52 32 11 152423109568630970
private theorem l3_1:LowCovers state02 1 2 52 32:=
  checkedLow 4163734030474820 rfl (by unfold Allows; decide)
private theorem p3_1:Covers state02 1 3 52 10:=
  checked 153 10614160264183399 rfl (by decide) (by unfold Allows; decide)
private theorem p3_2:Covers state02 1 11 52 17:=
  checked 281 15213289163835494 rfl (by decide) (by unfold Allows; decide)
private theorem p3_3:Covers state02 1 3 52 17:=
  byIndex 10 p3_1 p3_2
private theorem p3_4:Covers state02 1 18 52 32:=
  checked 301 54916393945286050 rfl (by decide) (by unfold Allows; decide)
private theorem p3_5:Covers state02 1 3 52 32:=
  byIndex 17 p3_3 p3_4

theorem state02_cert:Certified (prefixPlan 25 6 621 152423109568630970) ∧ LowCertified (prefixPlan 25 6 621 152423109568630970):=
  ⟨p3_5,l3_1⟩


private def state03:=pref 26 6 46 30 11 148509822505579443
private theorem l4_1:LowCovers state03 1 2 46 30:=
  checkedLow 3141525713076999 rfl (by unfold Allows; decide)
private theorem p4_1:Covers state03 1 3 46 9:=
  checked 173 7640993682113706 rfl (by decide) (by unfold Allows; decide)
private theorem p4_2:Covers state03 1 10 46 16:=
  checked 283 12783259012347440 rfl (by decide) (by unfold Allows; decide)
private theorem p4_3:Covers state03 1 3 46 16:=
  byIndex 9 p4_1 p4_2
private theorem p4_4:Covers state03 1 17 46 30:=
  checked 303 46032042969535150 rfl (by decide) (by unfold Allows; decide)
private theorem p4_5:Covers state03 1 3 46 30:=
  byIndex 16 p4_3 p4_4

theorem state03_cert:Certified (prefixPlan 26 6 647 148509822505579443) ∧ LowCertified (prefixPlan 26 6 647 148509822505579443):=
  ⟨p4_5,l4_1⟩


private def state04:=pref 27 6 40 28 10 144596532281924968
private theorem l5_1:LowCovers state04 1 2 40 28:=
  checkedLow 2288397482421932 rfl (by unfold Allows; decide)
private theorem p5_1:Covers state04 1 3 40 9:=
  checked 193 5878782761737606 rfl (by decide) (by unfold Allows; decide)
private theorem p5_2:Covers state04 1 10 40 15:=
  checked 289 10361591379761308 rfl (by decide) (by unfold Allows; decide)
private theorem p5_3:Covers state04 1 3 40 15:=
  byIndex 9 p5_1 p5_2
private theorem p5_4:Covers state04 1 16 40 28:=
  checked 305 32745749817651525 rfl (by decide) (by unfold Allows; decide)
private theorem p5_5:Covers state04 1 3 40 28:=
  byIndex 15 p5_3 p5_4

theorem state04_cert:Certified (prefixPlan 27 6 680 144596532281924968) ∧ LowCertified (prefixPlan 27 6 680 144596532281924968):=
  ⟨p5_5,l5_1⟩


private def state05:=pref 28 6 32 26 9 140683238649868793
private theorem l6_1:LowCovers state05 1 2 32 26:=
  checkedLow 1442309005709293 rfl (by unfold Allows; decide)
private theorem p6_1:Covers state05 1 3 32 14:=
  checked 214 8310098117277404 rfl (by decide) (by unfold Allows; decide)
private theorem p6_2:Covers state05 1 15 32 26:=
  checked 308 20913079495347113 rfl (by decide) (by unfold Allows; decide)
private theorem p6_3:Covers state05 1 3 32 26:=
  byIndex 14 p6_1 p6_2

theorem state05_cert:Certified (prefixPlan 28 6 725 140683238649868793) ∧ LowCertified (prefixPlan 28 6 725 140683238649868793):=
  ⟨p6_3,l6_1⟩


private def state06:=pref 29 6 22 22 8 136769941352261270
private theorem l7_1:LowCovers state06 1 2 22 22:=
  checkedLow 604662941464780 rfl (by unfold Allows; decide)
private theorem p7_1:Covers state06 1 3 22 22:=
  checked 234 16100535911117564 rfl (by decide) (by unfold Allows; decide)

theorem state06_cert:Certified (prefixPlan 29 6 793 136769941352261270) ∧ LowCertified (prefixPlan 29 6 793 136769941352261270):=
  ⟨p7_1,l7_1⟩


private def state07:=pref 14 7 92 38 14 158672055159080475
private theorem l8_1:LowCovers state07 1 2 92 20:=
  checkedLow 3493489341632128 rfl (by unfold Allows; decide)
private theorem l8_2:LowCovers state07 1 21 92 38:=
  checkedLow 11970373086370249 rfl (by unfold Allows; decide)
private theorem l8_3:LowCovers state07 1 2 92 38:=
  lowIndex 20 l8_1 l8_2
private theorem p8_1:Covers state07 1 3 23 7:=
  checked 32 11758377043292570 rfl (by decide) (by unfold Allows; decide)
private theorem p8_2:Covers state07 1 8 23 11:=
  checked 216 3471187487600886 rfl (by decide) (by unfold Allows; decide)
private theorem p8_3:Covers state07 1 3 23 11:=
  byIndex 7 p8_1 p8_2
private theorem p8_4:Covers state07 24 3 46 11:=
  checked 210 7052563514164177 rfl (by decide) (by unfold Allows; decide)
private theorem p8_5:Covers state07 1 3 46 11:=
  byTotal 23 p8_3 p8_4
private theorem p8_6:Covers state07 1 12 46 20:=
  checked 254 21975034801370060 rfl (by decide) (by unfold Allows; decide)
private theorem p8_7:Covers state07 1 3 46 20:=
  byIndex 11 p8_5 p8_6
private theorem p8_8:Covers state07 47 3 92 11:=
  checked 255 11213309377159199 rfl (by decide) (by unfold Allows; decide)
private theorem p8_9:Covers state07 47 12 92 20:=
  checked 288 37024458978775304 rfl (by decide) (by unfold Allows; decide)
private theorem p8_10:Covers state07 47 3 92 20:=
  byIndex 11 p8_8 p8_9
private theorem p8_11:Covers state07 1 3 92 20:=
  byTotal 46 p8_7 p8_10
private theorem p8_12:Covers state07 1 21 46 38:=
  checked 287 78485569582850005 rfl (by decide) (by unfold Allows; decide)
private theorem p8_13:Covers state07 47 21 92 29:=
  checked 301 78564903592852998 rfl (by decide) (by unfold Allows; decide)
private theorem p8_14:Covers state07 47 30 69 38:=
  checked 308 104408871709646770 rfl (by decide) (by unfold Allows; decide)
private theorem p8_15:Covers state07 70 30 92 34:=
  checked 311 110932654577337680 rfl (by decide) (by unfold Allows; decide)
private theorem p8_16:Covers state07 70 35 92 38:=
  checked 313 133974610980863798 rfl (by decide) (by unfold Allows; decide)
private theorem p8_17:Covers state07 70 30 92 38:=
  byIndex 34 p8_15 p8_16
private theorem p8_18:Covers state07 47 30 92 38:=
  byTotal 69 p8_14 p8_17
private theorem p8_19:Covers state07 47 21 92 38:=
  byIndex 29 p8_13 p8_18
private theorem p8_20:Covers state07 1 21 92 38:=
  byTotal 46 p8_12 p8_19
private theorem p8_21:Covers state07 1 3 92 38:=
  byIndex 20 p8_11 p8_20

theorem state07_cert:Certified (prefixPlan 14 7 527 158672055159080475) ∧ LowCertified (prefixPlan 14 7 527 158672055159080475):=
  ⟨p8_21,l8_3⟩


private def state08:=pref 15 7 88 37 13 152301050630390381
private theorem l9_1:LowCovers state08 1 2 88 19:=
  checkedLow 2997585903900548 rfl (by unfold Allows; decide)
private theorem l9_2:LowCovers state08 1 20 88 37:=
  checkedLow 10788424951125035 rfl (by unfold Allows; decide)
private theorem l9_3:LowCovers state08 1 2 88 37:=
  lowIndex 19 l9_1 l9_2
private theorem p9_1:Covers state08 1 3 22 7:=
  checked 52 6592777264665455 rfl (by decide) (by unfold Allows; decide)
private theorem p9_2:Covers state08 1 8 22 11:=
  checked 223 3199817991939456 rfl (by decide) (by unfold Allows; decide)
private theorem p9_3:Covers state08 1 3 22 11:=
  byIndex 7 p9_1 p9_2
private theorem p9_4:Covers state08 23 3 44 11:=
  checked 215 6566419818364429 rfl (by decide) (by unfold Allows; decide)
private theorem p9_5:Covers state08 1 3 44 11:=
  byTotal 22 p9_3 p9_4
private theorem p9_6:Covers state08 1 12 44 20:=
  checked 259 20543060914464880 rfl (by decide) (by unfold Allows; decide)
private theorem p9_7:Covers state08 1 3 44 20:=
  byIndex 11 p9_5 p9_6
private theorem p9_8:Covers state08 45 3 88 11:=
  checked 258 10577915963068330 rfl (by decide) (by unfold Allows; decide)
private theorem p9_9:Covers state08 45 12 88 20:=
  checked 290 35112815049489902 rfl (by decide) (by unfold Allows; decide)
private theorem p9_10:Covers state08 45 3 88 20:=
  byIndex 11 p9_8 p9_9
private theorem p9_11:Covers state08 1 3 88 20:=
  byTotal 44 p9_7 p9_10
private theorem p9_12:Covers state08 1 21 44 37:=
  checked 291 72427756611440266 rfl (by decide) (by unfold Allows; decide)
private theorem p9_13:Covers state08 45 21 88 29:=
  checked 303 74522791580549144 rfl (by decide) (by unfold Allows; decide)
private theorem p9_14:Covers state08 45 30 66 37:=
  checked 310 97193882043079216 rfl (by decide) (by unfold Allows; decide)
private theorem p9_15:Covers state08 67 30 88 33:=
  checked 312 103494769536492288 rfl (by decide) (by unfold Allows; decide)
private theorem p9_16:Covers state08 67 34 88 37:=
  checked 314 125237004125273716 rfl (by decide) (by unfold Allows; decide)
private theorem p9_17:Covers state08 67 30 88 37:=
  byIndex 33 p9_15 p9_16
private theorem p9_18:Covers state08 45 30 88 37:=
  byTotal 66 p9_14 p9_17
private theorem p9_19:Covers state08 45 21 88 37:=
  byIndex 29 p9_13 p9_18
private theorem p9_20:Covers state08 1 21 88 37:=
  byTotal 44 p9_12 p9_19
private theorem p9_21:Covers state08 1 3 88 37:=
  byIndex 20 p9_11 p9_20

theorem state08_cert:Certified (prefixPlan 15 7 538 152301050630390381) ∧ LowCertified (prefixPlan 15 7 538 152301050630390381):=
  ⟨p9_21,l9_3⟩


private def state09:=pref 16 7 83 36 13 145930045049724453
private theorem l10_1:LowCovers state09 1 2 83 19:=
  checkedLow 2807989385109573 rfl (by unfold Allows; decide)
private theorem l10_2:LowCovers state09 1 20 83 36:=
  checkedLow 9538196166509031 rfl (by unfold Allows; decide)
private theorem l10_3:LowCovers state09 1 2 83 36:=
  lowIndex 19 l10_1 l10_2
private theorem p10_1:Covers state09 1 3 21 11:=
  checked 73 10380906314430446 rfl (by decide) (by unfold Allows; decide)
private theorem p10_2:Covers state09 22 3 42 11:=
  checked 220 6103883665524477 rfl (by decide) (by unfold Allows; decide)
private theorem p10_3:Covers state09 1 3 42 11:=
  byTotal 21 p10_1 p10_2
private theorem p10_4:Covers state09 1 12 42 19:=
  checked 265 18415371084078796 rfl (by decide) (by unfold Allows; decide)
private theorem p10_5:Covers state09 1 3 42 19:=
  byIndex 11 p10_3 p10_4
private theorem p10_6:Covers state09 43 3 83 11:=
  checked 261 9841095071121579 rfl (by decide) (by unfold Allows; decide)
private theorem p10_7:Covers state09 43 12 83 19:=
  checked 292 31702537661822302 rfl (by decide) (by unfold Allows; decide)
private theorem p10_8:Covers state09 43 3 83 19:=
  byIndex 11 p10_6 p10_7
private theorem p10_9:Covers state09 1 3 83 19:=
  byTotal 42 p10_5 p10_8
private theorem p10_10:Covers state09 1 20 42 36:=
  checked 292 67481073678612782 rfl (by decide) (by unfold Allows; decide)
private theorem p10_11:Covers state09 43 20 83 28:=
  checked 304 68330955002505200 rfl (by decide) (by unfold Allows; decide)
private theorem p10_12:Covers state09 43 29 83 36:=
  checked 311 117242964366406960 rfl (by decide) (by unfold Allows; decide)
private theorem p10_13:Covers state09 43 20 83 36:=
  byIndex 28 p10_11 p10_12
private theorem p10_14:Covers state09 1 20 83 36:=
  byTotal 42 p10_10 p10_13
private theorem p10_15:Covers state09 1 3 83 36:=
  byIndex 19 p10_9 p10_14

theorem state09_cert:Certified (prefixPlan 16 7 549 145930045049724453) ∧ LowCertified (prefixPlan 16 7 549 145930045049724453):=
  ⟨p10_15,l10_3⟩


private def state10:=pref 17 7 79 35 13 139559038272143800
private theorem l11_1:LowCovers state10 1 2 79 18:=
  checkedLow 2381898714201846 rfl (by unfold Allows; decide)
private theorem l11_2:LowCovers state10 1 19 79 35:=
  checkedLow 8516456903540489 rfl (by unfold Allows; decide)
private theorem l11_3:LowCovers state10 1 2 79 35:=
  lowIndex 18 l11_1 l11_2
private theorem p11_1:Covers state10 1 3 20 11:=
  checked 93 7615584798297094 rfl (by decide) (by unfold Allows; decide)
private theorem p11_2:Covers state10 21 3 40 11:=
  checked 226 5634821420613287 rfl (by decide) (by unfold Allows; decide)
private theorem p11_3:Covers state10 1 3 40 11:=
  byTotal 20 p11_1 p11_2
private theorem p11_4:Covers state10 1 12 40 19:=
  checked 270 17148550206511966 rfl (by decide) (by unfold Allows; decide)
private theorem p11_5:Covers state10 1 3 40 19:=
  byIndex 11 p11_3 p11_4
private theorem p11_6:Covers state10 41 3 79 11:=
  checked 264 9239130416339548 rfl (by decide) (by unfold Allows; decide)
private theorem p11_7:Covers state10 41 12 79 19:=
  checked 295 29796553448404784 rfl (by decide) (by unfold Allows; decide)
private theorem p11_8:Covers state10 41 3 79 19:=
  byIndex 11 p11_6 p11_7
private theorem p11_9:Covers state10 1 3 79 19:=
  byTotal 40 p11_5 p11_8
private theorem p11_10:Covers state10 1 20 40 35:=
  checked 295 54979710236063863 rfl (by decide) (by unfold Allows; decide)
private theorem p11_11:Covers state10 41 20 79 27:=
  checked 306 62908495001513854 rfl (by decide) (by unfold Allows; decide)
private theorem p11_12:Covers state10 41 28 79 35:=
  checked 312 96669876693119971 rfl (by decide) (by unfold Allows; decide)
private theorem p11_13:Covers state10 41 20 79 35:=
  byIndex 27 p11_11 p11_12
private theorem p11_14:Covers state10 1 20 79 35:=
  byTotal 40 p11_10 p11_13
private theorem p11_15:Covers state10 1 3 79 35:=
  byIndex 19 p11_9 p11_14

theorem state10_cert:Certified (prefixPlan 17 7 561 139559038272143800) ∧ LowCertified (prefixPlan 17 7 561 139559038272143800):=
  ⟨p11_15,l11_3⟩


private def state11:=pref 18 7 74 33 12 133188030143358631
private theorem l12_1:LowCovers state11 1 2 74 33:=
  checkedLow 7050652357144629 rfl (by unfold Allows; decide)
private theorem p12_1:Covers state11 1 3 37 10:=
  checked 113 10522139681131777 rfl (by decide) (by unfold Allows; decide)
private theorem p12_2:Covers state11 1 11 37 18:=
  checked 270 15293932796334358 rfl (by decide) (by unfold Allows; decide)
private theorem p12_3:Covers state11 1 3 37 18:=
  byIndex 10 p12_1 p12_2
private theorem p12_4:Covers state11 38 3 74 10:=
  checked 266 8023824203252509 rfl (by decide) (by unfold Allows; decide)
private theorem p12_5:Covers state11 38 11 74 18:=
  checked 295 26898601929270004 rfl (by decide) (by unfold Allows; decide)
private theorem p12_6:Covers state11 38 3 74 18:=
  byIndex 10 p12_4 p12_5
private theorem p12_7:Covers state11 1 3 74 18:=
  byTotal 37 p12_3 p12_6
private theorem p12_8:Covers state11 1 19 37 33:=
  checked 296 48664934923261732 rfl (by decide) (by unfold Allows; decide)
private theorem p12_9:Covers state11 38 19 74 26:=
  checked 306 48902925692148227 rfl (by decide) (by unfold Allows; decide)
private theorem p12_10:Covers state11 38 27 74 33:=
  checked 312 86939794472962613 rfl (by decide) (by unfold Allows; decide)
private theorem p12_11:Covers state11 38 19 74 33:=
  byIndex 26 p12_9 p12_10
private theorem p12_12:Covers state11 1 19 74 33:=
  byTotal 37 p12_8 p12_11
private theorem p12_13:Covers state11 1 3 74 33:=
  byIndex 18 p12_7 p12_12

theorem state11_cert:Certified (prefixPlan 18 7 575 133188030143358631) ∧ LowCertified (prefixPlan 18 7 575 133188030143358631):=
  ⟨p12_13,l12_1⟩


private def state12:=pref 19 7 70 32 12 126817020499728262
private theorem l13_1:LowCovers state12 1 2 70 32:=
  checkedLow 6214511673963326 rfl (by unfold Allows; decide)
private theorem p13_1:Covers state12 1 3 35 10:=
  checked 133 8332816275000612 rfl (by decide) (by unfold Allows; decide)
private theorem p13_2:Covers state12 1 11 35 17:=
  checked 276 10540766435149824 rfl (by decide) (by unfold Allows; decide)
private theorem p13_3:Covers state12 1 3 35 17:=
  byIndex 10 p13_1 p13_2
private theorem p13_4:Covers state12 36 3 70 10:=
  checked 270 7454911484645236 rfl (by decide) (by unfold Allows; decide)
private theorem p13_5:Covers state12 36 11 70 17:=
  checked 298 18899783330576080 rfl (by decide) (by unfold Allows; decide)
private theorem p13_6:Covers state12 36 3 70 17:=
  byIndex 10 p13_4 p13_5
private theorem p13_7:Covers state12 1 3 70 17:=
  byTotal 35 p13_3 p13_6
private theorem p13_8:Covers state12 1 18 35 32:=
  checked 298 39015576737946267 rfl (by decide) (by unfold Allows; decide)
private theorem p13_9:Covers state12 36 18 70 25:=
  checked 307 44814088503865688 rfl (by decide) (by unfold Allows; decide)
private theorem p13_10:Covers state12 36 26 70 32:=
  checked 314 70053245521843213 rfl (by decide) (by unfold Allows; decide)
private theorem p13_11:Covers state12 36 18 70 32:=
  byIndex 25 p13_9 p13_10
private theorem p13_12:Covers state12 1 18 70 32:=
  byTotal 35 p13_8 p13_11
private theorem p13_13:Covers state12 1 3 70 32:=
  byIndex 17 p13_7 p13_12

theorem state12_cert:Certified (prefixPlan 19 7 590 126817020499728262) ∧ LowCertified (prefixPlan 19 7 590 126817020499728262):=
  ⟨p13_13,l13_1⟩


private def state13:=pref 20 7 65 31 12 120446009168261112
private theorem l14_1:LowCovers state13 1 2 65 31:=
  checkedLow 5336793312126255 rfl (by unfold Allows; decide)
private theorem p14_1:Covers state13 1 3 33 10:=
  checked 153 6733942435540990 rfl (by decide) (by unfold Allows; decide)
private theorem p14_2:Covers state13 1 11 33 17:=
  checked 281 9717623806656252 rfl (by decide) (by unfold Allows; decide)
private theorem p14_3:Covers state13 1 3 33 17:=
  byIndex 10 p14_1 p14_2
private theorem p14_4:Covers state13 34 3 65 10:=
  checked 274 6800506843138554 rfl (by decide) (by unfold Allows; decide)
private theorem p14_5:Covers state13 34 11 65 17:=
  checked 301 17332262720653243 rfl (by decide) (by unfold Allows; decide)
private theorem p14_6:Covers state13 34 3 65 17:=
  byIndex 10 p14_4 p14_5
private theorem p14_7:Covers state13 1 3 65 17:=
  byTotal 33 p14_3 p14_6
private theorem p14_8:Covers state13 1 18 65 31:=
  checked 301 66951731441835110 rfl (by decide) (by unfold Allows; decide)
private theorem p14_9:Covers state13 1 3 65 31:=
  byIndex 17 p14_7 p14_8

theorem state13_cert:Certified (prefixPlan 20 7 607 120446009168261112) ∧ LowCertified (prefixPlan 20 7 607 120446009168261112):=
  ⟨p14_9,l14_1⟩


private def state14:=pref 21 7 59 29 11 114074995966614703
private theorem l15_1:LowCovers state14 1 2 59 29:=
  checkedLow 4179091319546518 rfl (by unfold Allows; decide)
private theorem p15_1:Covers state14 1 3 30 9:=
  checked 173 4977724500695869 rfl (by decide) (by unfold Allows; decide)
private theorem p15_2:Covers state14 1 10 30 16:=
  checked 283 8397334919002467 rfl (by decide) (by unfold Allows; decide)
private theorem p15_3:Covers state14 1 3 30 16:=
  byIndex 9 p15_1 p15_2
private theorem p15_4:Covers state14 31 3 59 9:=
  checked 277 5673187481914614 rfl (by decide) (by unfold Allows; decide)
private theorem p15_5:Covers state14 31 10 59 16:=
  checked 301 15083191841343241 rfl (by decide) (by unfold Allows; decide)
private theorem p15_6:Covers state14 31 3 59 16:=
  byIndex 9 p15_4 p15_5
private theorem p15_7:Covers state14 1 3 59 16:=
  byTotal 30 p15_3 p15_6
private theorem p15_8:Covers state14 1 17 59 29:=
  checked 303 49888952446668403 rfl (by decide) (by unfold Allows; decide)
private theorem p15_9:Covers state14 1 3 59 29:=
  byIndex 16 p15_7 p15_8

theorem state14_cert:Certified (prefixPlan 21 7 627 114074995966614703) ∧ LowCertified (prefixPlan 21 7 627 114074995966614703):=
  ⟨p15_9,l15_1⟩


private def state15:=pref 22 7 54 28 11 107703980703095660
private theorem l16_1:LowCovers state15 1 2 54 28:=
  checkedLow 3495221857218826 rfl (by unfold Allows; decide)
private theorem p16_1:Covers state15 1 3 27 15:=
  checked 193 11311723613138160 rfl (by decide) (by unfold Allows; decide)
private theorem p16_2:Covers state15 28 3 54 9:=
  checked 281 5101574463791393 rfl (by decide) (by unfold Allows; decide)
private theorem p16_3:Covers state15 28 10 54 15:=
  checked 304 13050011683888412 rfl (by decide) (by unfold Allows; decide)
private theorem p16_4:Covers state15 28 3 54 15:=
  byIndex 9 p16_2 p16_3
private theorem p16_5:Covers state15 1 3 54 15:=
  byTotal 27 p16_1 p16_4
private theorem p16_6:Covers state15 1 16 54 28:=
  checked 305 44201098331719717 rfl (by decide) (by unfold Allows; decide)
private theorem p16_7:Covers state15 1 3 54 28:=
  byIndex 15 p16_5 p16_6

theorem state15_cert:Certified (prefixPlan 22 7 650 107703980703095660) ∧ LowCertified (prefixPlan 22 7 650 107703980703095660):=
  ⟨p16_7,l16_1⟩


private def state16:=pref 23 7 48 26 10 101332963176659713
private theorem l17_1:LowCovers state16 1 2 48 26:=
  checkedLow 2622850328548701 rfl (by unfold Allows; decide)
private theorem p17_1:Covers state16 1 3 24 14:=
  checked 214 6270611243868362 rfl (by decide) (by unfold Allows; decide)
private theorem p17_2:Covers state16 25 3 48 14:=
  checked 285 8852359652463337 rfl (by decide) (by unfold Allows; decide)
private theorem p17_3:Covers state16 1 3 48 14:=
  byTotal 24 p17_1 p17_2
private theorem p17_4:Covers state16 1 15 48 26:=
  checked 308 31427913090885377 rfl (by decide) (by unfold Allows; decide)
private theorem p17_5:Covers state16 1 3 48 26:=
  byIndex 14 p17_3 p17_4

theorem state16_cert:Certified (prefixPlan 23 7 678 101332963176659713) ∧ LowCertified (prefixPlan 23 7 678 101332963176659713):=
  ⟨p17_5,l17_1⟩


private def state17:=pref 24 7 41 24 9 94961943176911696
private theorem l18_1:LowCovers state17 1 2 41 24:=
  checkedLow 1841790605885205 rfl (by unfold Allows; decide)
private theorem p18_1:Covers state17 1 3 41 13:=
  checked 234 9059527815979252 rfl (by decide) (by unfold Allows; decide)
private theorem p18_2:Covers state17 1 14 41 24:=
  checked 310 25235656491775937 rfl (by decide) (by unfold Allows; decide)
private theorem p18_3:Covers state17 1 3 41 24:=
  byIndex 13 p18_1 p18_2

theorem state17_cert:Certified (prefixPlan 24 7 714 94961943176911696) ∧ LowCertified (prefixPlan 24 7 714 94961943176911696):=
  ⟨p18_3,l18_1⟩


private def state18:=pref 25 7 33 22 9 88590920484105545
private theorem l19_1:LowCovers state18 1 2 33 22:=
  checkedLow 1169034679943152 rfl (by unfold Allows; decide)
private theorem p19_1:Covers state18 1 3 33 12:=
  checked 254 6281484379670578 rfl (by decide) (by unfold Allows; decide)
private theorem p19_2:Covers state18 1 13 33 22:=
  checked 314 15714588728262578 rfl (by decide) (by unfold Allows; decide)
private theorem p19_3:Covers state18 1 3 33 22:=
  byIndex 12 p19_1 p19_2

theorem state18_cert:Certified (prefixPlan 25 7 762 88590920484105545) ∧ LowCertified (prefixPlan 25 7 762 88590920484105545):=
  ⟨p19_3,l19_1⟩


private def state19:=pref 26 7 24 18 8 82219894869144302
private theorem l20_1:LowCovers state19 1 2 24 18:=
  checkedLow 525063287424141 rfl (by unfold Allows; decide)
private theorem p20_1:Covers state19 1 3 24 18:=
  checked 274 9594886278182247 rfl (by decide) (by unfold Allows; decide)

theorem state19_cert:Certified (prefixPlan 26 7 840 82219894869144302) ∧ LowCertified (prefixPlan 26 7 840 82219894869144302):=
  ⟨p20_1,l20_1⟩


private def state20:=pref 9 8 101 35 13 158737559437973346
private theorem l21_1:LowCovers state20 1 2 101 18:=
  checkedLow 3124632884912928 rfl (by unfold Allows; decide)
private theorem l21_2:LowCovers state20 1 19 101 35:=
  checkedLow 11536233461005387 rfl (by unfold Allows; decide)
private theorem l21_3:LowCovers state20 1 2 101 35:=
  lowIndex 18 l21_1 l21_2
private theorem p21_1:Covers state20 1 3 26 7:=
  checked 32 13274949735386480 rfl (by decide) (by unfold Allows; decide)
private theorem p21_2:Covers state20 1 8 26 11:=
  checked 216 3902718644023662 rfl (by decide) (by unfold Allows; decide)
private theorem p21_3:Covers state20 1 3 26 11:=
  byIndex 7 p21_1 p21_2
private theorem p21_4:Covers state20 27 3 51 11:=
  checked 218 7418511058751240 rfl (by decide) (by unfold Allows; decide)
private theorem p21_5:Covers state20 1 3 51 11:=
  byTotal 26 p21_3 p21_4
private theorem p21_6:Covers state20 1 12 51 19:=
  checked 254 23321172938704386 rfl (by decide) (by unfold Allows; decide)
private theorem p21_7:Covers state20 1 3 51 19:=
  byIndex 11 p21_5 p21_6
private theorem p21_8:Covers state20 52 3 101 11:=
  checked 261 11783599842982698 rfl (by decide) (by unfold Allows; decide)
private theorem p21_9:Covers state20 52 12 101 19:=
  checked 290 38311297147280261 rfl (by decide) (by unfold Allows; decide)
private theorem p21_10:Covers state20 52 3 101 19:=
  byIndex 11 p21_8 p21_9
private theorem p21_11:Covers state20 1 3 101 19:=
  byTotal 51 p21_7 p21_10
private theorem p21_12:Covers state20 1 20 51 35:=
  checked 285 73263013649951871 rfl (by decide) (by unfold Allows; decide)
private theorem p21_13:Covers state20 52 20 101 27:=
  checked 301 81075325857461057 rfl (by decide) (by unfold Allows; decide)
private theorem p21_14:Covers state20 52 28 101 35:=
  checked 308 124395453913945346 rfl (by decide) (by unfold Allows; decide)
private theorem p21_15:Covers state20 52 20 101 35:=
  byIndex 27 p21_13 p21_14
private theorem p21_16:Covers state20 1 20 101 35:=
  byTotal 51 p21_12 p21_15
private theorem p21_17:Covers state20 1 3 101 35:=
  byIndex 19 p21_11 p21_16

theorem state20_cert:Certified (prefixPlan 9 8 533 158737559437973346) ∧ LowCertified (prefixPlan 9 8 533 158737559437973346):=
  ⟨p21_17,l21_3⟩


private def state21:=pref 10 8 96 34 13 149268720662670542
private theorem l22_1:LowCovers state21 1 2 96 18:=
  checkedLow 2955829664296773 rfl (by unfold Allows; decide)
private theorem l22_2:LowCovers state21 1 19 96 34:=
  checkedLow 10280787362652085 rfl (by unfold Allows; decide)
private theorem l22_3:LowCovers state21 1 2 96 34:=
  lowIndex 18 l22_1 l22_2
private theorem p22_1:Covers state21 1 3 24 6:=
  checked 52 6489898881467216 rfl (by decide) (by unfold Allows; decide)
private theorem p22_2:Covers state21 1 7 24 10:=
  checked 208 3522052346395511 rfl (by decide) (by unfold Allows; decide)
private theorem p22_3:Covers state21 1 3 24 10:=
  byIndex 6 p22_1 p22_2
private theorem p22_4:Covers state21 25 3 48 10:=
  checked 221 6432178086772957 rfl (by decide) (by unfold Allows; decide)
private theorem p22_5:Covers state21 1 3 48 10:=
  byTotal 24 p22_3 p22_4
private theorem p22_6:Covers state21 1 11 48 18:=
  checked 253 21271990509677563 rfl (by decide) (by unfold Allows; decide)
private theorem p22_7:Covers state21 1 3 48 18:=
  byIndex 10 p22_5 p22_6
private theorem p22_8:Covers state21 49 3 96 10:=
  checked 263 10383618049781632 rfl (by decide) (by unfold Allows; decide)
private theorem p22_9:Covers state21 49 11 96 18:=
  checked 290 35106592518059404 rfl (by decide) (by unfold Allows; decide)
private theorem p22_10:Covers state21 49 3 96 18:=
  byIndex 10 p22_8 p22_9
private theorem p22_11:Covers state21 1 3 96 18:=
  byTotal 48 p22_7 p22_10
private theorem p22_12:Covers state21 1 19 48 34:=
  checked 286 67453399740833535 rfl (by decide) (by unfold Allows; decide)
private theorem p22_13:Covers state21 49 19 96 26:=
  checked 302 63689268867119019 rfl (by decide) (by unfold Allows; decide)
private theorem p22_14:Covers state21 49 27 96 34:=
  checked 308 115951675633341540 rfl (by decide) (by unfold Allows; decide)
private theorem p22_15:Covers state21 49 19 96 34:=
  byIndex 26 p22_13 p22_14
private theorem p22_16:Covers state21 1 19 96 34:=
  byTotal 48 p22_12 p22_15
private theorem p22_17:Covers state21 1 3 96 34:=
  byIndex 18 p22_11 p22_16

theorem state21_cert:Certified (prefixPlan 10 8 543 149268720662670542) ∧ LowCertified (prefixPlan 10 8 543 149268720662670542):=
  ⟨p22_17,l22_3⟩


private def state22:=pref 11 8 92 33 13 139799881419822922
private theorem l23_1:LowCovers state22 1 2 92 17:=
  checkedLow 2508423064929823 rfl (by unfold Allows; decide)
private theorem l23_2:LowCovers state22 1 18 92 33:=
  checkedLow 9237071077333167 rfl (by unfold Allows; decide)
private theorem l23_3:LowCovers state22 1 2 92 33:=
  lowIndex 17 l23_1 l23_2
private theorem p23_1:Covers state22 1 3 23 10:=
  checked 73 10617181865850087 rfl (by decide) (by unfold Allows; decide)
private theorem p23_2:Covers state22 24 3 46 10:=
  checked 226 6006689553793084 rfl (by decide) (by unfold Allows; decide)
private theorem p23_3:Covers state22 1 3 46 10:=
  byTotal 23 p23_1 p23_2
private theorem p23_4:Covers state22 1 11 46 18:=
  checked 258 19931390016786328 rfl (by decide) (by unfold Allows; decide)
private theorem p23_5:Covers state22 1 3 46 18:=
  byIndex 10 p23_3 p23_4
private theorem p23_6:Covers state22 47 3 92 10:=
  checked 266 9816693460035566 rfl (by decide) (by unfold Allows; decide)
private theorem p23_7:Covers state22 47 11 92 18:=
  checked 292 33366303980110033 rfl (by decide) (by unfold Allows; decide)
private theorem p23_8:Covers state22 47 3 92 18:=
  byIndex 10 p23_6 p23_7
private theorem p23_9:Covers state22 1 3 92 18:=
  byTotal 46 p23_5 p23_8
private theorem p23_10:Covers state22 1 19 46 33:=
  checked 289 62549703933442602 rfl (by decide) (by unfold Allows; decide)
private theorem p23_11:Covers state22 47 19 92 26:=
  checked 304 60551659212051155 rfl (by decide) (by unfold Allows; decide)
private theorem p23_12:Covers state22 47 27 92 33:=
  checked 310 108013638478087537 rfl (by decide) (by unfold Allows; decide)
private theorem p23_13:Covers state22 47 19 92 33:=
  byIndex 26 p23_11 p23_12
private theorem p23_14:Covers state22 1 19 92 33:=
  byTotal 46 p23_10 p23_13
private theorem p23_15:Covers state22 1 3 92 33:=
  byIndex 18 p23_9 p23_14

theorem state22_cert:Certified (prefixPlan 11 8 554 139799881419822922) ∧ LowCertified (prefixPlan 11 8 554 139799881419822922):=
  ⟨p23_15,l23_3⟩


private def state23:=pref 12 8 88 32 13 130331041611246077
private theorem l24_1:LowCovers state23 1 2 88 17:=
  checkedLow 2389050282480395 rfl (by unfold Allows; decide)
private theorem l24_2:LowCovers state23 1 18 88 32:=
  checkedLow 8265289317451832 rfl (by unfold Allows; decide)
private theorem l24_3:LowCovers state23 1 2 88 32:=
  lowIndex 17 l24_1 l24_2
private theorem p24_1:Covers state23 1 3 22 10:=
  checked 93 7823160985402972 rfl (by decide) (by unfold Allows; decide)
private theorem p24_2:Covers state23 23 3 44 10:=
  checked 232 5573273607956916 rfl (by decide) (by unfold Allows; decide)
private theorem p24_3:Covers state23 1 3 44 10:=
  byTotal 22 p24_1 p24_2
private theorem p24_4:Covers state23 1 11 44 17:=
  checked 264 13875296034804850 rfl (by decide) (by unfold Allows; decide)
private theorem p24_5:Covers state23 1 3 44 17:=
  byIndex 10 p24_3 p24_4
private theorem p24_6:Covers state23 45 3 88 10:=
  checked 269 9264078796712924 rfl (by decide) (by unfold Allows; decide)
private theorem p24_7:Covers state23 45 11 88 17:=
  checked 294 23790104231037188 rfl (by decide) (by unfold Allows; decide)
private theorem p24_8:Covers state23 45 3 88 17:=
  byIndex 10 p24_6 p24_7
private theorem p24_9:Covers state23 1 3 88 17:=
  byTotal 44 p24_5 p24_8
private theorem p24_10:Covers state23 1 18 44 32:=
  checked 291 50716113130181582 rfl (by decide) (by unfold Allows; decide)
private theorem p24_11:Covers state23 45 18 88 25:=
  checked 304 56360685089390560 rfl (by decide) (by unfold Allows; decide)
private theorem p24_12:Covers state23 45 26 88 32:=
  checked 311 88338523119767504 rfl (by decide) (by unfold Allows; decide)
private theorem p24_13:Covers state23 45 18 88 32:=
  byIndex 25 p24_11 p24_12
private theorem p24_14:Covers state23 1 18 88 32:=
  byTotal 44 p24_10 p24_13
private theorem p24_15:Covers state23 1 3 88 32:=
  byIndex 17 p24_9 p24_14

theorem state23_cert:Certified (prefixPlan 12 8 566 130331041611246077) ∧ LowCertified (prefixPlan 12 8 566 130331041611246077):=
  ⟨p24_15,l24_3⟩


private def state24:=pref 13 8 84 31 12 120862201129404698
private theorem l25_1:LowCovers state24 1 2 84 31:=
  checkedLow 7362909366205132 rfl (by unfold Allows; decide)
private theorem p25_1:Covers state24 1 3 42 10:=
  byTotal 21 (checked 113 6049175979979549 rfl (by decide) (by unfold Allows; decide)) (checked 238 5163527960136678 rfl (by decide) (by unfold Allows; decide))
private theorem p25_2:Covers state24 1 11 42 17:=
  checked 270 12898682917872805 rfl (by decide) (by unfold Allows; decide)
private theorem p25_3:Covers state24 1 3 42 17:=
  byIndex 10 p25_1 p25_2
private theorem p25_4:Covers state24 43 3 84 10:=
  checked 272 8725295289041176 rfl (by decide) (by unfold Allows; decide)
private theorem p25_5:Covers state24 43 11 84 17:=
  checked 297 22429277793734366 rfl (by decide) (by unfold Allows; decide)
private theorem p25_6:Covers state24 43 3 84 17:=
  byIndex 10 p25_4 p25_5
private theorem p25_7:Covers state24 1 3 84 17:=
  byTotal 42 p25_3 p25_6
private theorem p25_8:Covers state24 1 18 42 31:=
  checked 294 46772949514967177 rfl (by decide) (by unfold Allows; decide)
private theorem p25_9:Covers state24 43 18 84 24:=
  checked 306 51899730670026545 rfl (by decide) (by unfold Allows; decide)
private theorem p25_10:Covers state24 43 25 84 31:=
  checked 312 82158426340792610 rfl (by decide) (by unfold Allows; decide)
private theorem p25_11:Covers state24 43 18 84 31:=
  byIndex 24 p25_9 p25_10
private theorem p25_12:Covers state24 1 18 84 31:=
  byTotal 42 p25_8 p25_11
private theorem p25_13:Covers state24 1 3 84 31:=
  byIndex 17 p25_7 p25_12

theorem state24_cert:Certified (prefixPlan 13 8 578 120862201129404698) ∧ LowCertified (prefixPlan 13 8 578 120862201129404698):=
  ⟨p25_13,l25_1⟩


private def state25:=pref 14 8 79 30 12 111393359857412582
private theorem l26_1:LowCovers state25 1 2 79 30:=
  checkedLow 6427814012857386 rfl (by unfold Allows; decide)
private theorem p26_1:Covers state25 1 3 40 9:=
  checked 133 8818980121835133 rfl (by decide) (by unfold Allows; decide)
private theorem p26_2:Covers state25 1 10 40 16:=
  checked 270 11773490329431052 rfl (by decide) (by unfold Allows; decide)
private theorem p26_3:Covers state25 1 3 40 16:=
  byIndex 9 p26_1 p26_2
private theorem p26_4:Covers state25 41 3 79 9:=
  checked 276 7508313118210469 rfl (by decide) (by unfold Allows; decide)
private theorem p26_5:Covers state25 41 10 79 16:=
  checked 298 20147151818603922 rfl (by decide) (by unfold Allows; decide)
private theorem p26_6:Covers state25 41 3 79 16:=
  byIndex 9 p26_4 p26_5
private theorem p26_7:Covers state25 1 3 79 16:=
  byTotal 40 p26_3 p26_6
private theorem p26_8:Covers state25 1 17 40 30:=
  checked 296 43189030062336945 rfl (by decide) (by unfold Allows; decide)
private theorem p26_9:Covers state25 41 17 79 23:=
  checked 307 39368317151903403 rfl (by decide) (by unfold Allows; decide)
private theorem p26_10:Covers state25 41 24 79 30:=
  checked 313 75304049362379295 rfl (by decide) (by unfold Allows; decide)
private theorem p26_11:Covers state25 41 17 79 30:=
  byIndex 23 p26_9 p26_10
private theorem p26_12:Covers state25 1 17 79 30:=
  byTotal 40 p26_8 p26_11
private theorem p26_13:Covers state25 1 3 79 30:=
  byIndex 16 p26_7 p26_12

theorem state25_cert:Certified (prefixPlan 14 8 593 111393359857412582) ∧ LowCertified (prefixPlan 14 8 593 111393359857412582):=
  ⟨p26_13,l26_1⟩


private def state26:=pref 15 8 74 29 12 101924517669032630
private theorem l27_1:LowCovers state26 1 2 74 29:=
  checkedLow 5570678998538293 rfl (by unfold Allows; decide)
private theorem p27_1:Covers state26 1 3 37 9:=
  checked 153 6992190880595161 rfl (by decide) (by unfold Allows; decide)
private theorem p27_2:Covers state26 1 10 37 16:=
  checked 276 10623905043337249 rfl (by decide) (by unfold Allows; decide)
private theorem p27_3:Covers state26 1 3 37 16:=
  byIndex 9 p27_1 p27_2
private theorem p27_4:Covers state26 38 3 74 9:=
  checked 279 6942146487467989 rfl (by decide) (by unfold Allows; decide)
private theorem p27_5:Covers state26 38 10 74 16:=
  checked 300 18723091465462094 rfl (by decide) (by unfold Allows; decide)
private theorem p27_6:Covers state26 38 3 74 16:=
  byIndex 9 p27_4 p27_5
private theorem p27_7:Covers state26 1 3 74 16:=
  byTotal 37 p27_3 p27_6
private theorem p27_8:Covers state26 1 17 37 29:=
  checked 299 33284726032330834 rfl (by decide) (by unfold Allows; decide)
private theorem p27_9:Covers state26 38 17 74 23:=
  checked 309 36603156536383950 rfl (by decide) (by unfold Allows; decide)
private theorem p27_10:Covers state26 38 24 74 29:=
  checked 315 59186812177221853 rfl (by decide) (by unfold Allows; decide)
private theorem p27_11:Covers state26 38 17 74 29:=
  byIndex 23 p27_9 p27_10
private theorem p27_12:Covers state26 1 17 74 29:=
  byTotal 37 p27_8 p27_11
private theorem p27_13:Covers state26 1 3 74 29:=
  byIndex 16 p27_7 p27_12

theorem state26_cert:Certified (prefixPlan 15 8 608 101924517669032630) ∧ LowCertified (prefixPlan 15 8 608 101924517669032630):=
  ⟨p27_13,l27_1⟩


private def state27:=pref 16 8 69 28 11 92455674428676843
private theorem l28_1:LowCovers state27 1 2 69 28:=
  checkedLow 4788247973072641 rfl (by unfold Allows; decide)
private theorem p28_1:Covers state27 1 3 35 9:=
  checked 173 5767128427670964 rfl (by decide) (by unfold Allows; decide)
private theorem p28_2:Covers state27 1 10 35 15:=
  checked 283 9330964474919948 rfl (by decide) (by unfold Allows; decide)
private theorem p28_3:Covers state27 1 3 35 15:=
  byIndex 9 p28_1 p28_2
private theorem p28_4:Covers state27 36 3 69 9:=
  checked 283 6362813554458171 rfl (by decide) (by unfold Allows; decide)
private theorem p28_5:Covers state27 36 10 69 15:=
  checked 303 16511340828871478 rfl (by decide) (by unfold Allows; decide)
private theorem p28_6:Covers state27 36 3 69 15:=
  byIndex 9 p28_4 p28_5
private theorem p28_7:Covers state27 1 3 69 15:=
  byTotal 35 p28_3 p28_6
private theorem p28_8:Covers state27 1 16 35 28:=
  checked 301 30472775726470586 rfl (by decide) (by unfold Allows; decide)
private theorem p28_9:Covers state27 36 16 69 22:=
  checked 311 32851121417036536 rfl (by decide) (by unfold Allows; decide)
private theorem p28_10:Covers state27 36 23 69 28:=
  checked 316 53690454048957210 rfl (by decide) (by unfold Allows; decide)
private theorem p28_11:Covers state27 36 16 69 28:=
  byIndex 22 p28_9 p28_10
private theorem p28_12:Covers state27 1 16 69 28:=
  byTotal 35 p28_8 p28_11
private theorem p28_13:Covers state27 1 3 69 28:=
  byIndex 15 p28_7 p28_12

theorem state27_cert:Certified (prefixPlan 16 8 626 92455674428676843) ∧ LowCertified (prefixPlan 16 8 626 92455674428676843):=
  ⟨p28_13,l28_1⟩


private def state28:=pref 17 8 64 26 11 82986829991406331
private theorem l29_1:LowCovers state28 1 2 64 26:=
  checkedLow 3803391651388109 rfl (by unfold Allows; decide)
private theorem p29_1:Covers state28 1 3 32 14:=
  checked 193 9352075563628747 rfl (by decide) (by unfold Allows; decide)
private theorem p29_2:Covers state28 33 3 64 8:=
  checked 286 3138467237772054 rfl (by decide) (by unfold Allows; decide)
private theorem p29_3:Covers state28 33 9 64 14:=
  checked 304 10771187250584135 rfl (by decide) (by unfold Allows; decide)
private theorem p29_4:Covers state28 33 3 64 14:=
  byIndex 8 p29_2 p29_3
private theorem p29_5:Covers state28 1 3 64 14:=
  byTotal 32 p29_1 p29_4
private theorem p29_6:Covers state28 1 15 64 26:=
  checked 303 42398628347451143 rfl (by decide) (by unfold Allows; decide)
private theorem p29_7:Covers state28 1 3 64 26:=
  byIndex 14 p29_5 p29_6

theorem state28_cert:Certified (prefixPlan 17 8 647 82986829991406331) ∧ LowCertified (prefixPlan 17 8 647 82986829991406331):=
  ⟨p29_7,l29_1⟩


private def state29:=pref 18 8 59 25 10 73517984202931304
private theorem l30_1:LowCovers state29 1 2 59 25:=
  checkedLow 3196298803913514 rfl (by unfold Allows; decide)
private theorem p30_1:Covers state29 1 3 30 14:=
  checked 214 7794115550507024 rfl (by decide) (by unfold Allows; decide)
private theorem p30_2:Covers state29 31 3 59 8:=
  checked 291 2831458530997365 rfl (by decide) (by unfold Allows; decide)
private theorem p30_3:Covers state29 31 9 59 14:=
  checked 308 9771840181562425 rfl (by decide) (by unfold Allows; decide)
private theorem p30_4:Covers state29 31 3 59 14:=
  byIndex 8 p30_2 p30_3
private theorem p30_5:Covers state29 1 3 59 14:=
  byTotal 30 p30_1 p30_4
private theorem p30_6:Covers state29 1 15 59 25:=
  checked 308 37320071600694919 rfl (by decide) (by unfold Allows; decide)
private theorem p30_7:Covers state29 1 3 59 25:=
  byIndex 14 p30_5 p30_6

theorem state29_cert:Certified (prefixPlan 18 8 670 73517984202931304) ∧ LowCertified (prefixPlan 18 8 670 73517984202931304):=
  ⟨p30_7,l30_1⟩


private def state30:=pref 19 8 53 23 10 64049136899611077
private theorem l31_1:LowCovers state30 1 2 53 23:=
  checkedLow 2395374904264003 rfl (by unfold Allows; decide)
private theorem p31_1:Covers state30 1 3 27 13:=
  checked 234 6015673505155744 rfl (by decide) (by unfold Allows; decide)
private theorem p31_2:Covers state30 28 3 53 8:=
  checked 296 2489586983505432 rfl (by decide) (by unfold Allows; decide)
private theorem p31_3:Covers state30 28 9 53 13:=
  checked 311 8241857612017298 rfl (by decide) (by unfold Allows; decide)
private theorem p31_4:Covers state30 28 3 53 13:=
  byIndex 8 p31_2 p31_3
private theorem p31_5:Covers state30 1 3 53 13:=
  byTotal 27 p31_1 p31_4
private theorem p31_6:Covers state30 1 14 53 23:=
  checked 310 26198309030631708 rfl (by decide) (by unfold Allows; decide)
private theorem p31_7:Covers state30 1 3 53 23:=
  byIndex 13 p31_5 p31_6

theorem state30_cert:Certified (prefixPlan 19 8 699 64049136899611077) ∧ LowCertified (prefixPlan 19 8 699 64049136899611077):=
  ⟨p31_7,l31_1⟩


private def state31:=pref 20 8 47 21 9 54580287908454068
private theorem l32_1:LowCovers state31 1 2 47 21:=
  checkedLow 1739892401196426 rfl (by unfold Allows; decide)
private theorem p32_1:Covers state31 1 3 24 12:=
  checked 254 4605841953203887 rfl (by decide) (by unfold Allows; decide)
private theorem p32_2:Covers state31 25 3 47 12:=
  checked 301 7208802342245026 rfl (by decide) (by unfold Allows; decide)
private theorem p32_3:Covers state31 1 3 47 12:=
  byTotal 24 p32_1 p32_2
private theorem p32_4:Covers state31 1 13 47 21:=
  checked 314 21521479855955972 rfl (by decide) (by unfold Allows; decide)
private theorem p32_5:Covers state31 1 3 47 21:=
  byIndex 12 p32_3 p32_4

theorem state31_cert:Certified (prefixPlan 20 8 734 54580287908454068) ∧ LowCertified (prefixPlan 20 8 734 54580287908454068):=
  ⟨p32_5,l32_1⟩


private def state32:=pref 21 8 39 19 8 45111437047117800
private theorem l33_1:LowCovers state32 1 2 39 19:=
  checkedLow 1139540019748993 rfl (by unfold Allows; decide)
private theorem p33_1:Covers state32 1 3 39 11:=
  checked 274 4290707503799320 rfl (by decide) (by unfold Allows; decide)
private theorem p33_2:Covers state32 1 12 39 19:=
  checked 317 13386723043272559 rfl (by decide) (by unfold Allows; decide)
private theorem p33_3:Covers state32 1 3 39 19:=
  byIndex 11 p33_1 p33_2

theorem state32_cert:Certified (prefixPlan 21 8 781 45111437047117800) ∧ LowCertified (prefixPlan 21 8 781 45111437047117800):=
  ⟨p33_3,l33_1⟩


private def state33:=pref 22 8 31 16 8 35642584123908898
private theorem l34_1:LowCovers state33 1 2 31 16:=
  checkedLow 616348415237435 rfl (by unfold Allows; decide)
private theorem p34_1:Covers state33 1 3 31 9:=
  checked 294 2732268337833510 rfl (by decide) (by unfold Allows; decide)
private theorem p34_2:Covers state33 1 10 31 16:=
  checked 321 7281401061913011 rfl (by decide) (by unfold Allows; decide)
private theorem p34_3:Covers state33 1 3 31 16:=
  byIndex 9 p34_1 p34_2

theorem state33_cert:Certified (prefixPlan 22 8 850 35642584123908898) ∧ LowCertified (prefixPlan 22 8 850 35642584123908898):=
  ⟨p34_3,l34_1⟩


private def state34:=pref 7 9 95 29 12 145963264337629390
private theorem l35_1:LowCovers state34 1 2 95 29:=
  checkedLow 7518901749126778 rfl (by unfold Allows; decide)
private theorem p35_1:Covers state34 1 3 24 9:=
  checked 93 7924809287755207 rfl (by decide) (by unfold Allows; decide)
private theorem p35_2:Covers state34 25 3 48 9:=
  checked 237 5456337101501609 rfl (by decide) (by unfold Allows; decide)
private theorem p35_3:Covers state34 1 3 48 9:=
  byTotal 24 p35_1 p35_2
private theorem p35_4:Covers state34 1 10 48 16:=
  checked 257 14833711360470076 rfl (by decide) (by unfold Allows; decide)
private theorem p35_5:Covers state34 1 3 48 16:=
  byIndex 9 p35_3 p35_4
private theorem p35_6:Covers state34 49 3 95 9:=
  checked 273 8985733783986279 rfl (by decide) (by unfold Allows; decide)
private theorem p35_7:Covers state34 49 10 95 16:=
  checked 294 24211592518173857 rfl (by decide) (by unfold Allows; decide)
private theorem p35_8:Covers state34 49 3 95 16:=
  byIndex 9 p35_6 p35_7
private theorem p35_9:Covers state34 1 3 95 16:=
  byTotal 48 p35_5 p35_8
private theorem p35_10:Covers state34 1 17 95 29:=
  checked 288 83537184393699929 rfl (by decide) (by unfold Allows; decide)
private theorem p35_11:Covers state34 1 3 95 29:=
  byIndex 16 p35_9 p35_10

theorem state34_cert:Certified (prefixPlan 7 9 579 145963264337629390) ∧ LowCertified (prefixPlan 7 9 579 145963264337629390):=
  ⟨p35_11,l35_1⟩


private def state35:=pref 8 9 91 28 12 132410004785226816
private theorem l36_1:LowCovers state35 1 2 91 28:=
  checkedLow 6684686276324903 rfl (by unfold Allows; decide)
private theorem p36_1:Covers state35 1 3 46 9:=
  checked 113 12053743266127836 rfl (by decide) (by unfold Allows; decide)
private theorem p36_2:Covers state35 1 10 46 15:=
  checked 264 13179651681386886 rfl (by decide) (by unfold Allows; decide)
private theorem p36_3:Covers state35 1 3 46 15:=
  byIndex 9 p36_1 p36_2
private theorem p36_4:Covers state35 47 3 91 9:=
  checked 276 8493921992536858 rfl (by decide) (by unfold Allows; decide)
private theorem p36_5:Covers state35 47 10 91 15:=
  checked 297 21922662304070448 rfl (by decide) (by unfold Allows; decide)
private theorem p36_6:Covers state35 47 3 91 15:=
  byIndex 9 p36_4 p36_5
private theorem p36_7:Covers state35 1 3 91 15:=
  byTotal 46 p36_3 p36_6
private theorem p36_8:Covers state35 1 16 46 28:=
  checked 289 41859351250246652 rfl (by decide) (by unfold Allows; decide)
private theorem p36_9:Covers state35 47 16 91 28:=
  checked 305 72902540846448069 rfl (by decide) (by unfold Allows; decide)
private theorem p36_10:Covers state35 1 16 91 28:=
  byTotal 46 p36_8 p36_9
private theorem p36_11:Covers state35 1 3 91 28:=
  byIndex 15 p36_7 p36_10

theorem state35_cert:Certified (prefixPlan 8 9 592 132410004785226816) ∧ LowCertified (prefixPlan 8 9 592 132410004785226816):=
  ⟨p36_11,l36_1⟩


private def state36:=pref 9 9 86 27 12 119168802338558696
private theorem l37_1:LowCovers state36 1 2 86 27:=
  checkedLow 5834452574998446 rfl (by unfold Allows; decide)
private theorem p37_1:Covers state36 1 3 43 9:=
  checked 133 9424521026580127 rfl (by decide) (by unfold Allows; decide)
private theorem p37_2:Covers state36 1 10 43 15:=
  checked 270 12019666371400929 rfl (by decide) (by unfold Allows; decide)
private theorem p37_3:Covers state36 1 3 43 15:=
  byIndex 9 p37_1 p37_2
private theorem p37_4:Covers state36 44 3 86 9:=
  checked 279 7923791014451995 rfl (by decide) (by unfold Allows; decide)
private theorem p37_5:Covers state36 44 10 86 15:=
  checked 299 20560140174010063 rfl (by decide) (by unfold Allows; decide)
private theorem p37_6:Covers state36 44 3 86 15:=
  byIndex 9 p37_4 p37_5
private theorem p37_7:Covers state36 1 3 86 15:=
  byTotal 43 p37_3 p37_6
private theorem p37_8:Covers state36 1 16 86 27:=
  byTotal 43 (checked 293 37672332241719525 rfl (by decide) (by unfold Allows; decide)) (checked 307 66743096709979245 rfl (by decide) (by unfold Allows; decide))
private theorem p37_9:Covers state36 1 3 86 27:=
  byIndex 15 p37_7 p37_8

theorem state36_cert:Certified (prefixPlan 9 9 607 119168802338558696) ∧ LowCertified (prefixPlan 9 9 607 119168802338558696):=
  ⟨p37_9,l37_1⟩


private def state37:=pref 10 9 82 26 11 105927827218420708
private theorem l38_1:LowCovers state37 1 2 82 26:=
  checkedLow 5131500639582443 rfl (by unfold Allows; decide)
private theorem p38_1:Covers state37 1 3 41 8:=
  checked 153 4112513392174488 rfl (by decide) (by unfold Allows; decide)
private theorem p38_2:Covers state37 1 9 41 14:=
  checked 270 8034391139806131 rfl (by decide) (by unfold Allows; decide)
private theorem p38_3:Covers state37 1 3 41 14:=
  byIndex 8 p38_1 p38_2
private theorem p38_4:Covers state37 42 3 82 8:=
  checked 282 4016117930903514 rfl (by decide) (by unfold Allows; decide)
private theorem p38_5:Covers state37 42 9 82 14:=
  checked 300 13777812458655486 rfl (by decide) (by unfold Allows; decide)
private theorem p38_6:Covers state37 42 3 82 14:=
  byIndex 8 p38_4 p38_5
private theorem p38_7:Covers state37 1 3 82 14:=
  byTotal 41 p38_3 p38_6
private theorem p38_8:Covers state37 1 15 82 26:=
  checked 295 55350855445491139 rfl (by decide) (by unfold Allows; decide)
private theorem p38_9:Covers state37 1 3 82 26:=
  byIndex 14 p38_7 p38_8

theorem state37_cert:Certified (prefixPlan 10 9 623 105927827218420708) ∧ LowCertified (prefixPlan 10 9 623 105927827218420708):=
  ⟨p38_9,l38_1⟩


private def state38:=pref 11 9 77 25 11 92686851630737905
private theorem l39_1:LowCovers state38 1 2 77 25:=
  checkedLow 4419159317043156 rfl (by unfold Allows; decide)
private theorem p39_1:Covers state38 1 3 39 8:=
  checked 173 3407346623304145 rfl (by decide) (by unfold Allows; decide)
private theorem p39_2:Covers state38 1 9 39 14:=
  checked 277 7414243156861779 rfl (by decide) (by unfold Allows; decide)
private theorem p39_3:Covers state38 1 3 39 14:=
  byIndex 8 p39_1 p39_2
private theorem p39_4:Covers state38 40 3 77 8:=
  checked 286 3706069323758507 rfl (by decide) (by unfold Allows; decide)
private theorem p39_5:Covers state38 40 9 77 14:=
  checked 303 12785353768650674 rfl (by decide) (by unfold Allows; decide)
private theorem p39_6:Covers state38 40 3 77 14:=
  byIndex 8 p39_4 p39_5
private theorem p39_7:Covers state38 1 3 77 14:=
  byTotal 39 p39_3 p39_6
private theorem p39_8:Covers state38 1 15 77 25:=
  checked 299 49823523438249306 rfl (by decide) (by unfold Allows; decide)
private theorem p39_9:Covers state38 1 3 77 25:=
  byIndex 14 p39_7 p39_8

theorem state38_cert:Certified (prefixPlan 11 9 641 92686851630737905) ∧ LowCertified (prefixPlan 11 9 641 92686851630737905):=
  ⟨p39_9,l39_1⟩


private def state39:=pref 12 9 72 23 10 79445875477325876
private theorem l40_1:LowCovers state39 1 2 72 23:=
  checkedLow 3477729921504072 rfl (by unfold Allows; decide)
private theorem p40_1:Covers state39 1 3 36 13:=
  checked 193 9923233567539847 rfl (by decide) (by unfold Allows; decide)
private theorem p40_2:Covers state39 37 3 72 8:=
  checked 290 3406075894333206 rfl (by decide) (by unfold Allows; decide)
private theorem p40_3:Covers state39 37 9 72 13:=
  checked 306 11221081550292166 rfl (by decide) (by unfold Allows; decide)
private theorem p40_4:Covers state39 37 3 72 13:=
  byIndex 8 p40_2 p40_3
private theorem p40_5:Covers state39 1 3 72 13:=
  byTotal 36 p40_1 p40_4
private theorem p40_6:Covers state39 1 14 72 23:=
  checked 301 36359755398696561 rfl (by decide) (by unfold Allows; decide)
private theorem p40_7:Covers state39 1 3 72 23:=
  byIndex 13 p40_5 p40_6

theorem state39_cert:Certified (prefixPlan 12 9 661 79445875477325876) ∧ LowCertified (prefixPlan 12 9 661 79445875477325876):=
  ⟨p40_7,l40_1⟩


private def state40:=pref 13 9 67 22 10 66204898650649313
private theorem l41_1:LowCovers state40 1 2 67 22:=
  checkedLow 2931681359802470 rfl (by unfold Allows; decide)
private theorem p41_1:Covers state40 1 3 34 12:=
  checked 214 7888054439590139 rfl (by decide) (by unfold Allows; decide)
private theorem p41_2:Covers state40 35 3 67 7:=
  checked 295 2823007039731313 rfl (by decide) (by unfold Allows; decide)
private theorem p41_3:Covers state40 35 8 67 12:=
  checked 307 9853693255928732 rfl (by decide) (by unfold Allows; decide)
private theorem p41_4:Covers state40 35 3 67 12:=
  byIndex 7 p41_2 p41_3
private theorem p41_5:Covers state40 1 3 67 12:=
  byTotal 34 p41_1 p41_4
private theorem p41_6:Covers state40 1 13 67 22:=
  checked 304 32455590792283976 rfl (by decide) (by unfold Allows; decide)
private theorem p41_7:Covers state40 1 3 67 22:=
  byIndex 12 p41_5 p41_6

theorem state40_cert:Certified (prefixPlan 13 9 685 66204898650649313) ∧ LowCertified (prefixPlan 13 9 685 66204898650649313):=
  ⟨p41_7,l41_1⟩


private def state41:=pref 14 9 61 20 9 52963921033822014
private theorem l42_1:LowCovers state41 1 2 61 20:=
  checkedLow 2181594931597409 rfl (by unfold Allows; decide)
private theorem p42_1:Covers state41 1 3 61 11:=
  byTotal 31 (checked 234 4120921962876886 rfl (by decide) (by unfold Allows; decide)) (checked 299 5934556172250763 rfl (by decide) (by unfold Allows; decide))
private theorem p42_2:Covers state41 1 12 61 20:=
  checked 307 22178842404325210 rfl (by decide) (by unfold Allows; decide)
private theorem p42_3:Covers state41 1 3 61 20:=
  byIndex 11 p42_1 p42_2

theorem state41_cert:Certified (prefixPlan 14 9 714 52963921033822014) ∧ LowCertified (prefixPlan 14 9 714 52963921033822014):=
  ⟨p42_3,l42_1⟩


private def state42:=pref 15 9 55 18 9 39722942500606877
private theorem l43_1:LowCovers state42 1 2 55 18:=
  checkedLow 1571643255244302 rfl (by unfold Allows; decide)
private theorem p43_1:Covers state42 1 3 55 10:=
  checked 254 6109173513676554 rfl (by decide) (by unfold Allows; decide)
private theorem p43_2:Covers state42 1 11 55 18:=
  checked 310 18418412049112863 rfl (by decide) (by unfold Allows; decide)
private theorem p43_3:Covers state42 1 3 55 18:=
  byIndex 10 p43_1 p43_2

theorem state42_cert:Certified (prefixPlan 15 9 748 39722942500606877) ∧ LowCertified (prefixPlan 15 9 748 39722942500606877):=
  ⟨p43_3,l43_1⟩


private def state43:=pref 16 9 48 16 8 26481962915415907
private theorem l44_1:LowCovers state43 1 2 48 16:=
  checkedLow 1061186705072176 rfl (by unfold Allows; decide)
private theorem p44_1:Covers state43 1 3 48 9:=
  checked 274 4536379723093328 rfl (by decide) (by unfold Allows; decide)
private theorem p44_2:Covers state43 1 10 48 16:=
  checked 314 11397427379514844 rfl (by decide) (by unfold Allows; decide)
private theorem p44_3:Covers state43 1 3 48 16:=
  byIndex 9 p44_1 p44_2

theorem state43_cert:Certified (prefixPlan 16 9 794 26481962915415907) ∧ LowCertified (prefixPlan 16 9 794 26481962915415907):=
  ⟨p44_3,l44_1⟩


private def state44:=pref 17 9 40 14 7 13240982133310211
private theorem l45_1:LowCovers state44 1 2 40 14:=
  checkedLow 655639137839525 rfl (by unfold Allows; decide)
private theorem p45_1:Covers state44 1 3 40 8:=
  checked 294 1859358043753723 rfl (by decide) (by unfold Allows; decide)
private theorem p45_2:Covers state44 1 9 40 14:=
  checked 319 6291887624650980 rfl (by decide) (by unfold Allows; decide)
private theorem p45_3:Covers state44 1 3 40 14:=
  byIndex 8 p45_1 p45_2

theorem state44_cert:Certified (prefixPlan 17 9 859 13240982133310211) ∧ LowCertified (prefixPlan 17 9 859 13240982133310211):=
  ⟨p45_3,l45_1⟩


private def state45:=pref 6 10 82 20 10 133787664815432592
private theorem l46_1:LowCovers state45 1 2 82 20:=
  checkedLow 3070297596459638 rfl (by unfold Allows; decide)
private theorem p46_1:Covers state45 1 3 41 11:=
  checked 173 7641873526399154 rfl (by decide) (by unfold Allows; decide)
private theorem p46_2:Covers state45 1 12 41 20:=
  checked 291 16492938405522145 rfl (by decide) (by unfold Allows; decide)
private theorem p46_3:Covers state45 1 3 41 20:=
  byIndex 11 p46_1 p46_2
private theorem p46_4:Covers state45 42 3 82 11:=
  checked 288 8192892832911716 rfl (by decide) (by unfold Allows; decide)
private theorem p46_5:Covers state45 42 12 82 20:=
  checked 308 29124981109467498 rfl (by decide) (by unfold Allows; decide)
private theorem p46_6:Covers state45 42 3 82 20:=
  byIndex 11 p46_4 p46_5
private theorem p46_7:Covers state45 1 3 82 20:=
  byTotal 41 p46_3 p46_6

theorem state45_cert:Certified (prefixPlan 6 10 675 133787664815432592) ∧ LowCertified (prefixPlan 6 10 675 133787664815432592):=
  ⟨p46_7,l46_1⟩


private def state46:=pref 7 10 77 19 10 109309095396715821
private theorem l47_1:LowCovers state46 1 2 77 19:=
  checkedLow 2580473562560403 rfl (by unfold Allows; decide)
private theorem p47_1:Covers state46 1 3 39 11:=
  checked 193 6417173044933483 rfl (by decide) (by unfold Allows; decide)
private theorem p47_2:Covers state46 1 12 39 19:=
  checked 296 14845333281923977 rfl (by decide) (by unfold Allows; decide)
private theorem p47_3:Covers state46 1 3 39 19:=
  byIndex 11 p47_1 p47_2
private theorem p47_4:Covers state46 40 3 77 11:=
  checked 292 7565897390082964 rfl (by decide) (by unfold Allows; decide)
private theorem p47_5:Covers state46 40 12 77 19:=
  checked 311 26110396397510277 rfl (by decide) (by unfold Allows; decide)
private theorem p47_6:Covers state46 40 3 77 19:=
  byIndex 11 p47_4 p47_5
private theorem p47_7:Covers state46 1 3 77 19:=
  byTotal 39 p47_3 p47_6

theorem state46_cert:Certified (prefixPlan 7 10 699 109309095396715821) ∧ LowCertified (prefixPlan 7 10 699 109309095396715821):=
  ⟨p47_7,l47_1⟩


private def state47:=pref 8 10 71 17 9 89419501185388469
private theorem l48_1:LowCovers state47 1 2 71 17:=
  checkedLow 1881715957070326 rfl (by unfold Allows; decide)
private theorem p48_1:Covers state47 1 3 36 17:=
  checked 214 14425121783304071 rfl (by decide) (by unfold Allows; decide)
private theorem p48_2:Covers state47 37 3 71 10:=
  checked 296 6420724550870767 rfl (by decide) (by unfold Allows; decide)
private theorem p48_3:Covers state47 37 11 71 17:=
  checked 312 17339791470979938 rfl (by decide) (by unfold Allows; decide)
private theorem p48_4:Covers state47 37 3 71 17:=
  byIndex 10 p48_2 p48_3
private theorem p48_5:Covers state47 1 3 71 17:=
  byTotal 36 p48_1 p48_4

theorem state47_cert:Certified (prefixPlan 8 10 729 89419501185388469) ∧ LowCertified (prefixPlan 8 10 729 89419501185388469):=
  ⟨p48_5,l48_1⟩


private def state48:=pref 9 10 65 16 9 71385606726411522
private theorem l49_1:LowCovers state48 1 2 65 16:=
  checkedLow 1506024994906917 rfl (by unfold Allows; decide)
private theorem p49_1:Covers state48 1 3 33 16:=
  checked 234 11474023767026530 rfl (by decide) (by unfold Allows; decide)
private theorem p49_2:Covers state48 34 3 65 9:=
  checked 300 5386037674669194 rfl (by decide) (by unfold Allows; decide)
private theorem p49_3:Covers state48 34 10 65 16:=
  checked 314 15131977839131823 rfl (by decide) (by unfold Allows; decide)
private theorem p49_4:Covers state48 34 3 65 16:=
  byIndex 9 p49_2 p49_3
private theorem p49_5:Covers state48 1 3 65 16:=
  byTotal 33 p49_1 p49_4

theorem state48_cert:Certified (prefixPlan 9 10 765 71385606726411522) ∧ LowCertified (prefixPlan 9 10 765 71385606726411522):=
  ⟨p49_5,l49_1⟩


private def state49:=pref 10 10 58 14 8 53663769293686410
private theorem l50_1:LowCovers state49 1 2 58 14:=
  checkedLow 1007325240676475 rfl (by unfold Allows; decide)
private theorem p50_1:Covers state49 1 3 29 14:=
  checked 254 6147282222024155 rfl (by decide) (by unfold Allows; decide)
private theorem p50_2:Covers state49 30 3 58 14:=
  checked 305 9450739066987325 rfl (by decide) (by unfold Allows; decide)
private theorem p50_3:Covers state49 1 3 58 14:=
  byTotal 29 p50_1 p50_2

theorem state49_cert:Certified (prefixPlan 10 10 814 53663769293686410) ∧ LowCertified (prefixPlan 10 10 814 53663769293686410):=
  ⟨p50_3,l50_1⟩

private theorem short01:Part27.prefixBound 24 6 600 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short02:Part27.prefixBound 25 6 621 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short03:Part27.prefixBound 26 6 647 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short04:Part27.prefixBound 27 6 680 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short05:Part27.prefixBound 28 6 725 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short06:Part27.prefixBound 29 6 793 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short07:Part27.prefixBound 14 7 527 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short08:Part27.prefixBound 15 7 538 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short09:Part27.prefixBound 16 7 549 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short10:Part27.prefixBound 17 7 561 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short11:Part27.prefixBound 18 7 575 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short12:Part27.prefixBound 19 7 590 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short13:Part27.prefixBound 20 7 607 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short14:Part27.prefixBound 21 7 627 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short15:Part27.prefixBound 22 7 650 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short16:Part27.prefixBound 23 7 678 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short17:Part27.prefixBound 24 7 714 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short18:Part27.prefixBound 25 7 762 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short19:Part27.prefixBound 26 7 840 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short20:Part27.prefixBound 9 8 533 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short21:Part27.prefixBound 10 8 543 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short22:Part27.prefixBound 11 8 554 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short23:Part27.prefixBound 12 8 566 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short24:Part27.prefixBound 13 8 578 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short25:Part27.prefixBound 14 8 593 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short26:Part27.prefixBound 15 8 608 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short27:Part27.prefixBound 16 8 626 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short28:Part27.prefixBound 17 8 647 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short29:Part27.prefixBound 18 8 670 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short30:Part27.prefixBound 19 8 699 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short31:Part27.prefixBound 20 8 734 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short32:Part27.prefixBound 21 8 781 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short33:Part27.prefixBound 22 8 850 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short34:Part27.prefixBound 7 9 579 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short35:Part27.prefixBound 8 9 592 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short36:Part27.prefixBound 9 9 607 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short37:Part27.prefixBound 10 9 623 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short38:Part27.prefixBound 11 9 641 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short39:Part27.prefixBound 12 9 661 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short40:Part27.prefixBound 13 9 685 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short41:Part27.prefixBound 14 9 714 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short42:Part27.prefixBound 15 9 748 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short43:Part27.prefixBound 16 9 794 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short44:Part27.prefixBound 17 9 859 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short45:Part27.prefixBound 6 10 675 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short46:Part27.prefixBound 7 10 699 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short47:Part27.prefixBound 8 10 729 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short48:Part27.prefixBound 9 10 765 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
private theorem short49:Part27.prefixBound 10 10 814 < Part27.mass:=
  projected_rect (by decide) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
inductive PrefixCase:ℕ → ℕ → ℕ → ℕ → Prop where
  | row01:PrefixCase 24 6 600 156336393709527404
  | row02:PrefixCase 25 6 621 152423109568630970
  | row03:PrefixCase 26 6 647 148509822505579443
  | row04:PrefixCase 27 6 680 144596532281924968
  | row05:PrefixCase 28 6 725 140683238649868793
  | row06:PrefixCase 29 6 793 136769941352261270
  | row07:PrefixCase 14 7 527 158672055159080475
  | row08:PrefixCase 15 7 538 152301050630390381
  | row09:PrefixCase 16 7 549 145930045049724453
  | row10:PrefixCase 17 7 561 139559038272143800
  | row11:PrefixCase 18 7 575 133188030143358631
  | row12:PrefixCase 19 7 590 126817020499728262
  | row13:PrefixCase 20 7 607 120446009168261112
  | row14:PrefixCase 21 7 627 114074995966614703
  | row15:PrefixCase 22 7 650 107703980703095660
  | row16:PrefixCase 23 7 678 101332963176659713
  | row17:PrefixCase 24 7 714 94961943176911696
  | row18:PrefixCase 25 7 762 88590920484105545
  | row19:PrefixCase 26 7 840 82219894869144302
  | row20:PrefixCase 9 8 533 158737559437973346
  | row21:PrefixCase 10 8 543 149268720662670542
  | row22:PrefixCase 11 8 554 139799881419822922
  | row23:PrefixCase 12 8 566 130331041611246077
  | row24:PrefixCase 13 8 578 120862201129404698
  | row25:PrefixCase 14 8 593 111393359857412582
  | row26:PrefixCase 15 8 608 101924517669032630
  | row27:PrefixCase 16 8 626 92455674428676843
  | row28:PrefixCase 17 8 647 82986829991406331
  | row29:PrefixCase 18 8 670 73517984202931304
  | row30:PrefixCase 19 8 699 64049136899611077
  | row31:PrefixCase 20 8 734 54580287908454068
  | row32:PrefixCase 21 8 781 45111437047117800
  | row33:PrefixCase 22 8 850 35642584123908898
  | row34:PrefixCase 7 9 579 145963264337629390
  | row35:PrefixCase 8 9 592 132410004785226816
  | row36:PrefixCase 9 9 607 119168802338558696
  | row37:PrefixCase 10 9 623 105927827218420708
  | row38:PrefixCase 11 9 641 92686851630737905
  | row39:PrefixCase 12 9 661 79445875477325876
  | row40:PrefixCase 13 9 685 66204898650649313
  | row41:PrefixCase 14 9 714 52963921033822014
  | row42:PrefixCase 15 9 748 39722942500606877
  | row43:PrefixCase 16 9 794 26481962915415907
  | row44:PrefixCase 17 9 859 13240982133310211
  | row45:PrefixCase 6 10 675 133787664815432592
  | row46:PrefixCase 7 10 699 109309095396715821
  | row47:PrefixCase 8 10 729 89419501185388469
  | row48:PrefixCase 9 10 765 71385606726411522
  | row49:PrefixCase 10 10 814 53663769293686410

theorem PrefixCase.cert {b j n limit:ℕ} (h:PrefixCase b j n limit) :
    Certified (prefixPlan b j n limit) ∧ LowCertified (prefixPlan b j n limit):=by
  cases h with
  | row01 => exact state01_cert
  | row02 => exact state02_cert
  | row03 => exact state03_cert
  | row04 => exact state04_cert
  | row05 => exact state05_cert
  | row06 => exact state06_cert
  | row07 => exact state07_cert
  | row08 => exact state08_cert
  | row09 => exact state09_cert
  | row10 => exact state10_cert
  | row11 => exact state11_cert
  | row12 => exact state12_cert
  | row13 => exact state13_cert
  | row14 => exact state14_cert
  | row15 => exact state15_cert
  | row16 => exact state16_cert
  | row17 => exact state17_cert
  | row18 => exact state18_cert
  | row19 => exact state19_cert
  | row20 => exact state20_cert
  | row21 => exact state21_cert
  | row22 => exact state22_cert
  | row23 => exact state23_cert
  | row24 => exact state24_cert
  | row25 => exact state25_cert
  | row26 => exact state26_cert
  | row27 => exact state27_cert
  | row28 => exact state28_cert
  | row29 => exact state29_cert
  | row30 => exact state30_cert
  | row31 => exact state31_cert
  | row32 => exact state32_cert
  | row33 => exact state33_cert
  | row34 => exact state34_cert
  | row35 => exact state35_cert
  | row36 => exact state36_cert
  | row37 => exact state37_cert
  | row38 => exact state38_cert
  | row39 => exact state39_cert
  | row40 => exact state40_cert
  | row41 => exact state41_cert
  | row42 => exact state42_cert
  | row43 => exact state43_cert
  | row44 => exact state44_cert
  | row45 => exact state45_cert
  | row46 => exact state46_cert
  | row47 => exact state47_cert
  | row48 => exact state48_cert
  | row49 => exact state49_cert

theorem PrefixCase.short {b j n limit:ℕ} (h:PrefixCase b j n limit) :
    Part27.prefixBound b j n < Part27.mass:=by
  cases h with
  | row01 => exact short01
  | row02 => exact short02
  | row03 => exact short03
  | row04 => exact short04
  | row05 => exact short05
  | row06 => exact short06
  | row07 => exact short07
  | row08 => exact short08
  | row09 => exact short09
  | row10 => exact short10
  | row11 => exact short11
  | row12 => exact short12
  | row13 => exact short13
  | row14 => exact short14
  | row15 => exact short15
  | row16 => exact short16
  | row17 => exact short17
  | row18 => exact short18
  | row19 => exact short19
  | row20 => exact short20
  | row21 => exact short21
  | row22 => exact short22
  | row23 => exact short23
  | row24 => exact short24
  | row25 => exact short25
  | row26 => exact short26
  | row27 => exact short27
  | row28 => exact short28
  | row29 => exact short29
  | row30 => exact short30
  | row31 => exact short31
  | row32 => exact short32
  | row33 => exact short33
  | row34 => exact short34
  | row35 => exact short35
  | row36 => exact short36
  | row37 => exact short37
  | row38 => exact short38
  | row39 => exact short39
  | row40 => exact short40
  | row41 => exact short41
  | row42 => exact short42
  | row43 => exact short43
  | row44 => exact short44
  | row45 => exact short45
  | row46 => exact short46
  | row47 => exact short47
  | row48 => exact short48
  | row49 => exact short49

theorem PrefixCase.small {b j n limit:ℕ} (h:PrefixCase b j n limit) :
    (prefixPlan b j n limit).«Z» < K1.p:=by
  cases h <;> decide

end
end Koala6979.Proof08
