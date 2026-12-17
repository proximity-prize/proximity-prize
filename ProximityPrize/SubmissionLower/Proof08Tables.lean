import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 3010
set_option synthInstance.maxHeartbeats 320000
namespace Koala6979.Proof08
noncomputable section

private theorem ufull1:Covers full 1 3 11 7:=
  checked 14 15078995830148269 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2:Covers full 12 3 22 5:=
  checked 14 7646343994121629 rfl (by decide) (by unfold Allows; decide)
private theorem ufull3:Covers full 12 6 22 7:=
  checked 14 29971838057252509 rfl (by decide) (by unfold Allows; decide)
private theorem ufull4:Covers full 12 3 22 7:=
  byIndex 5 ufull2 ufull3
private theorem ufull5:Covers full 1 3 22 7:=
  byTotal 11 ufull1 ufull4
private theorem ufull6:Covers full 1 8 11 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem ufull7:Covers full 12 8 17 9:=
  checked 14 48529276815952756 rfl (by decide) (by unfold Allows; decide)
private theorem ufull8:Covers full 12 10 14 10:=
  checked 15 39610946498317940 rfl (by decide) (by unfold Allows; decide)
private theorem ufull9:Covers full 12 11 14 11:=
  checked 14 46137256441340880 rfl (by decide) (by unfold Allows; decide)
private theorem ufull10:Covers full 12 10 14 11:=
  byIndex 10 ufull8 ufull9
private theorem ufull11:Covers full 15 10 17 10:=
  checked 15 47717739074214860 rfl (by decide) (by unfold Allows; decide)
private theorem ufull12:Covers full 15 11 17 11:=
  checked 14 55582153891425120 rfl (by decide) (by unfold Allows; decide)
private theorem ufull13:Covers full 15 10 17 11:=
  byIndex 10 ufull11 ufull12
private theorem ufull14:Covers full 12 10 17 11:=
  byTotal 14 ufull10 ufull13
private theorem ufull15:Covers full 12 8 17 11:=
  byIndex 9 ufull7 ufull14
private theorem ufull16:Covers full 18 8 20 9:=
  checked 14 56771926804189069 rfl (by decide) (by unfold Allows; decide)
private theorem ufull17:Covers full 21 8 22 8:=
  checked 14 32841213489969294 rfl (by decide) (by unfold Allows; decide)
private theorem ufull18:Covers full 21 9 22 9:=
  checked 15 57078107896651060 rfl (by decide) (by unfold Allows; decide)
private theorem ufull19:Covers full 21 8 22 9:=
  byIndex 8 ufull17 ufull18
private theorem ufull20:Covers full 18 8 22 9:=
  byTotal 20 ufull16 ufull19
private theorem ufull21:Covers full 18 10 20 10:=
  checked 15 55824531650111780 rfl (by decide) (by unfold Allows; decide)
private theorem ufull22:Covers full 18 11 20 11:=
  checked 14 65027051341509360 rfl (by decide) (by unfold Allows; decide)
private theorem ufull23:Covers full 18 10 20 11:=
  byIndex 10 ufull21 ufull22
private theorem ufull24:Covers full 21 10 22 10:=
  checked 15 61229060034043060 rfl (by decide) (by unfold Allows; decide)
private theorem ufull25:Covers full 21 11 22 11:=
  checked 14 71323649641565520 rfl (by decide) (by unfold Allows; decide)
private theorem ufull26:Covers full 21 10 22 11:=
  byIndex 10 ufull24 ufull25
private theorem ufull27:Covers full 18 10 22 11:=
  byTotal 20 ufull23 ufull26
private theorem ufull28:Covers full 18 8 22 11:=
  byIndex 9 ufull20 ufull27
private theorem ufull29:Covers full 12 8 22 11:=
  byTotal 17 ufull15 ufull28
private theorem ufull30:Covers full 1 8 22 11:=
  byTotal 11 ufull6 ufull29
private theorem ufull31:Covers full 1 3 22 11:=
  byIndex 7 ufull5 ufull30
private theorem ufull32:Covers full 23 3 33 5:=
  checked 14 11531449353607309 rfl (by decide) (by unfold Allows; decide)
private theorem ufull33:Covers full 23 6 33 7:=
  checked 14 44864680284356749 rfl (by decide) (by unfold Allows; decide)
private theorem ufull34:Covers full 23 3 33 7:=
  byIndex 5 ufull32 ufull33
private theorem ufull35:Covers full 34 3 44 5:=
  checked 14 15416554713092989 rfl (by decide) (by unfold Allows; decide)
private theorem ufull36:Covers full 34 6 44 7:=
  checked 14 59757522511460989 rfl (by decide) (by unfold Allows; decide)
private theorem ufull37:Covers full 34 3 44 7:=
  byIndex 5 ufull35 ufull36
private theorem ufull38:Covers full 23 3 44 7:=
  byTotal 33 ufull34 ufull37
private theorem ufull39:Covers full 23 8 25 8:=
  checked 14 37300528511421425 rfl (by decide) (by unfold Allows; decide)
private theorem ufull40:Covers full 23 9 25 9:=
  checked 15 64633870385867680 rfl (by decide) (by unfold Allows; decide)
private theorem ufull41:Covers full 23 8 25 9:=
  byIndex 8 ufull39 ufull40
private theorem ufull42:Covers full 26 8 28 8:=
  checked 14 41759843532873556 rfl (by decide) (by unfold Allows; decide)
private theorem ufull43:Covers full 26 9 27 9:=
  checked 15 69671045378678760 rfl (by decide) (by unfold Allows; decide)
private theorem ufull44:Covers full 28 9 28 9:=
  checked 15 72189632875084300 rfl (by decide) (by unfold Allows; decide)
private theorem ufull45:Covers full 26 9 28 9:=
  byTotal 27 ufull43 ufull44
private theorem ufull46:Covers full 26 8 28 9:=
  byIndex 8 ufull42 ufull45
private theorem ufull47:Covers full 23 8 28 9:=
  byTotal 25 ufull41 ufull46
private theorem ufull48:Covers full 23 10 25 10:=
  checked 15 69335852609939980 rfl (by decide) (by unfold Allows; decide)
private theorem ufull49:Covers full 23 11 24 11:=
  checked 14 77620247941621680 rfl (by decide) (by unfold Allows; decide)
private theorem ufull50:Covers full 25 11 25 11:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull51:Covers full 23 11 25 11:=
  byTotal 24 ufull49 ufull50
private theorem ufull52:Covers full 23 10 25 11:=
  byIndex 10 ufull48 ufull51
private theorem ufull53:Covers full 26 10 27 10:=
  checked 15 74740380993871260 rfl (by decide) (by unfold Allows; decide)
private theorem ufull54:Covers full 28 10 28 10:=
  checked 15 77442645185836900 rfl (by decide) (by unfold Allows; decide)
private theorem ufull55:Covers full 26 10 28 10:=
  byTotal 27 ufull53 ufull54
private theorem ufull56:Covers full 26 11 27 11:=
  checked 15 79809716609063760 rfl (by decide) (by unfold Allows; decide)
private theorem ufull57:Covers full 28 11 28 11:=
  checked 21 55130438331059666 rfl (by decide) (by unfold Allows; decide)
private theorem ufull58:Covers full 26 11 28 11:=
  byTotal 27 ufull56 ufull57
private theorem ufull59:Covers full 26 10 28 11:=
  byIndex 10 ufull55 ufull58
private theorem ufull60:Covers full 23 10 28 11:=
  byTotal 25 ufull52 ufull59
private theorem ufull61:Covers full 23 8 28 11:=
  byIndex 9 ufull47 ufull60
private theorem ufull62:Covers full 29 8 31 8:=
  checked 14 46219158554325687 rfl (by decide) (by unfold Allows; decide)
private theorem ufull63:Covers full 29 9 29 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull64:Covers full 30 9 30 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull65:Covers full 29 9 30 9:=
  byTotal 29 ufull63 ufull64
private theorem ufull66:Covers full 31 9 31 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull67:Covers full 29 9 31 9:=
  byTotal 30 ufull65 ufull66
private theorem ufull68:Covers full 29 8 31 9:=
  byIndex 8 ufull62 ufull67
private theorem ufull69:Covers full 32 8 33 8:=
  checked 14 49192035235293774 rfl (by decide) (by unfold Allows; decide)
private theorem ufull70:Covers full 32 9 32 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull71:Covers full 33 9 33 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull72:Covers full 32 9 33 9:=
  byTotal 32 ufull70 ufull71
private theorem ufull73:Covers full 32 8 33 9:=
  byIndex 8 ufull69 ufull72
private theorem ufull74:Covers full 29 8 33 9:=
  byTotal 31 ufull68 ufull73
private theorem ufull75:Covers full 29 10 29 10:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull76:Covers full 30 10 30 10:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull77:Covers full 29 10 30 10:=
  byTotal 29 ufull75 ufull76
private theorem ufull78:Covers full 31 10 31 10:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull79:Covers full 29 10 31 10:=
  byTotal 30 ufull77 ufull78
private theorem ufull80:Covers full 29 11 31 11:=
  checked 24 52201988662380982 rfl (by decide) (by unfold Allows; decide)
private theorem ufull81:Covers full 29 10 31 11:=
  byIndex 10 ufull79 ufull80
private theorem ufull82:Covers full 32 10 33 10:=
  checked 18 72763172916532080 rfl (by decide) (by unfold Allows; decide)
private theorem ufull83:Covers full 32 11 33 11:=
  checked 32 40189804938297186 rfl (by decide) (by unfold Allows; decide)
private theorem ufull84:Covers full 32 10 33 11:=
  byIndex 10 ufull82 ufull83
private theorem ufull85:Covers full 29 10 33 11:=
  byTotal 31 ufull81 ufull84
private theorem ufull86:Covers full 29 8 33 11:=
  byIndex 9 ufull74 ufull85
private theorem ufull87:Covers full 23 8 33 11:=
  byTotal 28 ufull61 ufull86
private theorem ufull88:Covers full 34 8 36 8:=
  checked 14 53651350256745905 rfl (by decide) (by unfold Allows; decide)
private theorem ufull89:Covers full 34 9 34 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull90:Covers full 35 9 35 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull91:Covers full 34 9 35 9:=
  byTotal 34 ufull89 ufull90
private theorem ufull92:Covers full 36 9 36 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull93:Covers full 34 9 36 9:=
  byTotal 35 ufull91 ufull92
private theorem ufull94:Covers full 34 8 36 9:=
  byIndex 8 ufull88 ufull93
private theorem ufull95:Covers full 37 8 39 8:=
  checked 14 58110665278198036 rfl (by decide) (by unfold Allows; decide)
private theorem ufull96:Covers full 37 9 39 9:=
  checked 18 79915276268436192 rfl (by decide) (by unfold Allows; decide)
private theorem ufull97:Covers full 37 8 39 9:=
  byIndex 8 ufull95 ufull96
private theorem ufull98:Covers full 34 8 39 9:=
  byTotal 36 ufull94 ufull97
private theorem ufull99:Covers full 34 10 36 10:=
  checked 24 56606147840892582 rfl (by decide) (by unfold Allows; decide)
private theorem ufull100:Covers full 34 11 36 11:=
  checked 37 37335241622398383 rfl (by decide) (by unfold Allows; decide)
private theorem ufull101:Covers full 34 10 36 11:=
  byIndex 10 ufull99 ufull100
private theorem ufull102:Covers full 37 10 39 10:=
  checked 32 44345193640327837 rfl (by decide) (by unfold Allows; decide)
private theorem ufull103:Covers full 37 11 39 11:=
  checked 45 32697430645535040 rfl (by decide) (by unfold Allows; decide)
private theorem ufull104:Covers full 37 10 39 11:=
  byIndex 10 ufull102 ufull103
private theorem ufull105:Covers full 34 10 39 11:=
  byTotal 36 ufull101 ufull104
private theorem ufull106:Covers full 34 8 39 11:=
  byIndex 9 ufull98 ufull105
private theorem ufull107:Covers full 40 8 42 8:=
  checked 14 62569980299650167 rfl (by decide) (by unfold Allows; decide)
private theorem ufull108:Covers full 40 9 42 9:=
  checked 26 56060795386832274 rfl (by decide) (by unfold Allows; decide)
private theorem ufull109:Covers full 40 8 42 9:=
  byIndex 8 ufull107 ufull108
private theorem ufull110:Covers full 43 8 44 9:=
  checked 21 74991355211715293 rfl (by decide) (by unfold Allows; decide)
private theorem ufull111:Covers full 40 8 44 9:=
  byTotal 42 ufull109 ufull110
private theorem ufull112:Covers full 40 10 42 10:=
  checked 40 37386273688655954 rfl (by decide) (by unfold Allows; decide)
private theorem ufull113:Covers full 40 11 42 11:=
  checked 52 30146652225783639 rfl (by decide) (by unfold Allows; decide)
private theorem ufull114:Covers full 40 10 42 11:=
  byIndex 10 ufull112 ufull113
private theorem ufull115:Covers full 43 10 44 10:=
  checked 47 32912419706532856 rfl (by decide) (by unfold Allows; decide)
private theorem ufull116:Covers full 43 11 44 11:=
  checked 59 27615152506500287 rfl (by decide) (by unfold Allows; decide)
private theorem ufull117:Covers full 43 10 44 11:=
  byIndex 10 ufull115 ufull116
private theorem ufull118:Covers full 40 10 44 11:=
  byTotal 42 ufull114 ufull117
private theorem ufull119:Covers full 40 8 44 11:=
  byIndex 9 ufull111 ufull118
private theorem ufull120:Covers full 34 8 44 11:=
  byTotal 39 ufull106 ufull119
private theorem ufull121:Covers full 23 8 44 11:=
  byTotal 33 ufull87 ufull120
private theorem ufull122:Covers full 23 3 44 11:=
  byIndex 7 ufull38 ufull121
private theorem ufull123:Covers full 1 3 44 11:=
  byTotal 22 ufull31 ufull122
private theorem ufull124:Covers full 1 12 3 13:=
  empty_tile (by decide)
private theorem ufull125:Covers full 4 12 6 13:=
  checked 15 63843206867615140 rfl (by decide) (by unfold Allows; decide)
private theorem ufull126:Covers full 1 12 6 13:=
  byTotal 3 ufull124 ufull125
private theorem ufull127:Covers full 1 14 3 15:=
  empty_tile (by decide)
private theorem ufull128:Covers full 4 14 6 14:=
  checked 15 67957887274900440 rfl (by decide) (by unfold Allows; decide)
private theorem ufull129:Covers full 4 15 4 15:=
  empty_tile (by decide)
private theorem ufull130:Covers full 5 15 5 15:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull131:Covers full 4 15 5 15:=
  byTotal 4 ufull129 ufull130
private theorem ufull132:Covers full 6 15 6 15:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull133:Covers full 4 15 6 15:=
  byTotal 5 ufull131 ufull132
private theorem ufull134:Covers full 4 14 6 15:=
  byIndex 14 ufull128 ufull133
private theorem ufull135:Covers full 1 14 6 15:=
  byTotal 3 ufull127 ufull134
private theorem ufull136:Covers full 1 12 6 15:=
  byIndex 13 ufull126 ufull135
private theorem ufull137:Covers full 7 12 9 12:=
  checked 15 64206453380302280 rfl (by decide) (by unfold Allows; decide)
private theorem ufull138:Covers full 7 13 9 13:=
  checked 15 68321133787587580 rfl (by decide) (by unfold Allows; decide)
private theorem ufull139:Covers full 7 12 9 13:=
  byIndex 12 ufull137 ufull138
private theorem ufull140:Covers full 10 12 11 12:=
  checked 15 67191737993617240 rfl (by decide) (by unfold Allows; decide)
private theorem ufull141:Covers full 10 13 11 13:=
  checked 15 71306418400902540 rfl (by decide) (by unfold Allows; decide)
private theorem ufull142:Covers full 10 12 11 13:=
  byIndex 12 ufull140 ufull141
private theorem ufull143:Covers full 7 12 11 13:=
  byTotal 9 ufull139 ufull142
private theorem ufull144:Covers full 7 14 9 14:=
  checked 15 72435814194872880 rfl (by decide) (by unfold Allows; decide)
private theorem ufull145:Covers full 7 15 7 15:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull146:Covers full 8 15 8 15:=
  checked 21 76887624690959760 rfl (by decide) (by unfold Allows; decide)
private theorem ufull147:Covers full 7 15 8 15:=
  byTotal 7 ufull145 ufull146
private theorem ufull148:Covers full 9 15 9 15:=
  checked 24 67236279171680182 rfl (by decide) (by unfold Allows; decide)
private theorem ufull149:Covers full 7 15 9 15:=
  byTotal 8 ufull147 ufull148
private theorem ufull150:Covers full 7 14 9 15:=
  byIndex 14 ufull144 ufull149
private theorem ufull151:Covers full 10 14 11 14:=
  checked 15 75421098808187840 rfl (by decide) (by unfold Allows; decide)
private theorem ufull152:Covers full 10 15 11 15:=
  checked 26 63823091258317398 rfl (by decide) (by unfold Allows; decide)
private theorem ufull153:Covers full 10 14 11 15:=
  byIndex 14 ufull151 ufull152
private theorem ufull154:Covers full 7 14 11 15:=
  byTotal 9 ufull150 ufull153
private theorem ufull155:Covers full 7 12 11 15:=
  byIndex 13 ufull143 ufull154
private theorem ufull156:Covers full 1 12 11 15:=
  byTotal 6 ufull136 ufull155
private theorem ufull157:Covers full 12 12 14 12:=
  checked 15 71669664913589680 rfl (by decide) (by unfold Allows; decide)
private theorem ufull158:Covers full 12 13 14 13:=
  checked 15 75784345320874980 rfl (by decide) (by unfold Allows; decide)
private theorem ufull159:Covers full 12 12 14 13:=
  byIndex 12 ufull157 ufull158
private theorem ufull160:Covers full 15 12 15 12:=
  checked 15 73162307220247160 rfl (by decide) (by unfold Allows; decide)
private theorem ufull161:Covers full 16 12 16 12:=
  checked 15 76727562525926080 rfl (by decide) (by unfold Allows; decide)
private theorem ufull162:Covers full 15 12 16 12:=
  byTotal 15 ufull160 ufull161
private theorem ufull163:Covers full 17 12 17 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull164:Covers full 15 12 17 12:=
  byTotal 16 ufull162 ufull163
private theorem ufull165:Covers full 15 13 16 13:=
  checked 15 81013054837656860 rfl (by decide) (by unfold Allows; decide)
private theorem ufull166:Covers full 17 13 17 13:=
  checked 18 68588894925897472 rfl (by decide) (by unfold Allows; decide)
private theorem ufull167:Covers full 15 13 17 13:=
  byTotal 16 ufull165 ufull166
private theorem ufull168:Covers full 15 12 17 13:=
  byIndex 12 ufull164 ufull167
private theorem ufull169:Covers full 12 12 17 13:=
  byTotal 14 ufull159 ufull168
private theorem ufull170:Covers full 12 14 14 14:=
  checked 18 63919220582528224 rfl (by decide) (by unfold Allows; decide)
private theorem ufull171:Covers full 12 15 14 15:=
  checked 32 53513274256735332 rfl (by decide) (by unfold Allows; decide)
private theorem ufull172:Covers full 12 14 14 15:=
  byIndex 14 ufull170 ufull171
private theorem ufull173:Covers full 15 14 17 15:=
  checked 26 71123426432580396 rfl (by decide) (by unfold Allows; decide)
private theorem ufull174:Covers full 12 14 17 15:=
  byTotal 14 ufull172 ufull173
private theorem ufull175:Covers full 12 12 17 15:=
  byIndex 13 ufull169 ufull174
private theorem ufull176:Covers full 18 12 18 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull177:Covers full 19 12 19 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull178:Covers full 18 12 19 12:=
  byTotal 18 ufull176 ufull177
private theorem ufull179:Covers full 20 12 20 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull180:Covers full 18 12 20 12:=
  byTotal 19 ufull178 ufull179
private theorem ufull181:Covers full 18 13 20 13:=
  checked 21 66603540077677853 rfl (by decide) (by unfold Allows; decide)
private theorem ufull182:Covers full 18 12 20 13:=
  byIndex 12 ufull180 ufull181
private theorem ufull183:Covers full 21 12 21 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull184:Covers full 22 12 22 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull185:Covers full 21 12 22 12:=
  byTotal 21 ufull183 ufull184
private theorem ufull186:Covers full 21 13 22 13:=
  checked 29 50469894348898495 rfl (by decide) (by unfold Allows; decide)
private theorem ufull187:Covers full 21 12 22 13:=
  byIndex 12 ufull185 ufull186
private theorem ufull188:Covers full 18 12 22 13:=
  byTotal 20 ufull182 ufull187
private theorem ufull189:Covers full 18 14 22 15:=
  checked 35 61943572459982535 rfl (by decide) (by unfold Allows; decide)
private theorem ufull190:Covers full 18 12 22 15:=
  byIndex 13 ufull188 ufull189
private theorem ufull191:Covers full 12 12 22 15:=
  byTotal 17 ufull175 ufull190
private theorem ufull192:Covers full 1 12 22 15:=
  byTotal 11 ufull156 ufull191
private theorem ufull193:Covers full 1 16 3 17:=
  empty_tile (by decide)
private theorem ufull194:Covers full 4 16 6 17:=
  checked 24 70464657693087177 rfl (by decide) (by unfold Allows; decide)
private theorem ufull195:Covers full 1 16 6 17:=
  byTotal 3 ufull193 ufull194
private theorem ufull196:Covers full 1 18 6 19:=
  checked 42 59482803137405378 rfl (by decide) (by unfold Allows; decide)
private theorem ufull197:Covers full 1 16 6 19:=
  byIndex 17 ufull195 ufull196
private theorem ufull198:Covers full 7 16 11 19:=
  checked 32 86941692347136446 rfl (by decide) (by unfold Allows; decide)
private theorem ufull199:Covers full 1 16 11 19:=
  byTotal 6 ufull197 ufull198
private theorem ufull200:Covers full 12 16 22 19:=
  checked 45 71971988767004925 rfl (by decide) (by unfold Allows; decide)
private theorem ufull201:Covers full 1 16 22 19:=
  byTotal 11 ufull199 ufull200
private theorem ufull202:Covers full 1 12 22 19:=
  byIndex 15 ufull192 ufull201
private theorem ufull203:Covers full 23 12 25 13:=
  checked 21 82347086143394453 rfl (by decide) (by unfold Allows; decide)
private theorem ufull204:Covers full 26 12 28 13:=
  checked 29 63549148003493824 rfl (by decide) (by unfold Allows; decide)
private theorem ufull205:Covers full 23 12 28 13:=
  byTotal 25 ufull203 ufull204
private theorem ufull206:Covers full 23 14 28 15:=
  checked 47 56496947264854210 rfl (by decide) (by unfold Allows; decide)
private theorem ufull207:Covers full 23 12 28 15:=
  byIndex 13 ufull205 ufull206
private theorem ufull208:Covers full 29 12 33 15:=
  checked 37 85458582757805061 rfl (by decide) (by unfold Allows; decide)
private theorem ufull209:Covers full 23 12 33 15:=
  byTotal 28 ufull207 ufull208
private theorem ufull210:Covers full 34 12 44 15:=
  checked 50 81467857634283043 rfl (by decide) (by unfold Allows; decide)
private theorem ufull211:Covers full 23 12 44 15:=
  byTotal 33 ufull209 ufull210
private theorem ufull212:Covers full 23 16 44 19:=
  checked 69 87574276245457323 rfl (by decide) (by unfold Allows; decide)
private theorem ufull213:Covers full 23 12 44 19:=
  byIndex 15 ufull211 ufull212
private theorem ufull214:Covers full 1 12 44 19:=
  byTotal 22 ufull202 ufull213
private theorem ufull215:Covers full 1 3 44 19:=
  byIndex 11 ufull123 ufull214
private theorem ufull216:Covers full 45 3 55 5:=
  checked 14 19301660072578669 rfl (by decide) (by unfold Allows; decide)
private theorem ufull217:Covers full 45 6 50 7:=
  checked 14 67880890998972392 rfl (by decide) (by unfold Allows; decide)
private theorem ufull218:Covers full 51 6 55 7:=
  checked 15 68429501010351460 rfl (by decide) (by unfold Allows; decide)
private theorem ufull219:Covers full 45 6 55 7:=
  byTotal 50 ufull217 ufull218
private theorem ufull220:Covers full 45 3 55 7:=
  byIndex 5 ufull216 ufull219
private theorem ufull221:Covers full 56 3 66 5:=
  checked 14 23186765432064349 rfl (by decide) (by unfold Allows; decide)
private theorem ufull222:Covers full 56 6 66 7:=
  checked 29 37883664485475544 rfl (by decide) (by unfold Allows; decide)
private theorem ufull223:Covers full 56 3 66 7:=
  byIndex 5 ufull221 ufull222
private theorem ufull224:Covers full 45 3 66 7:=
  byTotal 55 ufull220 ufull223
private theorem ufull225:Covers full 45 8 55 11:=
  checked 26 83799684239887554 rfl (by decide) (by unfold Allows; decide)
private theorem ufull226:Covers full 56 8 66 11:=
  checked 54 45261508522957087 rfl (by decide) (by unfold Allows; decide)
private theorem ufull227:Covers full 45 8 66 11:=
  byTotal 55 ufull225 ufull226
private theorem ufull228:Covers full 45 3 66 11:=
  byIndex 7 ufull224 ufull227
private theorem ufull229:Covers full 67 3 77 7:=
  checked 18 76586436074700720 rfl (by decide) (by unfold Allows; decide)
private theorem ufull230:Covers full 78 3 87 7:=
  checked 47 29493749167989845 rfl (by decide) (by unfold Allows; decide)
private theorem ufull231:Covers full 67 3 87 7:=
  byTotal 77 ufull229 ufull230
private theorem ufull232:Covers full 67 8 87 11:=
  checked 76 41583479977086272 rfl (by decide) (by unfold Allows; decide)
private theorem ufull233:Covers full 67 3 87 11:=
  byIndex 7 ufull231 ufull232
private theorem ufull234:Covers full 45 3 87 11:=
  byTotal 66 ufull228 ufull233
private theorem ufull235:Covers full 45 12 66 15:=
  checked 73 81082632841473785 rfl (by decide) (by unfold Allows; decide)
private theorem ufull236:Covers full 45 16 66 19:=
  checked 104 84524563724615443 rfl (by decide) (by unfold Allows; decide)
private theorem ufull237:Covers full 45 12 66 19:=
  byIndex 15 ufull235 ufull236
private theorem ufull238:Covers full 67 12 87 19:=
  checked 107 107391710393269677 rfl (by decide) (by unfold Allows; decide)
private theorem ufull239:Covers full 45 12 87 19:=
  byTotal 66 ufull237 ufull238
private theorem ufull240:Covers full 45 3 87 19:=
  byIndex 11 ufull234 ufull239
private theorem ufull241:Covers full 1 3 87 19:=
  byTotal 44 ufull215 ufull240
private theorem ufull242:Covers full 1 20 22 24:=
  checked 65 99086727258248438 rfl (by decide) (by unfold Allows; decide)
private theorem ufull243:Covers full 1 25 22 28:=
  checked 105 85160216377906920 rfl (by decide) (by unfold Allows; decide)
private theorem ufull244:Covers full 1 20 22 28:=
  byIndex 24 ufull242 ufull243
private theorem ufull245:Covers full 23 20 44 24:=
  checked 101 103152694198505123 rfl (by decide) (by unfold Allows; decide)
private theorem ufull246:Covers full 23 25 44 28:=
  checked 130 104349884035600507 rfl (by decide) (by unfold Allows; decide)
private theorem ufull247:Covers full 23 20 44 28:=
  byIndex 24 ufull245 ufull246
private theorem ufull248:Covers full 1 20 44 28:=
  byTotal 22 ufull244 ufull247
private theorem ufull249:Covers full 1 29 22 36:=
  checked 128 148911402556625717 rfl (by decide) (by unfold Allows; decide)
private theorem ufull250:Covers full 23 29 44 36:=
  checked 146 165502714070896420 rfl (by decide) (by unfold Allows; decide)
private theorem ufull251:Covers full 1 29 44 36:=
  byTotal 22 ufull249 ufull250
private theorem ufull252:Covers full 1 20 44 36:=
  byIndex 28 ufull248 ufull251
private theorem ufull253:Covers full 45 20 66 24:=
  checked 127 119650080551858779 rfl (by decide) (by unfold Allows; decide)
private theorem ufull254:Covers full 45 25 66 28:=
  checked 148 133674606139331028 rfl (by decide) (by unfold Allows; decide)
private theorem ufull255:Covers full 45 20 66 28:=
  byIndex 24 ufull253 ufull254
private theorem ufull256:Covers full 67 20 87 24:=
  checked 146 135310230401140326 rfl (by decide) (by unfold Allows; decide)
private theorem ufull257:Covers full 67 25 87 28:=
  checked 162 158707841210915497 rfl (by decide) (by unfold Allows; decide)
private theorem ufull258:Covers full 67 20 87 28:=
  byIndex 24 ufull256 ufull257
private theorem ufull259:Covers full 45 20 87 28:=
  byTotal 66 ufull255 ufull258
private theorem ufull260:Covers full 45 29 66 32:=
  checked 160 156500662698652919 rfl (by decide) (by unfold Allows; decide)
private theorem ufull261:Covers full 45 33 66 36:=
  checked 171 204190303977579377 rfl (by decide) (by unfold Allows; decide)
private theorem ufull262:Covers full 45 29 66 36:=
  byIndex 32 ufull260 ufull261
private theorem ufull263:Covers full 67 29 87 32:=
  checked 172 188956611484051964 rfl (by decide) (by unfold Allows; decide)
private theorem ufull264:Covers full 67 33 77 36:=
  checked 180 223856003086332818 rfl (by decide) (by unfold Allows; decide)
private theorem ufull265:Covers full 78 33 87 34:=
  checked 184 209549954832390665 rfl (by decide) (by unfold Allows; decide)
private theorem ufull266:Covers full 78 35 87 36:=
  checked 187 241617120943461331 rfl (by decide) (by unfold Allows; decide)
private theorem ufull267:Covers full 78 33 87 36:=
  byIndex 34 ufull265 ufull266
private theorem ufull268:Covers full 67 33 87 36:=
  byTotal 77 ufull264 ufull267
private theorem ufull269:Covers full 67 29 87 36:=
  byIndex 32 ufull263 ufull268
private theorem ufull270:Covers full 45 29 87 36:=
  byTotal 66 ufull262 ufull269
private theorem ufull271:Covers full 45 20 87 36:=
  byIndex 28 ufull259 ufull270
private theorem ufull272:Covers full 1 20 87 36:=
  byTotal 44 ufull252 ufull271
private theorem ufull273:Covers full 1 3 87 36:=
  byIndex 19 ufull241 ufull272
private theorem ufull274:Covers full 88 3 131 11:=
  checked 69 69081376165771040 rfl (by decide) (by unfold Allows; decide)
private theorem ufull275:Covers full 88 12 131 19:=
  checked 130 131361380227338578 rfl (by decide) (by unfold Allows; decide)
private theorem ufull276:Covers full 88 3 131 19:=
  byIndex 11 ufull274 ufull275
private theorem ufull277:Covers full 132 3 174 11:=
  checked 129 48004097816699765 rfl (by decide) (by unfold Allows; decide)
private theorem ufull278:Covers full 132 12 174 19:=
  checked 162 138815917846363915 rfl (by decide) (by unfold Allows; decide)
private theorem ufull279:Covers full 132 3 174 19:=
  byIndex 11 ufull277 ufull278
private theorem ufull280:Covers full 88 3 174 19:=
  byTotal 131 ufull276 ufull279
private theorem ufull281:Covers full 88 20 109 24:=
  checked 159 154339800668846495 rfl (by decide) (by unfold Allows; decide)
private theorem ufull282:Covers full 88 25 109 28:=
  checked 172 185591298048623069 rfl (by decide) (by unfold Allows; decide)
private theorem ufull283:Covers full 88 20 109 28:=
  byIndex 24 ufull281 ufull282
private theorem ufull284:Covers full 110 20 131 24:=
  checked 171 171456278936410951 rfl (by decide) (by unfold Allows; decide)
private theorem ufull285:Covers full 110 25 131 28:=
  checked 181 210647820156736143 rfl (by decide) (by unfold Allows; decide)
private theorem ufull286:Covers full 110 20 131 28:=
  byIndex 24 ufull284 ufull285
private theorem ufull287:Covers full 88 20 131 28:=
  byTotal 109 ufull283 ufull286
private theorem ufull288:Covers full 88 29 109 32:=
  checked 180 223996342936093204 rfl (by decide) (by unfold Allows; decide)
private theorem ufull289:Covers full 88 33 93 34:=
  checked 187 219648099808485369 rfl (by decide) (by unfold Allows; decide)
private theorem ufull290:Covers full 88 35 93 36:=
  checked 191 251907302542481226 rfl (by decide) (by unfold Allows; decide)
private theorem ufull291:Covers full 88 33 93 36:=
  byIndex 34 ufull289 ufull290
private theorem ufull292:Covers full 94 33 98 34:=
  checked 189 228427459578011500 rfl (by decide) (by unfold Allows; decide)
private theorem ufull293:Covers full 94 35 98 36:=
  checked 192 263365564717695547 rfl (by decide) (by unfold Allows; decide)
private theorem ufull294:Covers full 94 33 98 36:=
  byIndex 34 ufull292 ufull293
private theorem ufull295:Covers full 88 33 98 36:=
  byTotal 93 ufull291 ufull294
private theorem ufull296:Covers full 99 33 104 34:=
  checked 191 239224553306429449 rfl (by decide) (by unfold Allows; decide)
private theorem ufull297:Covers full 99 35 101 36:=
  checked 194 268202110177168855 rfl (by decide) (by unfold Allows; decide)
private theorem ufull298:Covers full 102 35 104 36:=
  checked 195 274359970604343980 rfl (by decide) (by unfold Allows; decide)
private theorem ufull299:Covers full 99 35 104 36:=
  byTotal 101 ufull297 ufull298
private theorem ufull300:Covers full 99 33 104 36:=
  byIndex 34 ufull296 ufull299
private theorem ufull301:Covers full 105 33 109 34:=
  checked 193 247613016517671409 rfl (by decide) (by unfold Allows; decide)
private theorem ufull302:Covers full 105 35 107 35:=
  checked 195 245554860387677560 rfl (by decide) (by unfold Allows; decide)
private theorem ufull303:Covers full 105 36 107 36:=
  checked 197 279008379733138334 rfl (by decide) (by unfold Allows; decide)
private theorem ufull304:Covers full 105 35 107 36:=
  byIndex 35 ufull302 ufull303
private theorem ufull305:Covers full 108 35 109 35:=
  checked 196 248662085674005604 rfl (by decide) (by unfold Allows; decide)
private theorem ufull306:Covers full 108 36 109 36:=
  checked 197 283992954689134186 rfl (by decide) (by unfold Allows; decide)
private theorem ufull307:Covers full 108 35 109 36:=
  byIndex 35 ufull305 ufull306
private theorem ufull308:Covers full 105 35 109 36:=
  byTotal 107 ufull304 ufull307
private theorem ufull309:Covers full 105 33 109 36:=
  byIndex 34 ufull301 ufull308
private theorem ufull310:Covers full 99 33 109 36:=
  byTotal 104 ufull300 ufull309
private theorem ufull311:Covers full 88 33 109 36:=
  byTotal 98 ufull295 ufull310
private theorem ufull312:Covers full 88 29 109 36:=
  byIndex 32 ufull288 ufull311
private theorem ufull313:Covers full 110 29 120 32:=
  checked 188 235157812860164079 rfl (by decide) (by unfold Allows; decide)
private theorem ufull314:Covers full 121 29 131 32:=
  checked 191 251920415205171342 rfl (by decide) (by unfold Allows; decide)
private theorem ufull315:Covers full 110 29 131 32:=
  byTotal 120 ufull313 ufull314
private theorem ufull316:Covers full 110 33 115 34:=
  checked 194 259336029730136990 rfl (by decide) (by unfold Allows; decide)
private theorem ufull317:Covers full 110 35 112 35:=
  checked 197 253915755392044160 rfl (by decide) (by unfold Allows; decide)
private theorem ufull318:Covers full 110 36 112 36:=
  checked 198 289975100112240128 rfl (by decide) (by unfold Allows; decide)
private theorem ufull319:Covers full 110 35 112 36:=
  byIndex 35 ufull317 ufull318
private theorem ufull320:Covers full 113 35 115 35:=
  checked 197 260451188438299239 rfl (by decide) (by unfold Allows; decide)
private theorem ufull321:Covers full 113 36 113 36:=
  checked 199 290962491288869502 rfl (by decide) (by unfold Allows; decide)
private theorem ufull322:Covers full 114 36 114 36:=
  checked 199 293429347261989898 rfl (by decide) (by unfold Allows; decide)
private theorem ufull323:Covers full 113 36 114 36:=
  byTotal 113 ufull321 ufull322
private theorem ufull324:Covers full 115 36 115 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull325:Covers full 113 36 115 36:=
  byTotal 114 ufull323 ufull324
private theorem ufull326:Covers full 113 35 115 36:=
  byIndex 35 ufull320 ufull325
private theorem ufull327:Covers full 110 35 115 36:=
  byTotal 112 ufull319 ufull326
private theorem ufull328:Covers full 110 33 115 36:=
  byIndex 34 ufull316 ufull327
private theorem ufull329:Covers full 116 33 120 34:=
  checked 196 267385693239404126 rfl (by decide) (by unfold Allows; decide)
private theorem ufull330:Covers full 116 35 118 35:=
  checked 198 265617459323095065 rfl (by decide) (by unfold Allows; decide)
private theorem ufull331:Covers full 116 36 116 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull332:Covers full 117 36 117 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull333:Covers full 116 36 117 36:=
  byTotal 116 ufull331 ufull332
private theorem ufull334:Covers full 118 36 118 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull335:Covers full 116 36 118 36:=
  byTotal 117 ufull333 ufull334
private theorem ufull336:Covers full 116 35 118 36:=
  byIndex 35 ufull330 ufull335
private theorem ufull337:Covers full 119 35 120 35:=
  checked 199 268574764840063918 rfl (by decide) (by unfold Allows; decide)
private theorem ufull338:Covers full 119 36 119 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull339:Covers full 120 36 120 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull340:Covers full 119 36 120 36:=
  byTotal 119 ufull338 ufull339
private theorem ufull341:Covers full 119 35 120 36:=
  byIndex 35 ufull337 ufull340
private theorem ufull342:Covers full 116 35 120 36:=
  byTotal 118 ufull336 ufull341
private theorem ufull343:Covers full 116 33 120 36:=
  byIndex 34 ufull329 ufull342
private theorem ufull344:Covers full 110 33 120 36:=
  byTotal 115 ufull328 ufull343
private theorem ufull345:Covers full 121 33 126 34:=
  checked 197 278825501728369040 rfl (by decide) (by unfold Allows; decide)
private theorem ufull346:Covers full 121 35 123 35:=
  checked 199 275043509794010272 rfl (by decide) (by unfold Allows; decide)
private theorem ufull347:Covers full 121 36 121 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull348:Covers full 122 36 122 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull349:Covers full 121 36 122 36:=
  byTotal 121 ufull347 ufull348
private theorem ufull350:Covers full 123 36 123 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull351:Covers full 121 36 123 36:=
  byTotal 122 ufull349 ufull350
private theorem ufull352:Covers full 121 35 123 36:=
  byIndex 35 ufull346 ufull351
private theorem ufull353:Covers full 124 35 126 35:=
  checked 200 280083258530961922 rfl (by decide) (by unfold Allows; decide)
private theorem ufull354:Covers full 124 36 124 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull355:Covers full 125 36 125 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull356:Covers full 124 36 125 36:=
  byTotal 124 ufull354 ufull355
private theorem ufull357:Covers full 126 36 126 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull358:Covers full 124 36 126 36:=
  byTotal 125 ufull356 ufull357
private theorem ufull359:Covers full 124 35 126 36:=
  byIndex 35 ufull353 ufull358
private theorem ufull360:Covers full 121 35 126 36:=
  byTotal 123 ufull352 ufull359
private theorem ufull361:Covers full 121 33 126 36:=
  byIndex 34 ufull345 ufull360
private theorem ufull362:Covers full 127 33 131 34:=
  checked 198 288022586933602179 rfl (by decide) (by unfold Allows; decide)
private theorem ufull363:Covers full 127 35 129 35:=
  checked 201 285072100715015071 rfl (by decide) (by unfold Allows; decide)
private theorem ufull364:Covers full 127 36 127 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull365:Covers full 128 36 128 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull366:Covers full 127 36 128 36:=
  byTotal 127 ufull364 ufull365
private theorem ufull367:Covers full 129 36 129 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull368:Covers full 127 36 129 36:=
  byTotal 128 ufull366 ufull367
private theorem ufull369:Covers full 127 35 129 36:=
  byIndex 35 ufull363 ufull368
private theorem ufull370:Covers full 130 35 131 35:=
  checked 201 289341036778898860 rfl (by decide) (by unfold Allows; decide)
private theorem ufull371:Covers full 130 36 131 36:=
  extraCheck 272745710231482072 rfl (by decide) (by unfold Allows; decide)
private theorem ufull372:Covers full 130 35 131 36:=
  byIndex 35 ufull370 ufull371
private theorem ufull373:Covers full 127 35 131 36:=
  byTotal 129 ufull369 ufull372
private theorem ufull374:Covers full 127 33 131 36:=
  byIndex 34 ufull362 ufull373
private theorem ufull375:Covers full 121 33 131 36:=
  byTotal 126 ufull361 ufull374
private theorem ufull376:Covers full 110 33 131 36:=
  byTotal 120 ufull344 ufull375
private theorem ufull377:Covers full 110 29 131 36:=
  byIndex 32 ufull315 ufull376
private theorem ufull378:Covers full 88 29 131 36:=
  byTotal 109 ufull312 ufull377
private theorem ufull379:Covers full 88 20 131 36:=
  byIndex 28 ufull287 ufull378
private theorem ufull380:Covers full 132 20 153 24:=
  checked 180 189448027222000149 rfl (by decide) (by unfold Allows; decide)
private theorem ufull381:Covers full 132 25 153 28:=
  checked 189 234546745191294452 rfl (by decide) (by unfold Allows; decide)
private theorem ufull382:Covers full 132 20 153 28:=
  byIndex 24 ufull380 ufull381
private theorem ufull383:Covers full 154 20 174 24:=
  checked 188 205648939336360024 rfl (by decide) (by unfold Allows; decide)
private theorem ufull384:Covers full 154 25 174 28:=
  checked 195 257694913895381943 rfl (by decide) (by unfold Allows; decide)
private theorem ufull385:Covers full 154 20 174 28:=
  byIndex 24 ufull383 ufull384
private theorem ufull386:Covers full 132 20 174 28:=
  byTotal 153 ufull382 ufull385
private theorem ufull387:Covers full 132 29 142 32:=
  checked 195 266759795510489947 rfl (by decide) (by unfold Allows; decide)
private theorem ufull388:Covers full 143 29 153 32:=
  checked 197 283890326894102719 rfl (by decide) (by unfold Allows; decide)
private theorem ufull389:Covers full 132 29 153 32:=
  byTotal 142 ufull387 ufull388
private theorem ufull390:Covers full 132 33 134 34:=
  checked 200 291409942751785399 rfl (by decide) (by unfold Allows; decide)
private theorem ufull391:Covers full 135 33 137 34:=
  checked 200 297721385746959504 rfl (by decide) (by unfold Allows; decide)
private theorem ufull392:Covers full 132 33 137 34:=
  byTotal 134 ufull390 ufull391
private theorem ufull393:Covers full 132 35 134 35:=
  checked 202 294258287905504822 rfl (by decide) (by unfold Allows; decide)
private theorem ufull394:Covers full 132 36 134 36:=
  extraCheck 278764429369219801 rfl (by decide) (by unfold Allows; decide)
private theorem ufull395:Covers full 132 35 134 36:=
  byIndex 35 ufull393 ufull394
private theorem ufull396:Covers full 135 35 137 36:=
  extraCheck 284783148506957530 rfl (by decide) (by unfold Allows; decide)
private theorem ufull397:Covers full 132 35 137 36:=
  byTotal 134 ufull395 ufull396
private theorem ufull398:Covers full 132 33 137 36:=
  byIndex 34 ufull392 ufull397
private theorem ufull399:Covers full 138 33 140 33:=
  checked 201 296443369743728343 rfl (by decide) (by unfold Allows; decide)
private theorem ufull400:Covers full 138 34 140 34:=
  checked 202 300977222423117191 rfl (by decide) (by unfold Allows; decide)
private theorem ufull401:Covers full 138 33 140 34:=
  byIndex 33 ufull399 ufull400
private theorem ufull402:Covers full 141 33 142 33:=
  checked 202 299036902321649681 rfl (by decide) (by unfold Allows; decide)
private theorem ufull403:Covers full 141 34 142 34:=
  extraCheck 251964191323235907 rfl (by decide) (by unfold Allows; decide)
private theorem ufull404:Covers full 141 33 142 34:=
  byIndex 33 ufull402 ufull403
private theorem ufull405:Covers full 138 33 142 34:=
  byTotal 140 ufull401 ufull404
private theorem ufull406:Covers full 138 35 142 36:=
  extraCheck 294814347069853746 rfl (by decide) (by unfold Allows; decide)
private theorem ufull407:Covers full 138 33 142 36:=
  byIndex 34 ufull405 ufull406
private theorem ufull408:Covers full 132 33 142 36:=
  byTotal 137 ufull398 ufull407
private theorem ufull409:Covers full 143 33 145 33:=
  checked 202 305161698950419089 rfl (by decide) (by unfold Allows; decide)
private theorem ufull410:Covers full 143 34 145 34:=
  extraCheck 257123337671988184 rfl (by decide) (by unfold Allows; decide)
private theorem ufull411:Covers full 143 33 145 34:=
  byIndex 33 ufull409 ufull410
private theorem ufull412:Covers full 146 33 148 34:=
  extraCheck 262282484020740461 rfl (by decide) (by unfold Allows; decide)
private theorem ufull413:Covers full 143 33 148 34:=
  byTotal 145 ufull411 ufull412
private theorem ufull414:Covers full 143 35 148 36:=
  extraCheck 306851785345329205 rfl (by decide) (by unfold Allows; decide)
private theorem ufull415:Covers full 143 33 148 36:=
  byIndex 34 ufull413 ufull414
private theorem ufull416:Covers full 149 33 153 34:=
  extraCheck 270881061268660922 rfl (by decide) (by unfold Allows; decide)
private theorem ufull417:Covers full 149 35 153 36:=
  extraCheck 316882983908225421 rfl (by decide) (by unfold Allows; decide)
private theorem ufull418:Covers full 149 33 153 36:=
  byIndex 34 ufull416 ufull417
private theorem ufull419:Covers full 143 33 153 36:=
  byTotal 148 ufull415 ufull418
private theorem ufull420:Covers full 132 33 153 36:=
  byTotal 142 ufull408 ufull419
private theorem ufull421:Covers full 132 29 153 36:=
  byIndex 32 ufull389 ufull420
private theorem ufull422:Covers full 154 29 159 32:=
  checked 200 290245968467312574 rfl (by decide) (by unfold Allows; decide)
private theorem ufull423:Covers full 160 29 164 32:=
  checked 201 297634172206554470 rfl (by decide) (by unfold Allows; decide)
private theorem ufull424:Covers full 154 29 164 32:=
  byTotal 159 ufull422 ufull423
private theorem ufull425:Covers full 165 29 174 32:=
  extraCheck 259077953172498759 rfl (by decide) (by unfold Allows; decide)
private theorem ufull426:Covers full 154 29 174 32:=
  byTotal 164 ufull424 ufull425
private theorem ufull427:Covers full 154 33 159 34:=
  extraCheck 281199353966165476 rfl (by decide) (by unfold Allows; decide)
private theorem ufull428:Covers full 154 35 156 36:=
  extraCheck 322901703045963150 rfl (by decide) (by unfold Allows; decide)
private theorem ufull429:Covers full 157 35 159 36:=
  extraCheck 328920422183700880 rfl (by decide) (by unfold Allows; decide)
private theorem ufull430:Covers full 154 35 159 36:=
  byTotal 156 ufull428 ufull429
private theorem ufull431:Covers full 154 33 159 36:=
  byIndex 34 ufull427 ufull430
private theorem ufull432:Covers full 160 33 164 34:=
  extraCheck 289797931214085937 rfl (by decide) (by unfold Allows; decide)
private theorem ufull433:Covers full 160 35 162 35:=
  extraCheck 292078382001167315 rfl (by decide) (by unfold Allows; decide)
private theorem ufull434:Covers full 160 36 162 36:=
  extraCheck 334939141321438609 rfl (by decide) (by unfold Allows; decide)
private theorem ufull435:Covers full 160 35 162 36:=
  byIndex 35 ufull433 ufull434
private theorem ufull436:Covers full 163 35 164 35:=
  extraCheck 295585640676059391 rfl (by decide) (by unfold Allows; decide)
private theorem ufull437:Covers full 163 36 164 36:=
  extraCheck 338951620746597096 rfl (by decide) (by unfold Allows; decide)
private theorem ufull438:Covers full 163 35 164 36:=
  byIndex 35 ufull436 ufull437
private theorem ufull439:Covers full 160 35 164 36:=
  byTotal 162 ufull435 ufull438
private theorem ufull440:Covers full 160 33 164 36:=
  byIndex 34 ufull432 ufull439
private theorem ufull441:Covers full 154 33 164 36:=
  byTotal 159 ufull431 ufull440
private theorem ufull442:Covers full 165 33 174 34:=
  extraCheck 306995085709926860 rfl (by decide) (by unfold Allows; decide)
private theorem ufull443:Covers full 165 35 167 35:=
  extraCheck 300846528688397505 rfl (by decide) (by unfold Allows; decide)
private theorem ufull444:Covers full 165 36 165 36:=
  extraCheck 340957860459176339 rfl (by decide) (by unfold Allows; decide)
private theorem ufull445:Covers full 166 36 166 36:=
  extraCheck 342964100171755582 rfl (by decide) (by unfold Allows; decide)
private theorem ufull446:Covers full 165 36 166 36:=
  byTotal 165 ufull444 ufull445
private theorem ufull447:Covers full 167 36 167 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull448:Covers full 165 36 167 36:=
  byTotal 166 ufull446 ufull447
private theorem ufull449:Covers full 165 35 167 36:=
  byIndex 35 ufull443 ufull448
private theorem ufull450:Covers full 168 35 169 35:=
  extraCheck 304353787363289580 rfl (by decide) (by unfold Allows; decide)
private theorem ufull451:Covers full 168 36 168 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull452:Covers full 169 36 169 36:=
  empty_tile (by decide)
private theorem ufull453:Covers full 168 36 169 36:=
  byTotal 168 ufull451 ufull452
private theorem ufull454:Covers full 168 35 169 36:=
  byIndex 35 ufull450 ufull453
private theorem ufull455:Covers full 165 35 169 36:=
  byTotal 167 ufull449 ufull454
private theorem ufull456:Covers full 170 35 172 35:=
  extraCheck 309614675375627694 rfl (by decide) (by unfold Allows; decide)
private theorem ufull457:Covers full 170 36 172 36:=
  empty_tile (by decide)
private theorem ufull458:Covers full 170 35 172 36:=
  byIndex 35 ufull456 ufull457
private theorem ufull459:Covers full 173 35 174 35:=
  extraCheck 313121934050519769 rfl (by decide) (by unfold Allows; decide)
private theorem ufull460:Covers full 173 36 174 36:=
  empty_tile (by decide)
private theorem ufull461:Covers full 173 35 174 36:=
  byIndex 35 ufull459 ufull460
private theorem ufull462:Covers full 170 35 174 36:=
  byTotal 172 ufull458 ufull461
private theorem ufull463:Covers full 165 35 174 36:=
  byTotal 169 ufull455 ufull462
private theorem ufull464:Covers full 165 33 174 36:=
  byIndex 34 ufull442 ufull463
private theorem ufull465:Covers full 154 33 174 36:=
  byTotal 164 ufull441 ufull464
private theorem ufull466:Covers full 154 29 174 36:=
  byIndex 32 ufull426 ufull465
private theorem ufull467:Covers full 132 29 174 36:=
  byTotal 153 ufull421 ufull466
private theorem ufull468:Covers full 132 20 174 36:=
  byIndex 28 ufull386 ufull467
private theorem ufull469:Covers full 88 20 174 36:=
  byTotal 131 ufull379 ufull468
private theorem ufull470:Covers full 88 3 174 36:=
  byIndex 19 ufull280 ufull469
private theorem ufull471:Covers full 1 3 174 36:=
  byTotal 87 ufull273 ufull470
private theorem ufull472:Covers full 1 37 22 41:=
  checked 158 156297768833488555 rfl (by decide) (by unfold Allows; decide)
private theorem ufull473:Covers full 1 42 22 45:=
  checked 171 206539767343842890 rfl (by decide) (by unfold Allows; decide)
private theorem ufull474:Covers full 1 37 22 45:=
  byIndex 41 ufull472 ufull473
private theorem ufull475:Covers full 23 37 44 41:=
  checked 170 173973562929275442 rfl (by decide) (by unfold Allows; decide)
private theorem ufull476:Covers full 23 42 44 45:=
  checked 180 227338271346363377 rfl (by decide) (by unfold Allows; decide)
private theorem ufull477:Covers full 23 37 44 45:=
  byIndex 41 ufull475 ufull476
private theorem ufull478:Covers full 1 37 44 45:=
  byTotal 22 ufull474 ufull477
private theorem ufull479:Covers full 1 46 11 49:=
  empty_tile (by decide)
private theorem ufull480:Covers full 12 46 22 49:=
  checked 184 233933521529766782 rfl (by decide) (by unfold Allows; decide)
private theorem ufull481:Covers full 1 46 22 49:=
  byTotal 11 ufull479 ufull480
private theorem ufull482:Covers full 1 50 11 53:=
  empty_tile (by decide)
private theorem ufull483:Covers full 12 50 17 53:=
  checked 190 264232120816143899 rfl (by decide) (by unfold Allows; decide)
private theorem ufull484:Covers full 18 50 22 53:=
  checked 192 269993063926413635 rfl (by decide) (by unfold Allows; decide)
private theorem ufull485:Covers full 12 50 22 53:=
  byTotal 17 ufull483 ufull484
private theorem ufull486:Covers full 1 50 22 53:=
  byTotal 11 ufull482 ufull485
private theorem ufull487:Covers full 1 46 22 53:=
  byIndex 49 ufull481 ufull486
private theorem ufull488:Covers full 23 46 33 49:=
  checked 187 247248451577572253 rfl (by decide) (by unfold Allows; decide)
private theorem ufull489:Covers full 34 46 44 49:=
  checked 191 258752461615206391 rfl (by decide) (by unfold Allows; decide)
private theorem ufull490:Covers full 23 46 44 49:=
  byTotal 33 ufull488 ufull489
private theorem ufull491:Covers full 23 50 28 51:=
  checked 193 270088164519319058 rfl (by decide) (by unfold Allows; decide)
private theorem ufull492:Covers full 23 52 28 53:=
  checked 196 274452995178549734 rfl (by decide) (by unfold Allows; decide)
private theorem ufull493:Covers full 23 50 28 53:=
  byIndex 51 ufull491 ufull492
private theorem ufull494:Covers full 29 50 33 51:=
  checked 195 275698092438249422 rfl (by decide) (by unfold Allows; decide)
private theorem ufull495:Covers full 29 52 33 53:=
  checked 198 279931849020171111 rfl (by decide) (by unfold Allows; decide)
private theorem ufull496:Covers full 29 50 33 53:=
  byIndex 51 ufull494 ufull495
private theorem ufull497:Covers full 23 50 33 53:=
  byTotal 28 ufull493 ufull496
private theorem ufull498:Covers full 34 50 39 51:=
  checked 196 284325247334258086 rfl (by decide) (by unfold Allows; decide)
private theorem ufull499:Covers full 34 52 39 53:=
  checked 199 288405354828067797 rfl (by decide) (by unfold Allows; decide)
private theorem ufull500:Covers full 34 50 39 53:=
  byIndex 51 ufull498 ufull499
private theorem ufull501:Covers full 40 50 44 51:=
  checked 198 289702847307615788 rfl (by decide) (by unfold Allows; decide)
private theorem ufull502:Covers full 40 52 44 53:=
  checked 200 295150924039464752 rfl (by decide) (by unfold Allows; decide)
private theorem ufull503:Covers full 40 50 44 53:=
  byIndex 51 ufull501 ufull502
private theorem ufull504:Covers full 34 50 44 53:=
  byTotal 39 ufull500 ufull503
private theorem ufull505:Covers full 23 50 44 53:=
  byTotal 33 ufull497 ufull504
private theorem ufull506:Covers full 23 46 44 53:=
  byIndex 49 ufull490 ufull505
private theorem ufull507:Covers full 1 46 44 53:=
  byTotal 22 ufull487 ufull506
private theorem ufull508:Covers full 1 37 44 53:=
  byIndex 45 ufull478 ufull507
private theorem ufull509:Covers full 45 37 55 41:=
  checked 179 201750668165218225 rfl (by decide) (by unfold Allows; decide)
private theorem ufull510:Covers full 56 37 66 41:=
  checked 183 233125834360932314 rfl (by decide) (by unfold Allows; decide)
private theorem ufull511:Covers full 45 37 66 41:=
  byTotal 55 ufull509 ufull510
private theorem ufull512:Covers full 45 42 55 45:=
  checked 188 250650462322481202 rfl (by decide) (by unfold Allows; decide)
private theorem ufull513:Covers full 56 42 61 43:=
  checked 191 238061651819662101 rfl (by decide) (by unfold Allows; decide)
private theorem ufull514:Covers full 56 44 61 45:=
  checked 194 266508735502099494 rfl (by decide) (by unfold Allows; decide)
private theorem ufull515:Covers full 56 42 61 45:=
  byIndex 43 ufull513 ufull514
private theorem ufull516:Covers full 62 42 66 43:=
  checked 193 253148172097204494 rfl (by decide) (by unfold Allows; decide)
private theorem ufull517:Covers full 62 44 66 45:=
  checked 196 283318804526438622 rfl (by decide) (by unfold Allows; decide)
private theorem ufull518:Covers full 62 42 66 45:=
  byIndex 43 ufull516 ufull517
private theorem ufull519:Covers full 56 42 66 45:=
  byTotal 61 ufull515 ufull518
private theorem ufull520:Covers full 45 42 66 45:=
  byTotal 55 ufull512 ufull519
private theorem ufull521:Covers full 45 37 66 45:=
  byIndex 41 ufull511 ufull520
private theorem ufull522:Covers full 67 37 72 39:=
  checked 187 238775596921554480 rfl (by decide) (by unfold Allows; decide)
private theorem ufull523:Covers full 73 37 77 39:=
  checked 189 251462005356394390 rfl (by decide) (by unfold Allows; decide)
private theorem ufull524:Covers full 67 37 77 39:=
  byTotal 72 ufull522 ufull523
private theorem ufull525:Covers full 67 40 77 41:=
  checked 192 256175570226757806 rfl (by decide) (by unfold Allows; decide)
private theorem ufull526:Covers full 67 37 77 41:=
  byIndex 39 ufull524 ufull525
private theorem ufull527:Covers full 78 37 82 39:=
  checked 191 263878490207514303 rfl (by decide) (by unfold Allows; decide)
private theorem ufull528:Covers full 83 37 87 38:=
  checked 192 244133654170502788 rfl (by decide) (by unfold Allows; decide)
private theorem ufull529:Covers full 83 39 87 39:=
  checked 195 273158225634041778 rfl (by decide) (by unfold Allows; decide)
private theorem ufull530:Covers full 83 37 87 39:=
  byIndex 38 ufull528 ufull529
private theorem ufull531:Covers full 78 37 87 39:=
  byTotal 82 ufull527 ufull530
private theorem ufull532:Covers full 78 40 82 41:=
  checked 195 267453443864051385 rfl (by decide) (by unfold Allows; decide)
private theorem ufull533:Covers full 83 40 87 41:=
  checked 196 281269117466002623 rfl (by decide) (by unfold Allows; decide)
private theorem ufull534:Covers full 78 40 87 41:=
  byTotal 82 ufull532 ufull533
private theorem ufull535:Covers full 78 37 87 41:=
  byIndex 39 ufull531 ufull534
private theorem ufull536:Covers full 67 37 87 41:=
  byTotal 77 ufull526 ufull535
private theorem ufull537:Covers full 67 42 72 43:=
  checked 195 271402225448519315 rfl (by decide) (by unfold Allows; decide)
private theorem ufull538:Covers full 67 44 69 44:=
  checked 197 262443571402840733 rfl (by decide) (by unfold Allows; decide)
private theorem ufull539:Covers full 67 45 69 45:=
  checked 198 292035619226787921 rfl (by decide) (by unfold Allows; decide)
private theorem ufull540:Covers full 67 44 69 45:=
  byIndex 44 ufull538 ufull539
private theorem ufull541:Covers full 70 44 72 44:=
  checked 198 271542693099257563 rfl (by decide) (by unfold Allows; decide)
private theorem ufull542:Covers full 70 45 70 45:=
  checked 199 294400091366142728 rfl (by decide) (by unfold Allows; decide)
private theorem ufull543:Covers full 71 45 71 45:=
  checked 199 298254541154613800 rfl (by decide) (by unfold Allows; decide)
private theorem ufull544:Covers full 70 45 71 45:=
  byTotal 70 ufull542 ufull543
private theorem ufull545:Covers full 72 45 72 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull546:Covers full 70 45 72 45:=
  byTotal 71 ufull544 ufull545
private theorem ufull547:Covers full 70 44 72 45:=
  byIndex 44 ufull541 ufull546
private theorem ufull548:Covers full 67 44 72 45:=
  byTotal 69 ufull540 ufull547
private theorem ufull549:Covers full 67 42 72 45:=
  byIndex 43 ufull537 ufull548
private theorem ufull550:Covers full 73 42 75 43:=
  checked 196 280387381243207957 rfl (by decide) (by unfold Allows; decide)
private theorem ufull551:Covers full 76 42 77 43:=
  checked 197 285833966198392202 rfl (by decide) (by unfold Allows; decide)
private theorem ufull552:Covers full 73 42 77 43:=
  byTotal 75 ufull550 ufull551
private theorem ufull553:Covers full 73 44 75 44:=
  checked 199 280548966615098711 rfl (by decide) (by unfold Allows; decide)
private theorem ufull554:Covers full 73 45 73 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull555:Covers full 74 45 74 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull556:Covers full 73 45 74 45:=
  byTotal 73 ufull554 ufull555
private theorem ufull557:Covers full 75 45 75 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull558:Covers full 73 45 75 45:=
  byTotal 74 ufull556 ufull557
private theorem ufull559:Covers full 73 44 75 45:=
  byIndex 44 ufull553 ufull558
private theorem ufull560:Covers full 76 44 77 44:=
  checked 199 287476763561371236 rfl (by decide) (by unfold Allows; decide)
private theorem ufull561:Covers full 76 45 76 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull562:Covers full 77 45 77 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull563:Covers full 76 45 77 45:=
  byTotal 76 ufull561 ufull562
private theorem ufull564:Covers full 76 44 77 45:=
  byIndex 44 ufull560 ufull563
private theorem ufull565:Covers full 73 44 77 45:=
  byTotal 75 ufull559 ufull564
private theorem ufull566:Covers full 73 42 77 45:=
  byIndex 43 ufull552 ufull565
private theorem ufull567:Covers full 67 42 77 45:=
  byTotal 72 ufull549 ufull566
private theorem ufull568:Covers full 78 42 79 42:=
  checked 197 288012034796782990 rfl (by decide) (by unfold Allows; decide)
private theorem ufull569:Covers full 80 42 80 42:=
  checked 198 289909925704564841 rfl (by decide) (by unfold Allows; decide)
private theorem ufull570:Covers full 78 42 80 42:=
  byTotal 79 ufull568 ufull569
private theorem ufull571:Covers full 78 43 80 43:=
  checked 199 293149626205670992 rfl (by decide) (by unfold Allows; decide)
private theorem ufull572:Covers full 78 42 80 43:=
  byIndex 42 ufull570 ufull571
private theorem ufull573:Covers full 81 42 81 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull574:Covers full 82 42 82 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull575:Covers full 81 42 82 42:=
  byTotal 81 ufull573 ufull574
private theorem ufull576:Covers full 81 43 81 43:=
  checked 199 296560403916255052 rfl (by decide) (by unfold Allows; decide)
private theorem ufull577:Covers full 82 43 82 43:=
  checked 200 298448485273403381 rfl (by decide) (by unfold Allows; decide)
private theorem ufull578:Covers full 81 43 82 43:=
  byTotal 81 ufull576 ufull577
private theorem ufull579:Covers full 81 42 82 43:=
  byIndex 42 ufull575 ufull578
private theorem ufull580:Covers full 78 42 82 43:=
  byTotal 80 ufull572 ufull579
private theorem ufull581:Covers full 83 42 83 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull582:Covers full 84 42 84 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull583:Covers full 83 42 84 42:=
  byTotal 83 ufull581 ufull582
private theorem ufull584:Covers full 85 42 85 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull585:Covers full 83 42 85 42:=
  byTotal 84 ufull583 ufull584
private theorem ufull586:Covers full 83 43 83 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull587:Covers full 84 43 84 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull588:Covers full 83 43 84 43:=
  byTotal 83 ufull586 ufull587
private theorem ufull589:Covers full 85 43 85 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull590:Covers full 83 43 85 43:=
  byTotal 84 ufull588 ufull589
private theorem ufull591:Covers full 83 42 85 43:=
  byIndex 42 ufull585 ufull590
private theorem ufull592:Covers full 86 42 86 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull593:Covers full 87 42 87 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull594:Covers full 86 42 87 42:=
  byTotal 86 ufull592 ufull593
private theorem ufull595:Covers full 86 43 86 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull596:Covers full 87 43 87 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull597:Covers full 86 43 87 43:=
  byTotal 86 ufull595 ufull596
private theorem ufull598:Covers full 86 42 87 43:=
  byIndex 42 ufull594 ufull597
private theorem ufull599:Covers full 83 42 87 43:=
  byTotal 85 ufull591 ufull598
private theorem ufull600:Covers full 78 42 87 43:=
  byTotal 82 ufull580 ufull599
private theorem ufull601:Covers full 78 44 80 44:=
  checked 200 296356436346359822 rfl (by decide) (by unfold Allows; decide)
private theorem ufull602:Covers full 78 45 78 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull603:Covers full 79 45 79 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull604:Covers full 78 45 79 45:=
  byTotal 78 ufull602 ufull603
private theorem ufull605:Covers full 80 45 80 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull606:Covers full 78 45 80 45:=
  byTotal 79 ufull604 ufull605
private theorem ufull607:Covers full 78 44 80 45:=
  byIndex 44 ufull601 ufull606
private theorem ufull608:Covers full 81 44 82 44:=
  checked 200 303249066810671573 rfl (by decide) (by unfold Allows; decide)
private theorem ufull609:Covers full 81 45 81 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull610:Covers full 82 45 82 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull611:Covers full 81 45 82 45:=
  byTotal 81 ufull609 ufull610
private theorem ufull612:Covers full 81 44 82 45:=
  byIndex 44 ufull608 ufull611
private theorem ufull613:Covers full 78 44 82 45:=
  byTotal 80 ufull607 ufull612
private theorem ufull614:Covers full 83 44 83 44:=
  checked 201 305146415466853573 rfl (by decide) (by unfold Allows; decide)
private theorem ufull615:Covers full 84 44 84 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull616:Covers full 83 44 84 44:=
  byTotal 83 ufull614 ufull615
private theorem ufull617:Covers full 85 44 85 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull618:Covers full 83 44 85 44:=
  byTotal 84 ufull616 ufull617
private theorem ufull619:Covers full 83 45 83 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull620:Covers full 84 45 84 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull621:Covers full 83 45 84 45:=
  byTotal 83 ufull619 ufull620
private theorem ufull622:Covers full 85 45 85 45:=
  extraCheck 286450208655057789 rfl (by decide) (by unfold Allows; decide)
private theorem ufull623:Covers full 83 45 85 45:=
  byTotal 84 ufull621 ufull622
private theorem ufull624:Covers full 83 44 85 45:=
  byIndex 44 ufull618 ufull623
private theorem ufull625:Covers full 86 44 86 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull626:Covers full 87 44 87 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull627:Covers full 86 44 87 44:=
  byTotal 86 ufull625 ufull626
private theorem ufull628:Covers full 86 45 87 45:=
  extraCheck 292719687149168412 rfl (by decide) (by unfold Allows; decide)
private theorem ufull629:Covers full 86 44 87 45:=
  byIndex 44 ufull627 ufull628
private theorem ufull630:Covers full 83 44 87 45:=
  byTotal 85 ufull624 ufull629
private theorem ufull631:Covers full 78 44 87 45:=
  byTotal 82 ufull613 ufull630
private theorem ufull632:Covers full 78 42 87 45:=
  byIndex 43 ufull600 ufull631
private theorem ufull633:Covers full 67 42 87 45:=
  byTotal 77 ufull567 ufull632
private theorem ufull634:Covers full 67 37 87 45:=
  byIndex 41 ufull536 ufull633
private theorem ufull635:Covers full 45 37 87 45:=
  byTotal 66 ufull521 ufull634
private theorem ufull636:Covers full 45 46 50 49:=
  checked 194 263688994183988510 rfl (by decide) (by unfold Allows; decide)
private theorem ufull637:Covers full 51 46 55 49:=
  checked 196 279513229288661098 rfl (by decide) (by unfold Allows; decide)
private theorem ufull638:Covers full 45 46 55 49:=
  byTotal 50 ufull636 ufull637
private theorem ufull639:Covers full 56 46 61 47:=
  checked 197 270503243009100752 rfl (by decide) (by unfold Allows; decide)
private theorem ufull640:Covers full 56 48 58 49:=
  checked 199 288573681501184020 rfl (by decide) (by unfold Allows; decide)
private theorem ufull641:Covers full 59 48 61 49:=
  checked 200 300379847186561136 rfl (by decide) (by unfold Allows; decide)
private theorem ufull642:Covers full 56 48 61 49:=
  byTotal 58 ufull640 ufull641
private theorem ufull643:Covers full 56 46 61 49:=
  byIndex 47 ufull639 ufull642
private theorem ufull644:Covers full 62 46 66 47:=
  checked 198 289059323278741148 rfl (by decide) (by unfold Allows; decide)
private theorem ufull645:Covers full 62 48 63 48:=
  checked 201 303260043582102218 rfl (by decide) (by unfold Allows; decide)
private theorem ufull646:Covers full 64 48 64 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull647:Covers full 62 48 64 48:=
  byTotal 63 ufull645 ufull646
private theorem ufull648:Covers full 62 49 64 49:=
  checked 202 310498584006397084 rfl (by decide) (by unfold Allows; decide)
private theorem ufull649:Covers full 62 48 64 49:=
  byIndex 48 ufull647 ufull648
private theorem ufull650:Covers full 65 48 65 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull651:Covers full 66 48 66 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull652:Covers full 65 48 66 48:=
  byTotal 65 ufull650 ufull651
private theorem ufull653:Covers full 65 49 66 49:=
  extraCheck 263618853796486875 rfl (by decide) (by unfold Allows; decide)
private theorem ufull654:Covers full 65 48 66 49:=
  byIndex 48 ufull652 ufull653
private theorem ufull655:Covers full 62 48 66 49:=
  byTotal 64 ufull649 ufull654
private theorem ufull656:Covers full 62 46 66 49:=
  byIndex 47 ufull644 ufull655
private theorem ufull657:Covers full 56 46 66 49:=
  byTotal 61 ufull643 ufull656
private theorem ufull658:Covers full 45 46 66 49:=
  byTotal 55 ufull638 ufull657
private theorem ufull659:Covers full 45 50 50 51:=
  checked 199 298126501083433675 rfl (by decide) (by unfold Allows; decide)
private theorem ufull660:Covers full 45 52 50 53:=
  checked 201 303461974864355949 rfl (by decide) (by unfold Allows; decide)
private theorem ufull661:Covers full 45 50 50 53:=
  byIndex 51 ufull659 ufull660
private theorem ufull662:Covers full 51 50 53 51:=
  checked 200 301538902061101325 rfl (by decide) (by unfold Allows; decide)
private theorem ufull663:Covers full 54 50 55 51:=
  checked 201 305482695958417707 rfl (by decide) (by unfold Allows; decide)
private theorem ufull664:Covers full 51 50 55 51:=
  byTotal 53 ufull662 ufull663
private theorem ufull665:Covers full 51 52 55 53:=
  extraCheck 257905739368593875 rfl (by decide) (by unfold Allows; decide)
private theorem ufull666:Covers full 51 50 55 53:=
  byIndex 51 ufull664 ufull665
private theorem ufull667:Covers full 45 50 55 53:=
  byTotal 50 ufull661 ufull666
private theorem ufull668:Covers full 56 50 58 50:=
  checked 202 288307480566947343 rfl (by decide) (by unfold Allows; decide)
private theorem ufull669:Covers full 56 51 58 51:=
  extraCheck 263056664161214901 rfl (by decide) (by unfold Allows; decide)
private theorem ufull670:Covers full 56 50 58 51:=
  byIndex 50 ufull668 ufull669
private theorem ufull671:Covers full 59 50 61 50:=
  checked 202 301624566872837680 rfl (by decide) (by unfold Allows; decide)
private theorem ufull672:Covers full 59 51 61 51:=
  extraCheck 275135843676094923 rfl (by decide) (by unfold Allows; decide)
private theorem ufull673:Covers full 59 50 61 51:=
  byIndex 50 ufull671 ufull672
private theorem ufull674:Covers full 56 50 61 51:=
  byTotal 58 ufull670 ufull673
private theorem ufull675:Covers full 56 52 61 53:=
  extraCheck 282693978495236971 rfl (by decide) (by unfold Allows; decide)
private theorem ufull676:Covers full 56 50 61 53:=
  byIndex 51 ufull674 ufull675
private theorem ufull677:Covers full 62 50 66 53:=
  extraCheck 303350844434106218 rfl (by decide) (by unfold Allows; decide)
private theorem ufull678:Covers full 56 50 66 53:=
  byTotal 61 ufull676 ufull677
private theorem ufull679:Covers full 45 50 66 53:=
  byTotal 55 ufull667 ufull678
private theorem ufull680:Covers full 45 46 66 53:=
  byIndex 49 ufull658 ufull679
private theorem ufull681:Covers full 67 46 69 47:=
  checked 200 297969194805623912 rfl (by decide) (by unfold Allows; decide)
private theorem ufull682:Covers full 70 46 71 46:=
  checked 200 301303038074233012 rfl (by decide) (by unfold Allows; decide)
private theorem ufull683:Covers full 72 46 72 46:=
  checked 201 303653174088146294 rfl (by decide) (by unfold Allows; decide)
private theorem ufull684:Covers full 70 46 72 46:=
  byTotal 71 ufull682 ufull683
private theorem ufull685:Covers full 70 47 71 47:=
  checked 201 304320742095674252 rfl (by decide) (by unfold Allows; decide)
private theorem ufull686:Covers full 72 47 72 47:=
  checked 202 306699973437493957 rfl (by decide) (by unfold Allows; decide)
private theorem ufull687:Covers full 70 47 72 47:=
  byTotal 71 ufull685 ufull686
private theorem ufull688:Covers full 70 46 72 47:=
  byIndex 46 ufull684 ufull687
private theorem ufull689:Covers full 67 46 72 47:=
  byTotal 69 ufull681 ufull688
private theorem ufull690:Covers full 67 48 67 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull691:Covers full 68 48 68 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull692:Covers full 67 48 68 48:=
  byTotal 67 ufull690 ufull691
private theorem ufull693:Covers full 69 48 69 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull694:Covers full 67 48 69 48:=
  byTotal 68 ufull692 ufull693
private theorem ufull695:Covers full 67 49 69 49:=
  extraCheck 274466938118148601 rfl (by decide) (by unfold Allows; decide)
private theorem ufull696:Covers full 67 48 69 49:=
  byIndex 48 ufull694 ufull695
private theorem ufull697:Covers full 70 48 72 49:=
  extraCheck 285315022439810327 rfl (by decide) (by unfold Allows; decide)
private theorem ufull698:Covers full 67 48 72 49:=
  byTotal 69 ufull696 ufull697
private theorem ufull699:Covers full 67 46 72 49:=
  byIndex 47 ufull689 ufull698
private theorem ufull700:Covers full 73 46 73 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull701:Covers full 74 46 74 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull702:Covers full 73 46 74 46:=
  byTotal 73 ufull700 ufull701
private theorem ufull703:Covers full 75 46 75 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull704:Covers full 73 46 75 46:=
  byTotal 74 ufull702 ufull703
private theorem ufull705:Covers full 73 47 73 47:=
  checked 202 310608454739593432 rfl (by decide) (by unfold Allows; decide)
private theorem ufull706:Covers full 74 47 74 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull707:Covers full 73 47 74 47:=
  byTotal 73 ufull705 ufull706
private theorem ufull708:Covers full 75 47 75 47:=
  extraCheck 262932191084708233 rfl (by decide) (by unfold Allows; decide)
private theorem ufull709:Covers full 73 47 75 47:=
  byTotal 74 ufull707 ufull708
private theorem ufull710:Covers full 73 46 75 47:=
  byIndex 46 ufull704 ufull709
private theorem ufull711:Covers full 76 46 76 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull712:Covers full 77 46 77 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull713:Covers full 76 46 77 46:=
  byTotal 76 ufull711 ufull712
private theorem ufull714:Covers full 76 47 77 47:=
  extraCheck 269386861450831018 rfl (by decide) (by unfold Allows; decide)
private theorem ufull715:Covers full 76 46 77 47:=
  byIndex 46 ufull713 ufull714
private theorem ufull716:Covers full 73 46 77 47:=
  byTotal 75 ufull710 ufull715
private theorem ufull717:Covers full 73 48 77 49:=
  extraCheck 303395162975913203 rfl (by decide) (by unfold Allows; decide)
private theorem ufull718:Covers full 73 46 77 49:=
  byIndex 47 ufull716 ufull717
private theorem ufull719:Covers full 67 46 77 49:=
  byTotal 72 ufull699 ufull718
private theorem ufull720:Covers full 78 46 78 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull721:Covers full 79 46 79 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull722:Covers full 78 46 79 46:=
  byTotal 78 ufull720 ufull721
private theorem ufull723:Covers full 80 46 80 46:=
  extraCheck 274922689709898213 rfl (by decide) (by unfold Allows; decide)
private theorem ufull724:Covers full 78 46 80 46:=
  byTotal 79 ufull722 ufull723
private theorem ufull725:Covers full 78 47 80 47:=
  extraCheck 279068867000015196 rfl (by decide) (by unfold Allows; decide)
private theorem ufull726:Covers full 78 46 80 47:=
  byIndex 46 ufull724 ufull725
private theorem ufull727:Covers full 81 46 82 47:=
  extraCheck 285523537366137981 rfl (by decide) (by unfold Allows; decide)
private theorem ufull728:Covers full 78 46 82 47:=
  byTotal 80 ufull726 ufull727
private theorem ufull729:Covers full 83 46 87 47:=
  extraCheck 301660213281444944 rfl (by decide) (by unfold Allows; decide)
private theorem ufull730:Covers full 78 46 87 47:=
  byTotal 82 ufull728 ufull729
private theorem ufull731:Covers full 78 48 80 49:=
  extraCheck 314243247297574929 rfl (by decide) (by unfold Allows; decide)
private theorem ufull732:Covers full 81 48 82 49:=
  extraCheck 321475303512016080 rfl (by decide) (by unfold Allows; decide)
private theorem ufull733:Covers full 78 48 82 49:=
  byTotal 80 ufull731 ufull732
private theorem ufull734:Covers full 83 48 84 48:=
  extraCheck 324050721603475781 rfl (by decide) (by unfold Allows; decide)
private theorem ufull735:Covers full 85 48 85 48:=
  extraCheck 327617355722658042 rfl (by decide) (by unfold Allows; decide)
private theorem ufull736:Covers full 83 48 85 48:=
  byTotal 84 ufull734 ufull735
private theorem ufull737:Covers full 83 49 84 49:=
  extraCheck 328707359726457230 rfl (by decide) (by unfold Allows; decide)
private theorem ufull738:Covers full 85 49 85 49:=
  extraCheck 332323387833677805 rfl (by decide) (by unfold Allows; decide)
private theorem ufull739:Covers full 83 49 85 49:=
  byTotal 84 ufull737 ufull738
private theorem ufull740:Covers full 83 48 85 49:=
  byIndex 48 ufull736 ufull739
private theorem ufull741:Covers full 86 48 86 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull742:Covers full 87 48 87 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull743:Covers full 86 48 87 48:=
  byTotal 86 ufull741 ufull742
private theorem ufull744:Covers full 86 49 86 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull745:Covers full 87 49 87 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull746:Covers full 86 49 87 49:=
  byTotal 86 ufull744 ufull745
private theorem ufull747:Covers full 86 48 87 49:=
  byIndex 48 ufull743 ufull746
private theorem ufull748:Covers full 83 48 87 49:=
  byTotal 85 ufull740 ufull747
private theorem ufull749:Covers full 78 48 87 49:=
  byTotal 82 ufull733 ufull748
private theorem ufull750:Covers full 78 46 87 49:=
  byIndex 47 ufull730 ufull749
private theorem ufull751:Covers full 67 46 87 49:=
  byTotal 77 ufull719 ufull750
private theorem ufull752:Covers full 67 50 72 51:=
  extraCheck 319426168563988335 rfl (by decide) (by unfold Allows; decide)
private theorem ufull753:Covers full 67 52 72 53:=
  extraCheck 328139083560749313 rfl (by decide) (by unfold Allows; decide)
private theorem ufull754:Covers full 67 50 72 53:=
  byIndex 51 ufull752 ufull753
private theorem ufull755:Covers full 73 50 75 50:=
  extraCheck 300375198992108675 rfl (by decide) (by unfold Allows; decide)
private theorem ufull756:Covers full 73 51 75 51:=
  extraCheck 331505348078868357 rfl (by decide) (by unfold Allows; decide)
private theorem ufull757:Covers full 73 50 75 51:=
  byIndex 50 ufull755 ufull756
private theorem ufull758:Covers full 76 50 77 50:=
  extraCheck 307706043182626454 rfl (by decide) (by unfold Allows; decide)
private theorem ufull759:Covers full 76 51 76 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull760:Covers full 77 51 77 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull761:Covers full 76 51 77 51:=
  byTotal 76 ufull759 ufull760
private theorem ufull762:Covers full 76 50 77 51:=
  byIndex 50 ufull758 ufull761
private theorem ufull763:Covers full 73 50 77 51:=
  byTotal 75 ufull757 ufull762
private theorem ufull764:Covers full 73 52 75 52:=
  extraCheck 336019275601469609 rfl (by decide) (by unfold Allows; decide)
private theorem ufull765:Covers full 73 53 75 53:=
  extraCheck 340533203124070861 rfl (by decide) (by unfold Allows; decide)
private theorem ufull766:Covers full 73 52 75 53:=
  byIndex 52 ufull764 ufull765
private theorem ufull767:Covers full 76 52 76 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull768:Covers full 77 52 77 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull769:Covers full 76 52 77 52:=
  byTotal 76 ufull767 ufull768
private theorem ufull770:Covers full 76 53 76 53:=
  extraCheck 344664576311844711 rfl (by decide) (by unfold Allows; decide)
private theorem ufull771:Covers full 77 53 77 53:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull772:Covers full 76 53 77 53:=
  byTotal 76 ufull770 ufull771
private theorem ufull773:Covers full 76 52 77 53:=
  byIndex 52 ufull769 ufull772
private theorem ufull774:Covers full 73 52 77 53:=
  byTotal 75 ufull766 ufull773
private theorem ufull775:Covers full 73 50 77 53:=
  byIndex 51 ufull763 ufull774
private theorem ufull776:Covers full 67 50 77 53:=
  byTotal 72 ufull754 ufull775
private theorem ufull777:Covers full 78 50 80 50:=
  extraCheck 318702309468403122 rfl (by decide) (by unfold Allows; decide)
private theorem ufull778:Covers full 78 51 78 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull779:Covers full 79 51 79 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull780:Covers full 78 51 79 51:=
  byTotal 78 ufull778 ufull779
private theorem ufull781:Covers full 80 51 80 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull782:Covers full 78 51 80 51:=
  byTotal 79 ufull780 ufull781
private theorem ufull783:Covers full 78 50 80 51:=
  byIndex 50 ufull777 ufull782
private theorem ufull784:Covers full 81 50 82 50:=
  extraCheck 326033153658920900 rfl (by decide) (by unfold Allows; decide)
private theorem ufull785:Covers full 81 51 81 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull786:Covers full 82 51 82 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull787:Covers full 81 51 82 51:=
  byTotal 81 ufull785 ufull786
private theorem ufull788:Covers full 81 50 82 51:=
  byIndex 50 ufull784 ufull787
private theorem ufull789:Covers full 78 50 82 51:=
  byTotal 80 ufull783 ufull788
private theorem ufull790:Covers full 83 50 84 50:=
  extraCheck 333363997849438679 rfl (by decide) (by unfold Allows; decide)
private theorem ufull791:Covers full 85 50 85 50:=
  extraCheck 337029419944697568 rfl (by decide) (by unfold Allows; decide)
private theorem ufull792:Covers full 83 50 85 50:=
  byTotal 84 ufull790 ufull791
private theorem ufull793:Covers full 83 51 83 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull794:Covers full 84 51 84 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull795:Covers full 83 51 84 51:=
  byTotal 83 ufull793 ufull794
private theorem ufull796:Covers full 85 51 85 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull797:Covers full 83 51 85 51:=
  byTotal 84 ufull795 ufull796
private theorem ufull798:Covers full 83 50 85 51:=
  byIndex 50 ufull792 ufull797
private theorem ufull799:Covers full 86 50 86 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull800:Covers full 87 50 87 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull801:Covers full 86 50 87 50:=
  byTotal 86 ufull799 ufull800
private theorem ufull802:Covers full 86 51 86 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull803:Covers full 87 51 87 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull804:Covers full 86 51 87 51:=
  byTotal 86 ufull802 ufull803
private theorem ufull805:Covers full 86 50 87 51:=
  byIndex 50 ufull801 ufull804
private theorem ufull806:Covers full 83 50 87 51:=
  byTotal 85 ufull798 ufull805
private theorem ufull807:Covers full 78 50 87 51:=
  byTotal 82 ufull789 ufull806
private theorem ufull808:Covers full 78 52 78 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull809:Covers full 79 52 79 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull810:Covers full 78 52 79 52:=
  byTotal 78 ufull808 ufull809
private theorem ufull811:Covers full 80 52 80 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull812:Covers full 78 52 80 52:=
  byTotal 79 ufull810 ufull811
private theorem ufull813:Covers full 78 53 78 53:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull814:Covers full 79 53 79 53:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull815:Covers full 78 53 79 53:=
  byTotal 78 ufull813 ufull814
private theorem ufull816:Covers full 80 53 80 53:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull817:Covers full 78 53 80 53:=
  byTotal 79 ufull815 ufull816
private theorem ufull818:Covers full 78 52 80 53:=
  byIndex 52 ufull812 ufull817
private theorem ufull819:Covers full 81 52 81 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull820:Covers full 82 52 82 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull821:Covers full 81 52 82 52:=
  byTotal 81 ufull819 ufull820
private theorem ufull822:Covers full 81 53 81 53:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull823:Covers full 82 53 82 53:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull824:Covers full 81 53 82 53:=
  byTotal 81 ufull822 ufull823
private theorem ufull825:Covers full 81 52 82 53:=
  byIndex 52 ufull821 ufull824
private theorem ufull826:Covers full 78 52 82 53:=
  byTotal 80 ufull818 ufull825
private theorem ufull827:Covers full 83 52 83 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull828:Covers full 84 52 84 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull829:Covers full 83 52 84 52:=
  byTotal 83 ufull827 ufull828
private theorem ufull830:Covers full 85 52 85 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull831:Covers full 83 52 85 52:=
  byTotal 84 ufull829 ufull830
private theorem ufull832:Covers full 83 53 83 53:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull833:Covers full 84 53 84 53:=
  empty_tile (by decide)
private theorem ufull834:Covers full 83 53 84 53:=
  byTotal 83 ufull832 ufull833
private theorem ufull835:Covers full 85 53 85 53:=
  empty_tile (by decide)
private theorem ufull836:Covers full 83 53 85 53:=
  byTotal 84 ufull834 ufull835
private theorem ufull837:Covers full 83 52 85 53:=
  byIndex 52 ufull831 ufull836
private theorem ufull838:Covers full 86 52 86 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull839:Covers full 87 52 87 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull840:Covers full 86 52 87 52:=
  byTotal 86 ufull838 ufull839
private theorem ufull841:Covers full 86 53 87 53:=
  empty_tile (by decide)
private theorem ufull842:Covers full 86 52 87 53:=
  byIndex 52 ufull840 ufull841
private theorem ufull843:Covers full 83 52 87 53:=
  byTotal 85 ufull837 ufull842
private theorem ufull844:Covers full 78 52 87 53:=
  byTotal 82 ufull826 ufull843
private theorem ufull845:Covers full 78 50 87 53:=
  byIndex 51 ufull807 ufull844
private theorem ufull846:Covers full 67 50 87 53:=
  byTotal 77 ufull776 ufull845
private theorem ufull847:Covers full 67 46 87 53:=
  byIndex 49 ufull751 ufull846
private theorem ufull848:Covers full 45 46 87 53:=
  byTotal 66 ufull680 ufull847
private theorem ufull849:Covers full 45 37 87 53:=
  byIndex 45 ufull635 ufull848
private theorem ufull850:Covers full 1 37 87 53:=
  byTotal 44 ufull508 ufull849
private theorem ufull851:Covers full 1 54 11 57:=
  empty_tile (by decide)
private theorem ufull852:Covers full 12 54 17 57:=
  empty_tile (by decide)
private theorem ufull853:Covers full 18 54 19 54:=
  checked 197 293622390146921421 rfl (by decide) (by unfold Allows; decide)
private theorem ufull854:Covers full 20 54 20 54:=
  checked 198 293976269688190077 rfl (by decide) (by unfold Allows; decide)
private theorem ufull855:Covers full 18 54 20 54:=
  byTotal 19 ufull853 ufull854
private theorem ufull856:Covers full 18 55 20 55:=
  checked 199 297195354634509017 rfl (by decide) (by unfold Allows; decide)
private theorem ufull857:Covers full 18 54 20 55:=
  byIndex 54 ufull855 ufull856
private theorem ufull858:Covers full 21 54 21 54:=
  checked 198 295835905076366023 rfl (by decide) (by unfold Allows; decide)
private theorem ufull859:Covers full 22 54 22 54:=
  checked 198 297695540464541969 rfl (by decide) (by unfold Allows; decide)
private theorem ufull860:Covers full 21 54 22 54:=
  byTotal 21 ufull858 ufull859
private theorem ufull861:Covers full 21 55 22 55:=
  checked 199 300895649539552991 rfl (by decide) (by unfold Allows; decide)
private theorem ufull862:Covers full 21 54 22 55:=
  byIndex 54 ufull860 ufull861
private theorem ufull863:Covers full 18 54 22 55:=
  byTotal 20 ufull857 ufull862
private theorem ufull864:Covers full 18 56 20 56:=
  checked 200 300381758515383094 rfl (by decide) (by unfold Allows; decide)
private theorem ufull865:Covers full 18 57 18 57:=
  empty_tile (by decide)
private theorem ufull866:Covers full 19 57 19 57:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull867:Covers full 18 57 19 57:=
  byTotal 18 ufull865 ufull866
private theorem ufull868:Covers full 20 57 20 57:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull869:Covers full 18 57 20 57:=
  byTotal 19 ufull867 ufull868
private theorem ufull870:Covers full 18 56 20 57:=
  byIndex 56 ufull864 ufull869
private theorem ufull871:Covers full 21 56 22 56:=
  checked 200 304063270197558824 rfl (by decide) (by unfold Allows; decide)
private theorem ufull872:Covers full 21 57 21 57:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull873:Covers full 22 57 22 57:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull874:Covers full 21 57 22 57:=
  byTotal 21 ufull872 ufull873
private theorem ufull875:Covers full 21 56 22 57:=
  byIndex 56 ufull871 ufull874
private theorem ufull876:Covers full 18 56 22 57:=
  byTotal 20 ufull870 ufull875
private theorem ufull877:Covers full 18 54 22 57:=
  byIndex 55 ufull863 ufull876
private theorem ufull878:Covers full 12 54 22 57:=
  byTotal 17 ufull852 ufull877
private theorem ufull879:Covers full 1 54 22 57:=
  byTotal 11 ufull851 ufull878
private theorem ufull880:Covers full 1 58 11 61:=
  empty_tile (by decide)
private theorem ufull881:Covers full 12 58 17 61:=
  empty_tile (by decide)
private theorem ufull882:Covers full 18 58 19 58:=
  empty_tile (by decide)
private theorem ufull883:Covers full 20 58 20 58:=
  extraCheck 281756760282672022 rfl (by decide) (by unfold Allows; decide)
private theorem ufull884:Covers full 18 58 20 58:=
  byTotal 19 ufull882 ufull883
private theorem ufull885:Covers full 18 59 20 59:=
  extraCheck 286026635930656464 rfl (by decide) (by unfold Allows; decide)
private theorem ufull886:Covers full 18 58 20 59:=
  byIndex 58 ufull884 ufull885
private theorem ufull887:Covers full 21 58 22 59:=
  extraCheck 289379662702270308 rfl (by decide) (by unfold Allows; decide)
private theorem ufull888:Covers full 18 58 22 59:=
  byTotal 20 ufull886 ufull887
private theorem ufull889:Covers full 18 60 20 60:=
  extraCheck 321269296609259671 rfl (by decide) (by unfold Allows; decide)
private theorem ufull890:Covers full 18 61 20 61:=
  empty_tile (by decide)
private theorem ufull891:Covers full 18 60 20 61:=
  byIndex 60 ufull889 ufull890
private theorem ufull892:Covers full 21 60 22 60:=
  extraCheck 324984557802206806 rfl (by decide) (by unfold Allows; decide)
private theorem ufull893:Covers full 21 61 22 61:=
  extraCheck 329709486189706321 rfl (by decide) (by unfold Allows; decide)
private theorem ufull894:Covers full 21 60 22 61:=
  byIndex 60 ufull892 ufull893
private theorem ufull895:Covers full 18 60 22 61:=
  byTotal 20 ufull891 ufull894
private theorem ufull896:Covers full 18 58 22 61:=
  byIndex 59 ufull888 ufull895
private theorem ufull897:Covers full 12 58 22 61:=
  byTotal 17 ufull881 ufull896
private theorem ufull898:Covers full 1 58 22 61:=
  byTotal 11 ufull880 ufull897
private theorem ufull899:Covers full 1 54 22 61:=
  byIndex 57 ufull879 ufull898
private theorem ufull900:Covers full 23 54 23 54:=
  checked 199 298026833118775476 rfl (by decide) (by unfold Allows; decide)
private theorem ufull901:Covers full 24 54 24 54:=
  checked 199 299876980571297463 rfl (by decide) (by unfold Allows; decide)
private theorem ufull902:Covers full 23 54 24 54:=
  byTotal 23 ufull900 ufull901
private theorem ufull903:Covers full 25 54 25 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull904:Covers full 23 54 25 54:=
  byTotal 24 ufull902 ufull903
private theorem ufull905:Covers full 23 55 24 55:=
  checked 200 303049772137771599 rfl (by decide) (by unfold Allows; decide)
private theorem ufull906:Covers full 25 55 25 55:=
  checked 200 304890527978859464 rfl (by decide) (by unfold Allows; decide)
private theorem ufull907:Covers full 23 55 25 55:=
  byTotal 24 ufull905 ufull906
private theorem ufull908:Covers full 23 54 25 55:=
  byIndex 54 ufull904 ufull907
private theorem ufull909:Covers full 26 54 26 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull910:Covers full 27 54 27 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull911:Covers full 26 54 27 54:=
  byTotal 26 ufull909 ufull910
private theorem ufull912:Covers full 28 54 28 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull913:Covers full 26 54 28 54:=
  byTotal 27 ufull911 ufull912
private theorem ufull914:Covers full 26 55 26 55:=
  checked 200 306731283819947329 rfl (by decide) (by unfold Allows; decide)
private theorem ufull915:Covers full 27 55 27 55:=
  checked 201 307013595016282492 rfl (by decide) (by unfold Allows; decide)
private theorem ufull916:Covers full 26 55 27 55:=
  byTotal 26 ufull914 ufull915
private theorem ufull917:Covers full 28 55 28 55:=
  checked 201 308845054110698196 rfl (by decide) (by unfold Allows; decide)
private theorem ufull918:Covers full 26 55 28 55:=
  byTotal 27 ufull916 ufull917
private theorem ufull919:Covers full 26 54 28 55:=
  byIndex 54 ufull913 ufull918
private theorem ufull920:Covers full 23 54 28 55:=
  byTotal 25 ufull908 ufull919
private theorem ufull921:Covers full 23 56 25 56:=
  checked 201 308021974399000084 rfl (by decide) (by unfold Allows; decide)
private theorem ufull922:Covers full 23 57 23 57:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull923:Covers full 24 57 24 57:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull924:Covers full 23 57 24 57:=
  byTotal 23 ufull922 ufull923
private theorem ufull925:Covers full 25 57 25 57:=
  extraCheck 285869451563722190 rfl (by decide) (by unfold Allows; decide)
private theorem ufull926:Covers full 23 57 25 57:=
  byTotal 24 ufull924 ufull925
private theorem ufull927:Covers full 23 56 25 57:=
  byIndex 56 ufull921 ufull926
private theorem ufull928:Covers full 26 56 28 56:=
  checked 202 311940892628567563 rfl (by decide) (by unfold Allows; decide)
private theorem ufull929:Covers full 26 57 28 57:=
  extraCheck 290898991721142956 rfl (by decide) (by unfold Allows; decide)
private theorem ufull930:Covers full 26 56 28 57:=
  byIndex 56 ufull928 ufull929
private theorem ufull931:Covers full 23 56 28 57:=
  byTotal 25 ufull927 ufull930
private theorem ufull932:Covers full 23 54 28 57:=
  byIndex 55 ufull920 ufull931
private theorem ufull933:Covers full 29 54 29 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull934:Covers full 30 54 30 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull935:Covers full 29 54 30 54:=
  byTotal 29 ufull933 ufull934
private theorem ufull936:Covers full 31 54 31 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull937:Covers full 29 54 31 54:=
  byTotal 30 ufull935 ufull936
private theorem ufull938:Covers full 29 55 29 55:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull939:Covers full 30 55 30 55:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull940:Covers full 29 55 30 55:=
  byTotal 29 ufull938 ufull939
private theorem ufull941:Covers full 31 55 31 55:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull942:Covers full 29 55 31 55:=
  byTotal 30 ufull940 ufull941
private theorem ufull943:Covers full 29 54 31 55:=
  byIndex 54 ufull937 ufull942
private theorem ufull944:Covers full 32 54 32 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull945:Covers full 33 54 33 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull946:Covers full 32 54 33 54:=
  byTotal 32 ufull944 ufull945
private theorem ufull947:Covers full 32 55 32 55:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull948:Covers full 33 55 33 55:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull949:Covers full 32 55 33 55:=
  byTotal 32 ufull947 ufull948
private theorem ufull950:Covers full 32 54 33 55:=
  byIndex 54 ufull946 ufull949
private theorem ufull951:Covers full 29 54 33 55:=
  byTotal 31 ufull943 ufull950
private theorem ufull952:Covers full 29 56 29 56:=
  checked 202 313763148410951027 rfl (by decide) (by unfold Allows; decide)
private theorem ufull953:Covers full 30 56 30 56:=
  extraCheck 260587117985367485 rfl (by decide) (by unfold Allows; decide)
private theorem ufull954:Covers full 29 56 30 56:=
  byTotal 29 ufull952 ufull953
private theorem ufull955:Covers full 31 56 31 56:=
  extraCheck 262091802220613582 rfl (by decide) (by unfold Allows; decide)
private theorem ufull956:Covers full 29 56 31 56:=
  byTotal 30 ufull954 ufull955
private theorem ufull957:Covers full 29 57 31 57:=
  extraCheck 295928531878563721 rfl (by decide) (by unfold Allows; decide)
private theorem ufull958:Covers full 29 56 31 57:=
  byIndex 56 ufull956 ufull957
private theorem ufull959:Covers full 32 56 33 57:=
  extraCheck 299281558650177565 rfl (by decide) (by unfold Allows; decide)
private theorem ufull960:Covers full 29 56 33 57:=
  byTotal 31 ufull958 ufull959
private theorem ufull961:Covers full 29 54 33 57:=
  byIndex 55 ufull951 ufull960
private theorem ufull962:Covers full 23 54 33 57:=
  byTotal 28 ufull932 ufull961
private theorem ufull963:Covers full 34 54 34 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull964:Covers full 35 54 35 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull965:Covers full 34 54 35 54:=
  byTotal 34 ufull963 ufull964
private theorem ufull966:Covers full 36 54 36 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull967:Covers full 34 54 36 54:=
  byTotal 35 ufull965 ufull966
private theorem ufull968:Covers full 34 55 34 55:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull969:Covers full 35 55 35 55:=
  extraCheck 264272709621487174 rfl (by decide) (by unfold Allows; decide)
private theorem ufull970:Covers full 34 55 35 55:=
  byTotal 34 ufull968 ufull969
private theorem ufull971:Covers full 36 55 36 55:=
  extraCheck 265777393856733271 rfl (by decide) (by unfold Allows; decide)
private theorem ufull972:Covers full 34 55 36 55:=
  byTotal 35 ufull970 ufull971
private theorem ufull973:Covers full 34 54 36 55:=
  byIndex 54 ufull967 ufull972
private theorem ufull974:Covers full 37 54 37 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull975:Covers full 38 54 38 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull976:Covers full 37 54 38 54:=
  byTotal 37 ufull974 ufull975
private theorem ufull977:Covers full 39 54 39 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull978:Covers full 37 54 39 54:=
  byTotal 38 ufull976 ufull977
private theorem ufull979:Covers full 37 55 39 55:=
  extraCheck 270291446562471563 rfl (by decide) (by unfold Allows; decide)
private theorem ufull980:Covers full 37 54 39 55:=
  byIndex 54 ufull978 ufull979
private theorem ufull981:Covers full 34 54 39 55:=
  byTotal 36 ufull973 ufull980
private theorem ufull982:Covers full 34 56 39 57:=
  extraCheck 309340638965019096 rfl (by decide) (by unfold Allows; decide)
private theorem ufull983:Covers full 34 54 39 57:=
  byIndex 55 ufull981 ufull982
private theorem ufull984:Covers full 40 54 44 55:=
  extraCheck 277814867738702049 rfl (by decide) (by unfold Allows; decide)
private theorem ufull985:Covers full 40 56 44 57:=
  extraCheck 317723205894053705 rfl (by decide) (by unfold Allows; decide)
private theorem ufull986:Covers full 40 54 44 57:=
  byIndex 55 ufull984 ufull985
private theorem ufull987:Covers full 34 54 44 57:=
  byTotal 39 ufull983 ufull986
private theorem ufull988:Covers full 23 54 44 57:=
  byTotal 33 ufull962 ufull987
private theorem ufull989:Covers full 23 58 28 59:=
  extraCheck 299438743017111839 rfl (by decide) (by unfold Allows; decide)
private theorem ufull990:Covers full 23 60 24 60:=
  extraCheck 328699818995153941 rfl (by decide) (by unfold Allows; decide)
private theorem ufull991:Covers full 25 60 25 60:=
  extraCheck 330557449591627508 rfl (by decide) (by unfold Allows; decide)
private theorem ufull992:Covers full 23 60 25 60:=
  byTotal 24 ufull990 ufull991
private theorem ufull993:Covers full 23 61 24 61:=
  extraCheck 333424747382653456 rfl (by decide) (by unfold Allows; decide)
private theorem ufull994:Covers full 25 61 25 61:=
  extraCheck 335282377979127024 rfl (by decide) (by unfold Allows; decide)
private theorem ufull995:Covers full 23 61 25 61:=
  byTotal 24 ufull993 ufull994
private theorem ufull996:Covers full 23 60 25 61:=
  byIndex 60 ufull992 ufull995
private theorem ufull997:Covers full 26 60 26 60:=
  extraCheck 332415080188101076 rfl (by decide) (by unfold Allows; decide)
private theorem ufull998:Covers full 27 60 27 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull999:Covers full 26 60 27 60:=
  byTotal 26 ufull997 ufull998
private theorem ufull1000:Covers full 28 60 28 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1001:Covers full 26 60 28 60:=
  byTotal 27 ufull999 ufull1000
private theorem ufull1002:Covers full 26 61 26 61:=
  extraCheck 337140008575600591 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1003:Covers full 27 61 27 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1004:Covers full 26 61 27 61:=
  byTotal 26 ufull1002 ufull1003
private theorem ufull1005:Covers full 28 61 28 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1006:Covers full 26 61 28 61:=
  byTotal 27 ufull1004 ufull1005
private theorem ufull1007:Covers full 26 60 28 61:=
  byIndex 60 ufull1001 ufull1006
private theorem ufull1008:Covers full 23 60 28 61:=
  byTotal 25 ufull996 ufull1007
private theorem ufull1009:Covers full 23 58 28 61:=
  byIndex 59 ufull989 ufull1008
private theorem ufull1010:Covers full 29 58 33 59:=
  extraCheck 307821309946146448 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1011:Covers full 29 60 29 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1012:Covers full 30 60 30 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1013:Covers full 29 60 30 60:=
  byTotal 29 ufull1011 ufull1012
private theorem ufull1014:Covers full 31 60 31 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1015:Covers full 29 60 31 60:=
  byTotal 30 ufull1013 ufull1014
private theorem ufull1016:Covers full 29 61 29 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1017:Covers full 30 61 30 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1018:Covers full 29 61 30 61:=
  byTotal 29 ufull1016 ufull1017
private theorem ufull1019:Covers full 31 61 31 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1020:Covers full 29 61 31 61:=
  byTotal 30 ufull1018 ufull1019
private theorem ufull1021:Covers full 29 60 31 61:=
  byIndex 60 ufull1015 ufull1020
private theorem ufull1022:Covers full 32 60 32 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1023:Covers full 33 60 33 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1024:Covers full 32 60 33 60:=
  byTotal 32 ufull1022 ufull1023
private theorem ufull1025:Covers full 32 61 32 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1026:Covers full 33 61 33 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1027:Covers full 32 61 33 61:=
  byTotal 32 ufull1025 ufull1026
private theorem ufull1028:Covers full 32 60 33 61:=
  byIndex 60 ufull1024 ufull1027
private theorem ufull1029:Covers full 29 60 33 61:=
  byTotal 31 ufull1021 ufull1028
private theorem ufull1030:Covers full 29 58 33 61:=
  byIndex 59 ufull1010 ufull1029
private theorem ufull1031:Covers full 23 58 33 61:=
  byTotal 28 ufull1009 ufull1030
private theorem ufull1032:Covers full 34 58 39 59:=
  extraCheck 317880390260987979 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1033:Covers full 34 60 34 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1034:Covers full 35 60 35 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1035:Covers full 34 60 35 60:=
  byTotal 34 ufull1033 ufull1034
private theorem ufull1036:Covers full 36 60 36 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1037:Covers full 34 60 36 60:=
  byTotal 35 ufull1035 ufull1036
private theorem ufull1038:Covers full 34 61 34 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1039:Covers full 35 61 35 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1040:Covers full 34 61 35 61:=
  byTotal 34 ufull1038 ufull1039
private theorem ufull1041:Covers full 36 61 36 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1042:Covers full 34 61 36 61:=
  byTotal 35 ufull1040 ufull1041
private theorem ufull1043:Covers full 34 60 36 61:=
  byIndex 60 ufull1037 ufull1042
private theorem ufull1044:Covers full 37 60 37 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1045:Covers full 38 60 38 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1046:Covers full 37 60 38 60:=
  byTotal 37 ufull1044 ufull1045
private theorem ufull1047:Covers full 39 60 39 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1048:Covers full 37 60 39 60:=
  byTotal 38 ufull1046 ufull1047
private theorem ufull1049:Covers full 37 61 37 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1050:Covers full 38 61 38 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1051:Covers full 37 61 38 61:=
  byTotal 37 ufull1049 ufull1050
private theorem ufull1052:Covers full 39 61 39 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1053:Covers full 37 61 39 61:=
  byTotal 38 ufull1051 ufull1052
private theorem ufull1054:Covers full 37 60 39 61:=
  byIndex 60 ufull1048 ufull1053
private theorem ufull1055:Covers full 34 60 39 61:=
  byTotal 36 ufull1043 ufull1054
private theorem ufull1056:Covers full 34 58 39 61:=
  byIndex 59 ufull1032 ufull1055
private theorem ufull1057:Covers full 40 58 44 59:=
  extraCheck 326262957190022588 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1058:Covers full 40 60 40 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1059:Covers full 41 60 41 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1060:Covers full 40 60 41 60:=
  byTotal 40 ufull1058 ufull1059
private theorem ufull1061:Covers full 42 60 42 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1062:Covers full 40 60 42 60:=
  byTotal 41 ufull1060 ufull1061
private theorem ufull1063:Covers full 40 61 40 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1064:Covers full 41 61 41 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1065:Covers full 40 61 41 61:=
  byTotal 40 ufull1063 ufull1064
private theorem ufull1066:Covers full 42 61 42 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1067:Covers full 40 61 42 61:=
  byTotal 41 ufull1065 ufull1066
private theorem ufull1068:Covers full 40 60 42 61:=
  byIndex 60 ufull1062 ufull1067
private theorem ufull1069:Covers full 43 60 43 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1070:Covers full 44 60 44 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1071:Covers full 43 60 44 60:=
  byTotal 43 ufull1069 ufull1070
private theorem ufull1072:Covers full 43 61 43 61:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1073:Covers full 44 61 44 61:=
  empty_tile (by decide)
private theorem ufull1074:Covers full 43 61 44 61:=
  byTotal 43 ufull1072 ufull1073
private theorem ufull1075:Covers full 43 60 44 61:=
  byIndex 60 ufull1071 ufull1074
private theorem ufull1076:Covers full 40 60 44 61:=
  byTotal 42 ufull1068 ufull1075
private theorem ufull1077:Covers full 40 58 44 61:=
  byIndex 59 ufull1057 ufull1076
private theorem ufull1078:Covers full 34 58 44 61:=
  byTotal 39 ufull1056 ufull1077
private theorem ufull1079:Covers full 23 58 44 61:=
  byTotal 33 ufull1031 ufull1078
private theorem ufull1080:Covers full 23 54 44 61:=
  byIndex 57 ufull988 ufull1079
private theorem ufull1081:Covers full 1 54 44 61:=
  byTotal 22 ufull899 ufull1080
private theorem ufull1082:Covers full 1 62 11 65:=
  empty_tile (by decide)
private theorem ufull1083:Covers full 12 62 17 65:=
  empty_tile (by decide)
private theorem ufull1084:Covers full 18 62 20 63:=
  empty_tile (by decide)
private theorem ufull1085:Covers full 21 62 22 62:=
  extraCheck 334434414577205837 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1086:Covers full 21 63 21 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1087:Covers full 22 63 22 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1088:Covers full 21 63 22 63:=
  byTotal 21 ufull1086 ufull1087
private theorem ufull1089:Covers full 21 62 22 63:=
  byIndex 62 ufull1085 ufull1088
private theorem ufull1090:Covers full 18 62 22 63:=
  byTotal 20 ufull1084 ufull1089
private theorem ufull1091:Covers full 18 64 20 65:=
  empty_tile (by decide)
private theorem ufull1092:Covers full 21 64 21 64:=
  empty_tile (by decide)
private theorem ufull1093:Covers full 22 64 22 64:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1094:Covers full 21 64 22 64:=
  byTotal 21 ufull1092 ufull1093
private theorem ufull1095:Covers full 21 65 21 65:=
  empty_tile (by decide)
private theorem ufull1096:Covers full 22 65 22 65:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1097:Covers full 21 65 22 65:=
  byTotal 21 ufull1095 ufull1096
private theorem ufull1098:Covers full 21 64 22 65:=
  byIndex 64 ufull1094 ufull1097
private theorem ufull1099:Covers full 18 64 22 65:=
  byTotal 20 ufull1091 ufull1098
private theorem ufull1100:Covers full 18 62 22 65:=
  byIndex 63 ufull1090 ufull1099
private theorem ufull1101:Covers full 12 62 22 65:=
  byTotal 17 ufull1083 ufull1100
private theorem ufull1102:Covers full 1 62 22 65:=
  byTotal 11 ufull1082 ufull1101
private theorem ufull1103:Covers full 1 66 11 69:=
  empty_tile (by decide)
private theorem ufull1104:Covers full 12 66 17 69:=
  empty_tile (by decide)
private theorem ufull1105:Covers full 18 66 20 67:=
  empty_tile (by decide)
private theorem ufull1106:Covers full 21 66 22 67:=
  empty_tile (by decide)
private theorem ufull1107:Covers full 18 66 22 67:=
  byTotal 20 ufull1105 ufull1106
private theorem ufull1108:Covers full 18 68 22 69:=
  empty_tile (by decide)
private theorem ufull1109:Covers full 18 66 22 69:=
  byIndex 67 ufull1107 ufull1108
private theorem ufull1110:Covers full 12 66 22 69:=
  byTotal 17 ufull1104 ufull1109
private theorem ufull1111:Covers full 1 66 22 69:=
  byTotal 11 ufull1103 ufull1110
private theorem ufull1112:Covers full 1 62 22 69:=
  byIndex 65 ufull1102 ufull1111
private theorem ufull1113:Covers full 23 62 25 62:=
  extraCheck 340007306366626540 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1114:Covers full 23 63 23 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1115:Covers full 24 63 24 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1116:Covers full 23 63 24 63:=
  byTotal 23 ufull1114 ufull1115
private theorem ufull1117:Covers full 25 63 25 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1118:Covers full 23 63 25 63:=
  byTotal 24 ufull1116 ufull1117
private theorem ufull1119:Covers full 23 62 25 63:=
  byIndex 62 ufull1113 ufull1118
private theorem ufull1120:Covers full 26 62 26 62:=
  extraCheck 341864936963100107 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1121:Covers full 27 62 27 62:=
  extraCheck 343722567559573675 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1122:Covers full 26 62 27 62:=
  byTotal 26 ufull1120 ufull1121
private theorem ufull1123:Covers full 28 62 28 62:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1124:Covers full 26 62 28 62:=
  byTotal 27 ufull1122 ufull1123
private theorem ufull1125:Covers full 26 63 26 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1126:Covers full 27 63 27 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1127:Covers full 26 63 27 63:=
  byTotal 26 ufull1125 ufull1126
private theorem ufull1128:Covers full 28 63 28 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1129:Covers full 26 63 28 63:=
  byTotal 27 ufull1127 ufull1128
private theorem ufull1130:Covers full 26 62 28 63:=
  byIndex 62 ufull1124 ufull1129
private theorem ufull1131:Covers full 23 62 28 63:=
  byTotal 25 ufull1119 ufull1130
private theorem ufull1132:Covers full 23 64 23 64:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1133:Covers full 24 64 24 64:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1134:Covers full 23 64 24 64:=
  byTotal 23 ufull1132 ufull1133
private theorem ufull1135:Covers full 25 64 25 64:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1136:Covers full 23 64 25 64:=
  byTotal 24 ufull1134 ufull1135
private theorem ufull1137:Covers full 23 65 23 65:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1138:Covers full 24 65 24 65:=
  empty_tile (by decide)
private theorem ufull1139:Covers full 23 65 24 65:=
  byTotal 23 ufull1137 ufull1138
private theorem ufull1140:Covers full 25 65 25 65:=
  empty_tile (by decide)
private theorem ufull1141:Covers full 23 65 25 65:=
  byTotal 24 ufull1139 ufull1140
private theorem ufull1142:Covers full 23 64 25 65:=
  byIndex 64 ufull1136 ufull1141
private theorem ufull1143:Covers full 26 64 26 64:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1144:Covers full 27 64 27 64:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1145:Covers full 26 64 27 64:=
  byTotal 26 ufull1143 ufull1144
private theorem ufull1146:Covers full 28 64 28 64:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1147:Covers full 26 64 28 64:=
  byTotal 27 ufull1145 ufull1146
private theorem ufull1148:Covers full 26 65 28 65:=
  empty_tile (by decide)
private theorem ufull1149:Covers full 26 64 28 65:=
  byIndex 64 ufull1147 ufull1148
private theorem ufull1150:Covers full 23 64 28 65:=
  byTotal 25 ufull1142 ufull1149
private theorem ufull1151:Covers full 23 62 28 65:=
  byIndex 63 ufull1131 ufull1150
private theorem ufull1152:Covers full 29 62 29 62:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1153:Covers full 30 62 30 62:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1154:Covers full 29 62 30 62:=
  byTotal 29 ufull1152 ufull1153
private theorem ufull1155:Covers full 31 62 31 62:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1156:Covers full 29 62 31 62:=
  byTotal 30 ufull1154 ufull1155
private theorem ufull1157:Covers full 29 63 29 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1158:Covers full 30 63 30 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1159:Covers full 29 63 30 63:=
  byTotal 29 ufull1157 ufull1158
private theorem ufull1160:Covers full 31 63 31 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1161:Covers full 29 63 31 63:=
  byTotal 30 ufull1159 ufull1160
private theorem ufull1162:Covers full 29 62 31 63:=
  byIndex 62 ufull1156 ufull1161
private theorem ufull1163:Covers full 32 62 32 62:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1164:Covers full 33 62 33 62:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1165:Covers full 32 62 33 62:=
  byTotal 32 ufull1163 ufull1164
private theorem ufull1166:Covers full 32 63 32 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1167:Covers full 33 63 33 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1168:Covers full 32 63 33 63:=
  byTotal 32 ufull1166 ufull1167
private theorem ufull1169:Covers full 32 62 33 63:=
  byIndex 62 ufull1165 ufull1168
private theorem ufull1170:Covers full 29 62 33 63:=
  byTotal 31 ufull1162 ufull1169
private theorem ufull1171:Covers full 29 64 33 65:=
  empty_tile (by decide)
private theorem ufull1172:Covers full 29 62 33 65:=
  byIndex 63 ufull1170 ufull1171
private theorem ufull1173:Covers full 23 62 33 65:=
  byTotal 28 ufull1151 ufull1172
private theorem ufull1174:Covers full 34 62 34 62:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1175:Covers full 35 62 35 62:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1176:Covers full 34 62 35 62:=
  byTotal 34 ufull1174 ufull1175
private theorem ufull1177:Covers full 36 62 36 62:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1178:Covers full 34 62 36 62:=
  byTotal 35 ufull1176 ufull1177
private theorem ufull1179:Covers full 34 63 36 63:=
  empty_tile (by decide)
private theorem ufull1180:Covers full 34 62 36 63:=
  byIndex 62 ufull1178 ufull1179
private theorem ufull1181:Covers full 37 62 37 62:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1182:Covers full 38 62 38 62:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1183:Covers full 37 62 38 62:=
  byTotal 37 ufull1181 ufull1182
private theorem ufull1184:Covers full 39 62 39 62:=
  empty_tile (by decide)
private theorem ufull1185:Covers full 37 62 39 62:=
  byTotal 38 ufull1183 ufull1184
private theorem ufull1186:Covers full 37 63 39 63:=
  empty_tile (by decide)
private theorem ufull1187:Covers full 37 62 39 63:=
  byIndex 62 ufull1185 ufull1186
private theorem ufull1188:Covers full 34 62 39 63:=
  byTotal 36 ufull1180 ufull1187
private theorem ufull1189:Covers full 34 64 39 65:=
  empty_tile (by decide)
private theorem ufull1190:Covers full 34 62 39 65:=
  byIndex 63 ufull1188 ufull1189
private theorem ufull1191:Covers full 40 62 44 65:=
  empty_tile (by decide)
private theorem ufull1192:Covers full 34 62 44 65:=
  byTotal 39 ufull1190 ufull1191
private theorem ufull1193:Covers full 23 62 44 65:=
  byTotal 33 ufull1173 ufull1192
private theorem ufull1194:Covers full 23 66 44 69:=
  empty_tile (by decide)
private theorem ufull1195:Covers full 23 62 44 69:=
  byIndex 65 ufull1193 ufull1194
private theorem ufull1196:Covers full 1 62 44 69:=
  byTotal 22 ufull1112 ufull1195
private theorem ufull1197:Covers full 1 54 44 69:=
  byIndex 61 ufull1081 ufull1196
private theorem ufull1198:Covers full 45 54 50 55:=
  extraCheck 286842973150178633 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1199:Covers full 45 56 50 57:=
  extraCheck 327782286208895236 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1200:Covers full 45 54 50 57:=
  byIndex 55 ufull1198 ufull1199
private theorem ufull1201:Covers full 51 54 55 55:=
  extraCheck 294366394326409119 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1202:Covers full 51 56 55 57:=
  extraCheck 336164853137929845 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1203:Covers full 51 54 55 57:=
  byIndex 55 ufull1201 ufull1202
private theorem ufull1204:Covers full 45 54 55 57:=
  byTotal 50 ufull1200 ufull1203
private theorem ufull1205:Covers full 56 54 61 55:=
  extraCheck 314651450702503459 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1206:Covers full 56 56 58 56:=
  extraCheck 304817874253156252 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1207:Covers full 56 57 58 57:=
  extraCheck 341194393295350610 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1208:Covers full 56 56 58 57:=
  byIndex 56 ufull1206 ufull1207
private theorem ufull1209:Covers full 59 56 61 56:=
  extraCheck 318693439634975069 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1210:Covers full 59 57 61 57:=
  extraCheck 348478865746962646 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1211:Covers full 59 56 61 57:=
  byIndex 56 ufull1209 ufull1210
private theorem ufull1212:Covers full 56 56 61 57:=
  byTotal 58 ufull1208 ufull1211
private theorem ufull1213:Covers full 56 54 61 57:=
  byIndex 55 ufull1205 ufull1212
private theorem ufull1214:Covers full 62 54 64 55:=
  extraCheck 328360257999995693 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1215:Covers full 65 54 66 55:=
  extraCheck 337499462864990515 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1216:Covers full 62 54 66 55:=
  byTotal 64 ufull1214 ufull1215
private theorem ufull1217:Covers full 62 56 64 56:=
  extraCheck 332569005016793887 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1218:Covers full 62 57 62 57:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1219:Covers full 63 57 63 57:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1220:Covers full 62 57 63 57:=
  byTotal 62 ufull1218 ufull1219
private theorem ufull1221:Covers full 64 57 64 57:=
  empty_tile (by decide)
private theorem ufull1222:Covers full 62 57 64 57:=
  byTotal 63 ufull1220 ufull1221
private theorem ufull1223:Covers full 62 56 64 57:=
  byIndex 56 ufull1217 ufull1222
private theorem ufull1224:Covers full 65 56 66 56:=
  extraCheck 341819381938006432 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1225:Covers full 65 57 66 57:=
  empty_tile (by decide)
private theorem ufull1226:Covers full 65 56 66 57:=
  byIndex 56 ufull1224 ufull1225
private theorem ufull1227:Covers full 62 56 66 57:=
  byTotal 64 ufull1223 ufull1226
private theorem ufull1228:Covers full 62 54 66 57:=
  byIndex 55 ufull1216 ufull1227
private theorem ufull1229:Covers full 56 54 66 57:=
  byTotal 61 ufull1213 ufull1228
private theorem ufull1230:Covers full 45 54 66 57:=
  byTotal 55 ufull1204 ufull1229
private theorem ufull1231:Covers full 45 58 50 59:=
  extraCheck 336322037504864119 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1232:Covers full 45 60 45 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1233:Covers full 46 60 46 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1234:Covers full 45 60 46 60:=
  byTotal 45 ufull1232 ufull1233
private theorem ufull1235:Covers full 47 60 47 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1236:Covers full 45 60 47 60:=
  byTotal 46 ufull1234 ufull1235
private theorem ufull1237:Covers full 45 61 47 61:=
  empty_tile (by decide)
private theorem ufull1238:Covers full 45 60 47 61:=
  byIndex 60 ufull1236 ufull1237
private theorem ufull1239:Covers full 48 60 48 60:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1240:Covers full 49 60 49 60:=
  empty_tile (by decide)
private theorem ufull1241:Covers full 48 60 49 60:=
  byTotal 48 ufull1239 ufull1240
private theorem ufull1242:Covers full 50 60 50 60:=
  empty_tile (by decide)
private theorem ufull1243:Covers full 48 60 50 60:=
  byTotal 49 ufull1241 ufull1242
private theorem ufull1244:Covers full 48 61 50 61:=
  empty_tile (by decide)
private theorem ufull1245:Covers full 48 60 50 61:=
  byIndex 60 ufull1243 ufull1244
private theorem ufull1246:Covers full 45 60 50 61:=
  byTotal 47 ufull1238 ufull1245
private theorem ufull1247:Covers full 45 58 50 61:=
  byIndex 59 ufull1231 ufull1246
private theorem ufull1248:Covers full 51 58 55 59:=
  extraCheck 344704604433898728 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1249:Covers full 51 60 55 61:=
  empty_tile (by decide)
private theorem ufull1250:Covers full 51 58 55 61:=
  byIndex 59 ufull1248 ufull1249
private theorem ufull1251:Covers full 45 58 55 61:=
  byTotal 50 ufull1247 ufull1250
private theorem ufull1252:Covers full 56 58 58 59:=
  extraCheck 349734144591319493 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1253:Covers full 59 58 61 59:=
  empty_tile (by decide)
private theorem ufull1254:Covers full 56 58 61 59:=
  byTotal 58 ufull1252 ufull1253
private theorem ufull1255:Covers full 56 60 61 61:=
  empty_tile (by decide)
private theorem ufull1256:Covers full 56 58 61 61:=
  byIndex 59 ufull1254 ufull1255
private theorem ufull1257:Covers full 62 58 66 61:=
  empty_tile (by decide)
private theorem ufull1258:Covers full 56 58 66 61:=
  byTotal 61 ufull1256 ufull1257
private theorem ufull1259:Covers full 45 58 66 61:=
  byTotal 55 ufull1251 ufull1258
private theorem ufull1260:Covers full 45 54 66 61:=
  byIndex 57 ufull1230 ufull1259
private theorem ufull1261:Covers full 67 54 67 54:=
  extraCheck 337693560196363148 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1262:Covers full 68 54 68 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1263:Covers full 67 54 68 54:=
  byTotal 67 ufull1261 ufull1262
private theorem ufull1264:Covers full 69 54 69 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1265:Covers full 67 54 69 54:=
  byTotal 68 ufull1263 ufull1264
private theorem ufull1266:Covers full 67 55 67 55:=
  extraCheck 342069065297487926 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1267:Covers full 68 55 68 55:=
  extraCheck 346638667729985337 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1268:Covers full 67 55 68 55:=
  byTotal 67 ufull1266 ufull1267
private theorem ufull1269:Covers full 69 55 69 55:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1270:Covers full 67 55 69 55:=
  byTotal 68 ufull1268 ufull1269
private theorem ufull1271:Covers full 67 54 69 55:=
  byIndex 54 ufull1265 ufull1270
private theorem ufull1272:Covers full 70 54 70 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1273:Covers full 71 54 71 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1274:Covers full 70 54 71 54:=
  byTotal 70 ufull1272 ufull1273
private theorem ufull1275:Covers full 72 54 72 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1276:Covers full 70 54 72 54:=
  byTotal 71 ufull1274 ufull1275
private theorem ufull1277:Covers full 70 55 70 55:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1278:Covers full 71 55 71 55:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1279:Covers full 70 55 71 55:=
  byTotal 70 ufull1277 ufull1278
private theorem ufull1280:Covers full 72 55 72 55:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1281:Covers full 70 55 72 55:=
  byTotal 71 ufull1279 ufull1280
private theorem ufull1282:Covers full 70 54 72 55:=
  byIndex 54 ufull1276 ufull1281
private theorem ufull1283:Covers full 67 54 72 55:=
  byTotal 69 ufull1271 ufull1282
private theorem ufull1284:Covers full 67 56 68 56:=
  extraCheck 351069758859218977 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1285:Covers full 69 56 69 56:=
  empty_tile (by decide)
private theorem ufull1286:Covers full 67 56 69 56:=
  byTotal 68 ufull1284 ufull1285
private theorem ufull1287:Covers full 67 57 69 57:=
  empty_tile (by decide)
private theorem ufull1288:Covers full 67 56 69 57:=
  byIndex 56 ufull1286 ufull1287
private theorem ufull1289:Covers full 70 56 72 57:=
  empty_tile (by decide)
private theorem ufull1290:Covers full 67 56 72 57:=
  byTotal 69 ufull1288 ufull1289
private theorem ufull1291:Covers full 67 54 72 57:=
  byIndex 55 ufull1283 ufull1290
private theorem ufull1292:Covers full 73 54 73 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1293:Covers full 74 54 74 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1294:Covers full 73 54 74 54:=
  byTotal 73 ufull1292 ufull1293
private theorem ufull1295:Covers full 75 54 75 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1296:Covers full 73 54 75 54:=
  byTotal 74 ufull1294 ufull1295
private theorem ufull1297:Covers full 73 55 73 55:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1298:Covers full 74 55 74 55:=
  empty_tile (by decide)
private theorem ufull1299:Covers full 73 55 74 55:=
  byTotal 73 ufull1297 ufull1298
private theorem ufull1300:Covers full 75 55 75 55:=
  empty_tile (by decide)
private theorem ufull1301:Covers full 73 55 75 55:=
  byTotal 74 ufull1299 ufull1300
private theorem ufull1302:Covers full 73 54 75 55:=
  byIndex 54 ufull1296 ufull1301
private theorem ufull1303:Covers full 76 54 76 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1304:Covers full 77 54 77 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1305:Covers full 76 54 77 54:=
  byTotal 76 ufull1303 ufull1304
private theorem ufull1306:Covers full 76 55 77 55:=
  empty_tile (by decide)
private theorem ufull1307:Covers full 76 54 77 55:=
  byIndex 54 ufull1305 ufull1306
private theorem ufull1308:Covers full 73 54 77 55:=
  byTotal 75 ufull1302 ufull1307
private theorem ufull1309:Covers full 73 56 77 57:=
  empty_tile (by decide)
private theorem ufull1310:Covers full 73 54 77 57:=
  byIndex 55 ufull1308 ufull1309
private theorem ufull1311:Covers full 67 54 77 57:=
  byTotal 72 ufull1291 ufull1310
private theorem ufull1312:Covers full 78 54 78 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1313:Covers full 79 54 79 54:=
  empty_tile (by decide)
private theorem ufull1314:Covers full 78 54 79 54:=
  byTotal 78 ufull1312 ufull1313
private theorem ufull1315:Covers full 80 54 80 54:=
  empty_tile (by decide)
private theorem ufull1316:Covers full 78 54 80 54:=
  byTotal 79 ufull1314 ufull1315
private theorem ufull1317:Covers full 78 55 80 55:=
  empty_tile (by decide)
private theorem ufull1318:Covers full 78 54 80 55:=
  byIndex 54 ufull1316 ufull1317
private theorem ufull1319:Covers full 81 54 82 55:=
  empty_tile (by decide)
private theorem ufull1320:Covers full 78 54 82 55:=
  byTotal 80 ufull1318 ufull1319
private theorem ufull1321:Covers full 83 54 87 55:=
  empty_tile (by decide)
private theorem ufull1322:Covers full 78 54 87 55:=
  byTotal 82 ufull1320 ufull1321
private theorem ufull1323:Covers full 78 56 87 57:=
  empty_tile (by decide)
private theorem ufull1324:Covers full 78 54 87 57:=
  byIndex 55 ufull1322 ufull1323
private theorem ufull1325:Covers full 67 54 87 57:=
  byTotal 77 ufull1311 ufull1324
private theorem ufull1326:Covers full 67 58 87 61:=
  empty_tile (by decide)
private theorem ufull1327:Covers full 67 54 87 61:=
  byIndex 57 ufull1325 ufull1326
private theorem ufull1328:Covers full 45 54 87 61:=
  byTotal 66 ufull1260 ufull1327
private theorem ufull1329:Covers full 45 62 87 69:=
  empty_tile (by decide)
private theorem ufull1330:Covers full 45 54 87 69:=
  byIndex 61 ufull1328 ufull1329
private theorem ufull1331:Covers full 1 54 87 69:=
  byTotal 44 ufull1197 ufull1330
private theorem ufull1332:Covers full 1 37 87 69:=
  byIndex 53 ufull850 ufull1331
private theorem ufull1333:Covers full 88 37 93 38:=
  checked 193 258680610085544056 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1334:Covers full 88 39 90 39:=
  checked 196 280563280929378346 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1335:Covers full 91 39 92 39:=
  checked 197 284967023115769865 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1336:Covers full 93 39 93 39:=
  checked 197 287891995448474331 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1337:Covers full 91 39 93 39:=
  byTotal 92 ufull1335 ufull1336
private theorem ufull1338:Covers full 88 39 93 39:=
  byTotal 90 ufull1334 ufull1337
private theorem ufull1339:Covers full 88 37 93 39:=
  byIndex 38 ufull1333 ufull1338
private theorem ufull1340:Covers full 94 37 98 38:=
  checked 195 269041815874706547 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1341:Covers full 94 39 94 39:=
  checked 198 289325598715634291 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1342:Covers full 95 39 95 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1343:Covers full 94 39 95 39:=
  byTotal 94 ufull1341 ufull1342
private theorem ufull1344:Covers full 96 39 96 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1345:Covers full 94 39 96 39:=
  byTotal 95 ufull1343 ufull1344
private theorem ufull1346:Covers full 97 39 97 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1347:Covers full 98 39 98 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1348:Covers full 97 39 98 39:=
  byTotal 97 ufull1346 ufull1347
private theorem ufull1349:Covers full 94 39 98 39:=
  byTotal 96 ufull1345 ufull1348
private theorem ufull1350:Covers full 94 37 98 39:=
  byIndex 38 ufull1340 ufull1349
private theorem ufull1351:Covers full 88 37 98 39:=
  byTotal 93 ufull1339 ufull1350
private theorem ufull1352:Covers full 88 40 90 41:=
  checked 197 288893127527643765 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1353:Covers full 91 40 93 40:=
  checked 198 291427284427669987 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1354:Covers full 91 41 93 41:=
  checked 199 294926499029526912 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1355:Covers full 91 40 93 41:=
  byIndex 40 ufull1353 ufull1354
private theorem ufull1356:Covers full 88 40 93 41:=
  byTotal 90 ufull1352 ufull1355
private theorem ufull1357:Covers full 94 40 94 40:=
  checked 199 292884850125367575 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1358:Covers full 95 40 95 40:=
  checked 199 295829289723206337 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1359:Covers full 94 40 95 40:=
  byTotal 94 ufull1357 ufull1358
private theorem ufull1360:Covers full 96 40 96 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1361:Covers full 94 40 96 40:=
  byTotal 95 ufull1359 ufull1360
private theorem ufull1362:Covers full 94 41 95 41:=
  checked 200 299386523804078837 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1363:Covers full 96 41 96 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1364:Covers full 94 41 96 41:=
  byTotal 95 ufull1362 ufull1363
private theorem ufull1365:Covers full 94 40 96 41:=
  byIndex 40 ufull1361 ufull1364
private theorem ufull1366:Covers full 97 40 97 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1367:Covers full 98 40 98 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1368:Covers full 97 40 98 40:=
  byTotal 97 ufull1366 ufull1367
private theorem ufull1369:Covers full 97 41 97 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1370:Covers full 98 41 98 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1371:Covers full 97 41 98 41:=
  byTotal 97 ufull1369 ufull1370
private theorem ufull1372:Covers full 97 40 98 41:=
  byIndex 40 ufull1368 ufull1371
private theorem ufull1373:Covers full 94 40 98 41:=
  byTotal 96 ufull1365 ufull1372
private theorem ufull1374:Covers full 88 40 98 41:=
  byTotal 93 ufull1356 ufull1373
private theorem ufull1375:Covers full 88 37 98 41:=
  byIndex 39 ufull1351 ufull1374
private theorem ufull1376:Covers full 99 37 104 38:=
  checked 196 283233595471357517 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1377:Covers full 99 39 99 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1378:Covers full 100 39 100 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1379:Covers full 99 39 100 39:=
  byTotal 99 ufull1377 ufull1378
private theorem ufull1380:Covers full 101 39 101 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1381:Covers full 99 39 101 39:=
  byTotal 100 ufull1379 ufull1380
private theorem ufull1382:Covers full 102 39 102 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1383:Covers full 103 39 103 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1384:Covers full 102 39 103 39:=
  byTotal 102 ufull1382 ufull1383
private theorem ufull1385:Covers full 104 39 104 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1386:Covers full 102 39 104 39:=
  byTotal 103 ufull1384 ufull1385
private theorem ufull1387:Covers full 99 39 104 39:=
  byTotal 101 ufull1381 ufull1386
private theorem ufull1388:Covers full 99 37 104 39:=
  byIndex 38 ufull1376 ufull1387
private theorem ufull1389:Covers full 105 37 107 38:=
  checked 198 288041597769159859 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1390:Covers full 108 37 109 38:=
  checked 199 291687738049297383 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1391:Covers full 105 37 109 38:=
  byTotal 107 ufull1389 ufull1390
private theorem ufull1392:Covers full 105 39 105 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1393:Covers full 106 39 106 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1394:Covers full 105 39 106 39:=
  byTotal 105 ufull1392 ufull1393
private theorem ufull1395:Covers full 107 39 107 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1396:Covers full 105 39 107 39:=
  byTotal 106 ufull1394 ufull1395
private theorem ufull1397:Covers full 108 39 108 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1398:Covers full 109 39 109 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1399:Covers full 108 39 109 39:=
  byTotal 108 ufull1397 ufull1398
private theorem ufull1400:Covers full 105 39 109 39:=
  byTotal 107 ufull1396 ufull1399
private theorem ufull1401:Covers full 105 37 109 39:=
  byIndex 38 ufull1391 ufull1400
private theorem ufull1402:Covers full 99 37 109 39:=
  byTotal 104 ufull1388 ufull1401
private theorem ufull1403:Covers full 99 40 99 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1404:Covers full 100 40 100 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1405:Covers full 99 40 100 40:=
  byTotal 99 ufull1403 ufull1404
private theorem ufull1406:Covers full 101 40 101 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1407:Covers full 99 40 101 40:=
  byTotal 100 ufull1405 ufull1406
private theorem ufull1408:Covers full 99 41 99 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1409:Covers full 100 41 100 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1410:Covers full 99 41 100 41:=
  byTotal 99 ufull1408 ufull1409
private theorem ufull1411:Covers full 101 41 101 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1412:Covers full 99 41 101 41:=
  byTotal 100 ufull1410 ufull1411
private theorem ufull1413:Covers full 99 40 101 41:=
  byIndex 40 ufull1407 ufull1412
private theorem ufull1414:Covers full 102 40 102 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1415:Covers full 103 40 103 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1416:Covers full 102 40 103 40:=
  byTotal 102 ufull1414 ufull1415
private theorem ufull1417:Covers full 104 40 104 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1418:Covers full 102 40 104 40:=
  byTotal 103 ufull1416 ufull1417
private theorem ufull1419:Covers full 102 41 102 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1420:Covers full 103 41 103 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1421:Covers full 102 41 103 41:=
  byTotal 102 ufull1419 ufull1420
private theorem ufull1422:Covers full 104 41 104 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1423:Covers full 102 41 104 41:=
  byTotal 103 ufull1421 ufull1422
private theorem ufull1424:Covers full 102 40 104 41:=
  byIndex 40 ufull1418 ufull1423
private theorem ufull1425:Covers full 99 40 104 41:=
  byTotal 101 ufull1413 ufull1424
private theorem ufull1426:Covers full 105 40 105 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1427:Covers full 106 40 106 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1428:Covers full 105 40 106 40:=
  byTotal 105 ufull1426 ufull1427
private theorem ufull1429:Covers full 107 40 107 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1430:Covers full 105 40 107 40:=
  byTotal 106 ufull1428 ufull1429
private theorem ufull1431:Covers full 105 41 107 41:=
  extraCheck 273943790319921443 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1432:Covers full 105 40 107 41:=
  byIndex 40 ufull1430 ufull1431
private theorem ufull1433:Covers full 108 40 108 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1434:Covers full 109 40 109 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1435:Covers full 108 40 109 40:=
  byTotal 108 ufull1433 ufull1434
private theorem ufull1436:Covers full 108 41 109 41:=
  extraCheck 278813298119159021 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1437:Covers full 108 40 109 41:=
  byIndex 40 ufull1435 ufull1436
private theorem ufull1438:Covers full 105 40 109 41:=
  byTotal 107 ufull1432 ufull1437
private theorem ufull1439:Covers full 99 40 109 41:=
  byTotal 104 ufull1425 ufull1438
private theorem ufull1440:Covers full 99 37 109 41:=
  byIndex 39 ufull1402 ufull1439
private theorem ufull1441:Covers full 88 37 109 41:=
  byTotal 98 ufull1375 ufull1440
private theorem ufull1442:Covers full 88 42 88 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1443:Covers full 89 42 89 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1444:Covers full 88 42 89 42:=
  byTotal 88 ufull1442 ufull1443
private theorem ufull1445:Covers full 90 42 90 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1446:Covers full 88 42 90 42:=
  byTotal 89 ufull1444 ufull1445
private theorem ufull1447:Covers full 88 43 88 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1448:Covers full 89 43 89 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1449:Covers full 88 43 89 43:=
  byTotal 88 ufull1447 ufull1448
private theorem ufull1450:Covers full 90 43 90 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1451:Covers full 88 43 90 43:=
  byTotal 89 ufull1449 ufull1450
private theorem ufull1452:Covers full 88 42 90 43:=
  byIndex 42 ufull1446 ufull1451
private theorem ufull1453:Covers full 91 42 91 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1454:Covers full 92 42 92 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1455:Covers full 91 42 92 42:=
  byTotal 91 ufull1453 ufull1454
private theorem ufull1456:Covers full 93 42 93 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1457:Covers full 91 42 93 42:=
  byTotal 92 ufull1455 ufull1456
private theorem ufull1458:Covers full 91 43 91 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1459:Covers full 92 43 92 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1460:Covers full 91 43 92 43:=
  byTotal 91 ufull1458 ufull1459
private theorem ufull1461:Covers full 93 43 93 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1462:Covers full 91 43 93 43:=
  byTotal 92 ufull1460 ufull1461
private theorem ufull1463:Covers full 91 42 93 43:=
  byIndex 42 ufull1457 ufull1462
private theorem ufull1464:Covers full 88 42 93 43:=
  byTotal 90 ufull1452 ufull1463
private theorem ufull1465:Covers full 88 44 88 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1466:Covers full 89 44 89 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1467:Covers full 88 44 89 44:=
  byTotal 88 ufull1465 ufull1466
private theorem ufull1468:Covers full 90 44 90 44:=
  extraCheck 270420991566721826 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1469:Covers full 88 44 90 44:=
  byTotal 89 ufull1467 ufull1468
private theorem ufull1470:Covers full 88 45 90 45:=
  extraCheck 302123904890334348 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1471:Covers full 88 44 90 45:=
  byIndex 44 ufull1469 ufull1470
private theorem ufull1472:Covers full 91 44 93 45:=
  extraCheck 311528122631500284 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1473:Covers full 88 44 93 45:=
  byTotal 90 ufull1471 ufull1472
private theorem ufull1474:Covers full 88 42 93 45:=
  byIndex 43 ufull1464 ufull1473
private theorem ufull1475:Covers full 94 42 94 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1476:Covers full 95 42 95 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1477:Covers full 94 42 95 42:=
  byTotal 94 ufull1475 ufull1476
private theorem ufull1478:Covers full 96 42 96 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1479:Covers full 94 42 96 42:=
  byTotal 95 ufull1477 ufull1478
private theorem ufull1480:Covers full 94 43 94 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1481:Covers full 95 43 95 43:=
  extraCheck 280020801682276560 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1482:Covers full 94 43 95 43:=
  byTotal 94 ufull1480 ufull1481
private theorem ufull1483:Covers full 96 43 96 43:=
  extraCheck 282794712185490152 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1484:Covers full 94 43 96 43:=
  byTotal 95 ufull1482 ufull1483
private theorem ufull1485:Covers full 94 42 96 43:=
  byIndex 42 ufull1479 ufull1484
private theorem ufull1486:Covers full 97 42 97 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1487:Covers full 98 42 98 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1488:Covers full 97 42 98 42:=
  byTotal 97 ufull1486 ufull1487
private theorem ufull1489:Covers full 97 43 98 43:=
  extraCheck 288342533191917337 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1490:Covers full 97 42 98 43:=
  byIndex 42 ufull1488 ufull1489
private theorem ufull1491:Covers full 94 42 98 43:=
  byTotal 96 ufull1485 ufull1490
private theorem ufull1492:Covers full 94 44 96 44:=
  extraCheck 287323666273809980 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1493:Covers full 94 45 96 45:=
  extraCheck 320932340372666219 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1494:Covers full 94 44 96 45:=
  byIndex 44 ufull1492 ufull1493
private theorem ufull1495:Covers full 97 44 98 44:=
  extraCheck 292957891176172698 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1496:Covers full 97 45 97 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1497:Covers full 98 45 98 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1498:Covers full 97 45 98 45:=
  byTotal 97 ufull1496 ufull1497
private theorem ufull1499:Covers full 97 44 98 45:=
  byIndex 44 ufull1495 ufull1498
private theorem ufull1500:Covers full 94 44 98 45:=
  byTotal 96 ufull1494 ufull1499
private theorem ufull1501:Covers full 94 42 98 45:=
  byIndex 43 ufull1491 ufull1500
private theorem ufull1502:Covers full 88 42 98 45:=
  byTotal 93 ufull1474 ufull1501
private theorem ufull1503:Covers full 99 42 99 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1504:Covers full 100 42 100 42:=
  extraCheck 289188592318153627 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1505:Covers full 99 42 100 42:=
  byTotal 99 ufull1503 ufull1504
private theorem ufull1506:Covers full 101 42 101 42:=
  extraCheck 291919300873399452 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1507:Covers full 99 42 101 42:=
  byTotal 100 ufull1505 ufull1506
private theorem ufull1508:Covers full 99 43 101 43:=
  extraCheck 296664264701558114 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1509:Covers full 99 42 101 43:=
  byIndex 42 ufull1507 ufull1508
private theorem ufull1510:Covers full 102 42 104 43:=
  extraCheck 304985996211198891 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1511:Covers full 99 42 104 43:=
  byTotal 101 ufull1509 ufull1510
private theorem ufull1512:Covers full 99 44 101 44:=
  extraCheck 301409228529716775 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1513:Covers full 99 45 99 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1514:Covers full 100 45 100 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1515:Covers full 99 45 100 45:=
  byTotal 99 ufull1513 ufull1514
private theorem ufull1516:Covers full 101 45 101 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1517:Covers full 99 45 101 45:=
  byTotal 100 ufull1515 ufull1516
private theorem ufull1518:Covers full 99 44 101 45:=
  byIndex 44 ufull1512 ufull1517
private theorem ufull1519:Covers full 102 44 104 44:=
  extraCheck 309860565883260852 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1520:Covers full 102 45 102 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1521:Covers full 103 45 103 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1522:Covers full 102 45 103 45:=
  byTotal 102 ufull1520 ufull1521
private theorem ufull1523:Covers full 104 45 104 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1524:Covers full 102 45 104 45:=
  byTotal 103 ufull1522 ufull1523
private theorem ufull1525:Covers full 102 44 104 45:=
  byIndex 44 ufull1519 ufull1524
private theorem ufull1526:Covers full 99 44 104 45:=
  byTotal 101 ufull1518 ufull1525
private theorem ufull1527:Covers full 99 42 104 45:=
  byIndex 43 ufull1511 ufull1526
private theorem ufull1528:Covers full 105 42 107 43:=
  extraCheck 313307727720839668 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1529:Covers full 108 42 109 43:=
  extraCheck 318855548727266853 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1530:Covers full 105 42 109 43:=
  byTotal 107 ufull1528 ufull1529
private theorem ufull1531:Covers full 105 44 107 44:=
  extraCheck 318311903236804929 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1532:Covers full 105 45 105 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1533:Covers full 106 45 106 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1534:Covers full 105 45 106 45:=
  byTotal 105 ufull1532 ufull1533
private theorem ufull1535:Covers full 107 45 107 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1536:Covers full 105 45 107 45:=
  byTotal 106 ufull1534 ufull1535
private theorem ufull1537:Covers full 105 44 107 45:=
  byIndex 44 ufull1531 ufull1536
private theorem ufull1538:Covers full 108 44 109 44:=
  extraCheck 323946128139167647 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1539:Covers full 108 45 108 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1540:Covers full 109 45 109 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1541:Covers full 108 45 109 45:=
  byTotal 108 ufull1539 ufull1540
private theorem ufull1542:Covers full 108 44 109 45:=
  byIndex 44 ufull1538 ufull1541
private theorem ufull1543:Covers full 105 44 109 45:=
  byTotal 107 ufull1537 ufull1542
private theorem ufull1544:Covers full 105 42 109 45:=
  byIndex 43 ufull1530 ufull1543
private theorem ufull1545:Covers full 99 42 109 45:=
  byTotal 104 ufull1527 ufull1544
private theorem ufull1546:Covers full 88 42 109 45:=
  byTotal 98 ufull1502 ufull1545
private theorem ufull1547:Covers full 88 37 109 45:=
  byIndex 41 ufull1441 ufull1546
private theorem ufull1548:Covers full 110 37 112 37:=
  checked 199 293928491884090010 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1549:Covers full 110 38 112 38:=
  checked 200 297841747698865274 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1550:Covers full 110 37 112 38:=
  byIndex 37 ufull1548 ufull1549
private theorem ufull1551:Covers full 113 37 114 37:=
  checked 200 297435688966250237 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1552:Covers full 115 37 115 37:=
  checked 200 299935298908051392 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1553:Covers full 113 37 115 37:=
  byTotal 114 ufull1551 ufull1552
private theorem ufull1554:Covers full 113 38 114 38:=
  checked 201 301401562572487745 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1555:Covers full 115 38 115 38:=
  checked 201 303933595634801166 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1556:Covers full 113 38 115 38:=
  byTotal 114 ufull1554 ufull1555
private theorem ufull1557:Covers full 113 37 115 38:=
  byIndex 37 ufull1553 ufull1556
private theorem ufull1558:Covers full 110 37 115 38:=
  byTotal 112 ufull1550 ufull1557
private theorem ufull1559:Covers full 110 39 110 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1560:Covers full 111 39 111 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1561:Covers full 110 39 111 39:=
  byTotal 110 ufull1559 ufull1560
private theorem ufull1562:Covers full 112 39 112 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1563:Covers full 110 39 112 39:=
  byTotal 111 ufull1561 ufull1562
private theorem ufull1564:Covers full 113 39 113 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1565:Covers full 114 39 114 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1566:Covers full 113 39 114 39:=
  byTotal 113 ufull1564 ufull1565
private theorem ufull1567:Covers full 115 39 115 39:=
  extraCheck 283547008435629389 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1568:Covers full 113 39 115 39:=
  byTotal 114 ufull1566 ufull1567
private theorem ufull1569:Covers full 110 39 115 39:=
  byTotal 112 ufull1563 ufull1568
private theorem ufull1570:Covers full 110 37 115 39:=
  byIndex 38 ufull1558 ufull1569
private theorem ufull1571:Covers full 116 37 116 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1572:Covers full 117 37 117 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1573:Covers full 116 37 117 37:=
  byTotal 116 ufull1571 ufull1572
private theorem ufull1574:Covers full 118 37 118 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1575:Covers full 116 37 118 37:=
  byTotal 117 ufull1573 ufull1574
private theorem ufull1576:Covers full 116 38 116 38:=
  checked 202 304925600412204463 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1577:Covers full 117 38 117 38:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1578:Covers full 116 38 117 38:=
  byTotal 116 ufull1576 ufull1577
private theorem ufull1579:Covers full 118 38 118 38:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1580:Covers full 116 38 118 38:=
  byTotal 117 ufull1578 ufull1579
private theorem ufull1581:Covers full 116 37 118 38:=
  byIndex 37 ufull1575 ufull1580
private theorem ufull1582:Covers full 119 37 119 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1583:Covers full 120 37 120 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1584:Covers full 119 37 120 37:=
  byTotal 119 ufull1582 ufull1583
private theorem ufull1585:Covers full 119 38 119 38:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1586:Covers full 120 38 120 38:=
  extraCheck 260106077458012104 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1587:Covers full 119 38 120 38:=
  byTotal 119 ufull1585 ufull1586
private theorem ufull1588:Covers full 119 37 120 38:=
  byIndex 37 ufull1584 ufull1587
private theorem ufull1589:Covers full 116 37 120 38:=
  byTotal 118 ufull1581 ufull1588
private theorem ufull1590:Covers full 116 39 120 39:=
  extraCheck 295319718654398403 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1591:Covers full 116 37 120 39:=
  byIndex 38 ufull1589 ufull1590
private theorem ufull1592:Covers full 110 37 120 39:=
  byTotal 115 ufull1570 ufull1591
private theorem ufull1593:Covers full 110 40 120 41:=
  extraCheck 305595591014965696 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1594:Covers full 110 37 120 41:=
  byIndex 39 ufull1592 ufull1593
private theorem ufull1595:Covers full 121 37 121 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1596:Covers full 122 37 122 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1597:Covers full 121 37 122 37:=
  byTotal 121 ufull1595 ufull1596
private theorem ufull1598:Covers full 123 37 123 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1599:Covers full 121 37 123 37:=
  byTotal 122 ufull1597 ufull1598
private theorem ufull1600:Covers full 121 38 123 38:=
  extraCheck 266346856043133149 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1601:Covers full 121 37 123 38:=
  byIndex 37 ufull1599 ufull1600
private theorem ufull1602:Covers full 124 37 124 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1603:Covers full 125 37 125 37:=
  extraCheck 265607823527943563 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1604:Covers full 124 37 125 37:=
  byTotal 124 ufull1602 ufull1603
private theorem ufull1605:Covers full 126 37 126 37:=
  extraCheck 267651073148420025 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1606:Covers full 124 37 126 37:=
  byTotal 125 ufull1604 ufull1605
private theorem ufull1607:Covers full 124 38 126 38:=
  extraCheck 272587634628254194 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1608:Covers full 124 37 126 38:=
  byIndex 37 ufull1606 ufull1607
private theorem ufull1609:Covers full 121 37 126 38:=
  byTotal 123 ufull1601 ufull1608
private theorem ufull1610:Covers full 121 39 126 39:=
  extraCheck 309446970916921220 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1611:Covers full 121 37 126 39:=
  byIndex 38 ufull1609 ufull1610
private theorem ufull1612:Covers full 127 37 131 38:=
  extraCheck 282988932270122603 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1613:Covers full 127 39 131 39:=
  extraCheck 321219681135690235 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1614:Covers full 127 37 131 39:=
  byIndex 38 ufull1612 ufull1613
private theorem ufull1615:Covers full 121 37 131 39:=
  byTotal 126 ufull1611 ufull1614
private theorem ufull1616:Covers full 121 40 126 41:=
  extraCheck 320204114412678429 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1617:Covers full 127 40 129 40:=
  extraCheck 322009486579858712 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1618:Covers full 127 41 129 41:=
  extraCheck 327508376111534795 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1619:Covers full 127 40 129 41:=
  byIndex 40 ufull1617 ufull1618
private theorem ufull1620:Covers full 130 40 131 40:=
  extraCheck 326798782523231303 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1621:Covers full 130 41 131 41:=
  extraCheck 332377883910772372 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1622:Covers full 130 40 131 41:=
  byIndex 40 ufull1620 ufull1621
private theorem ufull1623:Covers full 127 40 131 41:=
  byTotal 129 ufull1619 ufull1622
private theorem ufull1624:Covers full 121 40 131 41:=
  byTotal 126 ufull1616 ufull1623
private theorem ufull1625:Covers full 121 37 131 41:=
  byIndex 39 ufull1615 ufull1624
private theorem ufull1626:Covers full 110 37 131 41:=
  byTotal 120 ufull1594 ufull1625
private theorem ufull1627:Covers full 110 42 111 42:=
  extraCheck 319226386425857710 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1628:Covers full 112 42 112 42:=
  extraCheck 321957094981103535 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1629:Covers full 110 42 112 42:=
  byTotal 111 ufull1627 ufull1628
private theorem ufull1630:Covers full 110 43 111 43:=
  extraCheck 324403369733694037 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1631:Covers full 112 43 112 43:=
  extraCheck 327177280236907630 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1632:Covers full 110 43 112 43:=
  byTotal 111 ufull1630 ufull1631
private theorem ufull1633:Covers full 110 42 112 43:=
  byIndex 42 ufull1629 ufull1632
private theorem ufull1634:Covers full 113 42 113 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1635:Covers full 114 42 114 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1636:Covers full 113 42 114 42:=
  byTotal 113 ufull1634 ufull1635
private theorem ufull1637:Covers full 115 42 115 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1638:Covers full 113 42 115 42:=
  byTotal 114 ufull1636 ufull1637
private theorem ufull1639:Covers full 113 43 113 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1640:Covers full 114 43 114 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1641:Covers full 113 43 114 43:=
  byTotal 113 ufull1639 ufull1640
private theorem ufull1642:Covers full 115 43 115 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1643:Covers full 113 43 115 43:=
  byTotal 114 ufull1641 ufull1642
private theorem ufull1644:Covers full 113 42 115 43:=
  byIndex 42 ufull1638 ufull1643
private theorem ufull1645:Covers full 110 42 115 43:=
  byTotal 112 ufull1633 ufull1644
private theorem ufull1646:Covers full 110 44 111 44:=
  extraCheck 329580353041530365 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1647:Covers full 112 44 112 44:=
  extraCheck 332397465492711724 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1648:Covers full 110 44 112 44:=
  byTotal 111 ufull1646 ufull1647
private theorem ufull1649:Covers full 110 45 110 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1650:Covers full 111 45 111 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1651:Covers full 110 45 111 45:=
  byTotal 110 ufull1649 ufull1650
private theorem ufull1652:Covers full 112 45 112 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1653:Covers full 110 45 112 45:=
  byTotal 111 ufull1651 ufull1652
private theorem ufull1654:Covers full 110 44 112 45:=
  byIndex 44 ufull1648 ufull1653
private theorem ufull1655:Covers full 113 44 113 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1656:Covers full 114 44 114 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1657:Covers full 113 44 114 44:=
  byTotal 113 ufull1655 ufull1656
private theorem ufull1658:Covers full 115 44 115 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1659:Covers full 113 44 115 44:=
  byTotal 114 ufull1657 ufull1658
private theorem ufull1660:Covers full 113 45 113 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1661:Covers full 114 45 114 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1662:Covers full 113 45 114 45:=
  byTotal 113 ufull1660 ufull1661
private theorem ufull1663:Covers full 115 45 115 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1664:Covers full 113 45 115 45:=
  byTotal 114 ufull1662 ufull1663
private theorem ufull1665:Covers full 113 44 115 45:=
  byIndex 44 ufull1659 ufull1664
private theorem ufull1666:Covers full 110 44 115 45:=
  byTotal 112 ufull1654 ufull1665
private theorem ufull1667:Covers full 110 42 115 45:=
  byIndex 43 ufull1645 ufull1666
private theorem ufull1668:Covers full 116 42 116 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1669:Covers full 117 42 117 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1670:Covers full 116 42 117 42:=
  byTotal 116 ufull1668 ufull1669
private theorem ufull1671:Covers full 118 42 118 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1672:Covers full 116 42 118 42:=
  byTotal 117 ufull1670 ufull1671
private theorem ufull1673:Covers full 116 43 116 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1674:Covers full 117 43 117 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1675:Covers full 116 43 117 43:=
  byTotal 116 ufull1673 ufull1674
private theorem ufull1676:Covers full 118 43 118 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1677:Covers full 116 43 118 43:=
  byTotal 117 ufull1675 ufull1676
private theorem ufull1678:Covers full 116 42 118 43:=
  byIndex 42 ufull1672 ufull1677
private theorem ufull1679:Covers full 119 42 119 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1680:Covers full 120 42 120 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1681:Covers full 119 42 120 42:=
  byTotal 119 ufull1679 ufull1680
private theorem ufull1682:Covers full 119 43 119 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1683:Covers full 120 43 120 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1684:Covers full 119 43 120 43:=
  byTotal 119 ufull1682 ufull1683
private theorem ufull1685:Covers full 119 42 120 43:=
  byIndex 42 ufull1681 ufull1684
private theorem ufull1686:Covers full 116 42 120 43:=
  byTotal 118 ufull1678 ufull1685
private theorem ufull1687:Covers full 116 44 116 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1688:Covers full 117 44 117 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1689:Covers full 116 44 117 44:=
  byTotal 116 ufull1687 ufull1688
private theorem ufull1690:Covers full 118 44 118 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1691:Covers full 116 44 118 44:=
  byTotal 117 ufull1689 ufull1690
private theorem ufull1692:Covers full 116 45 116 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1693:Covers full 117 45 117 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1694:Covers full 116 45 117 45:=
  byTotal 116 ufull1692 ufull1693
private theorem ufull1695:Covers full 118 45 118 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1696:Covers full 116 45 118 45:=
  byTotal 117 ufull1694 ufull1695
private theorem ufull1697:Covers full 116 44 118 45:=
  byIndex 44 ufull1691 ufull1696
private theorem ufull1698:Covers full 119 44 119 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1699:Covers full 120 44 120 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1700:Covers full 119 44 120 44:=
  byTotal 119 ufull1698 ufull1699
private theorem ufull1701:Covers full 119 45 119 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1702:Covers full 120 45 120 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1703:Covers full 119 45 120 45:=
  byTotal 119 ufull1701 ufull1702
private theorem ufull1704:Covers full 119 44 120 45:=
  byIndex 44 ufull1700 ufull1703
private theorem ufull1705:Covers full 116 44 120 45:=
  byTotal 118 ufull1697 ufull1704
private theorem ufull1706:Covers full 116 42 120 45:=
  byIndex 43 ufull1686 ufull1705
private theorem ufull1707:Covers full 110 42 120 45:=
  byTotal 115 ufull1667 ufull1706
private theorem ufull1708:Covers full 121 42 121 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1709:Covers full 122 42 122 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1710:Covers full 121 42 122 42:=
  byTotal 121 ufull1708 ufull1709
private theorem ufull1711:Covers full 123 42 123 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1712:Covers full 121 42 123 42:=
  byTotal 122 ufull1710 ufull1711
private theorem ufull1713:Covers full 121 43 121 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1714:Covers full 122 43 122 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1715:Covers full 121 43 122 43:=
  byTotal 121 ufull1713 ufull1714
private theorem ufull1716:Covers full 123 43 123 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1717:Covers full 121 43 123 43:=
  byTotal 122 ufull1715 ufull1716
private theorem ufull1718:Covers full 121 42 123 43:=
  byIndex 42 ufull1712 ufull1717
private theorem ufull1719:Covers full 124 42 124 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1720:Covers full 125 42 125 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1721:Covers full 124 42 125 42:=
  byTotal 124 ufull1719 ufull1720
private theorem ufull1722:Covers full 126 42 126 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1723:Covers full 124 42 126 42:=
  byTotal 125 ufull1721 ufull1722
private theorem ufull1724:Covers full 124 43 124 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1725:Covers full 125 43 125 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1726:Covers full 124 43 125 43:=
  byTotal 124 ufull1724 ufull1725
private theorem ufull1727:Covers full 126 43 126 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1728:Covers full 124 43 126 43:=
  byTotal 125 ufull1726 ufull1727
private theorem ufull1729:Covers full 124 42 126 43:=
  byIndex 42 ufull1723 ufull1728
private theorem ufull1730:Covers full 121 42 126 43:=
  byTotal 123 ufull1718 ufull1729
private theorem ufull1731:Covers full 121 44 121 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1732:Covers full 122 44 122 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1733:Covers full 121 44 122 44:=
  byTotal 121 ufull1731 ufull1732
private theorem ufull1734:Covers full 123 44 123 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1735:Covers full 121 44 123 44:=
  byTotal 122 ufull1733 ufull1734
private theorem ufull1736:Covers full 121 45 121 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1737:Covers full 122 45 122 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1738:Covers full 121 45 122 45:=
  byTotal 121 ufull1736 ufull1737
private theorem ufull1739:Covers full 123 45 123 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1740:Covers full 121 45 123 45:=
  byTotal 122 ufull1738 ufull1739
private theorem ufull1741:Covers full 121 44 123 45:=
  byIndex 44 ufull1735 ufull1740
private theorem ufull1742:Covers full 124 44 124 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1743:Covers full 125 44 125 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1744:Covers full 124 44 125 44:=
  byTotal 124 ufull1742 ufull1743
private theorem ufull1745:Covers full 126 44 126 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1746:Covers full 124 44 126 44:=
  byTotal 125 ufull1744 ufull1745
private theorem ufull1747:Covers full 124 45 126 45:=
  empty_tile (by decide)
private theorem ufull1748:Covers full 124 44 126 45:=
  byIndex 44 ufull1746 ufull1747
private theorem ufull1749:Covers full 121 44 126 45:=
  byTotal 123 ufull1741 ufull1748
private theorem ufull1750:Covers full 121 42 126 45:=
  byIndex 43 ufull1730 ufull1749
private theorem ufull1751:Covers full 127 42 127 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1752:Covers full 128 42 128 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1753:Covers full 127 42 128 42:=
  byTotal 127 ufull1751 ufull1752
private theorem ufull1754:Covers full 129 42 129 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1755:Covers full 127 42 129 42:=
  byTotal 128 ufull1753 ufull1754
private theorem ufull1756:Covers full 127 43 127 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1757:Covers full 128 43 128 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1758:Covers full 127 43 128 43:=
  byTotal 127 ufull1756 ufull1757
private theorem ufull1759:Covers full 129 43 129 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1760:Covers full 127 43 129 43:=
  byTotal 128 ufull1758 ufull1759
private theorem ufull1761:Covers full 127 42 129 43:=
  byIndex 42 ufull1755 ufull1760
private theorem ufull1762:Covers full 130 42 130 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1763:Covers full 131 42 131 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1764:Covers full 130 42 131 42:=
  byTotal 130 ufull1762 ufull1763
private theorem ufull1765:Covers full 130 43 130 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1766:Covers full 131 43 131 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1767:Covers full 130 43 131 43:=
  byTotal 130 ufull1765 ufull1766
private theorem ufull1768:Covers full 130 42 131 43:=
  byIndex 42 ufull1764 ufull1767
private theorem ufull1769:Covers full 127 42 131 43:=
  byTotal 129 ufull1761 ufull1768
private theorem ufull1770:Covers full 127 44 127 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1771:Covers full 128 44 128 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1772:Covers full 127 44 128 44:=
  byTotal 127 ufull1770 ufull1771
private theorem ufull1773:Covers full 129 44 129 44:=
  empty_tile (by decide)
private theorem ufull1774:Covers full 127 44 129 44:=
  byTotal 128 ufull1772 ufull1773
private theorem ufull1775:Covers full 127 45 129 45:=
  empty_tile (by decide)
private theorem ufull1776:Covers full 127 44 129 45:=
  byIndex 44 ufull1774 ufull1775
private theorem ufull1777:Covers full 130 44 131 45:=
  empty_tile (by decide)
private theorem ufull1778:Covers full 127 44 131 45:=
  byTotal 129 ufull1776 ufull1777
private theorem ufull1779:Covers full 127 42 131 45:=
  byIndex 43 ufull1769 ufull1778
private theorem ufull1780:Covers full 121 42 131 45:=
  byTotal 126 ufull1750 ufull1779
private theorem ufull1781:Covers full 110 42 131 45:=
  byTotal 120 ufull1707 ufull1780
private theorem ufull1782:Covers full 110 37 131 45:=
  byIndex 41 ufull1626 ufull1781
private theorem ufull1783:Covers full 88 37 131 45:=
  byTotal 109 ufull1547 ufull1782
private theorem ufull1784:Covers full 88 46 90 47:=
  extraCheck 311342218830629121 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1785:Covers full 91 46 93 47:=
  extraCheck 321024224379813299 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1786:Covers full 88 46 93 47:=
  byTotal 90 ufull1784 ufull1785
private theorem ufull1787:Covers full 88 48 88 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1788:Covers full 89 48 89 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1789:Covers full 88 48 89 48:=
  byTotal 88 ufull1787 ufull1788
private theorem ufull1790:Covers full 90 48 90 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1791:Covers full 88 48 90 48:=
  byTotal 89 ufull1789 ufull1790
private theorem ufull1792:Covers full 88 49 88 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1793:Covers full 89 49 89 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1794:Covers full 88 49 89 49:=
  byTotal 88 ufull1792 ufull1793
private theorem ufull1795:Covers full 90 49 90 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1796:Covers full 88 49 90 49:=
  byTotal 89 ufull1794 ufull1795
private theorem ufull1797:Covers full 88 48 90 49:=
  byIndex 48 ufull1791 ufull1796
private theorem ufull1798:Covers full 91 48 91 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1799:Covers full 92 48 92 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1800:Covers full 91 48 92 48:=
  byTotal 91 ufull1798 ufull1799
private theorem ufull1801:Covers full 93 48 93 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1802:Covers full 91 48 93 48:=
  byTotal 92 ufull1800 ufull1801
private theorem ufull1803:Covers full 91 49 91 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1804:Covers full 92 49 92 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1805:Covers full 91 49 92 49:=
  byTotal 91 ufull1803 ufull1804
private theorem ufull1806:Covers full 93 49 93 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1807:Covers full 91 49 93 49:=
  byTotal 92 ufull1805 ufull1806
private theorem ufull1808:Covers full 91 48 93 49:=
  byIndex 48 ufull1802 ufull1807
private theorem ufull1809:Covers full 88 48 93 49:=
  byTotal 90 ufull1797 ufull1808
private theorem ufull1810:Covers full 88 46 93 49:=
  byIndex 47 ufull1786 ufull1809
private theorem ufull1811:Covers full 94 46 96 46:=
  extraCheck 325819285150831848 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1812:Covers full 94 47 96 47:=
  extraCheck 330706229928997476 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1813:Covers full 94 46 96 47:=
  byIndex 46 ufull1811 ufull1812
private theorem ufull1814:Covers full 97 46 97 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1815:Covers full 98 46 98 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1816:Covers full 97 46 98 46:=
  byTotal 97 ufull1814 ufull1815
private theorem ufull1817:Covers full 97 47 97 47:=
  extraCheck 333933565112058869 rfl (by decide) (by unfold Allows; decide)
private theorem ufull1818:Covers full 98 47 98 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1819:Covers full 97 47 98 47:=
  byTotal 97 ufull1817 ufull1818
private theorem ufull1820:Covers full 97 46 98 47:=
  byIndex 46 ufull1816 ufull1819
private theorem ufull1821:Covers full 94 46 98 47:=
  byTotal 96 ufull1813 ufull1820
private theorem ufull1822:Covers full 94 48 94 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1823:Covers full 95 48 95 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1824:Covers full 94 48 95 48:=
  byTotal 94 ufull1822 ufull1823
private theorem ufull1825:Covers full 96 48 96 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1826:Covers full 94 48 96 48:=
  byTotal 95 ufull1824 ufull1825
private theorem ufull1827:Covers full 94 49 94 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1828:Covers full 95 49 95 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1829:Covers full 94 49 95 49:=
  byTotal 94 ufull1827 ufull1828
private theorem ufull1830:Covers full 96 49 96 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1831:Covers full 94 49 96 49:=
  byTotal 95 ufull1829 ufull1830
private theorem ufull1832:Covers full 94 48 96 49:=
  byIndex 48 ufull1826 ufull1831
private theorem ufull1833:Covers full 97 48 97 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1834:Covers full 98 48 98 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1835:Covers full 97 48 98 48:=
  byTotal 97 ufull1833 ufull1834
private theorem ufull1836:Covers full 97 49 97 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1837:Covers full 98 49 98 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1838:Covers full 97 49 98 49:=
  byTotal 97 ufull1836 ufull1837
private theorem ufull1839:Covers full 97 48 98 49:=
  byIndex 48 ufull1835 ufull1838
private theorem ufull1840:Covers full 94 48 98 49:=
  byTotal 96 ufull1832 ufull1839
private theorem ufull1841:Covers full 94 46 98 49:=
  byIndex 47 ufull1821 ufull1840
private theorem ufull1842:Covers full 88 46 98 49:=
  byTotal 93 ufull1810 ufull1841
private theorem ufull1843:Covers full 99 46 99 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1844:Covers full 100 46 100 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1845:Covers full 99 46 100 46:=
  byTotal 99 ufull1843 ufull1844
private theorem ufull1846:Covers full 101 46 101 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1847:Covers full 99 46 101 46:=
  byTotal 100 ufull1845 ufull1846
private theorem ufull1848:Covers full 99 47 99 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1849:Covers full 100 47 100 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1850:Covers full 99 47 100 47:=
  byTotal 99 ufull1848 ufull1849
private theorem ufull1851:Covers full 101 47 101 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1852:Covers full 99 47 101 47:=
  byTotal 100 ufull1850 ufull1851
private theorem ufull1853:Covers full 99 46 101 47:=
  byIndex 46 ufull1847 ufull1852
private theorem ufull1854:Covers full 102 46 102 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1855:Covers full 103 46 103 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1856:Covers full 102 46 103 46:=
  byTotal 102 ufull1854 ufull1855
private theorem ufull1857:Covers full 104 46 104 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1858:Covers full 102 46 104 46:=
  byTotal 103 ufull1856 ufull1857
private theorem ufull1859:Covers full 102 47 102 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1860:Covers full 103 47 103 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1861:Covers full 102 47 103 47:=
  byTotal 102 ufull1859 ufull1860
private theorem ufull1862:Covers full 104 47 104 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1863:Covers full 102 47 104 47:=
  byTotal 103 ufull1861 ufull1862
private theorem ufull1864:Covers full 102 46 104 47:=
  byIndex 46 ufull1858 ufull1863
private theorem ufull1865:Covers full 99 46 104 47:=
  byTotal 101 ufull1853 ufull1864
private theorem ufull1866:Covers full 99 48 99 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1867:Covers full 100 48 100 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1868:Covers full 99 48 100 48:=
  byTotal 99 ufull1866 ufull1867
private theorem ufull1869:Covers full 101 48 101 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1870:Covers full 99 48 101 48:=
  byTotal 100 ufull1868 ufull1869
private theorem ufull1871:Covers full 99 49 99 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1872:Covers full 100 49 100 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1873:Covers full 99 49 100 49:=
  byTotal 99 ufull1871 ufull1872
private theorem ufull1874:Covers full 101 49 101 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1875:Covers full 99 49 101 49:=
  byTotal 100 ufull1873 ufull1874
private theorem ufull1876:Covers full 99 48 101 49:=
  byIndex 48 ufull1870 ufull1875
private theorem ufull1877:Covers full 102 48 102 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1878:Covers full 103 48 103 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1879:Covers full 102 48 103 48:=
  byTotal 102 ufull1877 ufull1878
private theorem ufull1880:Covers full 104 48 104 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1881:Covers full 102 48 104 48:=
  byTotal 103 ufull1879 ufull1880
private theorem ufull1882:Covers full 102 49 102 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1883:Covers full 103 49 103 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1884:Covers full 102 49 103 49:=
  byTotal 102 ufull1882 ufull1883
private theorem ufull1885:Covers full 104 49 104 49:=
  empty_tile (by decide)
private theorem ufull1886:Covers full 102 49 104 49:=
  byTotal 103 ufull1884 ufull1885
private theorem ufull1887:Covers full 102 48 104 49:=
  byIndex 48 ufull1881 ufull1886
private theorem ufull1888:Covers full 99 48 104 49:=
  byTotal 101 ufull1876 ufull1887
private theorem ufull1889:Covers full 99 46 104 49:=
  byIndex 47 ufull1865 ufull1888
private theorem ufull1890:Covers full 105 46 105 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1891:Covers full 106 46 106 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1892:Covers full 105 46 106 46:=
  byTotal 105 ufull1890 ufull1891
private theorem ufull1893:Covers full 107 46 107 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1894:Covers full 105 46 107 46:=
  byTotal 106 ufull1892 ufull1893
private theorem ufull1895:Covers full 105 47 105 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1896:Covers full 106 47 106 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1897:Covers full 105 47 106 47:=
  byTotal 105 ufull1895 ufull1896
private theorem ufull1898:Covers full 107 47 107 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1899:Covers full 105 47 107 47:=
  byTotal 106 ufull1897 ufull1898
private theorem ufull1900:Covers full 105 46 107 47:=
  byIndex 46 ufull1894 ufull1899
private theorem ufull1901:Covers full 108 46 108 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1902:Covers full 109 46 109 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1903:Covers full 108 46 109 46:=
  byTotal 108 ufull1901 ufull1902
private theorem ufull1904:Covers full 108 47 108 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1905:Covers full 109 47 109 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1906:Covers full 108 47 109 47:=
  byTotal 108 ufull1904 ufull1905
private theorem ufull1907:Covers full 108 46 109 47:=
  byIndex 46 ufull1903 ufull1906
private theorem ufull1908:Covers full 105 46 109 47:=
  byTotal 107 ufull1900 ufull1907
private theorem ufull1909:Covers full 105 48 105 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1910:Covers full 106 48 106 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1911:Covers full 105 48 106 48:=
  byTotal 105 ufull1909 ufull1910
private theorem ufull1912:Covers full 107 48 107 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1913:Covers full 105 48 107 48:=
  byTotal 106 ufull1911 ufull1912
private theorem ufull1914:Covers full 105 49 107 49:=
  empty_tile (by decide)
private theorem ufull1915:Covers full 105 48 107 49:=
  byIndex 48 ufull1913 ufull1914
private theorem ufull1916:Covers full 108 48 108 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1917:Covers full 109 48 109 48:=
  empty_tile (by decide)
private theorem ufull1918:Covers full 108 48 109 48:=
  byTotal 108 ufull1916 ufull1917
private theorem ufull1919:Covers full 108 49 109 49:=
  empty_tile (by decide)
private theorem ufull1920:Covers full 108 48 109 49:=
  byIndex 48 ufull1918 ufull1919
private theorem ufull1921:Covers full 105 48 109 49:=
  byTotal 107 ufull1915 ufull1920
private theorem ufull1922:Covers full 105 46 109 49:=
  byIndex 47 ufull1908 ufull1921
private theorem ufull1923:Covers full 99 46 109 49:=
  byTotal 104 ufull1889 ufull1922
private theorem ufull1924:Covers full 88 46 109 49:=
  byTotal 98 ufull1842 ufull1923
private theorem ufull1925:Covers full 88 50 88 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1926:Covers full 89 50 89 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1927:Covers full 88 50 89 50:=
  byTotal 88 ufull1925 ufull1926
private theorem ufull1928:Covers full 90 50 90 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1929:Covers full 88 50 90 50:=
  byTotal 89 ufull1927 ufull1928
private theorem ufull1930:Covers full 88 51 88 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1931:Covers full 89 51 89 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1932:Covers full 88 51 89 51:=
  byTotal 88 ufull1930 ufull1931
private theorem ufull1933:Covers full 90 51 90 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1934:Covers full 88 51 90 51:=
  byTotal 89 ufull1932 ufull1933
private theorem ufull1935:Covers full 88 50 90 51:=
  byIndex 50 ufull1929 ufull1934
private theorem ufull1936:Covers full 91 50 91 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1937:Covers full 92 50 92 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1938:Covers full 91 50 92 50:=
  byTotal 91 ufull1936 ufull1937
private theorem ufull1939:Covers full 93 50 93 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1940:Covers full 91 50 93 50:=
  byTotal 92 ufull1938 ufull1939
private theorem ufull1941:Covers full 91 51 91 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1942:Covers full 92 51 92 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1943:Covers full 91 51 92 51:=
  byTotal 91 ufull1941 ufull1942
private theorem ufull1944:Covers full 93 51 93 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1945:Covers full 91 51 93 51:=
  byTotal 92 ufull1943 ufull1944
private theorem ufull1946:Covers full 91 50 93 51:=
  byIndex 50 ufull1940 ufull1945
private theorem ufull1947:Covers full 88 50 93 51:=
  byTotal 90 ufull1935 ufull1946
private theorem ufull1948:Covers full 88 52 88 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1949:Covers full 89 52 89 52:=
  empty_tile (by decide)
private theorem ufull1950:Covers full 88 52 89 52:=
  byTotal 88 ufull1948 ufull1949
private theorem ufull1951:Covers full 90 52 90 52:=
  empty_tile (by decide)
private theorem ufull1952:Covers full 88 52 90 52:=
  byTotal 89 ufull1950 ufull1951
private theorem ufull1953:Covers full 88 53 90 53:=
  empty_tile (by decide)
private theorem ufull1954:Covers full 88 52 90 53:=
  byIndex 52 ufull1952 ufull1953
private theorem ufull1955:Covers full 91 52 93 53:=
  empty_tile (by decide)
private theorem ufull1956:Covers full 88 52 93 53:=
  byTotal 90 ufull1954 ufull1955
private theorem ufull1957:Covers full 88 50 93 53:=
  byIndex 51 ufull1947 ufull1956
private theorem ufull1958:Covers full 94 50 94 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1959:Covers full 95 50 95 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1960:Covers full 94 50 95 50:=
  byTotal 94 ufull1958 ufull1959
private theorem ufull1961:Covers full 96 50 96 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1962:Covers full 94 50 96 50:=
  byTotal 95 ufull1960 ufull1961
private theorem ufull1963:Covers full 94 51 96 51:=
  empty_tile (by decide)
private theorem ufull1964:Covers full 94 50 96 51:=
  byIndex 50 ufull1962 ufull1963
private theorem ufull1965:Covers full 97 50 97 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1966:Covers full 98 50 98 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1967:Covers full 97 50 98 50:=
  byTotal 97 ufull1965 ufull1966
private theorem ufull1968:Covers full 97 51 98 51:=
  empty_tile (by decide)
private theorem ufull1969:Covers full 97 50 98 51:=
  byIndex 50 ufull1967 ufull1968
private theorem ufull1970:Covers full 94 50 98 51:=
  byTotal 96 ufull1964 ufull1969
private theorem ufull1971:Covers full 94 52 98 53:=
  empty_tile (by decide)
private theorem ufull1972:Covers full 94 50 98 53:=
  byIndex 51 ufull1970 ufull1971
private theorem ufull1973:Covers full 88 50 98 53:=
  byTotal 93 ufull1957 ufull1972
private theorem ufull1974:Covers full 99 50 109 53:=
  empty_tile (by decide)
private theorem ufull1975:Covers full 88 50 109 53:=
  byTotal 98 ufull1973 ufull1974
private theorem ufull1976:Covers full 88 46 109 53:=
  byIndex 49 ufull1924 ufull1975
private theorem ufull1977:Covers full 110 46 110 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1978:Covers full 111 46 111 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1979:Covers full 110 46 111 46:=
  byTotal 110 ufull1977 ufull1978
private theorem ufull1980:Covers full 112 46 112 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1981:Covers full 110 46 112 46:=
  byTotal 111 ufull1979 ufull1980
private theorem ufull1982:Covers full 110 47 110 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1983:Covers full 111 47 111 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1984:Covers full 110 47 111 47:=
  byTotal 110 ufull1982 ufull1983
private theorem ufull1985:Covers full 112 47 112 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1986:Covers full 110 47 112 47:=
  byTotal 111 ufull1984 ufull1985
private theorem ufull1987:Covers full 110 46 112 47:=
  byIndex 46 ufull1981 ufull1986
private theorem ufull1988:Covers full 113 46 113 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1989:Covers full 114 46 114 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1990:Covers full 113 46 114 46:=
  byTotal 113 ufull1988 ufull1989
private theorem ufull1991:Covers full 115 46 115 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1992:Covers full 113 46 115 46:=
  byTotal 114 ufull1990 ufull1991
private theorem ufull1993:Covers full 113 47 113 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull1994:Covers full 114 47 114 47:=
  empty_tile (by decide)
private theorem ufull1995:Covers full 113 47 114 47:=
  byTotal 113 ufull1993 ufull1994
private theorem ufull1996:Covers full 115 47 115 47:=
  empty_tile (by decide)
private theorem ufull1997:Covers full 113 47 115 47:=
  byTotal 114 ufull1995 ufull1996
private theorem ufull1998:Covers full 113 46 115 47:=
  byIndex 46 ufull1992 ufull1997
private theorem ufull1999:Covers full 110 46 115 47:=
  byTotal 112 ufull1987 ufull1998
private theorem ufull2000:Covers full 110 48 115 49:=
  empty_tile (by decide)
private theorem ufull2001:Covers full 110 46 115 49:=
  byIndex 47 ufull1999 ufull2000
private theorem ufull2002:Covers full 116 46 116 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2003:Covers full 117 46 117 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2004:Covers full 116 46 117 46:=
  byTotal 116 ufull2002 ufull2003
private theorem ufull2005:Covers full 118 46 118 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2006:Covers full 116 46 118 46:=
  byTotal 117 ufull2004 ufull2005
private theorem ufull2007:Covers full 116 47 118 47:=
  empty_tile (by decide)
private theorem ufull2008:Covers full 116 46 118 47:=
  byIndex 46 ufull2006 ufull2007
private theorem ufull2009:Covers full 119 46 120 47:=
  empty_tile (by decide)
private theorem ufull2010:Covers full 116 46 120 47:=
  byTotal 118 ufull2008 ufull2009
private theorem ufull2011:Covers full 116 48 120 49:=
  empty_tile (by decide)
private theorem ufull2012:Covers full 116 46 120 49:=
  byIndex 47 ufull2010 ufull2011
private theorem ufull2013:Covers full 110 46 120 49:=
  byTotal 115 ufull2001 ufull2012
private theorem ufull2014:Covers full 121 46 131 49:=
  empty_tile (by decide)
private theorem ufull2015:Covers full 110 46 131 49:=
  byTotal 120 ufull2013 ufull2014
private theorem ufull2016:Covers full 110 50 131 53:=
  empty_tile (by decide)
private theorem ufull2017:Covers full 110 46 131 53:=
  byIndex 49 ufull2015 ufull2016
private theorem ufull2018:Covers full 88 46 131 53:=
  byTotal 109 ufull1976 ufull2017
private theorem ufull2019:Covers full 88 37 131 53:=
  byIndex 45 ufull1783 ufull2018
private theorem ufull2020:Covers full 132 37 137 38:=
  extraCheck 295470489440364693 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2021:Covers full 132 39 133 39:=
  extraCheck 325928765223197840 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2022:Covers full 134 39 134 39:=
  extraCheck 328283307266951643 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2023:Covers full 132 39 134 39:=
  byTotal 133 ufull2021 ufull2022
private theorem ufull2024:Covers full 135 39 135 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2025:Covers full 136 39 136 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2026:Covers full 135 39 136 39:=
  byTotal 135 ufull2024 ufull2025
private theorem ufull2027:Covers full 137 39 137 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2028:Covers full 135 39 137 39:=
  byTotal 136 ufull2026 ufull2027
private theorem ufull2029:Covers full 132 39 137 39:=
  byTotal 134 ufull2023 ufull2028
private theorem ufull2030:Covers full 132 37 137 39:=
  byIndex 38 ufull2020 ufull2029
private theorem ufull2031:Covers full 138 37 142 38:=
  extraCheck 305871787082233101 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2032:Covers full 138 39 138 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2033:Covers full 139 39 139 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2034:Covers full 138 39 139 39:=
  byTotal 138 ufull2032 ufull2033
private theorem ufull2035:Covers full 140 39 140 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2036:Covers full 138 39 140 39:=
  byTotal 139 ufull2034 ufull2035
private theorem ufull2037:Covers full 141 39 141 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2038:Covers full 142 39 142 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2039:Covers full 141 39 142 39:=
  byTotal 141 ufull2037 ufull2038
private theorem ufull2040:Covers full 138 39 142 39:=
  byTotal 140 ufull2036 ufull2039
private theorem ufull2041:Covers full 138 37 142 39:=
  byIndex 38 ufull2031 ufull2040
private theorem ufull2042:Covers full 132 37 142 39:=
  byTotal 137 ufull2030 ufull2041
private theorem ufull2043:Covers full 132 40 133 40:=
  extraCheck 331588078466603895 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2044:Covers full 134 40 134 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2045:Covers full 132 40 134 40:=
  byTotal 133 ufull2043 ufull2044
private theorem ufull2046:Covers full 132 41 132 41:=
  extraCheck 334812637810391161 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2047:Covers full 133 41 133 41:=
  extraCheck 337247391710009950 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2048:Covers full 132 41 133 41:=
  byTotal 132 ufull2046 ufull2047
private theorem ufull2049:Covers full 134 41 134 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2050:Covers full 132 41 134 41:=
  byTotal 133 ufull2048 ufull2049
private theorem ufull2051:Covers full 132 40 134 41:=
  byIndex 40 ufull2045 ufull2050
private theorem ufull2052:Covers full 135 40 135 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2053:Covers full 136 40 136 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2054:Covers full 135 40 136 40:=
  byTotal 135 ufull2052 ufull2053
private theorem ufull2055:Covers full 137 40 137 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2056:Covers full 135 40 137 40:=
  byTotal 136 ufull2054 ufull2055
private theorem ufull2057:Covers full 135 41 135 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2058:Covers full 136 41 136 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2059:Covers full 135 41 136 41:=
  byTotal 135 ufull2057 ufull2058
private theorem ufull2060:Covers full 137 41 137 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2061:Covers full 135 41 137 41:=
  byTotal 136 ufull2059 ufull2060
private theorem ufull2062:Covers full 135 40 137 41:=
  byIndex 40 ufull2056 ufull2061
private theorem ufull2063:Covers full 132 40 137 41:=
  byTotal 134 ufull2051 ufull2062
private theorem ufull2064:Covers full 138 40 138 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2065:Covers full 139 40 139 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2066:Covers full 138 40 139 40:=
  byTotal 138 ufull2064 ufull2065
private theorem ufull2067:Covers full 140 40 140 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2068:Covers full 138 40 140 40:=
  byTotal 139 ufull2066 ufull2067
private theorem ufull2069:Covers full 138 41 138 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2070:Covers full 139 41 139 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2071:Covers full 138 41 139 41:=
  byTotal 138 ufull2069 ufull2070
private theorem ufull2072:Covers full 140 41 140 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2073:Covers full 138 41 140 41:=
  byTotal 139 ufull2071 ufull2072
private theorem ufull2074:Covers full 138 40 140 41:=
  byIndex 40 ufull2068 ufull2073
private theorem ufull2075:Covers full 141 40 141 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2076:Covers full 142 40 142 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2077:Covers full 141 40 142 40:=
  byTotal 141 ufull2075 ufull2076
private theorem ufull2078:Covers full 141 41 141 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2079:Covers full 142 41 142 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2080:Covers full 141 41 142 41:=
  byTotal 141 ufull2078 ufull2079
private theorem ufull2081:Covers full 141 40 142 41:=
  byIndex 40 ufull2077 ufull2080
private theorem ufull2082:Covers full 138 40 142 41:=
  byTotal 140 ufull2074 ufull2081
private theorem ufull2083:Covers full 132 40 142 41:=
  byTotal 137 ufull2063 ufull2082
private theorem ufull2084:Covers full 132 37 142 41:=
  byIndex 39 ufull2042 ufull2083
private theorem ufull2085:Covers full 143 37 148 38:=
  extraCheck 318353344252475191 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2086:Covers full 143 39 143 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2087:Covers full 144 39 144 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2088:Covers full 143 39 144 39:=
  byTotal 143 ufull2086 ufull2087
private theorem ufull2089:Covers full 145 39 145 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2090:Covers full 143 39 145 39:=
  byTotal 144 ufull2088 ufull2089
private theorem ufull2091:Covers full 146 39 146 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2092:Covers full 147 39 147 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2093:Covers full 146 39 147 39:=
  byTotal 146 ufull2091 ufull2092
private theorem ufull2094:Covers full 148 39 148 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2095:Covers full 146 39 148 39:=
  byTotal 147 ufull2093 ufull2094
private theorem ufull2096:Covers full 143 39 148 39:=
  byTotal 145 ufull2090 ufull2095
private theorem ufull2097:Covers full 143 37 148 39:=
  byIndex 38 ufull2085 ufull2096
private theorem ufull2098:Covers full 149 37 153 38:=
  extraCheck 328754641894343599 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2099:Covers full 149 39 149 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2100:Covers full 150 39 150 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2101:Covers full 149 39 150 39:=
  byTotal 149 ufull2099 ufull2100
private theorem ufull2102:Covers full 151 39 151 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2103:Covers full 149 39 151 39:=
  byTotal 150 ufull2101 ufull2102
private theorem ufull2104:Covers full 152 39 152 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2105:Covers full 153 39 153 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2106:Covers full 152 39 153 39:=
  byTotal 152 ufull2104 ufull2105
private theorem ufull2107:Covers full 149 39 153 39:=
  byTotal 151 ufull2103 ufull2106
private theorem ufull2108:Covers full 149 37 153 39:=
  byIndex 38 ufull2098 ufull2107
private theorem ufull2109:Covers full 143 37 153 39:=
  byTotal 148 ufull2097 ufull2108
private theorem ufull2110:Covers full 143 40 143 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2111:Covers full 144 40 144 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2112:Covers full 143 40 144 40:=
  byTotal 143 ufull2110 ufull2111
private theorem ufull2113:Covers full 145 40 145 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2114:Covers full 143 40 145 40:=
  byTotal 144 ufull2112 ufull2113
private theorem ufull2115:Covers full 143 41 143 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2116:Covers full 144 41 144 41:=
  empty_tile (by decide)
private theorem ufull2117:Covers full 143 41 144 41:=
  byTotal 143 ufull2115 ufull2116
private theorem ufull2118:Covers full 145 41 145 41:=
  empty_tile (by decide)
private theorem ufull2119:Covers full 143 41 145 41:=
  byTotal 144 ufull2117 ufull2118
private theorem ufull2120:Covers full 143 40 145 41:=
  byIndex 40 ufull2114 ufull2119
private theorem ufull2121:Covers full 146 40 146 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2122:Covers full 147 40 147 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2123:Covers full 146 40 147 40:=
  byTotal 146 ufull2121 ufull2122
private theorem ufull2124:Covers full 148 40 148 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2125:Covers full 146 40 148 40:=
  byTotal 147 ufull2123 ufull2124
private theorem ufull2126:Covers full 146 41 148 41:=
  empty_tile (by decide)
private theorem ufull2127:Covers full 146 40 148 41:=
  byIndex 40 ufull2125 ufull2126
private theorem ufull2128:Covers full 143 40 148 41:=
  byTotal 145 ufull2120 ufull2127
private theorem ufull2129:Covers full 149 40 153 41:=
  empty_tile (by decide)
private theorem ufull2130:Covers full 143 40 153 41:=
  byTotal 148 ufull2128 ufull2129
private theorem ufull2131:Covers full 143 37 153 41:=
  byIndex 39 ufull2109 ufull2130
private theorem ufull2132:Covers full 132 37 153 41:=
  byTotal 142 ufull2084 ufull2131
private theorem ufull2133:Covers full 132 42 132 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2134:Covers full 133 42 133 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2135:Covers full 132 42 133 42:=
  byTotal 132 ufull2133 ufull2134
private theorem ufull2136:Covers full 134 42 134 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2137:Covers full 132 42 134 42:=
  byTotal 133 ufull2135 ufull2136
private theorem ufull2138:Covers full 132 43 132 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2139:Covers full 133 43 133 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2140:Covers full 132 43 133 43:=
  byTotal 132 ufull2138 ufull2139
private theorem ufull2141:Covers full 134 43 134 43:=
  empty_tile (by decide)
private theorem ufull2142:Covers full 132 43 134 43:=
  byTotal 133 ufull2140 ufull2141
private theorem ufull2143:Covers full 132 42 134 43:=
  byIndex 42 ufull2137 ufull2142
private theorem ufull2144:Covers full 135 42 135 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2145:Covers full 136 42 136 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2146:Covers full 135 42 136 42:=
  byTotal 135 ufull2144 ufull2145
private theorem ufull2147:Covers full 137 42 137 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2148:Covers full 135 42 137 42:=
  byTotal 136 ufull2146 ufull2147
private theorem ufull2149:Covers full 135 43 137 43:=
  empty_tile (by decide)
private theorem ufull2150:Covers full 135 42 137 43:=
  byIndex 42 ufull2148 ufull2149
private theorem ufull2151:Covers full 132 42 137 43:=
  byTotal 134 ufull2143 ufull2150
private theorem ufull2152:Covers full 132 44 137 45:=
  empty_tile (by decide)
private theorem ufull2153:Covers full 132 42 137 45:=
  byIndex 43 ufull2151 ufull2152
private theorem ufull2154:Covers full 138 42 138 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem ufull2155:Covers full 139 42 139 42:=
  empty_tile (by decide)
private theorem ufull2156:Covers full 138 42 139 42:=
  byTotal 138 ufull2154 ufull2155
private theorem ufull2157:Covers full 140 42 140 42:=
  empty_tile (by decide)
private theorem ufull2158:Covers full 138 42 140 42:=
  byTotal 139 ufull2156 ufull2157
private theorem ufull2159:Covers full 138 43 140 43:=
  empty_tile (by decide)
private theorem ufull2160:Covers full 138 42 140 43:=
  byIndex 42 ufull2158 ufull2159
private theorem ufull2161:Covers full 141 42 142 43:=
  empty_tile (by decide)
private theorem ufull2162:Covers full 138 42 142 43:=
  byTotal 140 ufull2160 ufull2161
private theorem ufull2163:Covers full 138 44 142 45:=
  empty_tile (by decide)
private theorem ufull2164:Covers full 138 42 142 45:=
  byIndex 43 ufull2162 ufull2163
private theorem ufull2165:Covers full 132 42 142 45:=
  byTotal 137 ufull2153 ufull2164
private theorem ufull2166:Covers full 143 42 153 45:=
  empty_tile (by decide)
private theorem ufull2167:Covers full 132 42 153 45:=
  byTotal 142 ufull2165 ufull2166
private theorem ufull2168:Covers full 132 37 153 45:=
  byIndex 41 ufull2132 ufull2167
private theorem ufull2169:Covers full 154 37 156 38:=
  extraCheck 334995420479464644 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2170:Covers full 157 37 159 37:=
  extraCheck 335078310624143284 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2171:Covers full 157 38 159 38:=
  extraCheck 341236199064585689 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2172:Covers full 157 37 159 38:=
  byIndex 37 ufull2170 ufull2171
private theorem ufull2173:Covers full 154 37 159 38:=
  byTotal 156 ufull2169 ufull2172
private theorem ufull2174:Covers full 154 39 159 39:=
  empty_tile (by decide)
private theorem ufull2175:Covers full 154 37 159 39:=
  byIndex 38 ufull2173 ufull2174
private theorem ufull2176:Covers full 160 37 162 37:=
  extraCheck 341208059485572672 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2177:Covers full 160 38 162 38:=
  empty_tile (by decide)
private theorem ufull2178:Covers full 160 37 162 38:=
  byIndex 37 ufull2176 ufull2177
private theorem ufull2179:Covers full 163 37 164 37:=
  extraCheck 345294558726525597 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2180:Covers full 163 38 164 38:=
  empty_tile (by decide)
private theorem ufull2181:Covers full 163 37 164 38:=
  byIndex 37 ufull2179 ufull2180
private theorem ufull2182:Covers full 160 37 164 38:=
  byTotal 162 ufull2178 ufull2181
private theorem ufull2183:Covers full 160 39 164 39:=
  empty_tile (by decide)
private theorem ufull2184:Covers full 160 37 164 39:=
  byIndex 38 ufull2182 ufull2183
private theorem ufull2185:Covers full 154 37 164 39:=
  byTotal 159 ufull2175 ufull2184
private theorem ufull2186:Covers full 154 40 164 41:=
  empty_tile (by decide)
private theorem ufull2187:Covers full 154 37 164 41:=
  byIndex 39 ufull2185 ufull2186
private theorem ufull2188:Covers full 165 37 174 41:=
  empty_tile (by decide)
private theorem ufull2189:Covers full 154 37 174 41:=
  byTotal 164 ufull2187 ufull2188
private theorem ufull2190:Covers full 154 42 174 45:=
  empty_tile (by decide)
private theorem ufull2191:Covers full 154 37 174 45:=
  byIndex 41 ufull2189 ufull2190
private theorem ufull2192:Covers full 132 37 174 45:=
  byTotal 153 ufull2168 ufull2191
private theorem ufull2193:Covers full 132 46 174 53:=
  empty_tile (by decide)
private theorem ufull2194:Covers full 132 37 174 53:=
  byIndex 45 ufull2192 ufull2193
private theorem ufull2195:Covers full 88 37 174 53:=
  byTotal 131 ufull2019 ufull2194
private theorem ufull2196:Covers full 88 54 174 69:=
  empty_tile (by decide)
private theorem ufull2197:Covers full 88 37 174 69:=
  byIndex 53 ufull2195 ufull2196
private theorem ufull2198:Covers full 1 37 174 69:=
  byTotal 87 ufull1332 ufull2197
private theorem ufull2199:Covers full 1 3 174 69:=
  byIndex 36 ufull471 ufull2198
private theorem ufull2200:Covers full 175 3 218 19:=
  checked 160 175706295194546595 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2201:Covers full 219 3 261 19:=
  checked 181 185251258394627408 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2202:Covers full 175 3 261 19:=
  byTotal 218 ufull2200 ufull2201
private theorem ufull2203:Covers full 175 20 196 24:=
  checked 194 223940836304730843 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2204:Covers full 175 25 196 28:=
  checked 200 282273127338046030 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2205:Covers full 175 20 196 28:=
  byIndex 24 ufull2203 ufull2204
private theorem ufull2206:Covers full 197 20 218 24:=
  checked 200 241118506046601916 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2207:Covers full 197 25 218 28:=
  extraCheck 256175056860069720 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2208:Covers full 197 20 218 28:=
  byIndex 24 ufull2206 ufull2207
private theorem ufull2209:Covers full 175 20 218 28:=
  byTotal 196 ufull2205 ufull2208
private theorem ufull2210:Covers full 175 29 196 32:=
  extraCheck 291084946362887619 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2211:Covers full 175 33 180 34:=
  extraCheck 317313378407431414 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2212:Covers full 175 35 180 36:=
  empty_tile (by decide)
private theorem ufull2213:Covers full 175 33 180 36:=
  byIndex 34 ufull2211 ufull2212
private theorem ufull2214:Covers full 181 33 185 34:=
  extraCheck 325911955655351875 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2215:Covers full 181 35 185 36:=
  empty_tile (by decide)
private theorem ufull2216:Covers full 181 33 185 36:=
  byIndex 34 ufull2214 ufull2215
private theorem ufull2217:Covers full 175 33 185 36:=
  byTotal 180 ufull2213 ufull2216
private theorem ufull2218:Covers full 186 33 196 36:=
  empty_tile (by decide)
private theorem ufull2219:Covers full 175 33 196 36:=
  byTotal 185 ufull2217 ufull2218
private theorem ufull2220:Covers full 175 29 196 36:=
  byIndex 32 ufull2210 ufull2219
private theorem ufull2221:Covers full 197 29 218 32:=
  extraCheck 323091939553276479 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2222:Covers full 197 33 218 36:=
  empty_tile (by decide)
private theorem ufull2223:Covers full 197 29 218 36:=
  byIndex 32 ufull2221 ufull2222
private theorem ufull2224:Covers full 175 29 218 36:=
  byTotal 196 ufull2220 ufull2223
private theorem ufull2225:Covers full 175 20 218 36:=
  byIndex 28 ufull2209 ufull2224
private theorem ufull2226:Covers full 219 20 261 28:=
  extraCheck 305893361756394615 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2227:Covers full 219 29 261 36:=
  empty_tile (by decide)
private theorem ufull2228:Covers full 219 20 261 36:=
  byIndex 28 ufull2226 ufull2227
private theorem ufull2229:Covers full 175 20 261 36:=
  byTotal 218 ufull2225 ufull2228
private theorem ufull2230:Covers full 175 3 261 36:=
  byIndex 19 ufull2202 ufull2229
private theorem ufull2231:Covers full 262 3 348 19:=
  checked 195 228529776306851535 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2232:Covers full 262 20 348 36:=
  empty_tile (by decide)
private theorem ufull2233:Covers full 262 3 348 36:=
  byIndex 19 ufull2231 ufull2232
private theorem ufull2234:Covers full 175 3 348 36:=
  byTotal 261 ufull2230 ufull2233
private theorem ufull2235:Covers full 175 37 348 69:=
  empty_tile (by decide)
private theorem ufull2236:Covers full 175 3 348 69:=
  byIndex 36 ufull2234 ufull2235
private theorem ufull2237:Covers full 1 3 348 69:=
  byTotal 174 ufull2199 ufull2236
private theorem lfull1:LowCovers full 1 2 87 35:=
  checkedLow 9614557469891361 rfl (by unfold Allows; decide)
private theorem lfull2:LowCovers full 88 2 174 35:=
  checkedLow 21556401128957094 rfl (by unfold Allows; decide)
private theorem lfull3:LowCovers full 1 2 174 35:=
  lowTotal 87 lfull1 lfull2
private theorem lfull4:LowCovers full 1 36 174 69:=
  checkedLow 77498236872662193 rfl (by unfold Allows; decide)
private theorem lfull5:LowCovers full 1 2 174 69:=
  lowIndex 35 lfull3 lfull4
private theorem lfull6:LowCovers full 175 2 348 69:=
  checkedLow 173789222430141423 rfl (by unfold Allows; decide)
private theorem lfull7:LowCovers full 1 2 348 69:=
  lowTotal 174 lfull5 lfull6
theorem full_cert:Certified full ∧ LowCertified full:=
  ⟨ufull2237,lfull7⟩


private theorem udivided1:Covers divided 1 3 11 7:=
  checked 14 15078995830148269 rfl (by decide) (by unfold Allows; decide)
private theorem udivided2:Covers divided 12 3 22 5:=
  checked 14 7646343994121629 rfl (by decide) (by unfold Allows; decide)
private theorem udivided3:Covers divided 12 6 22 7:=
  checked 14 29971838057252509 rfl (by decide) (by unfold Allows; decide)
private theorem udivided4:Covers divided 12 3 22 7:=
  byIndex 5 udivided2 udivided3
private theorem udivided5:Covers divided 1 3 22 7:=
  byTotal 11 udivided1 udivided4
private theorem udivided6:Covers divided 1 8 11 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem udivided7:Covers divided 12 8 17 11:=
  checked 14 55582153891425120 rfl (by decide) (by unfold Allows; decide)
private theorem udivided8:Covers divided 18 8 22 9:=
  checked 14 62267026796346610 rfl (by decide) (by unfold Allows; decide)
private theorem udivided9:Covers divided 18 10 20 10:=
  checked 15 55824531650111780 rfl (by decide) (by unfold Allows; decide)
private theorem udivided10:Covers divided 18 11 20 11:=
  checked 14 65027051341509360 rfl (by decide) (by unfold Allows; decide)
private theorem udivided11:Covers divided 18 10 20 11:=
  byIndex 10 udivided9 udivided10
private theorem udivided12:Covers divided 21 10 22 10:=
  checked 15 61229060034043060 rfl (by decide) (by unfold Allows; decide)
private theorem udivided13:Covers divided 21 11 22 11:=
  checked 14 71323649641565520 rfl (by decide) (by unfold Allows; decide)
private theorem udivided14:Covers divided 21 10 22 11:=
  byIndex 10 udivided12 udivided13
private theorem udivided15:Covers divided 18 10 22 11:=
  byTotal 20 udivided11 udivided14
private theorem udivided16:Covers divided 18 8 22 11:=
  byIndex 9 udivided8 udivided15
private theorem udivided17:Covers divided 12 8 22 11:=
  byTotal 17 udivided7 udivided16
private theorem udivided18:Covers divided 1 8 22 11:=
  byTotal 11 udivided6 udivided17
private theorem udivided19:Covers divided 1 3 22 11:=
  byIndex 7 udivided5 udivided18
private theorem udivided20:Covers divided 23 3 33 5:=
  checked 14 11531449353607309 rfl (by decide) (by unfold Allows; decide)
private theorem udivided21:Covers divided 23 6 33 7:=
  checked 14 44864680284356749 rfl (by decide) (by unfold Allows; decide)
private theorem udivided22:Covers divided 23 3 33 7:=
  byIndex 5 udivided20 udivided21
private theorem udivided23:Covers divided 34 3 44 5:=
  checked 14 15416554713092989 rfl (by decide) (by unfold Allows; decide)
private theorem udivided24:Covers divided 34 6 39 7:=
  checked 14 52988048771868152 rfl (by decide) (by unfold Allows; decide)
private theorem udivided25:Covers divided 40 6 42 6:=
  checked 14 51529485731597541 rfl (by decide) (by unfold Allows; decide)
private theorem udivided26:Covers divided 40 7 42 7:=
  checked 14 57049733015623854 rfl (by decide) (by unfold Allows; decide)
private theorem udivided27:Covers divided 40 6 42 7:=
  byIndex 6 udivided25 udivided26
private theorem udivided28:Covers divided 43 6 44 6:=
  checked 14 53972188042303723 rfl (by decide) (by unfold Allows; decide)
private theorem udivided29:Covers divided 43 7 44 7:=
  checked 14 59757522511460989 rfl (by decide) (by unfold Allows; decide)
private theorem udivided30:Covers divided 43 6 44 7:=
  byIndex 6 udivided28 udivided29
private theorem udivided31:Covers divided 40 6 44 7:=
  byTotal 42 udivided27 udivided30
private theorem udivided32:Covers divided 34 6 44 7:=
  byTotal 39 udivided24 udivided31
private theorem udivided33:Covers divided 34 3 44 7:=
  byIndex 5 udivided23 udivided32
private theorem udivided34:Covers divided 23 3 44 7:=
  byTotal 33 udivided22 udivided33
private theorem udivided35:Covers divided 23 8 25 8:=
  checked 14 37300528511421425 rfl (by decide) (by unfold Allows; decide)
private theorem udivided36:Covers divided 23 9 25 9:=
  checked 15 64633870385867680 rfl (by decide) (by unfold Allows; decide)
private theorem udivided37:Covers divided 23 8 25 9:=
  byIndex 8 udivided35 udivided36
private theorem udivided38:Covers divided 26 8 28 8:=
  checked 14 41759843532873556 rfl (by decide) (by unfold Allows; decide)
private theorem udivided39:Covers divided 26 9 28 9:=
  checked 15 72189632875084300 rfl (by decide) (by unfold Allows; decide)
private theorem udivided40:Covers divided 26 8 28 9:=
  byIndex 8 udivided38 udivided39
private theorem udivided41:Covers divided 23 8 28 9:=
  byTotal 25 udivided37 udivided40
private theorem udivided42:Covers divided 23 10 25 10:=
  checked 15 69335852609939980 rfl (by decide) (by unfold Allows; decide)
private theorem udivided43:Covers divided 23 11 25 11:=
  checked 14 80768547091649760 rfl (by decide) (by unfold Allows; decide)
private theorem udivided44:Covers divided 23 10 25 11:=
  byIndex 10 udivided42 udivided43
private theorem udivided45:Covers divided 26 10 28 10:=
  checked 15 77442645185836900 rfl (by decide) (by unfold Allows; decide)
private theorem udivided46:Covers divided 26 11 28 11:=
  checked 15 82695657496589500 rfl (by decide) (by unfold Allows; decide)
private theorem udivided47:Covers divided 26 10 28 11:=
  byIndex 10 udivided45 udivided46
private theorem udivided48:Covers divided 23 10 28 11:=
  byTotal 25 udivided44 udivided47
private theorem udivided49:Covers divided 23 8 28 11:=
  byIndex 9 udivided41 udivided48
private theorem udivided50:Covers divided 29 8 31 8:=
  checked 14 46219158554325687 rfl (by decide) (by unfold Allows; decide)
private theorem udivided51:Covers divided 29 9 29 9:=
  checked 15 74708220371489840 rfl (by decide) (by unfold Allows; decide)
private theorem udivided52:Covers divided 30 9 30 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided53:Covers divided 29 9 30 9:=
  byTotal 29 udivided51 udivided52
private theorem udivided54:Covers divided 31 9 31 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided55:Covers divided 29 9 31 9:=
  byTotal 30 udivided53 udivided54
private theorem udivided56:Covers divided 29 8 31 9:=
  byIndex 8 udivided50 udivided55
private theorem udivided57:Covers divided 32 8 33 8:=
  checked 14 49192035235293774 rfl (by decide) (by unfold Allows; decide)
private theorem udivided58:Covers divided 32 9 32 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided59:Covers divided 33 9 33 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided60:Covers divided 32 9 33 9:=
  byTotal 32 udivided58 udivided59
private theorem udivided61:Covers divided 32 8 33 9:=
  byIndex 8 udivided57 udivided60
private theorem udivided62:Covers divided 29 8 33 9:=
  byTotal 31 udivided56 udivided61
private theorem udivided63:Covers divided 29 10 29 10:=
  checked 15 80144909377802540 rfl (by decide) (by unfold Allows; decide)
private theorem udivided64:Covers divided 30 10 30 10:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided65:Covers divided 29 10 30 10:=
  byTotal 29 udivided63 udivided64
private theorem udivided66:Covers divided 31 10 31 10:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided67:Covers divided 29 10 31 10:=
  byTotal 30 udivided65 udivided66
private theorem udivided68:Covers divided 29 11 31 11:=
  checked 24 52201988662380982 rfl (by decide) (by unfold Allows; decide)
private theorem udivided69:Covers divided 29 10 31 11:=
  byIndex 10 udivided67 udivided68
private theorem udivided70:Covers divided 32 10 33 10:=
  checked 18 72763172916532080 rfl (by decide) (by unfold Allows; decide)
private theorem udivided71:Covers divided 32 11 33 11:=
  checked 32 40189804938297186 rfl (by decide) (by unfold Allows; decide)
private theorem udivided72:Covers divided 32 10 33 11:=
  byIndex 10 udivided70 udivided71
private theorem udivided73:Covers divided 29 10 33 11:=
  byTotal 31 udivided69 udivided72
private theorem udivided74:Covers divided 29 8 33 11:=
  byIndex 9 udivided62 udivided73
private theorem udivided75:Covers divided 23 8 33 11:=
  byTotal 28 udivided49 udivided74
private theorem udivided76:Covers divided 34 8 36 8:=
  checked 14 53651350256745905 rfl (by decide) (by unfold Allows; decide)
private theorem udivided77:Covers divided 34 9 34 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided78:Covers divided 35 9 35 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided79:Covers divided 34 9 35 9:=
  byTotal 34 udivided77 udivided78
private theorem udivided80:Covers divided 36 9 36 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided81:Covers divided 34 9 36 9:=
  byTotal 35 udivided79 udivided80
private theorem udivided82:Covers divided 34 8 36 9:=
  byIndex 8 udivided76 udivided81
private theorem udivided83:Covers divided 37 8 39 8:=
  checked 14 58110665278198036 rfl (by decide) (by unfold Allows; decide)
private theorem udivided84:Covers divided 37 9 37 9:=
  checked 18 75885536274187328 rfl (by decide) (by unfold Allows; decide)
private theorem udivided85:Covers divided 38 9 38 9:=
  checked 21 64917005226093133 rfl (by decide) (by unfold Allows; decide)
private theorem udivided86:Covers divided 37 9 38 9:=
  byTotal 37 udivided84 udivided85
private theorem udivided87:Covers divided 39 9 39 9:=
  checked 24 57082340191740137 rfl (by decide) (by unfold Allows; decide)
private theorem udivided88:Covers divided 37 9 39 9:=
  byTotal 38 udivided86 udivided87
private theorem udivided89:Covers divided 37 8 39 9:=
  byIndex 8 udivided83 udivided88
private theorem udivided90:Covers divided 34 8 39 9:=
  byTotal 36 udivided82 udivided89
private theorem udivided91:Covers divided 34 10 36 10:=
  checked 24 56606147840892582 rfl (by decide) (by unfold Allows; decide)
private theorem udivided92:Covers divided 34 11 36 11:=
  checked 37 37335241622398383 rfl (by decide) (by unfold Allows; decide)
private theorem udivided93:Covers divided 34 10 36 11:=
  byIndex 10 udivided91 udivided92
private theorem udivided94:Covers divided 37 10 39 10:=
  checked 32 44345193640327837 rfl (by decide) (by unfold Allows; decide)
private theorem udivided95:Covers divided 37 11 39 11:=
  checked 45 32697430645535040 rfl (by decide) (by unfold Allows; decide)
private theorem udivided96:Covers divided 37 10 39 11:=
  byIndex 10 udivided94 udivided95
private theorem udivided97:Covers divided 34 10 39 11:=
  byTotal 36 udivided93 udivided96
private theorem udivided98:Covers divided 34 8 39 11:=
  byIndex 9 udivided90 udivided97
private theorem udivided99:Covers divided 40 8 42 8:=
  checked 14 62569980299650167 rfl (by decide) (by unfold Allows; decide)
private theorem udivided100:Covers divided 40 9 42 9:=
  checked 26 56060795386832274 rfl (by decide) (by unfold Allows; decide)
private theorem udivided101:Covers divided 40 8 42 9:=
  byIndex 8 udivided99 udivided100
private theorem udivided102:Covers divided 43 8 44 8:=
  checked 21 40053968154822266 rfl (by decide) (by unfold Allows; decide)
private theorem udivided103:Covers divided 43 9 44 9:=
  checked 35 42182637306589852 rfl (by decide) (by unfold Allows; decide)
private theorem udivided104:Covers divided 43 8 44 9:=
  byIndex 8 udivided102 udivided103
private theorem udivided105:Covers divided 40 8 44 9:=
  byTotal 42 udivided101 udivided104
private theorem udivided106:Covers divided 40 10 42 10:=
  checked 40 37386273688655954 rfl (by decide) (by unfold Allows; decide)
private theorem udivided107:Covers divided 40 11 42 11:=
  checked 52 30146652225783639 rfl (by decide) (by unfold Allows; decide)
private theorem udivided108:Covers divided 40 10 42 11:=
  byIndex 10 udivided106 udivided107
private theorem udivided109:Covers divided 43 10 44 10:=
  checked 47 32912419706532856 rfl (by decide) (by unfold Allows; decide)
private theorem udivided110:Covers divided 43 11 44 11:=
  checked 59 27615152506500287 rfl (by decide) (by unfold Allows; decide)
private theorem udivided111:Covers divided 43 10 44 11:=
  byIndex 10 udivided109 udivided110
private theorem udivided112:Covers divided 40 10 44 11:=
  byTotal 42 udivided108 udivided111
private theorem udivided113:Covers divided 40 8 44 11:=
  byIndex 9 udivided105 udivided112
private theorem udivided114:Covers divided 34 8 44 11:=
  byTotal 39 udivided98 udivided113
private theorem udivided115:Covers divided 23 8 44 11:=
  byTotal 33 udivided75 udivided114
private theorem udivided116:Covers divided 23 3 44 11:=
  byIndex 7 udivided34 udivided115
private theorem udivided117:Covers divided 1 3 44 11:=
  byTotal 22 udivided19 udivided116
private theorem udivided118:Covers divided 1 12 6 13:=
  checked 15 63843206867615140 rfl (by decide) (by unfold Allows; decide)
private theorem udivided119:Covers divided 1 14 3 15:=
  empty_tile (by decide)
private theorem udivided120:Covers divided 4 14 6 14:=
  checked 15 67957887274900440 rfl (by decide) (by unfold Allows; decide)
private theorem udivided121:Covers divided 4 15 6 15:=
  checked 15 110667334008438280 rfl (by decide) (by unfold Allows; decide)
private theorem udivided122:Covers divided 4 14 6 15:=
  byIndex 14 udivided120 udivided121
private theorem udivided123:Covers divided 1 14 6 15:=
  byTotal 3 udivided119 udivided122
private theorem udivided124:Covers divided 1 12 6 15:=
  byIndex 13 udivided118 udivided123
private theorem udivided125:Covers divided 7 12 11 13:=
  checked 15 71306418400902540 rfl (by decide) (by unfold Allows; decide)
private theorem udivided126:Covers divided 7 14 9 14:=
  checked 15 72435814194872880 rfl (by decide) (by unfold Allows; decide)
private theorem udivided127:Covers divided 7 15 9 15:=
  checked 18 94130790840352256 rfl (by decide) (by unfold Allows; decide)
private theorem udivided128:Covers divided 7 14 9 15:=
  byIndex 14 udivided126 udivided127
private theorem udivided129:Covers divided 10 14 11 14:=
  checked 15 75421098808187840 rfl (by decide) (by unfold Allows; decide)
private theorem udivided130:Covers divided 10 15 11 15:=
  checked 26 63823091258317398 rfl (by decide) (by unfold Allows; decide)
private theorem udivided131:Covers divided 10 14 11 15:=
  byIndex 14 udivided129 udivided130
private theorem udivided132:Covers divided 7 14 11 15:=
  byTotal 9 udivided128 udivided131
private theorem udivided133:Covers divided 7 12 11 15:=
  byIndex 13 udivided125 udivided132
private theorem udivided134:Covers divided 1 12 11 15:=
  byTotal 6 udivided124 udivided133
private theorem udivided135:Covers divided 12 12 17 13:=
  checked 15 85736118657371840 rfl (by decide) (by unfold Allows; decide)
private theorem udivided136:Covers divided 12 14 14 15:=
  checked 18 103458996896354976 rfl (by decide) (by unfold Allows; decide)
private theorem udivided137:Covers divided 15 14 17 15:=
  checked 26 71123426432580396 rfl (by decide) (by unfold Allows; decide)
private theorem udivided138:Covers divided 12 14 17 15:=
  byTotal 14 udivided136 udivided137
private theorem udivided139:Covers divided 12 12 17 15:=
  byIndex 13 udivided135 udivided138
private theorem udivided140:Covers divided 18 12 19 12:=
  checked 15 90159188691265480 rfl (by decide) (by unfold Allows; decide)
private theorem udivided141:Covers divided 20 12 20 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided142:Covers divided 18 12 20 12:=
  byTotal 19 udivided140 udivided141
private theorem udivided143:Covers divided 18 13 20 13:=
  checked 21 66603540077677853 rfl (by decide) (by unfold Allows; decide)
private theorem udivided144:Covers divided 18 12 20 13:=
  byIndex 12 udivided142 udivided143
private theorem udivided145:Covers divided 21 12 21 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided146:Covers divided 22 12 22 12:=
  checked 18 82872651885283904 rfl (by decide) (by unfold Allows; decide)
private theorem udivided147:Covers divided 21 12 22 12:=
  byTotal 21 udivided145 udivided146
private theorem udivided148:Covers divided 21 13 22 13:=
  checked 29 50469894348898495 rfl (by decide) (by unfold Allows; decide)
private theorem udivided149:Covers divided 21 12 22 13:=
  byIndex 12 udivided147 udivided148
private theorem udivided150:Covers divided 18 12 22 13:=
  byTotal 20 udivided144 udivided149
private theorem udivided151:Covers divided 18 14 22 15:=
  checked 35 61943572459982535 rfl (by decide) (by unfold Allows; decide)
private theorem udivided152:Covers divided 18 12 22 15:=
  byIndex 13 udivided150 udivided151
private theorem udivided153:Covers divided 12 12 22 15:=
  byTotal 17 udivided139 udivided152
private theorem udivided154:Covers divided 1 12 22 15:=
  byTotal 11 udivided134 udivided153
private theorem udivided155:Covers divided 1 16 3 17:=
  empty_tile (by decide)
private theorem udivided156:Covers divided 4 16 6 17:=
  checked 24 70464657693087177 rfl (by decide) (by unfold Allows; decide)
private theorem udivided157:Covers divided 1 16 6 17:=
  byTotal 3 udivided155 udivided156
private theorem udivided158:Covers divided 1 18 6 19:=
  checked 42 59482803137405378 rfl (by decide) (by unfold Allows; decide)
private theorem udivided159:Covers divided 1 16 6 19:=
  byIndex 17 udivided157 udivided158
private theorem udivided160:Covers divided 7 16 11 19:=
  checked 32 86941692347136446 rfl (by decide) (by unfold Allows; decide)
private theorem udivided161:Covers divided 1 16 11 19:=
  byTotal 6 udivided159 udivided160
private theorem udivided162:Covers divided 12 16 22 19:=
  checked 45 71971988767004925 rfl (by decide) (by unfold Allows; decide)
private theorem udivided163:Covers divided 1 16 22 19:=
  byTotal 11 udivided161 udivided162
private theorem udivided164:Covers divided 1 12 22 19:=
  byIndex 15 udivided154 udivided163
private theorem udivided165:Covers divided 23 12 28 13:=
  checked 21 91793213782824413 rfl (by decide) (by unfold Allows; decide)
private theorem udivided166:Covers divided 23 14 28 15:=
  checked 47 56496947264854210 rfl (by decide) (by unfold Allows; decide)
private theorem udivided167:Covers divided 23 12 28 15:=
  byIndex 13 udivided165 udivided166
private theorem udivided168:Covers divided 29 12 33 15:=
  checked 37 85458582757805061 rfl (by decide) (by unfold Allows; decide)
private theorem udivided169:Covers divided 23 12 33 15:=
  byTotal 28 udivided167 udivided168
private theorem udivided170:Covers divided 34 12 44 15:=
  checked 50 81467857634283043 rfl (by decide) (by unfold Allows; decide)
private theorem udivided171:Covers divided 23 12 44 15:=
  byTotal 33 udivided169 udivided170
private theorem udivided172:Covers divided 23 16 44 19:=
  checked 69 87574276245457323 rfl (by decide) (by unfold Allows; decide)
private theorem udivided173:Covers divided 23 12 44 19:=
  byIndex 15 udivided171 udivided172
private theorem udivided174:Covers divided 1 12 44 19:=
  byTotal 22 udivided164 udivided173
private theorem udivided175:Covers divided 1 3 44 19:=
  byIndex 11 udivided117 udivided174
private theorem udivided176:Covers divided 45 3 55 5:=
  checked 14 19301660072578669 rfl (by decide) (by unfold Allows; decide)
private theorem udivided177:Covers divided 45 6 47 6:=
  checked 14 57636241508362996 rfl (by decide) (by unfold Allows; decide)
private theorem udivided178:Covers divided 45 7 47 7:=
  checked 14 63819206755216690 rfl (by decide) (by unfold Allows; decide)
private theorem udivided179:Covers divided 45 6 47 7:=
  byIndex 6 udivided177 udivided178
private theorem udivided180:Covers divided 48 6 48 6:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided181:Covers divided 49 6 49 6:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided182:Covers divided 48 6 49 6:=
  byTotal 48 udivided180 udivided181
private theorem udivided183:Covers divided 50 6 50 6:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided184:Covers divided 48 6 50 6:=
  byTotal 49 udivided182 udivided183
private theorem udivided185:Covers divided 48 7 50 7:=
  checked 21 41482766721594240 rfl (by decide) (by unfold Allows; decide)
private theorem udivided186:Covers divided 48 6 50 7:=
  byIndex 6 udivided184 udivided185
private theorem udivided187:Covers divided 45 6 50 7:=
  byTotal 47 udivided179 udivided186
private theorem udivided188:Covers divided 51 6 52 6:=
  checked 15 58431080844701080 rfl (by decide) (by unfold Allows; decide)
private theorem udivided189:Covers divided 53 6 53 6:=
  checked 21 39700435158072053 rfl (by decide) (by unfold Allows; decide)
private theorem udivided190:Covers divided 51 6 53 6:=
  byTotal 52 udivided188 udivided189
private theorem udivided191:Covers divided 51 7 53 7:=
  checked 29 30437243371923424 rfl (by decide) (by unfold Allows; decide)
private theorem udivided192:Covers divided 51 6 53 7:=
  byIndex 6 udivided190 udivided191
private theorem udivided193:Covers divided 54 6 55 7:=
  checked 24 39102572005915120 rfl (by decide) (by unfold Allows; decide)
private theorem udivided194:Covers divided 51 6 55 7:=
  byTotal 53 udivided192 udivided193
private theorem udivided195:Covers divided 45 6 55 7:=
  byTotal 50 udivided187 udivided194
private theorem udivided196:Covers divided 45 3 55 7:=
  byIndex 5 udivided176 udivided195
private theorem udivided197:Covers divided 56 3 66 5:=
  checked 14 23186765432064349 rfl (by decide) (by unfold Allows; decide)
private theorem udivided198:Covers divided 56 6 66 7:=
  checked 29 37883664485475544 rfl (by decide) (by unfold Allows; decide)
private theorem udivided199:Covers divided 56 3 66 7:=
  byIndex 5 udivided197 udivided198
private theorem udivided200:Covers divided 45 3 66 7:=
  byTotal 55 udivided196 udivided199
private theorem udivided201:Covers divided 45 8 50 9:=
  checked 26 66573160589220615 rfl (by decide) (by unfold Allows; decide)
private theorem udivided202:Covers divided 45 10 47 10:=
  checked 52 31539346489759361 rfl (by decide) (by unfold Allows; decide)
private theorem udivided203:Covers divided 45 11 47 11:=
  checked 63 27505706871915712 rfl (by decide) (by unfold Allows; decide)
private theorem udivided204:Covers divided 45 10 47 11:=
  byIndex 10 udivided202 udivided203
private theorem udivided205:Covers divided 48 10 50 10:=
  checked 59 29334098016231638 rfl (by decide) (by unfold Allows; decide)
private theorem udivided206:Covers divided 48 11 50 11:=
  checked 69 26579337640391960 rfl (by decide) (by unfold Allows; decide)
private theorem udivided207:Covers divided 48 10 50 11:=
  byIndex 10 udivided205 udivided206
private theorem udivided208:Covers divided 45 10 50 11:=
  byTotal 47 udivided204 udivided207
private theorem udivided209:Covers divided 45 8 50 11:=
  byIndex 9 udivided201 udivided208
private theorem udivided210:Covers divided 51 8 55 11:=
  checked 42 49420326603010609 rfl (by decide) (by unfold Allows; decide)
private theorem udivided211:Covers divided 45 8 55 11:=
  byTotal 50 udivided209 udivided210
private theorem udivided212:Covers divided 56 8 66 11:=
  checked 54 45261508522957087 rfl (by decide) (by unfold Allows; decide)
private theorem udivided213:Covers divided 45 8 66 11:=
  byTotal 55 udivided211 udivided212
private theorem udivided214:Covers divided 45 3 66 11:=
  byIndex 7 udivided200 udivided213
private theorem udivided215:Covers divided 67 3 77 5:=
  checked 18 19852705247136688 rfl (by decide) (by unfold Allows; decide)
private theorem udivided216:Covers divided 67 6 77 7:=
  checked 56 21675406436236052 rfl (by decide) (by unfold Allows; decide)
private theorem udivided217:Covers divided 67 3 77 7:=
  byIndex 5 udivided215 udivided216
private theorem udivided218:Covers divided 78 3 87 7:=
  checked 47 29493749167989845 rfl (by decide) (by unfold Allows; decide)
private theorem udivided219:Covers divided 67 3 87 7:=
  byTotal 77 udivided217 udivided218
private theorem udivided220:Covers divided 67 8 87 11:=
  checked 76 41583479977086272 rfl (by decide) (by unfold Allows; decide)
private theorem udivided221:Covers divided 67 3 87 11:=
  byIndex 7 udivided219 udivided220
private theorem udivided222:Covers divided 45 3 87 11:=
  byTotal 66 udivided214 udivided221
private theorem udivided223:Covers divided 45 12 66 15:=
  checked 73 81082632841473785 rfl (by decide) (by unfold Allows; decide)
private theorem udivided224:Covers divided 45 16 66 19:=
  checked 104 84524563724615443 rfl (by decide) (by unfold Allows; decide)
private theorem udivided225:Covers divided 45 12 66 19:=
  byIndex 15 udivided223 udivided224
private theorem udivided226:Covers divided 67 12 87 19:=
  checked 107 107391710393269677 rfl (by decide) (by unfold Allows; decide)
private theorem udivided227:Covers divided 45 12 87 19:=
  byTotal 66 udivided225 udivided226
private theorem udivided228:Covers divided 45 3 87 19:=
  byIndex 11 udivided222 udivided227
private theorem udivided229:Covers divided 1 3 87 19:=
  byTotal 44 udivided175 udivided228
private theorem udivided230:Covers divided 1 20 22 28:=
  checked 65 140102291460427513 rfl (by decide) (by unfold Allows; decide)
private theorem udivided231:Covers divided 23 20 44 28:=
  checked 101 135228931352257800 rfl (by decide) (by unfold Allows; decide)
private theorem udivided232:Covers divided 1 20 44 28:=
  byTotal 22 udivided230 udivided231
private theorem udivided233:Covers divided 1 29 44 36:=
  checked 128 189335104897105505 rfl (by decide) (by unfold Allows; decide)
private theorem udivided234:Covers divided 1 20 44 36:=
  byIndex 28 udivided232 udivided233
private theorem udivided235:Covers divided 45 20 66 28:=
  checked 127 156313047501637089 rfl (by decide) (by unfold Allows; decide)
private theorem udivided236:Covers divided 67 20 87 24:=
  checked 146 135310230401140326 rfl (by decide) (by unfold Allows; decide)
private theorem udivided237:Covers divided 67 25 87 28:=
  checked 162 158707841210915497 rfl (by decide) (by unfold Allows; decide)
private theorem udivided238:Covers divided 67 20 87 28:=
  byIndex 24 udivided236 udivided237
private theorem udivided239:Covers divided 45 20 87 28:=
  byTotal 66 udivided235 udivided238
private theorem udivided240:Covers divided 45 29 66 36:=
  checked 160 218496631007855639 rfl (by decide) (by unfold Allows; decide)
private theorem udivided241:Covers divided 67 29 87 32:=
  checked 172 188956611484051964 rfl (by decide) (by unfold Allows; decide)
private theorem udivided242:Covers divided 67 33 87 36:=
  checked 180 251172600302807259 rfl (by decide) (by unfold Allows; decide)
private theorem udivided243:Covers divided 67 29 87 36:=
  byIndex 32 udivided241 udivided242
private theorem udivided244:Covers divided 45 29 87 36:=
  byTotal 66 udivided240 udivided243
private theorem udivided245:Covers divided 45 20 87 36:=
  byIndex 28 udivided239 udivided244
private theorem udivided246:Covers divided 1 20 87 36:=
  byTotal 44 udivided234 udivided245
private theorem udivided247:Covers divided 1 3 87 36:=
  byIndex 19 udivided229 udivided246
private theorem udivided248:Covers divided 88 3 109 7:=
  checked 69 24626780187694643 rfl (by decide) (by unfold Allows; decide)
private theorem udivided249:Covers divided 88 8 109 11:=
  checked 108 36166499358419936 rfl (by decide) (by unfold Allows; decide)
private theorem udivided250:Covers divided 88 3 109 11:=
  byIndex 7 udivided248 udivided249
private theorem udivided251:Covers divided 110 3 131 11:=
  checked 104 45142285415256323 rfl (by decide) (by unfold Allows; decide)
private theorem udivided252:Covers divided 88 3 131 11:=
  byTotal 109 udivided250 udivided251
private theorem udivided253:Covers divided 88 12 109 19:=
  checked 130 109652099093590731 rfl (by decide) (by unfold Allows; decide)
private theorem udivided254:Covers divided 110 12 131 19:=
  checked 148 115054450268082754 rfl (by decide) (by unfold Allows; decide)
private theorem udivided255:Covers divided 88 12 131 19:=
  byTotal 109 udivided253 udivided254
private theorem udivided256:Covers divided 88 3 131 19:=
  byIndex 11 udivided252 udivided255
private theorem udivided257:Covers divided 132 3 174 11:=
  checked 129 48004097816699765 rfl (by decide) (by unfold Allows; decide)
private theorem udivided258:Covers divided 132 12 153 19:=
  checked 162 122263987376465257 rfl (by decide) (by unfold Allows; decide)
private theorem udivided259:Covers divided 154 12 174 19:=
  checked 173 129833711397481544 rfl (by decide) (by unfold Allows; decide)
private theorem udivided260:Covers divided 132 12 174 19:=
  byTotal 153 udivided258 udivided259
private theorem udivided261:Covers divided 132 3 174 19:=
  byIndex 11 udivided257 udivided260
private theorem udivided262:Covers divided 88 3 174 19:=
  byTotal 131 udivided256 udivided261
private theorem udivided263:Covers divided 88 20 109 24:=
  checked 159 154339800668846495 rfl (by decide) (by unfold Allows; decide)
private theorem udivided264:Covers divided 88 25 109 28:=
  checked 172 185591298048623069 rfl (by decide) (by unfold Allows; decide)
private theorem udivided265:Covers divided 88 20 109 28:=
  byIndex 24 udivided263 udivided264
private theorem udivided266:Covers divided 110 20 131 24:=
  checked 171 171456278936410951 rfl (by decide) (by unfold Allows; decide)
private theorem udivided267:Covers divided 110 25 131 28:=
  checked 181 210647820156736143 rfl (by decide) (by unfold Allows; decide)
private theorem udivided268:Covers divided 110 20 131 28:=
  byIndex 24 udivided266 udivided267
private theorem udivided269:Covers divided 88 20 131 28:=
  byTotal 109 udivided265 udivided268
private theorem udivided270:Covers divided 88 29 109 32:=
  checked 180 223996342936093204 rfl (by decide) (by unfold Allows; decide)
private theorem udivided271:Covers divided 88 33 93 36:=
  checked 187 257383548249926470 rfl (by decide) (by unfold Allows; decide)
private theorem udivided272:Covers divided 94 33 98 36:=
  checked 189 267613396406690637 rfl (by decide) (by unfold Allows; decide)
private theorem udivided273:Covers divided 88 33 98 36:=
  byTotal 93 udivided271 udivided272
private theorem udivided274:Covers divided 99 33 104 34:=
  checked 191 239224553306429449 rfl (by decide) (by unfold Allows; decide)
private theorem udivided275:Covers divided 99 35 104 36:=
  checked 194 275796410241015938 rfl (by decide) (by unfold Allows; decide)
private theorem udivided276:Covers divided 99 33 104 36:=
  byIndex 34 udivided274 udivided275
private theorem udivided277:Covers divided 105 33 109 34:=
  checked 193 247613016517671409 rfl (by decide) (by unfold Allows; decide)
private theorem udivided278:Covers divided 105 35 109 36:=
  checked 195 286951214633812667 rfl (by decide) (by unfold Allows; decide)
private theorem udivided279:Covers divided 105 33 109 36:=
  byIndex 34 udivided277 udivided278
private theorem udivided280:Covers divided 99 33 109 36:=
  byTotal 104 udivided276 udivided279
private theorem udivided281:Covers divided 88 33 109 36:=
  byTotal 98 udivided273 udivided280
private theorem udivided282:Covers divided 88 29 109 36:=
  byIndex 32 udivided270 udivided281
private theorem udivided283:Covers divided 110 29 120 32:=
  checked 188 235157812860164079 rfl (by decide) (by unfold Allows; decide)
private theorem udivided284:Covers divided 121 29 126 32:=
  checked 191 242595360370930874 rfl (by decide) (by unfold Allows; decide)
private theorem udivided285:Covers divided 127 29 131 32:=
  checked 193 249268621360906380 rfl (by decide) (by unfold Allows; decide)
private theorem udivided286:Covers divided 121 29 131 32:=
  byTotal 126 udivided284 udivided285
private theorem udivided287:Covers divided 110 29 131 32:=
  byTotal 120 udivided283 udivided286
private theorem udivided288:Covers divided 110 33 115 34:=
  checked 194 259336029730136990 rfl (by decide) (by unfold Allows; decide)
private theorem udivided289:Covers divided 110 35 112 35:=
  checked 197 253915755392044160 rfl (by decide) (by unfold Allows; decide)
private theorem udivided290:Covers divided 110 36 112 36:=
  checked 198 289975100112240128 rfl (by decide) (by unfold Allows; decide)
private theorem udivided291:Covers divided 110 35 112 36:=
  byIndex 35 udivided289 udivided290
private theorem udivided292:Covers divided 113 35 115 35:=
  checked 197 260451188438299239 rfl (by decide) (by unfold Allows; decide)
private theorem udivided293:Covers divided 113 36 115 36:=
  checked 199 295896203235110294 rfl (by decide) (by unfold Allows; decide)
private theorem udivided294:Covers divided 113 35 115 36:=
  byIndex 35 udivided292 udivided293
private theorem udivided295:Covers divided 110 35 115 36:=
  byTotal 112 udivided291 udivided294
private theorem udivided296:Covers divided 110 33 115 36:=
  byIndex 34 udivided288 udivided295
private theorem udivided297:Covers divided 116 33 120 34:=
  checked 196 267385693239404126 rfl (by decide) (by unfold Allows; decide)
private theorem udivided298:Covers divided 116 35 118 35:=
  checked 198 265617459323095065 rfl (by decide) (by unfold Allows; decide)
private theorem udivided299:Covers divided 116 36 116 36:=
  checked 199 298363059208230690 rfl (by decide) (by unfold Allows; decide)
private theorem udivided300:Covers divided 117 36 117 36:=
  checked 200 299302859774339152 rfl (by decide) (by unfold Allows; decide)
private theorem udivided301:Covers divided 116 36 117 36:=
  byTotal 116 udivided299 udivided300
private theorem udivided302:Covers divided 118 36 118 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided303:Covers divided 116 36 118 36:=
  byTotal 117 udivided301 udivided302
private theorem udivided304:Covers divided 116 35 118 36:=
  byIndex 35 udivided298 udivided303
private theorem udivided305:Covers divided 119 35 120 35:=
  checked 199 268574764840063918 rfl (by decide) (by unfold Allows; decide)
private theorem udivided306:Covers divided 119 36 119 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided307:Covers divided 120 36 120 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided308:Covers divided 119 36 120 36:=
  byTotal 119 udivided306 udivided307
private theorem udivided309:Covers divided 119 35 120 36:=
  byIndex 35 udivided305 udivided308
private theorem udivided310:Covers divided 116 35 120 36:=
  byTotal 118 udivided304 udivided309
private theorem udivided311:Covers divided 116 33 120 36:=
  byIndex 34 udivided297 udivided310
private theorem udivided312:Covers divided 110 33 120 36:=
  byTotal 115 udivided296 udivided311
private theorem udivided313:Covers divided 121 33 126 34:=
  checked 197 278825501728369040 rfl (by decide) (by unfold Allows; decide)
private theorem udivided314:Covers divided 121 35 123 35:=
  checked 199 275043509794010272 rfl (by decide) (by unfold Allows; decide)
private theorem udivided315:Covers divided 121 36 121 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided316:Covers divided 122 36 122 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided317:Covers divided 121 36 122 36:=
  byTotal 121 udivided315 udivided316
private theorem udivided318:Covers divided 123 36 123 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided319:Covers divided 121 36 123 36:=
  byTotal 122 udivided317 udivided318
private theorem udivided320:Covers divided 121 35 123 36:=
  byIndex 35 udivided314 udivided319
private theorem udivided321:Covers divided 124 35 126 35:=
  checked 200 280083258530961922 rfl (by decide) (by unfold Allows; decide)
private theorem udivided322:Covers divided 124 36 124 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided323:Covers divided 125 36 125 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided324:Covers divided 124 36 125 36:=
  byTotal 124 udivided322 udivided323
private theorem udivided325:Covers divided 126 36 126 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided326:Covers divided 124 36 126 36:=
  byTotal 125 udivided324 udivided325
private theorem udivided327:Covers divided 124 35 126 36:=
  byIndex 35 udivided321 udivided326
private theorem udivided328:Covers divided 121 35 126 36:=
  byTotal 123 udivided320 udivided327
private theorem udivided329:Covers divided 121 33 126 36:=
  byIndex 34 udivided313 udivided328
private theorem udivided330:Covers divided 127 33 129 33:=
  checked 198 278085780867347697 rfl (by decide) (by unfold Allows; decide)
private theorem udivided331:Covers divided 127 34 129 34:=
  checked 200 280890871093161891 rfl (by decide) (by unfold Allows; decide)
private theorem udivided332:Covers divided 127 33 129 34:=
  byIndex 33 udivided330 udivided331
private theorem udivided333:Covers divided 130 33 131 33:=
  checked 199 280812671540218753 rfl (by decide) (by unfold Allows; decide)
private theorem udivided334:Covers divided 130 34 131 34:=
  checked 200 285098499756611294 rfl (by decide) (by unfold Allows; decide)
private theorem udivided335:Covers divided 130 33 131 34:=
  byIndex 33 udivided333 udivided334
private theorem udivided336:Covers divided 127 33 131 34:=
  byTotal 129 udivided332 udivided335
private theorem udivided337:Covers divided 127 35 129 35:=
  checked 201 285072100715015071 rfl (by decide) (by unfold Allows; decide)
private theorem udivided338:Covers divided 127 36 127 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided339:Covers divided 128 36 128 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided340:Covers divided 127 36 128 36:=
  byTotal 127 udivided338 udivided339
private theorem udivided341:Covers divided 129 36 129 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided342:Covers divided 127 36 129 36:=
  byTotal 128 udivided340 udivided341
private theorem udivided343:Covers divided 127 35 129 36:=
  byIndex 35 udivided337 udivided342
private theorem udivided344:Covers divided 130 35 131 35:=
  checked 201 289341036778898860 rfl (by decide) (by unfold Allows; decide)
private theorem udivided345:Covers divided 130 36 131 36:=
  extraCheck 272745710231482072 rfl (by decide) (by unfold Allows; decide)
private theorem udivided346:Covers divided 130 35 131 36:=
  byIndex 35 udivided344 udivided345
private theorem udivided347:Covers divided 127 35 131 36:=
  byTotal 129 udivided343 udivided346
private theorem udivided348:Covers divided 127 33 131 36:=
  byIndex 34 udivided336 udivided347
private theorem udivided349:Covers divided 121 33 131 36:=
  byTotal 126 udivided329 udivided348
private theorem udivided350:Covers divided 110 33 131 36:=
  byTotal 120 udivided312 udivided349
private theorem udivided351:Covers divided 110 29 131 36:=
  byIndex 32 udivided287 udivided350
private theorem udivided352:Covers divided 88 29 131 36:=
  byTotal 109 udivided282 udivided351
private theorem udivided353:Covers divided 88 20 131 36:=
  byIndex 28 udivided269 udivided352
private theorem udivided354:Covers divided 132 20 142 24:=
  checked 180 176093095140144254 rfl (by decide) (by unfold Allows; decide)
private theorem udivided355:Covers divided 143 20 153 24:=
  checked 184 185261330487812300 rfl (by decide) (by unfold Allows; decide)
private theorem udivided356:Covers divided 132 20 153 24:=
  byTotal 142 udivided354 udivided355
private theorem udivided357:Covers divided 132 25 142 28:=
  checked 189 218067222025483338 rfl (by decide) (by unfold Allows; decide)
private theorem udivided358:Covers divided 143 25 148 28:=
  checked 192 223451988512354071 rfl (by decide) (by unfold Allows; decide)
private theorem udivided359:Covers divided 149 25 153 28:=
  checked 194 228406778039689886 rfl (by decide) (by unfold Allows; decide)
private theorem udivided360:Covers divided 143 25 153 28:=
  byTotal 148 udivided358 udivided359
private theorem udivided361:Covers divided 132 25 153 28:=
  byTotal 142 udivided357 udivided360
private theorem udivided362:Covers divided 132 20 153 28:=
  byIndex 24 udivided356 udivided361
private theorem udivided363:Covers divided 154 20 164 22:=
  checked 188 152837930530113206 rfl (by decide) (by unfold Allows; decide)
private theorem udivided364:Covers divided 154 23 164 24:=
  checked 192 189926580935357246 rfl (by decide) (by unfold Allows; decide)
private theorem udivided365:Covers divided 154 20 164 24:=
  byIndex 22 udivided363 udivided364
private theorem udivided366:Covers divided 165 20 174 22:=
  checked 191 159426535743707562 rfl (by decide) (by unfold Allows; decide)
private theorem udivided367:Covers divided 165 23 174 24:=
  checked 195 198151321756388565 rfl (by decide) (by unfold Allows; decide)
private theorem udivided368:Covers divided 165 20 174 24:=
  byIndex 22 udivided366 udivided367
private theorem udivided369:Covers divided 154 20 174 24:=
  byTotal 164 udivided365 udivided368
private theorem udivided370:Covers divided 154 25 159 26:=
  checked 195 191468432939746727 rfl (by decide) (by unfold Allows; decide)
private theorem udivided371:Covers divided 154 27 159 28:=
  checked 198 232295472500901470 rfl (by decide) (by unfold Allows; decide)
private theorem udivided372:Covers divided 154 25 159 28:=
  byIndex 26 udivided370 udivided371
private theorem udivided373:Covers divided 160 25 164 26:=
  checked 197 195338929688379763 rfl (by decide) (by unfold Allows; decide)
private theorem udivided374:Covers divided 160 27 164 28:=
  checked 199 238218805685824671 rfl (by decide) (by unfold Allows; decide)
private theorem udivided375:Covers divided 160 25 164 28:=
  byIndex 26 udivided373 udivided374
private theorem udivided376:Covers divided 154 25 164 28:=
  byTotal 159 udivided372 udivided375
private theorem udivided377:Covers divided 165 25 174 26:=
  checked 198 205966045280893737 rfl (by decide) (by unfold Allows; decide)
private theorem udivided378:Covers divided 165 27 169 28:=
  checked 200 244082003508464387 rfl (by decide) (by unfold Allows; decide)
private theorem udivided379:Covers divided 170 27 172 28:=
  checked 201 247071292713207038 rfl (by decide) (by unfold Allows; decide)
private theorem udivided380:Covers divided 173 27 174 28:=
  checked 202 248630268682981573 rfl (by decide) (by unfold Allows; decide)
private theorem udivided381:Covers divided 170 27 174 28:=
  byTotal 172 udivided379 udivided380
private theorem udivided382:Covers divided 165 27 174 28:=
  byTotal 169 udivided378 udivided381
private theorem udivided383:Covers divided 165 25 174 28:=
  byIndex 26 udivided377 udivided382
private theorem udivided384:Covers divided 154 25 174 28:=
  byTotal 164 udivided376 udivided383
private theorem udivided385:Covers divided 154 20 174 28:=
  byIndex 24 udivided369 udivided384
private theorem udivided386:Covers divided 132 20 174 28:=
  byTotal 153 udivided362 udivided385
private theorem udivided387:Covers divided 132 29 137 30:=
  checked 195 246571056455974685 rfl (by decide) (by unfold Allows; decide)
private theorem udivided388:Covers divided 132 31 137 32:=
  checked 197 254973043449365267 rfl (by decide) (by unfold Allows; decide)
private theorem udivided389:Covers divided 132 29 137 32:=
  byIndex 30 udivided387 udivided388
private theorem udivided390:Covers divided 138 29 142 30:=
  checked 196 253992135165399317 rfl (by decide) (by unfold Allows; decide)
private theorem udivided391:Covers divided 138 31 142 32:=
  checked 199 261315718051092193 rfl (by decide) (by unfold Allows; decide)
private theorem udivided392:Covers divided 138 29 142 32:=
  byIndex 30 udivided390 udivided391
private theorem udivided393:Covers divided 132 29 142 32:=
  byTotal 137 udivided389 udivided392
private theorem udivided394:Covers divided 143 29 145 29:=
  checked 197 218556429464925796 rfl (by decide) (by unfold Allows; decide)
private theorem udivided395:Covers divided 143 30 145 30:=
  checked 199 255243804261974620 rfl (by decide) (by unfold Allows; decide)
private theorem udivided396:Covers divided 143 29 145 30:=
  byIndex 29 udivided394 udivided395
private theorem udivided397:Covers divided 146 29 148 29:=
  checked 198 221825392195878434 rfl (by decide) (by unfold Allows; decide)
private theorem udivided398:Covers divided 146 30 148 30:=
  checked 199 260383108080469300 rfl (by decide) (by unfold Allows; decide)
private theorem udivided399:Covers divided 146 29 148 30:=
  byIndex 29 udivided397 udivided398
private theorem udivided400:Covers divided 143 29 148 30:=
  byTotal 145 udivided396 udivided399
private theorem udivided401:Covers divided 143 31 148 32:=
  checked 200 270668086845780302 rfl (by decide) (by unfold Allows; decide)
private theorem udivided402:Covers divided 143 29 148 32:=
  byIndex 30 udivided400 udivided401
private theorem udivided403:Covers divided 149 29 151 29:=
  checked 199 225060998164270331 rfl (by decide) (by unfold Allows; decide)
private theorem udivided404:Covers divided 149 30 151 30:=
  checked 200 264174582396938782 rfl (by decide) (by unfold Allows; decide)
private theorem udivided405:Covers divided 149 29 151 30:=
  byIndex 29 udivided403 udivided404
private theorem udivided406:Covers divided 152 29 153 29:=
  checked 200 226815355743811057 rfl (by decide) (by unfold Allows; decide)
private theorem udivided407:Covers divided 152 30 152 30:=
  checked 201 264536164553898615 rfl (by decide) (by unfold Allows; decide)
private theorem udivided408:Covers divided 153 30 153 30:=
  checked 201 266231961773469250 rfl (by decide) (by unfold Allows; decide)
private theorem udivided409:Covers divided 152 30 153 30:=
  byTotal 152 udivided407 udivided408
private theorem udivided410:Covers divided 152 29 153 30:=
  byIndex 29 udivided406 udivided409
private theorem udivided411:Covers divided 149 29 153 30:=
  byTotal 151 udivided405 udivided410
private theorem udivided412:Covers divided 149 31 151 31:=
  checked 201 268726949560904001 rfl (by decide) (by unfold Allows; decide)
private theorem udivided413:Covers divided 149 32 151 32:=
  checked 202 273233564291060524 rfl (by decide) (by unfold Allows; decide)
private theorem udivided414:Covers divided 149 31 151 32:=
  byIndex 31 udivided412 udivided413
private theorem udivided415:Covers divided 152 31 153 31:=
  checked 202 270825758413574972 rfl (by decide) (by unfold Allows; decide)
private theorem udivided416:Covers divided 152 32 153 32:=
  extraCheck 228525823308945757 rfl (by decide) (by unfold Allows; decide)
private theorem udivided417:Covers divided 152 31 153 32:=
  byIndex 31 udivided415 udivided416
private theorem udivided418:Covers divided 149 31 153 32:=
  byTotal 151 udivided414 udivided417
private theorem udivided419:Covers divided 149 29 153 32:=
  byIndex 30 udivided411 udivided418
private theorem udivided420:Covers divided 143 29 153 32:=
  byTotal 148 udivided402 udivided419
private theorem udivided421:Covers divided 132 29 153 32:=
  byTotal 142 udivided393 udivided420
private theorem udivided422:Covers divided 132 33 132 33:=
  checked 200 281449552275420878 rfl (by decide) (by unfold Allows; decide)
private theorem udivided423:Covers divided 133 33 133 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided424:Covers divided 132 33 133 33:=
  byTotal 132 udivided422 udivided423
private theorem udivided425:Covers divided 134 33 134 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided426:Covers divided 132 33 134 33:=
  byTotal 133 udivided424 udivided425
private theorem udivided427:Covers divided 132 34 133 34:=
  checked 201 287844986357333118 rfl (by decide) (by unfold Allows; decide)
private theorem udivided428:Covers divided 134 34 134 34:=
  checked 201 289938175364150120 rfl (by decide) (by unfold Allows; decide)
private theorem udivided429:Covers divided 132 34 134 34:=
  byTotal 133 udivided427 udivided428
private theorem udivided430:Covers divided 132 33 134 34:=
  byIndex 33 udivided426 udivided429
private theorem udivided431:Covers divided 135 33 135 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided432:Covers divided 136 33 136 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided433:Covers divided 135 33 136 33:=
  byTotal 135 udivided431 udivided432
private theorem udivided434:Covers divided 137 33 137 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided435:Covers divided 135 33 137 33:=
  byTotal 136 udivided433 udivided434
private theorem udivided436:Covers divided 135 34 135 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided437:Covers divided 136 34 136 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided438:Covers divided 135 34 136 34:=
  byTotal 135 udivided436 udivided437
private theorem udivided439:Covers divided 137 34 137 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided440:Covers divided 135 34 137 34:=
  byTotal 136 udivided438 udivided439
private theorem udivided441:Covers divided 135 33 137 34:=
  byIndex 33 udivided435 udivided440
private theorem udivided442:Covers divided 132 33 137 34:=
  byTotal 134 udivided430 udivided441
private theorem udivided443:Covers divided 132 35 134 35:=
  checked 202 294258287905504822 rfl (by decide) (by unfold Allows; decide)
private theorem udivided444:Covers divided 132 36 134 36:=
  extraCheck 278764429369219801 rfl (by decide) (by unfold Allows; decide)
private theorem udivided445:Covers divided 132 35 134 36:=
  byIndex 35 udivided443 udivided444
private theorem udivided446:Covers divided 135 35 137 36:=
  extraCheck 284783148506957530 rfl (by decide) (by unfold Allows; decide)
private theorem udivided447:Covers divided 132 35 137 36:=
  byTotal 134 udivided445 udivided446
private theorem udivided448:Covers divided 132 33 137 36:=
  byIndex 34 udivided442 udivided447
private theorem udivided449:Covers divided 138 33 138 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided450:Covers divided 139 33 139 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided451:Covers divided 138 33 139 33:=
  byTotal 138 udivided449 udivided450
private theorem udivided452:Covers divided 140 33 140 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided453:Covers divided 138 33 140 33:=
  byTotal 139 udivided451 udivided452
private theorem udivided454:Covers divided 138 34 138 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided455:Covers divided 139 34 139 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided456:Covers divided 138 34 139 34:=
  byTotal 138 udivided454 udivided455
private theorem udivided457:Covers divided 140 34 140 34:=
  extraCheck 248524760424067722 rfl (by decide) (by unfold Allows; decide)
private theorem udivided458:Covers divided 138 34 140 34:=
  byTotal 139 udivided456 udivided457
private theorem udivided459:Covers divided 138 33 140 34:=
  byIndex 33 udivided453 udivided458
private theorem udivided460:Covers divided 141 33 141 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided461:Covers divided 142 33 142 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided462:Covers divided 141 33 142 33:=
  byTotal 141 udivided460 udivided461
private theorem udivided463:Covers divided 141 34 142 34:=
  extraCheck 251964191323235907 rfl (by decide) (by unfold Allows; decide)
private theorem udivided464:Covers divided 141 33 142 34:=
  byIndex 33 udivided462 udivided463
private theorem udivided465:Covers divided 138 33 142 34:=
  byTotal 140 udivided459 udivided464
private theorem udivided466:Covers divided 138 35 142 36:=
  extraCheck 294814347069853746 rfl (by decide) (by unfold Allows; decide)
private theorem udivided467:Covers divided 138 33 142 36:=
  byIndex 34 udivided465 udivided466
private theorem udivided468:Covers divided 132 33 142 36:=
  byTotal 137 udivided448 udivided467
private theorem udivided469:Covers divided 143 33 143 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided470:Covers divided 144 33 144 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided471:Covers divided 143 33 144 33:=
  byTotal 143 udivided469 udivided470
private theorem udivided472:Covers divided 145 33 145 33:=
  extraCheck 251979992079391695 rfl (by decide) (by unfold Allows; decide)
private theorem udivided473:Covers divided 143 33 145 33:=
  byTotal 144 udivided471 udivided472
private theorem udivided474:Covers divided 143 34 145 34:=
  extraCheck 257123337671988184 rfl (by decide) (by unfold Allows; decide)
private theorem udivided475:Covers divided 143 33 145 34:=
  byIndex 33 udivided473 udivided474
private theorem udivided476:Covers divided 146 33 148 34:=
  extraCheck 262282484020740461 rfl (by decide) (by unfold Allows; decide)
private theorem udivided477:Covers divided 143 33 148 34:=
  byTotal 145 udivided475 udivided476
private theorem udivided478:Covers divided 143 35 145 35:=
  extraCheck 262266683264584672 rfl (by decide) (by unfold Allows; decide)
private theorem udivided479:Covers divided 143 36 145 36:=
  extraCheck 300833066207591476 rfl (by decide) (by unfold Allows; decide)
private theorem udivided480:Covers divided 143 35 145 36:=
  byIndex 35 udivided478 udivided479
private theorem udivided481:Covers divided 146 35 148 35:=
  extraCheck 267527571276922786 rfl (by decide) (by unfold Allows; decide)
private theorem udivided482:Covers divided 146 36 148 36:=
  extraCheck 306851785345329205 rfl (by decide) (by unfold Allows; decide)
private theorem udivided483:Covers divided 146 35 148 36:=
  byIndex 35 udivided481 udivided482
private theorem udivided484:Covers divided 143 35 148 36:=
  byTotal 145 udivided480 udivided483
private theorem udivided485:Covers divided 143 33 148 36:=
  byIndex 34 udivided477 udivided484
private theorem udivided486:Covers divided 149 33 153 34:=
  extraCheck 270881061268660922 rfl (by decide) (by unfold Allows; decide)
private theorem udivided487:Covers divided 149 35 151 35:=
  extraCheck 272788459289260899 rfl (by decide) (by unfold Allows; decide)
private theorem udivided488:Covers divided 149 36 149 36:=
  extraCheck 308858025057908448 rfl (by decide) (by unfold Allows; decide)
private theorem udivided489:Covers divided 150 36 150 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided490:Covers divided 149 36 150 36:=
  byTotal 149 udivided488 udivided489
private theorem udivided491:Covers divided 151 36 151 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided492:Covers divided 149 36 151 36:=
  byTotal 150 udivided490 udivided491
private theorem udivided493:Covers divided 149 35 151 36:=
  byIndex 35 udivided487 udivided492
private theorem udivided494:Covers divided 152 35 153 35:=
  extraCheck 276295717964152975 rfl (by decide) (by unfold Allows; decide)
private theorem udivided495:Covers divided 152 36 152 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided496:Covers divided 153 36 153 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided497:Covers divided 152 36 153 36:=
  byTotal 152 udivided495 udivided496
private theorem udivided498:Covers divided 152 35 153 36:=
  byIndex 35 udivided494 udivided497
private theorem udivided499:Covers divided 149 35 153 36:=
  byTotal 151 udivided493 udivided498
private theorem udivided500:Covers divided 149 33 153 36:=
  byIndex 34 udivided486 udivided499
private theorem udivided501:Covers divided 143 33 153 36:=
  byTotal 148 udivided485 udivided500
private theorem udivided502:Covers divided 132 33 153 36:=
  byTotal 142 udivided468 udivided501
private theorem udivided503:Covers divided 132 29 153 36:=
  byIndex 32 udivided421 udivided502
private theorem udivided504:Covers divided 154 29 156 29:=
  checked 200 231160554535692733 rfl (by decide) (by unfold Allows; decide)
private theorem udivided505:Covers divided 154 30 154 30:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided506:Covers divided 155 30 155 30:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided507:Covers divided 154 30 155 30:=
  byTotal 154 udivided505 udivided506
private theorem udivided508:Covers divided 156 30 156 30:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided509:Covers divided 154 30 156 30:=
  byTotal 155 udivided507 udivided508
private theorem udivided510:Covers divided 154 29 156 30:=
  byIndex 29 udivided504 udivided509
private theorem udivided511:Covers divided 157 29 159 29:=
  checked 201 234316330330970498 rfl (by decide) (by unfold Allows; decide)
private theorem udivided512:Covers divided 157 30 157 30:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided513:Covers divided 158 30 158 30:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided514:Covers divided 157 30 158 30:=
  byTotal 157 udivided512 udivided513
private theorem udivided515:Covers divided 159 30 159 30:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided516:Covers divided 157 30 159 30:=
  byTotal 158 udivided514 udivided515
private theorem udivided517:Covers divided 157 29 159 30:=
  byIndex 29 udivided511 udivided516
private theorem udivided518:Covers divided 154 29 159 30:=
  byTotal 156 udivided510 udivided517
private theorem udivided519:Covers divided 154 31 154 31:=
  checked 202 272550356180515745 rfl (by decide) (by unfold Allows; decide)
private theorem udivided520:Covers divided 155 31 155 31:=
  extraCheck 226475999317609323 rfl (by decide) (by unfold Allows; decide)
private theorem udivided521:Covers divided 154 31 155 31:=
  byTotal 154 udivided519 udivided520
private theorem udivided522:Covers divided 156 31 156 31:=
  extraCheck 227900044776618508 rfl (by decide) (by unfold Allows; decide)
private theorem udivided523:Covers divided 154 31 156 31:=
  byTotal 155 udivided521 udivided522
private theorem udivided524:Covers divided 154 32 156 32:=
  extraCheck 232890413289453329 rfl (by decide) (by unfold Allows; decide)
private theorem udivided525:Covers divided 154 31 156 32:=
  byIndex 31 udivided523 udivided524
private theorem udivided526:Covers divided 157 31 159 32:=
  extraCheck 237255003269960900 rfl (by decide) (by unfold Allows; decide)
private theorem udivided527:Covers divided 154 31 159 32:=
  byTotal 156 udivided525 udivided526
private theorem udivided528:Covers divided 154 29 159 32:=
  byIndex 30 udivided518 udivided527
private theorem udivided529:Covers divided 160 29 162 29:=
  checked 201 238639583674408327 rfl (by decide) (by unfold Allows; decide)
private theorem udivided530:Covers divided 160 30 162 30:=
  extraCheck 231269041810878769 rfl (by decide) (by unfold Allows; decide)
private theorem udivided531:Covers divided 160 29 162 30:=
  byIndex 29 udivided529 udivided530
private theorem udivided532:Covers divided 163 29 164 29:=
  checked 202 240308075421440413 rfl (by decide) (by unfold Allows; decide)
private theorem udivided533:Covers divided 163 30 164 30:=
  extraCheck 234055496993243796 rfl (by decide) (by unfold Allows; decide)
private theorem udivided534:Covers divided 163 29 164 30:=
  byIndex 29 udivided532 udivided533
private theorem udivided535:Covers divided 160 29 164 30:=
  byTotal 162 udivided531 udivided534
private theorem udivided536:Covers divided 160 31 164 32:=
  extraCheck 244529319904140187 rfl (by decide) (by unfold Allows; decide)
private theorem udivided537:Covers divided 160 29 164 32:=
  byIndex 30 udivided535 udivided536
private theorem udivided538:Covers divided 154 29 164 32:=
  byTotal 159 udivided528 udivided537
private theorem udivided539:Covers divided 165 29 174 32:=
  extraCheck 259077953172498759 rfl (by decide) (by unfold Allows; decide)
private theorem udivided540:Covers divided 154 29 174 32:=
  byTotal 164 udivided538 udivided539
private theorem udivided541:Covers divided 154 33 159 34:=
  extraCheck 281199353966165476 rfl (by decide) (by unfold Allows; decide)
private theorem udivided542:Covers divided 154 35 156 35:=
  extraCheck 281556605976491088 rfl (by decide) (by unfold Allows; decide)
private theorem udivided543:Covers divided 154 36 154 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided544:Covers divided 155 36 155 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided545:Covers divided 154 36 155 36:=
  byTotal 154 udivided543 udivided544
private theorem udivided546:Covers divided 156 36 156 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided547:Covers divided 154 36 156 36:=
  byTotal 155 udivided545 udivided546
private theorem udivided548:Covers divided 154 35 156 36:=
  byIndex 35 udivided542 udivided547
private theorem udivided549:Covers divided 157 35 159 35:=
  extraCheck 286817493988829202 rfl (by decide) (by unfold Allows; decide)
private theorem udivided550:Covers divided 157 36 157 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided551:Covers divided 158 36 158 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided552:Covers divided 157 36 158 36:=
  byTotal 157 udivided550 udivided551
private theorem udivided553:Covers divided 159 36 159 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided554:Covers divided 157 36 159 36:=
  byTotal 158 udivided552 udivided553
private theorem udivided555:Covers divided 157 35 159 36:=
  byIndex 35 udivided549 udivided554
private theorem udivided556:Covers divided 154 35 159 36:=
  byTotal 156 udivided548 udivided555
private theorem udivided557:Covers divided 154 33 159 36:=
  byIndex 34 udivided541 udivided556
private theorem udivided558:Covers divided 160 33 164 34:=
  extraCheck 289797931214085937 rfl (by decide) (by unfold Allows; decide)
private theorem udivided559:Covers divided 160 35 162 35:=
  extraCheck 292078382001167315 rfl (by decide) (by unfold Allows; decide)
private theorem udivided560:Covers divided 160 36 160 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided561:Covers divided 161 36 161 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided562:Covers divided 160 36 161 36:=
  byTotal 160 udivided560 udivided561
private theorem udivided563:Covers divided 162 36 162 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided564:Covers divided 160 36 162 36:=
  byTotal 161 udivided562 udivided563
private theorem udivided565:Covers divided 160 35 162 36:=
  byIndex 35 udivided559 udivided564
private theorem udivided566:Covers divided 163 35 164 35:=
  extraCheck 295585640676059391 rfl (by decide) (by unfold Allows; decide)
private theorem udivided567:Covers divided 163 36 163 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided568:Covers divided 164 36 164 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided569:Covers divided 163 36 164 36:=
  byTotal 163 udivided567 udivided568
private theorem udivided570:Covers divided 163 35 164 36:=
  byIndex 35 udivided566 udivided569
private theorem udivided571:Covers divided 160 35 164 36:=
  byTotal 162 udivided565 udivided570
private theorem udivided572:Covers divided 160 33 164 36:=
  byIndex 34 udivided558 udivided571
private theorem udivided573:Covers divided 154 33 164 36:=
  byTotal 159 udivided557 udivided572
private theorem udivided574:Covers divided 165 33 167 33:=
  extraCheck 289067626437278923 rfl (by decide) (by unfold Allows; decide)
private theorem udivided575:Covers divided 165 34 167 34:=
  extraCheck 294957077562838214 rfl (by decide) (by unfold Allows; decide)
private theorem udivided576:Covers divided 165 33 167 34:=
  byIndex 33 udivided574 udivided575
private theorem udivided577:Covers divided 168 33 169 33:=
  extraCheck 292439229560723217 rfl (by decide) (by unfold Allows; decide)
private theorem udivided578:Covers divided 168 34 169 34:=
  extraCheck 298396508462006399 rfl (by decide) (by unfold Allows; decide)
private theorem udivided579:Covers divided 168 33 169 34:=
  byIndex 33 udivided577 udivided578
private theorem udivided580:Covers divided 165 33 169 34:=
  byTotal 167 udivided576 udivided579
private theorem udivided581:Covers divided 170 33 170 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided582:Covers divided 171 33 171 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided583:Covers divided 170 33 171 33:=
  byTotal 170 udivided581 udivided582
private theorem udivided584:Covers divided 172 33 172 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided585:Covers divided 170 33 172 33:=
  byTotal 171 udivided583 udivided584
private theorem udivided586:Covers divided 170 34 170 34:=
  extraCheck 300116223911590491 rfl (by decide) (by unfold Allows; decide)
private theorem udivided587:Covers divided 171 34 171 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided588:Covers divided 170 34 171 34:=
  byTotal 170 udivided586 udivided587
private theorem udivided589:Covers divided 172 34 172 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided590:Covers divided 170 34 172 34:=
  byTotal 171 udivided588 udivided589
private theorem udivided591:Covers divided 170 33 172 34:=
  byIndex 33 udivided585 udivided590
private theorem udivided592:Covers divided 173 33 173 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided593:Covers divided 174 33 174 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided594:Covers divided 173 33 174 33:=
  byTotal 173 udivided592 udivided593
private theorem udivided595:Covers divided 173 34 173 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided596:Covers divided 174 34 174 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided597:Covers divided 173 34 174 34:=
  byTotal 173 udivided595 udivided596
private theorem udivided598:Covers divided 173 33 174 34:=
  byIndex 33 udivided594 udivided597
private theorem udivided599:Covers divided 170 33 174 34:=
  byTotal 172 udivided591 udivided598
private theorem udivided600:Covers divided 165 33 174 34:=
  byTotal 169 udivided580 udivided599
private theorem udivided601:Covers divided 165 35 167 35:=
  extraCheck 300846528688397505 rfl (by decide) (by unfold Allows; decide)
private theorem udivided602:Covers divided 165 36 165 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided603:Covers divided 166 36 166 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided604:Covers divided 165 36 166 36:=
  byTotal 165 udivided602 udivided603
private theorem udivided605:Covers divided 167 36 167 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided606:Covers divided 165 36 167 36:=
  byTotal 166 udivided604 udivided605
private theorem udivided607:Covers divided 165 35 167 36:=
  byIndex 35 udivided601 udivided606
private theorem udivided608:Covers divided 168 35 169 35:=
  extraCheck 304353787363289580 rfl (by decide) (by unfold Allows; decide)
private theorem udivided609:Covers divided 168 36 168 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided610:Covers divided 169 36 169 36:=
  empty_tile (by decide)
private theorem udivided611:Covers divided 168 36 169 36:=
  byTotal 168 udivided609 udivided610
private theorem udivided612:Covers divided 168 35 169 36:=
  byIndex 35 udivided608 udivided611
private theorem udivided613:Covers divided 165 35 169 36:=
  byTotal 167 udivided607 udivided612
private theorem udivided614:Covers divided 170 35 171 35:=
  extraCheck 307861046038181656 rfl (by decide) (by unfold Allows; decide)
private theorem udivided615:Covers divided 172 35 172 35:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided616:Covers divided 170 35 172 35:=
  byTotal 171 udivided614 udivided615
private theorem udivided617:Covers divided 170 36 172 36:=
  empty_tile (by decide)
private theorem udivided618:Covers divided 170 35 172 36:=
  byIndex 35 udivided616 udivided617
private theorem udivided619:Covers divided 173 35 173 35:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided620:Covers divided 174 35 174 35:=
  empty_tile (by decide)
private theorem udivided621:Covers divided 173 35 174 35:=
  byTotal 173 udivided619 udivided620
private theorem udivided622:Covers divided 173 36 174 36:=
  empty_tile (by decide)
private theorem udivided623:Covers divided 173 35 174 36:=
  byIndex 35 udivided621 udivided622
private theorem udivided624:Covers divided 170 35 174 36:=
  byTotal 172 udivided618 udivided623
private theorem udivided625:Covers divided 165 35 174 36:=
  byTotal 169 udivided613 udivided624
private theorem udivided626:Covers divided 165 33 174 36:=
  byIndex 34 udivided600 udivided625
private theorem udivided627:Covers divided 154 33 174 36:=
  byTotal 164 udivided573 udivided626
private theorem udivided628:Covers divided 154 29 174 36:=
  byIndex 32 udivided540 udivided627
private theorem udivided629:Covers divided 132 29 174 36:=
  byTotal 153 udivided503 udivided628
private theorem udivided630:Covers divided 132 20 174 36:=
  byIndex 28 udivided386 udivided629
private theorem udivided631:Covers divided 88 20 174 36:=
  byTotal 131 udivided353 udivided630
private theorem udivided632:Covers divided 88 3 174 36:=
  byIndex 19 udivided262 udivided631
private theorem udivided633:Covers divided 1 3 174 36:=
  byTotal 87 udivided247 udivided632
private theorem udivided634:Covers divided 1 37 44 45:=
  checked 158 259605638892298824 rfl (by decide) (by unfold Allows; decide)
private theorem udivided635:Covers divided 1 46 44 53:=
  checked 180 328501310936579414 rfl (by decide) (by unfold Allows; decide)
private theorem udivided636:Covers divided 1 37 44 53:=
  byIndex 45 udivided634 udivided635
private theorem udivided637:Covers divided 45 37 66 41:=
  checked 179 238424148778226230 rfl (by decide) (by unfold Allows; decide)
private theorem udivided638:Covers divided 45 42 66 45:=
  checked 188 295570428505960292 rfl (by decide) (by unfold Allows; decide)
private theorem udivided639:Covers divided 45 37 66 45:=
  byIndex 41 udivided637 udivided638
private theorem udivided640:Covers divided 67 37 77 41:=
  checked 187 263136862895963182 rfl (by decide) (by unfold Allows; decide)
private theorem udivided641:Covers divided 78 37 87 41:=
  checked 191 288749679100736735 rfl (by decide) (by unfold Allows; decide)
private theorem udivided642:Covers divided 67 37 87 41:=
  byTotal 77 udivided640 udivided641
private theorem udivided643:Covers divided 67 42 77 45:=
  checked 195 328076682383053572 rfl (by decide) (by unfold Allows; decide)
private theorem udivided644:Covers divided 78 42 87 43:=
  checked 197 320293369872334251 rfl (by decide) (by unfold Allows; decide)
private theorem udivided645:Covers divided 78 44 82 45:=
  checked 200 338924283300750947 rfl (by decide) (by unfold Allows; decide)
private theorem udivided646:Covers divided 83 44 85 44:=
  checked 201 312004234666194053 rfl (by decide) (by unfold Allows; decide)
private theorem udivided647:Covers divided 83 45 85 45:=
  checked 202 346907036612406669 rfl (by decide) (by unfold Allows; decide)
private theorem udivided648:Covers divided 83 44 85 45:=
  byIndex 44 udivided646 udivided647
private theorem udivided649:Covers divided 86 44 87 44:=
  checked 202 317259731986813254 rfl (by decide) (by unfold Allows; decide)
private theorem udivided650:Covers divided 86 45 87 45:=
  extraCheck 292719687149168412 rfl (by decide) (by unfold Allows; decide)
private theorem udivided651:Covers divided 86 44 87 45:=
  byIndex 44 udivided649 udivided650
private theorem udivided652:Covers divided 83 44 87 45:=
  byTotal 85 udivided648 udivided651
private theorem udivided653:Covers divided 78 44 87 45:=
  byTotal 82 udivided645 udivided652
private theorem udivided654:Covers divided 78 42 87 45:=
  byIndex 43 udivided644 udivided653
private theorem udivided655:Covers divided 67 42 87 45:=
  byTotal 77 udivided643 udivided654
private theorem udivided656:Covers divided 67 37 87 45:=
  byIndex 41 udivided642 udivided655
private theorem udivided657:Covers divided 45 37 87 45:=
  byTotal 66 udivided639 udivided656
private theorem udivided658:Covers divided 45 46 66 49:=
  checked 194 332629024947399670 rfl (by decide) (by unfold Allows; decide)
private theorem udivided659:Covers divided 45 50 66 53:=
  checked 199 372997721982753053 rfl (by decide) (by unfold Allows; decide)
private theorem udivided660:Covers divided 45 46 66 53:=
  byIndex 49 udivided658 udivided659
private theorem udivided661:Covers divided 67 46 72 49:=
  checked 200 349040205116722278 rfl (by decide) (by unfold Allows; decide)
private theorem udivided662:Covers divided 73 46 77 47:=
  checked 201 327890068735607452 rfl (by decide) (by unfold Allows; decide)
private theorem udivided663:Covers divided 73 48 77 49:=
  extraCheck 303395162975913203 rfl (by decide) (by unfold Allows; decide)
private theorem udivided664:Covers divided 73 46 77 49:=
  byIndex 47 udivided662 udivided663
private theorem udivided665:Covers divided 67 46 77 49:=
  byTotal 72 udivided661 udivided664
private theorem udivided666:Covers divided 78 46 82 47:=
  checked 202 345784786458488711 rfl (by decide) (by unfold Allows; decide)
private theorem udivided667:Covers divided 83 46 87 47:=
  extraCheck 301660213281444944 rfl (by decide) (by unfold Allows; decide)
private theorem udivided668:Covers divided 78 46 87 47:=
  byTotal 82 udivided666 udivided667
private theorem udivided669:Covers divided 78 48 87 49:=
  extraCheck 339555444048118956 rfl (by decide) (by unfold Allows; decide)
private theorem udivided670:Covers divided 78 46 87 49:=
  byIndex 47 udivided668 udivided669
private theorem udivided671:Covers divided 67 46 87 49:=
  byTotal 77 udivided665 udivided670
private theorem udivided672:Covers divided 67 50 77 53:=
  extraCheck 348795949499618560 rfl (by decide) (by unfold Allows; decide)
private theorem udivided673:Covers divided 78 50 87 53:=
  extraCheck 390109681377357053 rfl (by decide) (by unfold Allows; decide)
private theorem udivided674:Covers divided 67 50 87 53:=
  byTotal 77 udivided672 udivided673
private theorem udivided675:Covers divided 67 46 87 53:=
  byIndex 49 udivided671 udivided674
private theorem udivided676:Covers divided 45 46 87 53:=
  byTotal 66 udivided660 udivided675
private theorem udivided677:Covers divided 45 37 87 53:=
  byIndex 45 udivided657 udivided676
private theorem udivided678:Covers divided 1 37 87 53:=
  byTotal 44 udivided636 udivided677
private theorem udivided679:Covers divided 1 54 22 57:=
  checked 193 356223256046940228 rfl (by decide) (by unfold Allows; decide)
private theorem udivided680:Covers divided 1 58 22 61:=
  checked 198 407487108572919095 rfl (by decide) (by unfold Allows; decide)
private theorem udivided681:Covers divided 1 54 22 61:=
  byIndex 57 udivided679 udivided680
private theorem udivided682:Covers divided 23 54 44 57:=
  checked 199 390669860308504811 rfl (by decide) (by unfold Allows; decide)
private theorem udivided683:Covers divided 23 58 44 61:=
  extraCheck 370577359312124806 rfl (by decide) (by unfold Allows; decide)
private theorem udivided684:Covers divided 23 54 44 61:=
  byIndex 57 udivided682 udivided683
private theorem udivided685:Covers divided 1 54 44 61:=
  byTotal 22 udivided681 udivided684
private theorem udivided686:Covers divided 1 62 22 65:=
  extraCheck 383920959412978169 rfl (by decide) (by unfold Allows; decide)
private theorem udivided687:Covers divided 1 66 22 69:=
  extraCheck 484561413914338092 rfl (by decide) (by unfold Allows; decide)
private theorem udivided688:Covers divided 1 62 22 69:=
  byIndex 65 udivided686 udivided687
private theorem udivided689:Covers divided 23 62 44 65:=
  extraCheck 428977748492390921 rfl (by decide) (by unfold Allows; decide)
private theorem udivided690:Covers divided 23 66 44 69:=
  empty_tile (by decide)
private theorem udivided691:Covers divided 23 62 44 69:=
  byIndex 65 udivided689 udivided690
private theorem udivided692:Covers divided 1 62 44 69:=
  byTotal 22 udivided688 udivided691
private theorem udivided693:Covers divided 1 54 44 69:=
  byIndex 61 udivided685 udivided692
private theorem udivided694:Covers divided 45 54 66 57:=
  extraCheck 373626384834302090 rfl (by decide) (by unfold Allows; decide)
private theorem udivided695:Covers divided 45 58 66 61:=
  extraCheck 421538221117538052 rfl (by decide) (by unfold Allows; decide)
private theorem udivided696:Covers divided 45 54 66 61:=
  byIndex 57 udivided694 udivided695
private theorem udivided697:Covers divided 67 54 72 57:=
  extraCheck 403803407739109423 rfl (by decide) (by unfold Allows; decide)
private theorem udivided698:Covers divided 73 54 77 55:=
  extraCheck 387765089622462037 rfl (by decide) (by unfold Allows; decide)
private theorem udivided699:Covers divided 73 56 77 57:=
  empty_tile (by decide)
private theorem udivided700:Covers divided 73 54 77 57:=
  byIndex 55 udivided698 udivided699
private theorem udivided701:Covers divided 67 54 77 57:=
  byTotal 72 udivided697 udivided700
private theorem udivided702:Covers divided 78 54 82 55:=
  extraCheck 410613101784949093 rfl (by decide) (by unfold Allows; decide)
private theorem udivided703:Covers divided 83 54 87 55:=
  empty_tile (by decide)
private theorem udivided704:Covers divided 78 54 87 55:=
  byTotal 82 udivided702 udivided703
private theorem udivided705:Covers divided 78 56 87 57:=
  empty_tile (by decide)
private theorem udivided706:Covers divided 78 54 87 57:=
  byIndex 55 udivided704 udivided705
private theorem udivided707:Covers divided 67 54 87 57:=
  byTotal 77 udivided701 udivided706
private theorem udivided708:Covers divided 67 58 87 61:=
  empty_tile (by decide)
private theorem udivided709:Covers divided 67 54 87 61:=
  byIndex 57 udivided707 udivided708
private theorem udivided710:Covers divided 45 54 87 61:=
  byTotal 66 udivided696 udivided709
private theorem udivided711:Covers divided 45 62 87 69:=
  empty_tile (by decide)
private theorem udivided712:Covers divided 45 54 87 69:=
  byIndex 61 udivided710 udivided711
private theorem udivided713:Covers divided 1 54 87 69:=
  byTotal 44 udivided693 udivided712
private theorem udivided714:Covers divided 1 37 87 69:=
  byIndex 53 udivided678 udivided713
private theorem udivided715:Covers divided 88 37 93 39:=
  checked 193 293952879563179054 rfl (by decide) (by unfold Allows; decide)
private theorem udivided716:Covers divided 94 37 98 38:=
  checked 195 269041815874706547 rfl (by decide) (by unfold Allows; decide)
private theorem udivided717:Covers divided 94 39 98 39:=
  checked 198 300965488613986424 rfl (by decide) (by unfold Allows; decide)
private theorem udivided718:Covers divided 94 37 98 39:=
  byIndex 38 udivided716 udivided717
private theorem udivided719:Covers divided 88 37 98 39:=
  byTotal 93 udivided715 udivided718
private theorem udivided720:Covers divided 88 40 98 41:=
  checked 197 313090063189834614 rfl (by decide) (by unfold Allows; decide)
private theorem udivided721:Covers divided 88 37 98 41:=
  byIndex 39 udivided719 udivided720
private theorem udivided722:Covers divided 99 37 104 38:=
  checked 196 283233595471357517 rfl (by decide) (by unfold Allows; decide)
private theorem udivided723:Covers divided 99 39 101 39:=
  checked 199 308115327435517103 rfl (by decide) (by unfold Allows; decide)
private theorem udivided724:Covers divided 102 39 104 39:=
  checked 200 315192579060890110 rfl (by decide) (by unfold Allows; decide)
private theorem udivided725:Covers divided 99 39 104 39:=
  byTotal 101 udivided723 udivided724
private theorem udivided726:Covers divided 99 37 104 39:=
  byIndex 38 udivided722 udivided725
private theorem udivided727:Covers divided 105 37 109 38:=
  checked 198 293183572603396344 rfl (by decide) (by unfold Allows; decide)
private theorem udivided728:Covers divided 105 39 105 39:=
  checked 200 318073008667715828 rfl (by decide) (by unfold Allows; decide)
private theorem udivided729:Covers divided 106 39 106 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided730:Covers divided 105 39 106 39:=
  byTotal 105 udivided728 udivided729
private theorem udivided731:Covers divided 107 39 107 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided732:Covers divided 105 39 107 39:=
  byTotal 106 udivided730 udivided731
private theorem udivided733:Covers divided 108 39 108 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided734:Covers divided 109 39 109 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided735:Covers divided 108 39 109 39:=
  byTotal 108 udivided733 udivided734
private theorem udivided736:Covers divided 105 39 109 39:=
  byTotal 107 udivided732 udivided735
private theorem udivided737:Covers divided 105 37 109 39:=
  byIndex 38 udivided727 udivided736
private theorem udivided738:Covers divided 99 37 109 39:=
  byTotal 104 udivided726 udivided737
private theorem udivided739:Covers divided 99 40 101 41:=
  checked 200 317257864610417763 rfl (by decide) (by unfold Allows; decide)
private theorem udivided740:Covers divided 102 40 104 41:=
  checked 201 324546092917559008 rfl (by decide) (by unfold Allows; decide)
private theorem udivided741:Covers divided 99 40 104 41:=
  byTotal 101 udivided739 udivided740
private theorem udivided742:Covers divided 105 40 106 40:=
  checked 201 324902790700448546 rfl (by decide) (by unfold Allows; decide)
private theorem udivided743:Covers divided 107 40 107 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided744:Covers divided 105 40 107 40:=
  byTotal 106 udivided742 udivided743
private theorem udivided745:Covers divided 105 41 107 41:=
  extraCheck 273943790319921443 rfl (by decide) (by unfold Allows; decide)
private theorem udivided746:Covers divided 105 40 107 41:=
  byIndex 40 udivided744 udivided745
private theorem udivided747:Covers divided 108 40 108 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided748:Covers divided 109 40 109 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided749:Covers divided 108 40 109 40:=
  byTotal 108 udivided747 udivided748
private theorem udivided750:Covers divided 108 41 109 41:=
  extraCheck 278813298119159021 rfl (by decide) (by unfold Allows; decide)
private theorem udivided751:Covers divided 108 40 109 41:=
  byIndex 40 udivided749 udivided750
private theorem udivided752:Covers divided 105 40 109 41:=
  byTotal 107 udivided746 udivided751
private theorem udivided753:Covers divided 99 40 109 41:=
  byTotal 104 udivided741 udivided752
private theorem udivided754:Covers divided 99 37 109 41:=
  byIndex 39 udivided738 udivided753
private theorem udivided755:Covers divided 88 37 109 41:=
  byTotal 98 udivided721 udivided754
private theorem udivided756:Covers divided 88 42 90 43:=
  checked 200 325596198218559757 rfl (by decide) (by unfold Allows; decide)
private theorem udivided757:Covers divided 91 42 93 43:=
  checked 200 335776590572993398 rfl (by decide) (by unfold Allows; decide)
private theorem udivided758:Covers divided 88 42 93 43:=
  byTotal 90 udivided756 udivided757
private theorem udivided759:Covers divided 88 44 90 44:=
  checked 202 327494768681306332 rfl (by decide) (by unfold Allows; decide)
private theorem udivided760:Covers divided 88 45 90 45:=
  extraCheck 302123904890334348 rfl (by decide) (by unfold Allows; decide)
private theorem udivided761:Covers divided 88 44 90 45:=
  byIndex 44 udivided759 udivided760
private theorem udivided762:Covers divided 91 44 93 45:=
  extraCheck 311528122631500284 rfl (by decide) (by unfold Allows; decide)
private theorem udivided763:Covers divided 88 44 93 45:=
  byTotal 90 udivided761 udivided762
private theorem udivided764:Covers divided 88 42 93 45:=
  byIndex 43 udivided758 udivided763
private theorem udivided765:Covers divided 94 42 95 42:=
  checked 201 335373469391938404 rfl (by decide) (by unfold Allows; decide)
private theorem udivided766:Covers divided 96 42 96 42:=
  checked 202 336995214579990191 rfl (by decide) (by unfold Allows; decide)
private theorem udivided767:Covers divided 94 42 96 42:=
  byTotal 95 udivided765 udivided766
private theorem udivided768:Covers divided 94 43 96 43:=
  checked 202 342480028325141340 rfl (by decide) (by unfold Allows; decide)
private theorem udivided769:Covers divided 94 42 96 43:=
  byIndex 42 udivided767 udivided768
private theorem udivided770:Covers divided 97 42 97 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided771:Covers divided 98 42 98 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided772:Covers divided 97 42 98 42:=
  byTotal 97 udivided770 udivided771
private theorem udivided773:Covers divided 97 43 98 43:=
  extraCheck 288342533191917337 rfl (by decide) (by unfold Allows; decide)
private theorem udivided774:Covers divided 97 42 98 43:=
  byIndex 42 udivided772 udivided773
private theorem udivided775:Covers divided 94 42 98 43:=
  byTotal 96 udivided769 udivided774
private theorem udivided776:Covers divided 94 44 98 45:=
  extraCheck 327201818866776843 rfl (by decide) (by unfold Allows; decide)
private theorem udivided777:Covers divided 94 42 98 45:=
  byIndex 43 udivided775 udivided776
private theorem udivided778:Covers divided 88 42 98 45:=
  byTotal 93 udivided764 udivided777
private theorem udivided779:Covers divided 99 42 99 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided780:Covers divided 100 42 100 42:=
  extraCheck 289188592318153627 rfl (by decide) (by unfold Allows; decide)
private theorem udivided781:Covers divided 99 42 100 42:=
  byTotal 99 udivided779 udivided780
private theorem udivided782:Covers divided 101 42 101 42:=
  extraCheck 291919300873399452 rfl (by decide) (by unfold Allows; decide)
private theorem udivided783:Covers divided 99 42 101 42:=
  byTotal 100 udivided781 udivided782
private theorem udivided784:Covers divided 99 43 101 43:=
  extraCheck 296664264701558114 rfl (by decide) (by unfold Allows; decide)
private theorem udivided785:Covers divided 99 42 101 43:=
  byIndex 42 udivided783 udivided784
private theorem udivided786:Covers divided 102 42 104 43:=
  extraCheck 304985996211198891 rfl (by decide) (by unfold Allows; decide)
private theorem udivided787:Covers divided 99 42 104 43:=
  byTotal 101 udivided785 udivided786
private theorem udivided788:Covers divided 99 44 104 45:=
  extraCheck 346010254349108714 rfl (by decide) (by unfold Allows; decide)
private theorem udivided789:Covers divided 99 42 104 45:=
  byIndex 43 udivided787 udivided788
private theorem udivided790:Covers divided 105 42 109 43:=
  extraCheck 318855548727266853 rfl (by decide) (by unfold Allows; decide)
private theorem udivided791:Covers divided 105 44 107 44:=
  extraCheck 318311903236804929 rfl (by decide) (by unfold Allows; decide)
private theorem udivided792:Covers divided 105 45 107 45:=
  extraCheck 355414472090274650 rfl (by decide) (by unfold Allows; decide)
private theorem udivided793:Covers divided 105 44 107 45:=
  byIndex 44 udivided791 udivided792
private theorem udivided794:Covers divided 108 44 109 44:=
  extraCheck 323946128139167647 rfl (by decide) (by unfold Allows; decide)
private theorem udivided795:Covers divided 108 45 109 45:=
  extraCheck 361683950584385274 rfl (by decide) (by unfold Allows; decide)
private theorem udivided796:Covers divided 108 44 109 45:=
  byIndex 44 udivided794 udivided795
private theorem udivided797:Covers divided 105 44 109 45:=
  byTotal 107 udivided793 udivided796
private theorem udivided798:Covers divided 105 42 109 45:=
  byIndex 43 udivided790 udivided797
private theorem udivided799:Covers divided 99 42 109 45:=
  byTotal 104 udivided789 udivided798
private theorem udivided800:Covers divided 88 42 109 45:=
  byTotal 98 udivided778 udivided799
private theorem udivided801:Covers divided 88 37 109 45:=
  byIndex 41 udivided755 udivided800
private theorem udivided802:Covers divided 110 37 112 38:=
  checked 199 299361348452430913 rfl (by decide) (by unfold Allows; decide)
private theorem udivided803:Covers divided 113 37 115 38:=
  checked 200 305476405764927060 rfl (by decide) (by unfold Allows; decide)
private theorem udivided804:Covers divided 110 37 115 38:=
  byTotal 112 udivided802 udivided803
private theorem udivided805:Covers divided 110 39 110 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided806:Covers divided 111 39 111 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided807:Covers divided 110 39 111 39:=
  byTotal 110 udivided805 udivided806
private theorem udivided808:Covers divided 112 39 112 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided809:Covers divided 110 39 112 39:=
  byTotal 111 udivided807 udivided808
private theorem udivided810:Covers divided 113 39 113 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided811:Covers divided 114 39 114 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided812:Covers divided 113 39 114 39:=
  byTotal 113 udivided810 udivided811
private theorem udivided813:Covers divided 115 39 115 39:=
  extraCheck 283547008435629389 rfl (by decide) (by unfold Allows; decide)
private theorem udivided814:Covers divided 113 39 115 39:=
  byTotal 114 udivided812 udivided813
private theorem udivided815:Covers divided 110 39 115 39:=
  byTotal 112 udivided809 udivided814
private theorem udivided816:Covers divided 110 37 115 39:=
  byIndex 38 udivided804 udivided815
private theorem udivided817:Covers divided 116 37 117 37:=
  checked 200 304934518791653701 rfl (by decide) (by unfold Allows; decide)
private theorem udivided818:Covers divided 118 37 118 37:=
  checked 201 305881431113588922 rfl (by decide) (by unfold Allows; decide)
private theorem udivided819:Covers divided 116 37 118 37:=
  byTotal 117 udivided817 udivided818
private theorem udivided820:Covers divided 116 38 118 38:=
  checked 202 309964218968365842 rfl (by decide) (by unfold Allows; decide)
private theorem udivided821:Covers divided 116 37 118 38:=
  byIndex 37 udivided819 udivided820
private theorem udivided822:Covers divided 119 37 119 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided823:Covers divided 120 37 120 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided824:Covers divided 119 37 120 37:=
  byTotal 119 udivided822 udivided823
private theorem udivided825:Covers divided 119 38 120 38:=
  checked 202 315002837524527222 rfl (by decide) (by unfold Allows; decide)
private theorem udivided826:Covers divided 119 37 120 38:=
  byIndex 37 udivided824 udivided825
private theorem udivided827:Covers divided 116 37 120 38:=
  byTotal 118 udivided821 udivided826
private theorem udivided828:Covers divided 116 39 120 39:=
  extraCheck 295319718654398403 rfl (by decide) (by unfold Allows; decide)
private theorem udivided829:Covers divided 116 37 120 39:=
  byIndex 38 udivided827 udivided828
private theorem udivided830:Covers divided 110 37 120 39:=
  byTotal 115 udivided816 udivided829
private theorem udivided831:Covers divided 110 40 120 41:=
  extraCheck 305595591014965696 rfl (by decide) (by unfold Allows; decide)
private theorem udivided832:Covers divided 110 37 120 41:=
  byIndex 39 udivided830 udivided831
private theorem udivided833:Covers divided 121 37 121 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided834:Covers divided 122 37 122 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided835:Covers divided 121 37 122 37:=
  byTotal 121 udivided833 udivided834
private theorem udivided836:Covers divided 123 37 123 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided837:Covers divided 121 37 123 37:=
  byTotal 122 udivided835 udivided836
private theorem udivided838:Covers divided 121 38 123 38:=
  extraCheck 266346856043133149 rfl (by decide) (by unfold Allows; decide)
private theorem udivided839:Covers divided 121 37 123 38:=
  byIndex 37 udivided837 udivided838
private theorem udivided840:Covers divided 124 37 124 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided841:Covers divided 125 37 125 37:=
  extraCheck 265607823527943563 rfl (by decide) (by unfold Allows; decide)
private theorem udivided842:Covers divided 124 37 125 37:=
  byTotal 124 udivided840 udivided841
private theorem udivided843:Covers divided 126 37 126 37:=
  extraCheck 267651073148420025 rfl (by decide) (by unfold Allows; decide)
private theorem udivided844:Covers divided 124 37 126 37:=
  byTotal 125 udivided842 udivided843
private theorem udivided845:Covers divided 124 38 126 38:=
  extraCheck 272587634628254194 rfl (by decide) (by unfold Allows; decide)
private theorem udivided846:Covers divided 124 37 126 38:=
  byIndex 37 udivided844 udivided845
private theorem udivided847:Covers divided 121 37 126 38:=
  byTotal 123 udivided839 udivided846
private theorem udivided848:Covers divided 121 39 126 39:=
  extraCheck 309446970916921220 rfl (by decide) (by unfold Allows; decide)
private theorem udivided849:Covers divided 121 37 126 39:=
  byIndex 38 udivided847 udivided848
private theorem udivided850:Covers divided 127 37 131 38:=
  extraCheck 282988932270122603 rfl (by decide) (by unfold Allows; decide)
private theorem udivided851:Covers divided 127 39 131 39:=
  extraCheck 321219681135690235 rfl (by decide) (by unfold Allows; decide)
private theorem udivided852:Covers divided 127 37 131 39:=
  byIndex 38 udivided850 udivided851
private theorem udivided853:Covers divided 121 37 131 39:=
  byTotal 126 udivided849 udivided852
private theorem udivided854:Covers divided 121 40 126 41:=
  extraCheck 320204114412678429 rfl (by decide) (by unfold Allows; decide)
private theorem udivided855:Covers divided 127 40 129 41:=
  extraCheck 327508376111534795 rfl (by decide) (by unfold Allows; decide)
private theorem udivided856:Covers divided 130 40 131 41:=
  extraCheck 332377883910772372 rfl (by decide) (by unfold Allows; decide)
private theorem udivided857:Covers divided 127 40 131 41:=
  byTotal 129 udivided855 udivided856
private theorem udivided858:Covers divided 121 40 131 41:=
  byTotal 126 udivided854 udivided857
private theorem udivided859:Covers divided 121 37 131 41:=
  byIndex 39 udivided853 udivided858
private theorem udivided860:Covers divided 110 37 131 41:=
  byTotal 120 udivided832 udivided859
private theorem udivided861:Covers divided 110 42 115 43:=
  extraCheck 335499011746548407 rfl (by decide) (by unfold Allows; decide)
private theorem udivided862:Covers divided 110 44 112 44:=
  extraCheck 332397465492711724 rfl (by decide) (by unfold Allows; decide)
private theorem udivided863:Covers divided 110 45 110 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided864:Covers divided 111 45 111 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided865:Covers divided 110 45 111 45:=
  byTotal 110 udivided863 udivided864
private theorem udivided866:Covers divided 112 45 112 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided867:Covers divided 110 45 112 45:=
  byTotal 111 udivided865 udivided866
private theorem udivided868:Covers divided 110 44 112 45:=
  byIndex 44 udivided862 udivided867
private theorem udivided869:Covers divided 113 44 115 44:=
  extraCheck 340848802846255801 rfl (by decide) (by unfold Allows; decide)
private theorem udivided870:Covers divided 113 45 113 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided871:Covers divided 114 45 114 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided872:Covers divided 113 45 114 45:=
  byTotal 113 udivided870 udivided871
private theorem udivided873:Covers divided 115 45 115 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided874:Covers divided 113 45 115 45:=
  byTotal 114 udivided872 udivided873
private theorem udivided875:Covers divided 113 44 115 45:=
  byIndex 44 udivided869 udivided874
private theorem udivided876:Covers divided 110 44 115 45:=
  byTotal 112 udivided868 udivided875
private theorem udivided877:Covers divided 110 42 115 45:=
  byIndex 43 udivided861 udivided876
private theorem udivided878:Covers divided 116 42 118 42:=
  extraCheck 338341346312578490 rfl (by decide) (by unfold Allows; decide)
private theorem udivided879:Covers divided 116 43 118 43:=
  extraCheck 343820743256189184 rfl (by decide) (by unfold Allows; decide)
private theorem udivided880:Covers divided 116 42 118 43:=
  byIndex 42 udivided878 udivided879
private theorem udivided881:Covers divided 119 42 120 42:=
  extraCheck 343802763423070141 rfl (by decide) (by unfold Allows; decide)
private theorem udivided882:Covers divided 119 43 120 43:=
  extraCheck 349368564262616369 rfl (by decide) (by unfold Allows; decide)
private theorem udivided883:Covers divided 119 42 120 43:=
  byIndex 42 udivided881 udivided882
private theorem udivided884:Covers divided 116 42 120 43:=
  byTotal 118 udivided880 udivided883
private theorem udivided885:Covers divided 116 44 118 44:=
  extraCheck 349300140199799878 rfl (by decide) (by unfold Allows; decide)
private theorem udivided886:Covers divided 116 45 116 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided887:Covers divided 117 45 117 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided888:Covers divided 116 45 117 45:=
  byTotal 116 udivided886 udivided887
private theorem udivided889:Covers divided 118 45 118 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided890:Covers divided 116 45 118 45:=
  byTotal 117 udivided888 udivided889
private theorem udivided891:Covers divided 116 44 118 45:=
  byIndex 44 udivided885 udivided890
private theorem udivided892:Covers divided 119 44 120 44:=
  extraCheck 354934365102162596 rfl (by decide) (by unfold Allows; decide)
private theorem udivided893:Covers divided 119 45 119 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided894:Covers divided 120 45 120 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided895:Covers divided 119 45 120 45:=
  byTotal 119 udivided893 udivided894
private theorem udivided896:Covers divided 119 44 120 45:=
  byIndex 44 udivided892 udivided895
private theorem udivided897:Covers divided 116 44 120 45:=
  byTotal 118 udivided891 udivided896
private theorem udivided898:Covers divided 116 42 120 45:=
  byIndex 43 udivided884 udivided897
private theorem udivided899:Covers divided 110 42 120 45:=
  byTotal 115 udivided877 udivided898
private theorem udivided900:Covers divided 121 42 121 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided901:Covers divided 122 42 122 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided902:Covers divided 121 42 122 42:=
  byTotal 121 udivided900 udivided901
private theorem udivided903:Covers divided 123 42 123 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided904:Covers divided 121 42 123 42:=
  byTotal 122 udivided902 udivided903
private theorem udivided905:Covers divided 121 43 121 43:=
  extraCheck 352142474765829961 rfl (by decide) (by unfold Allows; decide)
private theorem udivided906:Covers divided 122 43 122 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided907:Covers divided 121 43 122 43:=
  byTotal 121 udivided905 udivided906
private theorem udivided908:Covers divided 123 43 123 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided909:Covers divided 121 43 123 43:=
  byTotal 122 udivided907 udivided908
private theorem udivided910:Covers divided 121 42 123 43:=
  byIndex 42 udivided904 udivided909
private theorem udivided911:Covers divided 124 42 124 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided912:Covers divided 125 42 125 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided913:Covers divided 124 42 125 42:=
  byTotal 124 udivided911 udivided912
private theorem udivided914:Covers divided 126 42 126 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided915:Covers divided 124 42 126 42:=
  byTotal 125 udivided913 udivided914
private theorem udivided916:Covers divided 124 43 124 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided917:Covers divided 125 43 125 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided918:Covers divided 124 43 125 43:=
  byTotal 124 udivided916 udivided917
private theorem udivided919:Covers divided 126 43 126 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided920:Covers divided 124 43 126 43:=
  byTotal 125 udivided918 udivided919
private theorem udivided921:Covers divided 124 42 126 43:=
  byIndex 42 udivided915 udivided920
private theorem udivided922:Covers divided 121 42 126 43:=
  byTotal 123 udivided910 udivided921
private theorem udivided923:Covers divided 121 44 121 44:=
  extraCheck 357751477553343955 rfl (by decide) (by unfold Allows; decide)
private theorem udivided924:Covers divided 122 44 122 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided925:Covers divided 121 44 122 44:=
  byTotal 121 udivided923 udivided924
private theorem udivided926:Covers divided 123 44 123 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided927:Covers divided 121 44 123 44:=
  byTotal 122 udivided925 udivided926
private theorem udivided928:Covers divided 121 45 121 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided929:Covers divided 122 45 122 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided930:Covers divided 121 45 122 45:=
  byTotal 121 udivided928 udivided929
private theorem udivided931:Covers divided 123 45 123 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided932:Covers divided 121 45 123 45:=
  byTotal 122 udivided930 udivided931
private theorem udivided933:Covers divided 121 44 123 45:=
  byIndex 44 udivided927 udivided932
private theorem udivided934:Covers divided 124 44 124 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided935:Covers divided 125 44 125 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided936:Covers divided 124 44 125 44:=
  byTotal 124 udivided934 udivided935
private theorem udivided937:Covers divided 126 44 126 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided938:Covers divided 124 44 126 44:=
  byTotal 125 udivided936 udivided937
private theorem udivided939:Covers divided 124 45 126 45:=
  empty_tile (by decide)
private theorem udivided940:Covers divided 124 44 126 45:=
  byIndex 44 udivided938 udivided939
private theorem udivided941:Covers divided 121 44 126 45:=
  byTotal 123 udivided933 udivided940
private theorem udivided942:Covers divided 121 42 126 45:=
  byIndex 43 udivided922 udivided941
private theorem udivided943:Covers divided 127 42 127 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided944:Covers divided 128 42 128 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided945:Covers divided 127 42 128 42:=
  byTotal 127 udivided943 udivided944
private theorem udivided946:Covers divided 129 42 129 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided947:Covers divided 127 42 129 42:=
  byTotal 128 udivided945 udivided946
private theorem udivided948:Covers divided 127 43 127 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided949:Covers divided 128 43 128 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided950:Covers divided 127 43 128 43:=
  byTotal 127 udivided948 udivided949
private theorem udivided951:Covers divided 129 43 129 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided952:Covers divided 127 43 129 43:=
  byTotal 128 udivided950 udivided951
private theorem udivided953:Covers divided 127 42 129 43:=
  byIndex 42 udivided947 udivided952
private theorem udivided954:Covers divided 130 42 130 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided955:Covers divided 131 42 131 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided956:Covers divided 130 42 131 42:=
  byTotal 130 udivided954 udivided955
private theorem udivided957:Covers divided 130 43 130 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided958:Covers divided 131 43 131 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided959:Covers divided 130 43 131 43:=
  byTotal 130 udivided957 udivided958
private theorem udivided960:Covers divided 130 42 131 43:=
  byIndex 42 udivided956 udivided959
private theorem udivided961:Covers divided 127 42 131 43:=
  byTotal 129 udivided953 udivided960
private theorem udivided962:Covers divided 127 44 127 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided963:Covers divided 128 44 128 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided964:Covers divided 127 44 128 44:=
  byTotal 127 udivided962 udivided963
private theorem udivided965:Covers divided 129 44 129 44:=
  empty_tile (by decide)
private theorem udivided966:Covers divided 127 44 129 44:=
  byTotal 128 udivided964 udivided965
private theorem udivided967:Covers divided 127 45 129 45:=
  empty_tile (by decide)
private theorem udivided968:Covers divided 127 44 129 45:=
  byIndex 44 udivided966 udivided967
private theorem udivided969:Covers divided 130 44 131 45:=
  empty_tile (by decide)
private theorem udivided970:Covers divided 127 44 131 45:=
  byTotal 129 udivided968 udivided969
private theorem udivided971:Covers divided 127 42 131 45:=
  byIndex 43 udivided961 udivided970
private theorem udivided972:Covers divided 121 42 131 45:=
  byTotal 126 udivided942 udivided971
private theorem udivided973:Covers divided 110 42 131 45:=
  byTotal 120 udivided899 udivided972
private theorem udivided974:Covers divided 110 37 131 45:=
  byIndex 41 udivided860 udivided973
private theorem udivided975:Covers divided 88 37 131 45:=
  byTotal 109 udivided801 udivided974
private theorem udivided976:Covers divided 88 46 93 49:=
  extraCheck 361251612691442407 rfl (by decide) (by unfold Allows; decide)
private theorem udivided977:Covers divided 94 46 98 47:=
  extraCheck 337160900295120261 rfl (by decide) (by unfold Allows; decide)
private theorem udivided978:Covers divided 94 48 98 49:=
  extraCheck 379331753227545284 rfl (by decide) (by unfold Allows; decide)
private theorem udivided979:Covers divided 94 46 98 49:=
  byIndex 47 udivided977 udivided978
private theorem udivided980:Covers divided 88 46 98 49:=
  byTotal 93 udivided976 udivided979
private theorem udivided981:Covers divided 99 46 104 47:=
  extraCheck 356524911393488617 rfl (by decide) (by unfold Allows; decide)
private theorem udivided982:Covers divided 99 48 100 48:=
  extraCheck 381116867510391961 rfl (by decide) (by unfold Allows; decide)
private theorem udivided983:Covers divided 101 48 101 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided984:Covers divided 99 48 101 48:=
  byTotal 100 udivided982 udivided983
private theorem udivided985:Covers divided 99 49 100 49:=
  extraCheck 386563809441986434 rfl (by decide) (by unfold Allows; decide)
private theorem udivided986:Covers divided 101 49 101 49:=
  extraCheck 390179837549207010 rfl (by decide) (by unfold Allows; decide)
private theorem udivided987:Covers divided 99 49 101 49:=
  byTotal 100 udivided985 udivided986
private theorem udivided988:Covers divided 99 48 101 49:=
  byIndex 48 udivided984 udivided987
private theorem udivided989:Covers divided 102 48 102 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided990:Covers divided 103 48 103 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided991:Covers divided 102 48 103 48:=
  byTotal 102 udivided989 udivided990
private theorem udivided992:Covers divided 104 48 104 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided993:Covers divided 102 48 104 48:=
  byTotal 103 udivided991 udivided992
private theorem udivided994:Covers divided 102 49 102 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided995:Covers divided 103 49 103 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided996:Covers divided 102 49 103 49:=
  byTotal 102 udivided994 udivided995
private theorem udivided997:Covers divided 104 49 104 49:=
  empty_tile (by decide)
private theorem udivided998:Covers divided 102 49 104 49:=
  byTotal 103 udivided996 udivided997
private theorem udivided999:Covers divided 102 48 104 49:=
  byIndex 48 udivided993 udivided998
private theorem udivided1000:Covers divided 99 48 104 49:=
  byTotal 101 udivided988 udivided999
private theorem udivided1001:Covers divided 99 46 104 49:=
  byIndex 47 udivided981 udivided1000
private theorem udivided1002:Covers divided 105 46 107 47:=
  extraCheck 366206916942672794 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1003:Covers divided 108 46 109 46:=
  extraCheck 367172768946590426 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1004:Covers divided 108 47 109 47:=
  extraCheck 372661587308795579 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1005:Covers divided 108 46 109 47:=
  byIndex 46 udivided1003 udivided1004
private theorem udivided1006:Covers divided 105 46 109 47:=
  byTotal 107 udivided1002 udivided1005
private theorem udivided1007:Covers divided 105 48 105 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1008:Covers divided 106 48 106 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1009:Covers divided 105 48 106 48:=
  byTotal 105 udivided1007 udivided1008
private theorem udivided1010:Covers divided 107 48 107 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1011:Covers divided 105 48 107 48:=
  byTotal 106 udivided1009 udivided1010
private theorem udivided1012:Covers divided 105 49 107 49:=
  empty_tile (by decide)
private theorem udivided1013:Covers divided 105 48 107 49:=
  byIndex 48 udivided1011 udivided1012
private theorem udivided1014:Covers divided 108 48 108 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1015:Covers divided 109 48 109 48:=
  empty_tile (by decide)
private theorem udivided1016:Covers divided 108 48 109 48:=
  byTotal 108 udivided1014 udivided1015
private theorem udivided1017:Covers divided 108 49 109 49:=
  empty_tile (by decide)
private theorem udivided1018:Covers divided 108 48 109 49:=
  byIndex 48 udivided1016 udivided1017
private theorem udivided1019:Covers divided 105 48 109 49:=
  byTotal 107 udivided1013 udivided1018
private theorem udivided1020:Covers divided 105 46 109 49:=
  byIndex 47 udivided1006 udivided1019
private theorem udivided1021:Covers divided 99 46 109 49:=
  byTotal 104 udivided1001 udivided1020
private theorem udivided1022:Covers divided 88 46 109 49:=
  byTotal 98 udivided980 udivided1021
private theorem udivided1023:Covers divided 88 50 90 51:=
  extraCheck 391901245653268465 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1024:Covers divided 91 50 93 50:=
  extraCheck 366352796706768683 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1025:Covers divided 91 51 92 51:=
  extraCheck 399954031996521813 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1026:Covers divided 93 51 93 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1027:Covers divided 91 51 93 51:=
  byTotal 92 udivided1025 udivided1026
private theorem udivided1028:Covers divided 91 50 93 51:=
  byIndex 50 udivided1024 udivided1027
private theorem udivided1029:Covers divided 88 50 93 51:=
  byTotal 90 udivided1023 udivided1028
private theorem udivided1030:Covers divided 88 52 90 53:=
  extraCheck 402503800940678601 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1031:Covers divided 91 52 93 53:=
  empty_tile (by decide)
private theorem udivided1032:Covers divided 88 52 93 53:=
  byTotal 90 udivided1030 udivided1031
private theorem udivided1033:Covers divided 88 50 93 53:=
  byIndex 51 udivided1029 udivided1032
private theorem udivided1034:Covers divided 94 50 96 50:=
  extraCheck 377349062992545351 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1035:Covers divided 94 51 96 51:=
  empty_tile (by decide)
private theorem udivided1036:Covers divided 94 50 96 51:=
  byIndex 50 udivided1034 udivided1035
private theorem udivided1037:Covers divided 97 50 98 50:=
  extraCheck 384679907183063129 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1038:Covers divided 97 51 98 51:=
  empty_tile (by decide)
private theorem udivided1039:Covers divided 97 50 98 51:=
  byIndex 50 udivided1037 udivided1038
private theorem udivided1040:Covers divided 94 50 98 51:=
  byTotal 96 udivided1036 udivided1039
private theorem udivided1041:Covers divided 94 52 98 53:=
  empty_tile (by decide)
private theorem udivided1042:Covers divided 94 50 98 53:=
  byIndex 51 udivided1040 udivided1041
private theorem udivided1043:Covers divided 88 50 98 53:=
  byTotal 93 udivided1033 udivided1042
private theorem udivided1044:Covers divided 99 50 109 53:=
  empty_tile (by decide)
private theorem udivided1045:Covers divided 88 50 109 53:=
  byTotal 98 udivided1043 udivided1044
private theorem udivided1046:Covers divided 88 46 109 53:=
  byIndex 49 udivided1022 udivided1045
private theorem udivided1047:Covers divided 110 46 110 46:=
  extraCheck 370353806161648779 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1048:Covers divided 111 46 111 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1049:Covers divided 110 46 111 46:=
  byTotal 110 udivided1047 udivided1048
private theorem udivided1050:Covers divided 112 46 112 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1051:Covers divided 110 46 112 46:=
  byTotal 111 udivided1049 udivided1050
private theorem udivided1052:Covers divided 110 47 110 47:=
  extraCheck 375888922491856972 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1053:Covers divided 111 47 111 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1054:Covers divided 110 47 111 47:=
  byTotal 110 udivided1052 udivided1053
private theorem udivided1055:Covers divided 112 47 112 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1056:Covers divided 110 47 112 47:=
  byTotal 111 udivided1054 udivided1055
private theorem udivided1057:Covers divided 110 46 112 47:=
  byIndex 46 udivided1051 udivided1056
private theorem udivided1058:Covers divided 113 46 113 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1059:Covers divided 114 46 114 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1060:Covers divided 113 46 114 46:=
  byTotal 113 udivided1058 udivided1059
private theorem udivided1061:Covers divided 115 46 115 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1062:Covers divided 113 46 115 46:=
  byTotal 114 udivided1060 udivided1061
private theorem udivided1063:Covers divided 113 47 113 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1064:Covers divided 114 47 114 47:=
  empty_tile (by decide)
private theorem udivided1065:Covers divided 113 47 114 47:=
  byTotal 113 udivided1063 udivided1064
private theorem udivided1066:Covers divided 115 47 115 47:=
  empty_tile (by decide)
private theorem udivided1067:Covers divided 113 47 115 47:=
  byTotal 114 udivided1065 udivided1066
private theorem udivided1068:Covers divided 113 46 115 47:=
  byIndex 46 udivided1062 udivided1067
private theorem udivided1069:Covers divided 110 46 115 47:=
  byTotal 112 udivided1057 udivided1068
private theorem udivided1070:Covers divided 110 48 115 49:=
  empty_tile (by decide)
private theorem udivided1071:Covers divided 110 46 115 49:=
  byIndex 47 udivided1069 udivided1070
private theorem udivided1072:Covers divided 116 46 116 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1073:Covers divided 117 46 117 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1074:Covers divided 116 46 117 46:=
  byTotal 116 udivided1072 udivided1073
private theorem udivided1075:Covers divided 118 46 118 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1076:Covers divided 116 46 118 46:=
  byTotal 117 udivided1074 udivided1075
private theorem udivided1077:Covers divided 116 47 118 47:=
  empty_tile (by decide)
private theorem udivided1078:Covers divided 116 46 118 47:=
  byIndex 46 udivided1076 udivided1077
private theorem udivided1079:Covers divided 119 46 120 47:=
  empty_tile (by decide)
private theorem udivided1080:Covers divided 116 46 120 47:=
  byTotal 118 udivided1078 udivided1079
private theorem udivided1081:Covers divided 116 48 120 49:=
  empty_tile (by decide)
private theorem udivided1082:Covers divided 116 46 120 49:=
  byIndex 47 udivided1080 udivided1081
private theorem udivided1083:Covers divided 110 46 120 49:=
  byTotal 115 udivided1071 udivided1082
private theorem udivided1084:Covers divided 121 46 131 49:=
  empty_tile (by decide)
private theorem udivided1085:Covers divided 110 46 131 49:=
  byTotal 120 udivided1083 udivided1084
private theorem udivided1086:Covers divided 110 50 131 53:=
  empty_tile (by decide)
private theorem udivided1087:Covers divided 110 46 131 53:=
  byIndex 49 udivided1085 udivided1086
private theorem udivided1088:Covers divided 88 46 131 53:=
  byTotal 109 udivided1046 udivided1087
private theorem udivided1089:Covers divided 88 37 131 53:=
  byIndex 45 udivided975 udivided1088
private theorem udivided1090:Covers divided 132 37 137 38:=
  extraCheck 295470489440364693 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1091:Covers divided 132 39 133 39:=
  extraCheck 325928765223197840 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1092:Covers divided 134 39 134 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1093:Covers divided 132 39 134 39:=
  byTotal 133 udivided1091 udivided1092
private theorem udivided1094:Covers divided 135 39 135 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1095:Covers divided 136 39 136 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1096:Covers divided 135 39 136 39:=
  byTotal 135 udivided1094 udivided1095
private theorem udivided1097:Covers divided 137 39 137 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1098:Covers divided 135 39 137 39:=
  byTotal 136 udivided1096 udivided1097
private theorem udivided1099:Covers divided 132 39 137 39:=
  byTotal 134 udivided1093 udivided1098
private theorem udivided1100:Covers divided 132 37 137 39:=
  byIndex 38 udivided1090 udivided1099
private theorem udivided1101:Covers divided 138 37 142 38:=
  extraCheck 305871787082233101 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1102:Covers divided 138 39 138 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1103:Covers divided 139 39 139 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1104:Covers divided 138 39 139 39:=
  byTotal 138 udivided1102 udivided1103
private theorem udivided1105:Covers divided 140 39 140 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1106:Covers divided 138 39 140 39:=
  byTotal 139 udivided1104 udivided1105
private theorem udivided1107:Covers divided 141 39 141 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1108:Covers divided 142 39 142 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1109:Covers divided 141 39 142 39:=
  byTotal 141 udivided1107 udivided1108
private theorem udivided1110:Covers divided 138 39 142 39:=
  byTotal 140 udivided1106 udivided1109
private theorem udivided1111:Covers divided 138 37 142 39:=
  byIndex 38 udivided1101 udivided1110
private theorem udivided1112:Covers divided 132 37 142 39:=
  byTotal 137 udivided1100 udivided1111
private theorem udivided1113:Covers divided 132 40 133 40:=
  extraCheck 331588078466603895 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1114:Covers divided 134 40 134 40:=
  extraCheck 333982726438290191 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1115:Covers divided 132 40 134 40:=
  byTotal 133 udivided1113 udivided1114
private theorem udivided1116:Covers divided 132 41 134 41:=
  extraCheck 339682145609628738 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1117:Covers divided 132 40 134 41:=
  byIndex 40 udivided1115 udivided1116
private theorem udivided1118:Covers divided 135 40 135 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1119:Covers divided 136 40 136 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1120:Covers divided 135 40 136 40:=
  byTotal 135 udivided1118 udivided1119
private theorem udivided1121:Covers divided 137 40 137 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1122:Covers divided 135 40 137 40:=
  byTotal 136 udivided1120 udivided1121
private theorem udivided1123:Covers divided 135 41 135 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1124:Covers divided 136 41 136 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1125:Covers divided 135 41 136 41:=
  byTotal 135 udivided1123 udivided1124
private theorem udivided1126:Covers divided 137 41 137 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1127:Covers divided 135 41 137 41:=
  byTotal 136 udivided1125 udivided1126
private theorem udivided1128:Covers divided 135 40 137 41:=
  byIndex 40 udivided1122 udivided1127
private theorem udivided1129:Covers divided 132 40 137 41:=
  byTotal 134 udivided1117 udivided1128
private theorem udivided1130:Covers divided 138 40 138 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1131:Covers divided 139 40 139 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1132:Covers divided 138 40 139 40:=
  byTotal 138 udivided1130 udivided1131
private theorem udivided1133:Covers divided 140 40 140 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1134:Covers divided 138 40 140 40:=
  byTotal 139 udivided1132 udivided1133
private theorem udivided1135:Covers divided 138 41 138 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1136:Covers divided 139 41 139 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1137:Covers divided 138 41 139 41:=
  byTotal 138 udivided1135 udivided1136
private theorem udivided1138:Covers divided 140 41 140 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1139:Covers divided 138 41 140 41:=
  byTotal 139 udivided1137 udivided1138
private theorem udivided1140:Covers divided 138 40 140 41:=
  byIndex 40 udivided1134 udivided1139
private theorem udivided1141:Covers divided 141 40 141 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1142:Covers divided 142 40 142 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1143:Covers divided 141 40 142 40:=
  byTotal 141 udivided1141 udivided1142
private theorem udivided1144:Covers divided 141 41 141 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1145:Covers divided 142 41 142 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1146:Covers divided 141 41 142 41:=
  byTotal 141 udivided1144 udivided1145
private theorem udivided1147:Covers divided 141 40 142 41:=
  byIndex 40 udivided1143 udivided1146
private theorem udivided1148:Covers divided 138 40 142 41:=
  byTotal 140 udivided1140 udivided1147
private theorem udivided1149:Covers divided 132 40 142 41:=
  byTotal 137 udivided1129 udivided1148
private theorem udivided1150:Covers divided 132 37 142 41:=
  byIndex 39 udivided1112 udivided1149
private theorem udivided1151:Covers divided 143 37 145 38:=
  extraCheck 312112565667354146 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1152:Covers divided 146 37 148 37:=
  extraCheck 312602564798902198 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1153:Covers divided 146 38 148 38:=
  extraCheck 318353344252475191 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1154:Covers divided 146 37 148 38:=
  byIndex 37 udivided1152 udivided1153
private theorem udivided1155:Covers divided 143 37 148 38:=
  byTotal 145 udivided1151 udivided1154
private theorem udivided1156:Covers divided 143 39 143 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1157:Covers divided 144 39 144 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1158:Covers divided 143 39 144 39:=
  byTotal 143 udivided1156 udivided1157
private theorem udivided1159:Covers divided 145 39 145 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1160:Covers divided 143 39 145 39:=
  byTotal 144 udivided1158 udivided1159
private theorem udivided1161:Covers divided 146 39 146 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1162:Covers divided 147 39 147 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1163:Covers divided 146 39 147 39:=
  byTotal 146 udivided1161 udivided1162
private theorem udivided1164:Covers divided 148 39 148 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1165:Covers divided 146 39 148 39:=
  byTotal 147 udivided1163 udivided1164
private theorem udivided1166:Covers divided 143 39 148 39:=
  byTotal 145 udivided1160 udivided1165
private theorem udivided1167:Covers divided 143 37 148 39:=
  byIndex 38 udivided1155 udivided1166
private theorem udivided1168:Covers divided 149 37 150 37:=
  extraCheck 316689064039855123 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1169:Covers divided 151 37 151 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1170:Covers divided 149 37 151 37:=
  byTotal 150 udivided1168 udivided1169
private theorem udivided1171:Covers divided 149 38 150 38:=
  extraCheck 322513863309222554 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1172:Covers divided 151 38 151 38:=
  extraCheck 324594122837596236 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1173:Covers divided 149 38 151 38:=
  byTotal 150 udivided1171 udivided1172
private theorem udivided1174:Covers divided 149 37 151 38:=
  byIndex 37 udivided1170 udivided1173
private theorem udivided1175:Covers divided 152 37 152 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1176:Covers divided 153 37 153 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1177:Covers divided 152 37 153 37:=
  byTotal 152 udivided1175 udivided1176
private theorem udivided1178:Covers divided 152 38 152 38:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1179:Covers divided 153 38 153 38:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1180:Covers divided 152 38 153 38:=
  byTotal 152 udivided1178 udivided1179
private theorem udivided1181:Covers divided 152 37 153 38:=
  byIndex 37 udivided1177 udivided1180
private theorem udivided1182:Covers divided 149 37 153 38:=
  byTotal 151 udivided1174 udivided1181
private theorem udivided1183:Covers divided 149 39 149 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1184:Covers divided 150 39 150 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1185:Covers divided 149 39 150 39:=
  byTotal 149 udivided1183 udivided1184
private theorem udivided1186:Covers divided 151 39 151 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1187:Covers divided 149 39 151 39:=
  byTotal 150 udivided1185 udivided1186
private theorem udivided1188:Covers divided 152 39 152 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1189:Covers divided 153 39 153 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1190:Covers divided 152 39 153 39:=
  byTotal 152 udivided1188 udivided1189
private theorem udivided1191:Covers divided 149 39 153 39:=
  byTotal 151 udivided1187 udivided1190
private theorem udivided1192:Covers divided 149 37 153 39:=
  byIndex 38 udivided1182 udivided1191
private theorem udivided1193:Covers divided 143 37 153 39:=
  byTotal 148 udivided1167 udivided1192
private theorem udivided1194:Covers divided 143 40 143 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1195:Covers divided 144 40 144 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1196:Covers divided 143 40 144 40:=
  byTotal 143 udivided1194 udivided1195
private theorem udivided1197:Covers divided 145 40 145 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1198:Covers divided 143 40 145 40:=
  byTotal 144 udivided1196 udivided1197
private theorem udivided1199:Covers divided 143 41 143 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1200:Covers divided 144 41 144 41:=
  empty_tile (by decide)
private theorem udivided1201:Covers divided 143 41 144 41:=
  byTotal 143 udivided1199 udivided1200
private theorem udivided1202:Covers divided 145 41 145 41:=
  empty_tile (by decide)
private theorem udivided1203:Covers divided 143 41 145 41:=
  byTotal 144 udivided1201 udivided1202
private theorem udivided1204:Covers divided 143 40 145 41:=
  byIndex 40 udivided1198 udivided1203
private theorem udivided1205:Covers divided 146 40 146 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1206:Covers divided 147 40 147 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1207:Covers divided 146 40 147 40:=
  byTotal 146 udivided1205 udivided1206
private theorem udivided1208:Covers divided 148 40 148 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1209:Covers divided 146 40 148 40:=
  byTotal 147 udivided1207 udivided1208
private theorem udivided1210:Covers divided 146 41 148 41:=
  empty_tile (by decide)
private theorem udivided1211:Covers divided 146 40 148 41:=
  byIndex 40 udivided1209 udivided1210
private theorem udivided1212:Covers divided 143 40 148 41:=
  byTotal 145 udivided1204 udivided1211
private theorem udivided1213:Covers divided 149 40 153 41:=
  empty_tile (by decide)
private theorem udivided1214:Covers divided 143 40 153 41:=
  byTotal 148 udivided1212 udivided1213
private theorem udivided1215:Covers divided 143 37 153 41:=
  byIndex 39 udivided1193 udivided1214
private theorem udivided1216:Covers divided 132 37 153 41:=
  byTotal 142 udivided1150 udivided1215
private theorem udivided1217:Covers divided 132 42 132 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1218:Covers divided 133 42 133 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1219:Covers divided 132 42 133 42:=
  byTotal 132 udivided1217 udivided1218
private theorem udivided1220:Covers divided 134 42 134 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1221:Covers divided 132 42 134 42:=
  byTotal 133 udivided1219 udivided1220
private theorem udivided1222:Covers divided 132 43 132 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1223:Covers divided 133 43 133 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1224:Covers divided 132 43 133 43:=
  byTotal 132 udivided1222 udivided1223
private theorem udivided1225:Covers divided 134 43 134 43:=
  empty_tile (by decide)
private theorem udivided1226:Covers divided 132 43 134 43:=
  byTotal 133 udivided1224 udivided1225
private theorem udivided1227:Covers divided 132 42 134 43:=
  byIndex 42 udivided1221 udivided1226
private theorem udivided1228:Covers divided 135 42 135 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1229:Covers divided 136 42 136 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1230:Covers divided 135 42 136 42:=
  byTotal 135 udivided1228 udivided1229
private theorem udivided1231:Covers divided 137 42 137 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1232:Covers divided 135 42 137 42:=
  byTotal 136 udivided1230 udivided1231
private theorem udivided1233:Covers divided 135 43 137 43:=
  empty_tile (by decide)
private theorem udivided1234:Covers divided 135 42 137 43:=
  byIndex 42 udivided1232 udivided1233
private theorem udivided1235:Covers divided 132 42 137 43:=
  byTotal 134 udivided1227 udivided1234
private theorem udivided1236:Covers divided 132 44 137 45:=
  empty_tile (by decide)
private theorem udivided1237:Covers divided 132 42 137 45:=
  byIndex 43 udivided1235 udivided1236
private theorem udivided1238:Covers divided 138 42 138 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1239:Covers divided 139 42 139 42:=
  empty_tile (by decide)
private theorem udivided1240:Covers divided 138 42 139 42:=
  byTotal 138 udivided1238 udivided1239
private theorem udivided1241:Covers divided 140 42 140 42:=
  empty_tile (by decide)
private theorem udivided1242:Covers divided 138 42 140 42:=
  byTotal 139 udivided1240 udivided1241
private theorem udivided1243:Covers divided 138 43 140 43:=
  empty_tile (by decide)
private theorem udivided1244:Covers divided 138 42 140 43:=
  byIndex 42 udivided1242 udivided1243
private theorem udivided1245:Covers divided 141 42 142 43:=
  empty_tile (by decide)
private theorem udivided1246:Covers divided 138 42 142 43:=
  byTotal 140 udivided1244 udivided1245
private theorem udivided1247:Covers divided 138 44 142 45:=
  empty_tile (by decide)
private theorem udivided1248:Covers divided 138 42 142 45:=
  byIndex 43 udivided1246 udivided1247
private theorem udivided1249:Covers divided 132 42 142 45:=
  byTotal 137 udivided1237 udivided1248
private theorem udivided1250:Covers divided 143 42 153 45:=
  empty_tile (by decide)
private theorem udivided1251:Covers divided 132 42 153 45:=
  byTotal 142 udivided1249 udivided1250
private theorem udivided1252:Covers divided 132 37 153 45:=
  byIndex 41 udivided1216 udivided1251
private theorem udivided1253:Covers divided 154 37 154 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1254:Covers divided 155 37 155 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1255:Covers divided 154 37 155 37:=
  byTotal 154 udivided1253 udivided1254
private theorem udivided1256:Covers divided 156 37 156 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1257:Covers divided 154 37 156 37:=
  byTotal 155 udivided1255 udivided1256
private theorem udivided1258:Covers divided 154 38 154 38:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1259:Covers divided 155 38 155 38:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1260:Covers divided 154 38 155 38:=
  byTotal 154 udivided1258 udivided1259
private theorem udivided1261:Covers divided 156 38 156 38:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1262:Covers divided 154 38 156 38:=
  byTotal 155 udivided1260 udivided1261
private theorem udivided1263:Covers divided 154 37 156 38:=
  byIndex 37 udivided1257 udivided1262
private theorem udivided1264:Covers divided 157 37 157 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1265:Covers divided 158 37 158 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1266:Covers divided 157 37 158 37:=
  byTotal 157 udivided1264 udivided1265
private theorem udivided1267:Covers divided 159 37 159 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1268:Covers divided 157 37 159 37:=
  byTotal 158 udivided1266 udivided1267
private theorem udivided1269:Covers divided 157 38 157 38:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1270:Covers divided 158 38 158 38:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1271:Covers divided 157 38 158 38:=
  byTotal 157 udivided1269 udivided1270
private theorem udivided1272:Covers divided 159 38 159 38:=
  empty_tile (by decide)
private theorem udivided1273:Covers divided 157 38 159 38:=
  byTotal 158 udivided1271 udivided1272
private theorem udivided1274:Covers divided 157 37 159 38:=
  byIndex 37 udivided1268 udivided1273
private theorem udivided1275:Covers divided 154 37 159 38:=
  byTotal 156 udivided1263 udivided1274
private theorem udivided1276:Covers divided 154 39 159 39:=
  empty_tile (by decide)
private theorem udivided1277:Covers divided 154 37 159 39:=
  byIndex 38 udivided1275 udivided1276
private theorem udivided1278:Covers divided 160 37 160 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1279:Covers divided 161 37 161 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1280:Covers divided 160 37 161 37:=
  byTotal 160 udivided1278 udivided1279
private theorem udivided1281:Covers divided 162 37 162 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1282:Covers divided 160 37 162 37:=
  byTotal 161 udivided1280 udivided1281
private theorem udivided1283:Covers divided 160 38 162 38:=
  empty_tile (by decide)
private theorem udivided1284:Covers divided 160 37 162 38:=
  byIndex 37 udivided1282 udivided1283
private theorem udivided1285:Covers divided 163 37 163 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1286:Covers divided 164 37 164 37:=
  empty_tile (by decide)
private theorem udivided1287:Covers divided 163 37 164 37:=
  byTotal 163 udivided1285 udivided1286
private theorem udivided1288:Covers divided 163 38 164 38:=
  empty_tile (by decide)
private theorem udivided1289:Covers divided 163 37 164 38:=
  byIndex 37 udivided1287 udivided1288
private theorem udivided1290:Covers divided 160 37 164 38:=
  byTotal 162 udivided1284 udivided1289
private theorem udivided1291:Covers divided 160 39 164 39:=
  empty_tile (by decide)
private theorem udivided1292:Covers divided 160 37 164 39:=
  byIndex 38 udivided1290 udivided1291
private theorem udivided1293:Covers divided 154 37 164 39:=
  byTotal 159 udivided1277 udivided1292
private theorem udivided1294:Covers divided 154 40 164 41:=
  empty_tile (by decide)
private theorem udivided1295:Covers divided 154 37 164 41:=
  byIndex 39 udivided1293 udivided1294
private theorem udivided1296:Covers divided 165 37 174 41:=
  empty_tile (by decide)
private theorem udivided1297:Covers divided 154 37 174 41:=
  byTotal 164 udivided1295 udivided1296
private theorem udivided1298:Covers divided 154 42 174 45:=
  empty_tile (by decide)
private theorem udivided1299:Covers divided 154 37 174 45:=
  byIndex 41 udivided1297 udivided1298
private theorem udivided1300:Covers divided 132 37 174 45:=
  byTotal 153 udivided1252 udivided1299
private theorem udivided1301:Covers divided 132 46 174 53:=
  empty_tile (by decide)
private theorem udivided1302:Covers divided 132 37 174 53:=
  byIndex 45 udivided1300 udivided1301
private theorem udivided1303:Covers divided 88 37 174 53:=
  byTotal 131 udivided1089 udivided1302
private theorem udivided1304:Covers divided 88 54 174 69:=
  empty_tile (by decide)
private theorem udivided1305:Covers divided 88 37 174 69:=
  byIndex 53 udivided1303 udivided1304
private theorem udivided1306:Covers divided 1 37 174 69:=
  byTotal 87 udivided714 udivided1305
private theorem udivided1307:Covers divided 1 3 174 69:=
  byIndex 36 udivided633 udivided1306
private theorem udivided1308:Covers divided 175 3 218 11:=
  checked 160 48231166328138606 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1309:Covers divided 175 12 196 19:=
  checked 181 139487694615493477 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1310:Covers divided 197 12 218 15:=
  checked 189 99115369762911202 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1311:Covers divided 197 16 218 19:=
  checked 195 143676501799707372 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1312:Covers divided 197 12 218 19:=
  byIndex 15 udivided1310 udivided1311
private theorem udivided1313:Covers divided 175 12 218 19:=
  byTotal 196 udivided1309 udivided1312
private theorem udivided1314:Covers divided 175 3 218 19:=
  byIndex 11 udivided1308 udivided1313
private theorem udivided1315:Covers divided 219 3 261 11:=
  checked 181 50906958491466533 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1316:Covers divided 219 12 240 15:=
  checked 195 105636738364548675 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1317:Covers divided 219 16 240 19:=
  checked 200 154025213449389807 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1318:Covers divided 219 12 240 19:=
  byIndex 15 udivided1316 udivided1317
private theorem udivided1319:Covers divided 241 12 261 15:=
  checked 200 111904078828745432 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1320:Covers divided 241 16 261 19:=
  extraCheck 136824580888977919 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1321:Covers divided 241 12 261 19:=
  byIndex 15 udivided1319 udivided1320
private theorem udivided1322:Covers divided 219 12 261 19:=
  byTotal 240 udivided1318 udivided1321
private theorem udivided1323:Covers divided 219 3 261 19:=
  byIndex 11 udivided1315 udivided1322
private theorem udivided1324:Covers divided 175 3 261 19:=
  byTotal 218 udivided1314 udivided1323
private theorem udivided1325:Covers divided 175 20 185 22:=
  checked 194 166696740569307371 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1326:Covers divided 175 23 185 24:=
  checked 198 207225009003667168 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1327:Covers divided 175 20 185 24:=
  byIndex 22 udivided1325 udivided1326
private theorem udivided1328:Covers divided 186 20 196 22:=
  checked 197 173742093699270072 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1329:Covers divided 186 23 196 24:=
  checked 200 217120303219307568 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1330:Covers divided 186 20 196 24:=
  byIndex 22 udivided1328 udivided1329
private theorem udivided1331:Covers divided 175 20 196 24:=
  byTotal 185 udivided1327 udivided1330
private theorem udivided1332:Covers divided 175 25 180 26:=
  checked 200 210781495999550465 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1333:Covers divided 175 27 180 28:=
  extraCheck 212237950207503534 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1334:Covers divided 175 25 180 28:=
  byIndex 26 udivided1332 udivided1333
private theorem udivided1335:Covers divided 181 25 185 26:=
  checked 202 214360642949878111 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1336:Covers divided 181 27 185 28:=
  extraCheck 218019148451262242 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1337:Covers divided 181 25 185 28:=
  byIndex 26 udivided1335 udivided1336
private theorem udivided1338:Covers divided 175 25 185 28:=
  byTotal 180 udivided1334 udivided1337
private theorem udivided1339:Covers divided 186 25 196 28:=
  extraCheck 230737784587531402 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1340:Covers divided 175 25 196 28:=
  byTotal 185 udivided1338 udivided1339
private theorem udivided1341:Covers divided 175 20 196 28:=
  byIndex 24 udivided1331 udivided1340
private theorem udivided1342:Covers divided 197 20 207 22:=
  checked 200 180572867546086702 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1343:Covers divided 197 23 207 24:=
  extraCheck 187288475986274208 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1344:Covers divided 197 20 207 24:=
  byIndex 22 udivided1342 udivided1343
private theorem udivided1345:Covers divided 208 20 218 22:=
  checked 202 188139415253767671 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1346:Covers divided 208 23 218 24:=
  extraCheck 197096870087886214 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1347:Covers divided 208 20 218 24:=
  byIndex 22 udivided1345 udivided1346
private theorem udivided1348:Covers divided 197 20 218 24:=
  byTotal 207 udivided1344 udivided1347
private theorem udivided1349:Covers divided 197 25 202 28:=
  extraCheck 237675222480041852 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1350:Covers divided 203 25 207 28:=
  extraCheck 243456420723800561 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1351:Covers divided 197 25 207 28:=
  byTotal 202 udivided1349 udivided1350
private theorem udivided1352:Covers divided 208 25 213 26:=
  extraCheck 203349054206082313 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1353:Covers divided 208 27 213 28:=
  extraCheck 250393858616311011 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1354:Covers divided 208 25 213 28:=
  byIndex 26 udivided1352 udivided1353
private theorem udivided1355:Covers divided 214 25 218 26:=
  extraCheck 208053673438921742 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1356:Covers divided 214 27 218 28:=
  empty_tile (by decide)
private theorem udivided1357:Covers divided 214 25 218 28:=
  byIndex 26 udivided1355 udivided1356
private theorem udivided1358:Covers divided 208 25 218 28:=
  byTotal 213 udivided1354 udivided1357
private theorem udivided1359:Covers divided 197 25 218 28:=
  byTotal 207 udivided1351 udivided1358
private theorem udivided1360:Covers divided 197 20 218 28:=
  byIndex 24 udivided1348 udivided1359
private theorem udivided1361:Covers divided 175 20 218 28:=
  byTotal 196 udivided1341 udivided1360
private theorem udivided1362:Covers divided 175 29 180 30:=
  extraCheck 256347138452164013 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1363:Covers divided 175 31 180 32:=
  extraCheck 267807133133513903 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1364:Covers divided 175 29 180 32:=
  byIndex 30 udivided1362 udivided1363
private theorem udivided1365:Covers divided 181 29 185 30:=
  extraCheck 263313276408076580 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1366:Covers divided 181 31 185 32:=
  extraCheck 275081449767693189 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1367:Covers divided 181 29 185 32:=
  byIndex 30 udivided1365 udivided1366
private theorem udivided1368:Covers divided 175 29 185 32:=
  byTotal 180 udivided1364 udivided1367
private theorem udivided1369:Covers divided 186 29 188 30:=
  extraCheck 267492959181624121 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1370:Covers divided 189 29 191 29:=
  extraCheck 230395620194493168 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1371:Covers divided 189 30 191 30:=
  extraCheck 271672641955171662 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1372:Covers divided 189 29 191 30:=
  byIndex 29 udivided1370 udivided1371
private theorem udivided1373:Covers divided 186 29 191 30:=
  byTotal 188 udivided1369 udivided1372
private theorem udivided1374:Covers divided 186 31 191 32:=
  extraCheck 283810629728708333 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1375:Covers divided 186 29 191 32:=
  byIndex 30 udivided1373 udivided1374
private theorem udivided1376:Covers divided 192 29 194 29:=
  extraCheck 233947504684122588 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1377:Covers divided 192 30 194 30:=
  extraCheck 275852324728719202 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1378:Covers divided 192 29 194 30:=
  byIndex 29 udivided1376 udivided1377
private theorem udivided1379:Covers divided 195 29 196 29:=
  extraCheck 236315427677208868 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1380:Covers divided 195 30 196 30:=
  extraCheck 278638779911084229 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1381:Covers divided 195 29 196 30:=
  byIndex 29 udivided1379 udivided1380
private theorem udivided1382:Covers divided 192 29 196 30:=
  byTotal 194 udivided1378 udivided1381
private theorem udivided1383:Covers divided 192 31 194 31:=
  extraCheck 282013772218967553 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1384:Covers divided 192 32 194 32:=
  empty_tile (by decide)
private theorem udivided1385:Covers divided 192 31 194 32:=
  byIndex 31 udivided1383 udivided1384
private theorem udivided1386:Covers divided 195 31 196 32:=
  empty_tile (by decide)
private theorem udivided1387:Covers divided 192 31 196 32:=
  byTotal 194 udivided1385 udivided1386
private theorem udivided1388:Covers divided 192 29 196 32:=
  byIndex 30 udivided1382 udivided1387
private theorem udivided1389:Covers divided 186 29 196 32:=
  byTotal 191 udivided1375 udivided1388
private theorem udivided1390:Covers divided 175 29 196 32:=
  byTotal 185 udivided1368 udivided1389
private theorem udivided1391:Covers divided 175 33 175 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1392:Covers divided 176 33 176 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1393:Covers divided 175 33 176 33:=
  byTotal 175 udivided1391 udivided1392
private theorem udivided1394:Covers divided 177 33 177 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1395:Covers divided 175 33 177 33:=
  byTotal 176 udivided1393 udivided1394
private theorem udivided1396:Covers divided 175 34 175 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1397:Covers divided 176 34 176 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1398:Covers divided 175 34 176 34:=
  byTotal 175 udivided1396 udivided1397
private theorem udivided1399:Covers divided 177 34 177 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1400:Covers divided 175 34 177 34:=
  byTotal 176 udivided1398 udivided1399
private theorem udivided1401:Covers divided 175 33 177 34:=
  byIndex 33 udivided1395 udivided1400
private theorem udivided1402:Covers divided 178 33 178 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1403:Covers divided 179 33 179 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1404:Covers divided 178 33 179 33:=
  byTotal 178 udivided1402 udivided1403
private theorem udivided1405:Covers divided 180 33 180 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1406:Covers divided 178 33 180 33:=
  byTotal 179 udivided1404 udivided1405
private theorem udivided1407:Covers divided 178 34 178 34:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1408:Covers divided 179 34 179 34:=
  empty_tile (by decide)
private theorem udivided1409:Covers divided 178 34 179 34:=
  byTotal 178 udivided1407 udivided1408
private theorem udivided1410:Covers divided 180 34 180 34:=
  empty_tile (by decide)
private theorem udivided1411:Covers divided 178 34 180 34:=
  byTotal 179 udivided1409 udivided1410
private theorem udivided1412:Covers divided 178 33 180 34:=
  byIndex 33 udivided1406 udivided1411
private theorem udivided1413:Covers divided 175 33 180 34:=
  byTotal 177 udivided1401 udivided1412
private theorem udivided1414:Covers divided 175 35 180 36:=
  empty_tile (by decide)
private theorem udivided1415:Covers divided 175 33 180 36:=
  byIndex 34 udivided1413 udivided1414
private theorem udivided1416:Covers divided 181 33 181 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1417:Covers divided 182 33 182 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1418:Covers divided 181 33 182 33:=
  byTotal 181 udivided1416 udivided1417
private theorem udivided1419:Covers divided 183 33 183 33:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1420:Covers divided 181 33 183 33:=
  byTotal 182 udivided1418 udivided1419
private theorem udivided1421:Covers divided 181 34 183 34:=
  empty_tile (by decide)
private theorem udivided1422:Covers divided 181 33 183 34:=
  byIndex 33 udivided1420 udivided1421
private theorem udivided1423:Covers divided 184 33 185 34:=
  empty_tile (by decide)
private theorem udivided1424:Covers divided 181 33 185 34:=
  byTotal 183 udivided1422 udivided1423
private theorem udivided1425:Covers divided 181 35 185 36:=
  empty_tile (by decide)
private theorem udivided1426:Covers divided 181 33 185 36:=
  byIndex 34 udivided1424 udivided1425
private theorem udivided1427:Covers divided 175 33 185 36:=
  byTotal 180 udivided1415 udivided1426
private theorem udivided1428:Covers divided 186 33 196 36:=
  empty_tile (by decide)
private theorem udivided1429:Covers divided 175 33 196 36:=
  byTotal 185 udivided1427 udivided1428
private theorem udivided1430:Covers divided 175 29 196 36:=
  byIndex 32 udivided1390 udivided1429
private theorem udivided1431:Covers divided 197 29 199 29:=
  extraCheck 239867312166838288 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1432:Covers divided 197 30 197 30:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1433:Covers divided 198 30 198 30:=
  separate91 rfl (by unfold ridge91;decide)
private theorem udivided1434:Covers divided 197 30 198 30:=
  byTotal 197 udivided1432 udivided1433
private theorem udivided1435:Covers divided 199 30 199 30:=
  empty_tile (by decide)
private theorem udivided1436:Covers divided 197 30 199 30:=
  byTotal 198 udivided1434 udivided1435
private theorem udivided1437:Covers divided 197 29 199 30:=
  byIndex 29 udivided1431 udivided1436
private theorem udivided1438:Covers divided 200 29 202 29:=
  extraCheck 243419196656467707 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1439:Covers divided 200 30 202 30:=
  empty_tile (by decide)
private theorem udivided1440:Covers divided 200 29 202 30:=
  byIndex 29 udivided1438 udivided1439
private theorem udivided1441:Covers divided 197 29 202 30:=
  byTotal 199 udivided1437 udivided1440
private theorem udivided1442:Covers divided 197 31 202 32:=
  empty_tile (by decide)
private theorem udivided1443:Covers divided 197 29 202 32:=
  byIndex 30 udivided1441 udivided1442
private theorem udivided1444:Covers divided 203 29 205 29:=
  extraCheck 246971081146097127 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1445:Covers divided 203 30 205 30:=
  empty_tile (by decide)
private theorem udivided1446:Covers divided 203 29 205 30:=
  byIndex 29 udivided1444 udivided1445
private theorem udivided1447:Covers divided 206 29 207 30:=
  empty_tile (by decide)
private theorem udivided1448:Covers divided 203 29 207 30:=
  byTotal 205 udivided1446 udivided1447
private theorem udivided1449:Covers divided 203 31 207 32:=
  empty_tile (by decide)
private theorem udivided1450:Covers divided 203 29 207 32:=
  byIndex 30 udivided1448 udivided1449
private theorem udivided1451:Covers divided 197 29 207 32:=
  byTotal 202 udivided1443 udivided1450
private theorem udivided1452:Covers divided 208 29 218 32:=
  empty_tile (by decide)
private theorem udivided1453:Covers divided 197 29 218 32:=
  byTotal 207 udivided1451 udivided1452
private theorem udivided1454:Covers divided 197 33 218 36:=
  empty_tile (by decide)
private theorem udivided1455:Covers divided 197 29 218 36:=
  byIndex 32 udivided1453 udivided1454
private theorem udivided1456:Covers divided 175 29 218 36:=
  byTotal 196 udivided1430 udivided1455
private theorem udivided1457:Covers divided 175 20 218 36:=
  byIndex 28 udivided1361 udivided1456
private theorem udivided1458:Covers divided 219 20 229 24:=
  extraCheck 206905264189498219 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1459:Covers divided 230 20 240 22:=
  extraCheck 170844485864486054 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1460:Covers divided 230 23 240 24:=
  extraCheck 216713658291110224 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1461:Covers divided 230 20 240 24:=
  byIndex 22 udivided1459 udivided1460
private theorem udivided1462:Covers divided 219 20 240 24:=
  byTotal 229 udivided1458 udivided1461
private theorem udivided1463:Covers divided 219 25 224 26:=
  extraCheck 213699216518329057 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1464:Covers divided 219 27 224 28:=
  empty_tile (by decide)
private theorem udivided1465:Covers divided 219 25 224 28:=
  byIndex 26 udivided1463 udivided1464
private theorem udivided1466:Covers divided 225 25 229 28:=
  empty_tile (by decide)
private theorem udivided1467:Covers divided 219 25 229 28:=
  byTotal 224 udivided1465 udivided1466
private theorem udivided1468:Covers divided 230 25 240 28:=
  empty_tile (by decide)
private theorem udivided1469:Covers divided 219 25 240 28:=
  byTotal 229 udivided1467 udivided1468
private theorem udivided1470:Covers divided 219 20 240 28:=
  byIndex 24 udivided1462 udivided1469
private theorem udivided1471:Covers divided 241 20 251 22:=
  extraCheck 178590912125567740 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1472:Covers divided 241 23 251 24:=
  empty_tile (by decide)
private theorem udivided1473:Covers divided 241 20 251 24:=
  byIndex 22 udivided1471 udivided1472
private theorem udivided1474:Covers divided 252 20 261 24:=
  empty_tile (by decide)
private theorem udivided1475:Covers divided 241 20 261 24:=
  byTotal 251 udivided1473 udivided1474
private theorem udivided1476:Covers divided 241 25 261 28:=
  empty_tile (by decide)
private theorem udivided1477:Covers divided 241 20 261 28:=
  byIndex 24 udivided1475 udivided1476
private theorem udivided1478:Covers divided 219 20 261 28:=
  byTotal 240 udivided1470 udivided1477
private theorem udivided1479:Covers divided 219 29 261 36:=
  empty_tile (by decide)
private theorem udivided1480:Covers divided 219 20 261 36:=
  byIndex 28 udivided1478 udivided1479
private theorem udivided1481:Covers divided 175 20 261 36:=
  byTotal 218 udivided1457 udivided1480
private theorem udivided1482:Covers divided 175 3 261 36:=
  byIndex 19 udivided1324 udivided1481
private theorem udivided1483:Covers divided 262 3 305 11:=
  checked 195 55131330208826217 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1484:Covers divided 262 12 305 19:=
  extraCheck 159704902083882288 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1485:Covers divided 262 3 305 19:=
  byIndex 11 udivided1483 udivided1484
private theorem udivided1486:Covers divided 306 3 348 11:=
  extraCheck 50101082564555666 rfl (by decide) (by unfold Allows; decide)
private theorem udivided1487:Covers divided 306 12 348 19:=
  empty_tile (by decide)
private theorem udivided1488:Covers divided 306 3 348 19:=
  byIndex 11 udivided1486 udivided1487
private theorem udivided1489:Covers divided 262 3 348 19:=
  byTotal 305 udivided1485 udivided1488
private theorem udivided1490:Covers divided 262 20 348 36:=
  empty_tile (by decide)
private theorem udivided1491:Covers divided 262 3 348 36:=
  byIndex 19 udivided1489 udivided1490
private theorem udivided1492:Covers divided 175 3 348 36:=
  byTotal 261 udivided1482 udivided1491
private theorem udivided1493:Covers divided 175 37 348 69:=
  empty_tile (by decide)
private theorem udivided1494:Covers divided 175 3 348 69:=
  byIndex 36 udivided1492 udivided1493
private theorem udivided1495:Covers divided 1 3 348 69:=
  byTotal 174 udivided1307 udivided1494
private theorem ldivided1:LowCovers divided 1 2 87 35:=
  checkedLow 9614557469891361 rfl (by unfold Allows; decide)
private theorem ldivided2:LowCovers divided 88 2 174 35:=
  checkedLow 21556401128957094 rfl (by unfold Allows; decide)
private theorem ldivided3:LowCovers divided 1 2 174 35:=
  lowTotal 87 ldivided1 ldivided2
private theorem ldivided4:LowCovers divided 1 36 174 69:=
  checkedLow 77498236872662193 rfl (by unfold Allows; decide)
private theorem ldivided5:LowCovers divided 1 2 174 69:=
  lowIndex 35 ldivided3 ldivided4
private theorem ldivided6:LowCovers divided 175 2 348 35:=
  checkedLow 45440088447088560 rfl (by unfold Allows; decide)
private theorem ldivided7:LowCovers divided 175 36 348 69:=
  lowEmpty (by decide)
private theorem ldivided8:LowCovers divided 175 2 348 69:=
  lowIndex 35 ldivided6 ldivided7
private theorem ldivided9:LowCovers divided 1 2 348 69:=
  lowTotal 174 ldivided5 ldivided8
theorem divided_cert:Certified divided ∧ LowCertified divided:=
  ⟨udivided1495,ldivided9⟩


private theorem utilted1:Covers tilted 1 3 11 7:=
  checked 14 15078995830148269 rfl (by decide) (by unfold Allows; decide)
private theorem utilted2:Covers tilted 12 3 22 5:=
  checked 14 7646343994121629 rfl (by decide) (by unfold Allows; decide)
private theorem utilted3:Covers tilted 12 6 22 7:=
  checked 14 29971838057252509 rfl (by decide) (by unfold Allows; decide)
private theorem utilted4:Covers tilted 12 3 22 7:=
  byIndex 5 utilted2 utilted3
private theorem utilted5:Covers tilted 1 3 22 7:=
  byTotal 11 utilted1 utilted4
private theorem utilted6:Covers tilted 1 8 11 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem utilted7:Covers tilted 12 8 17 11:=
  checked 14 55582153891425120 rfl (by decide) (by unfold Allows; decide)
private theorem utilted8:Covers tilted 18 8 20 9:=
  checked 14 56771926804189069 rfl (by decide) (by unfold Allows; decide)
private theorem utilted9:Covers tilted 21 8 22 9:=
  checked 14 62267026796346610 rfl (by decide) (by unfold Allows; decide)
private theorem utilted10:Covers tilted 18 8 22 9:=
  byTotal 20 utilted8 utilted9
private theorem utilted11:Covers tilted 18 10 20 10:=
  checked 15 55824531650111780 rfl (by decide) (by unfold Allows; decide)
private theorem utilted12:Covers tilted 18 11 20 11:=
  checked 14 65027051341509360 rfl (by decide) (by unfold Allows; decide)
private theorem utilted13:Covers tilted 18 10 20 11:=
  byIndex 10 utilted11 utilted12
private theorem utilted14:Covers tilted 21 10 22 10:=
  checked 15 61229060034043060 rfl (by decide) (by unfold Allows; decide)
private theorem utilted15:Covers tilted 21 11 22 11:=
  checked 14 71323649641565520 rfl (by decide) (by unfold Allows; decide)
private theorem utilted16:Covers tilted 21 10 22 11:=
  byIndex 10 utilted14 utilted15
private theorem utilted17:Covers tilted 18 10 22 11:=
  byTotal 20 utilted13 utilted16
private theorem utilted18:Covers tilted 18 8 22 11:=
  byIndex 9 utilted10 utilted17
private theorem utilted19:Covers tilted 12 8 22 11:=
  byTotal 17 utilted7 utilted18
private theorem utilted20:Covers tilted 1 8 22 11:=
  byTotal 11 utilted6 utilted19
private theorem utilted21:Covers tilted 1 3 22 11:=
  byIndex 7 utilted5 utilted20
private theorem utilted22:Covers tilted 23 3 33 5:=
  checked 14 11531449353607309 rfl (by decide) (by unfold Allows; decide)
private theorem utilted23:Covers tilted 23 6 33 7:=
  checked 14 44864680284356749 rfl (by decide) (by unfold Allows; decide)
private theorem utilted24:Covers tilted 23 3 33 7:=
  byIndex 5 utilted22 utilted23
private theorem utilted25:Covers tilted 34 3 44 5:=
  checked 14 15416554713092989 rfl (by decide) (by unfold Allows; decide)
private theorem utilted26:Covers tilted 34 6 44 7:=
  checked 14 59757522511460989 rfl (by decide) (by unfold Allows; decide)
private theorem utilted27:Covers tilted 34 3 44 7:=
  byIndex 5 utilted25 utilted26
private theorem utilted28:Covers tilted 23 3 44 7:=
  byTotal 33 utilted24 utilted27
private theorem utilted29:Covers tilted 23 8 25 8:=
  checked 14 37300528511421425 rfl (by decide) (by unfold Allows; decide)
private theorem utilted30:Covers tilted 23 9 25 9:=
  checked 15 64633870385867680 rfl (by decide) (by unfold Allows; decide)
private theorem utilted31:Covers tilted 23 8 25 9:=
  byIndex 8 utilted29 utilted30
private theorem utilted32:Covers tilted 26 8 28 8:=
  checked 14 41759843532873556 rfl (by decide) (by unfold Allows; decide)
private theorem utilted33:Covers tilted 26 9 28 9:=
  checked 15 72189632875084300 rfl (by decide) (by unfold Allows; decide)
private theorem utilted34:Covers tilted 26 8 28 9:=
  byIndex 8 utilted32 utilted33
private theorem utilted35:Covers tilted 23 8 28 9:=
  byTotal 25 utilted31 utilted34
private theorem utilted36:Covers tilted 23 10 25 10:=
  checked 15 69335852609939980 rfl (by decide) (by unfold Allows; decide)
private theorem utilted37:Covers tilted 23 11 25 11:=
  checked 14 80768547091649760 rfl (by decide) (by unfold Allows; decide)
private theorem utilted38:Covers tilted 23 10 25 11:=
  byIndex 10 utilted36 utilted37
private theorem utilted39:Covers tilted 26 10 28 10:=
  checked 15 77442645185836900 rfl (by decide) (by unfold Allows; decide)
private theorem utilted40:Covers tilted 26 11 28 11:=
  checked 15 82695657496589500 rfl (by decide) (by unfold Allows; decide)
private theorem utilted41:Covers tilted 26 10 28 11:=
  byIndex 10 utilted39 utilted40
private theorem utilted42:Covers tilted 23 10 28 11:=
  byTotal 25 utilted38 utilted41
private theorem utilted43:Covers tilted 23 8 28 11:=
  byIndex 9 utilted35 utilted42
private theorem utilted44:Covers tilted 29 8 31 8:=
  checked 14 46219158554325687 rfl (by decide) (by unfold Allows; decide)
private theorem utilted45:Covers tilted 29 9 29 9:=
  checked 15 74708220371489840 rfl (by decide) (by unfold Allows; decide)
private theorem utilted46:Covers tilted 30 9 30 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted47:Covers tilted 29 9 30 9:=
  byTotal 29 utilted45 utilted46
private theorem utilted48:Covers tilted 31 9 31 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted49:Covers tilted 29 9 31 9:=
  byTotal 30 utilted47 utilted48
private theorem utilted50:Covers tilted 29 8 31 9:=
  byIndex 8 utilted44 utilted49
private theorem utilted51:Covers tilted 32 8 33 8:=
  checked 14 49192035235293774 rfl (by decide) (by unfold Allows; decide)
private theorem utilted52:Covers tilted 32 9 32 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted53:Covers tilted 33 9 33 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted54:Covers tilted 32 9 33 9:=
  byTotal 32 utilted52 utilted53
private theorem utilted55:Covers tilted 32 8 33 9:=
  byIndex 8 utilted51 utilted54
private theorem utilted56:Covers tilted 29 8 33 9:=
  byTotal 31 utilted50 utilted55
private theorem utilted57:Covers tilted 29 10 29 10:=
  checked 15 80144909377802540 rfl (by decide) (by unfold Allows; decide)
private theorem utilted58:Covers tilted 30 10 30 10:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted59:Covers tilted 29 10 30 10:=
  byTotal 29 utilted57 utilted58
private theorem utilted60:Covers tilted 31 10 31 10:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted61:Covers tilted 29 10 31 10:=
  byTotal 30 utilted59 utilted60
private theorem utilted62:Covers tilted 29 11 31 11:=
  checked 24 52201988662380982 rfl (by decide) (by unfold Allows; decide)
private theorem utilted63:Covers tilted 29 10 31 11:=
  byIndex 10 utilted61 utilted62
private theorem utilted64:Covers tilted 32 10 33 10:=
  checked 18 72763172916532080 rfl (by decide) (by unfold Allows; decide)
private theorem utilted65:Covers tilted 32 11 33 11:=
  checked 32 40189804938297186 rfl (by decide) (by unfold Allows; decide)
private theorem utilted66:Covers tilted 32 10 33 11:=
  byIndex 10 utilted64 utilted65
private theorem utilted67:Covers tilted 29 10 33 11:=
  byTotal 31 utilted63 utilted66
private theorem utilted68:Covers tilted 29 8 33 11:=
  byIndex 9 utilted56 utilted67
private theorem utilted69:Covers tilted 23 8 33 11:=
  byTotal 28 utilted43 utilted68
private theorem utilted70:Covers tilted 34 8 36 8:=
  checked 14 53651350256745905 rfl (by decide) (by unfold Allows; decide)
private theorem utilted71:Covers tilted 34 9 34 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted72:Covers tilted 35 9 35 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted73:Covers tilted 34 9 35 9:=
  byTotal 34 utilted71 utilted72
private theorem utilted74:Covers tilted 36 9 36 9:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted75:Covers tilted 34 9 36 9:=
  byTotal 35 utilted73 utilted74
private theorem utilted76:Covers tilted 34 8 36 9:=
  byIndex 8 utilted70 utilted75
private theorem utilted77:Covers tilted 37 8 39 8:=
  checked 14 58110665278198036 rfl (by decide) (by unfold Allows; decide)
private theorem utilted78:Covers tilted 37 9 39 9:=
  checked 18 79915276268436192 rfl (by decide) (by unfold Allows; decide)
private theorem utilted79:Covers tilted 37 8 39 9:=
  byIndex 8 utilted77 utilted78
private theorem utilted80:Covers tilted 34 8 39 9:=
  byTotal 36 utilted76 utilted79
private theorem utilted81:Covers tilted 34 10 36 10:=
  checked 24 56606147840892582 rfl (by decide) (by unfold Allows; decide)
private theorem utilted82:Covers tilted 34 11 36 11:=
  checked 37 37335241622398383 rfl (by decide) (by unfold Allows; decide)
private theorem utilted83:Covers tilted 34 10 36 11:=
  byIndex 10 utilted81 utilted82
private theorem utilted84:Covers tilted 37 10 39 10:=
  checked 32 44345193640327837 rfl (by decide) (by unfold Allows; decide)
private theorem utilted85:Covers tilted 37 11 39 11:=
  checked 45 32697430645535040 rfl (by decide) (by unfold Allows; decide)
private theorem utilted86:Covers tilted 37 10 39 11:=
  byIndex 10 utilted84 utilted85
private theorem utilted87:Covers tilted 34 10 39 11:=
  byTotal 36 utilted83 utilted86
private theorem utilted88:Covers tilted 34 8 39 11:=
  byIndex 9 utilted80 utilted87
private theorem utilted89:Covers tilted 40 8 42 8:=
  checked 14 62569980299650167 rfl (by decide) (by unfold Allows; decide)
private theorem utilted90:Covers tilted 40 9 42 9:=
  checked 26 56060795386832274 rfl (by decide) (by unfold Allows; decide)
private theorem utilted91:Covers tilted 40 8 42 9:=
  byIndex 8 utilted89 utilted90
private theorem utilted92:Covers tilted 43 8 44 9:=
  checked 21 74991355211715293 rfl (by decide) (by unfold Allows; decide)
private theorem utilted93:Covers tilted 40 8 44 9:=
  byTotal 42 utilted91 utilted92
private theorem utilted94:Covers tilted 40 10 42 10:=
  checked 40 37386273688655954 rfl (by decide) (by unfold Allows; decide)
private theorem utilted95:Covers tilted 40 11 42 11:=
  checked 52 30146652225783639 rfl (by decide) (by unfold Allows; decide)
private theorem utilted96:Covers tilted 40 10 42 11:=
  byIndex 10 utilted94 utilted95
private theorem utilted97:Covers tilted 43 10 44 10:=
  checked 47 32912419706532856 rfl (by decide) (by unfold Allows; decide)
private theorem utilted98:Covers tilted 43 11 44 11:=
  checked 59 27615152506500287 rfl (by decide) (by unfold Allows; decide)
private theorem utilted99:Covers tilted 43 10 44 11:=
  byIndex 10 utilted97 utilted98
private theorem utilted100:Covers tilted 40 10 44 11:=
  byTotal 42 utilted96 utilted99
private theorem utilted101:Covers tilted 40 8 44 11:=
  byIndex 9 utilted93 utilted100
private theorem utilted102:Covers tilted 34 8 44 11:=
  byTotal 39 utilted88 utilted101
private theorem utilted103:Covers tilted 23 8 44 11:=
  byTotal 33 utilted69 utilted102
private theorem utilted104:Covers tilted 23 3 44 11:=
  byIndex 7 utilted28 utilted103
private theorem utilted105:Covers tilted 1 3 44 11:=
  byTotal 22 utilted21 utilted104
private theorem utilted106:Covers tilted 1 12 6 13:=
  checked 15 63843206867615140 rfl (by decide) (by unfold Allows; decide)
private theorem utilted107:Covers tilted 1 14 3 15:=
  empty_tile (by decide)
private theorem utilted108:Covers tilted 4 14 6 14:=
  checked 15 67957887274900440 rfl (by decide) (by unfold Allows; decide)
private theorem utilted109:Covers tilted 4 15 4 15:=
  empty_tile (by decide)
private theorem utilted110:Covers tilted 5 15 5 15:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted111:Covers tilted 4 15 5 15:=
  byTotal 4 utilted109 utilted110
private theorem utilted112:Covers tilted 6 15 6 15:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted113:Covers tilted 4 15 6 15:=
  byTotal 5 utilted111 utilted112
private theorem utilted114:Covers tilted 4 14 6 15:=
  byIndex 14 utilted108 utilted113
private theorem utilted115:Covers tilted 1 14 6 15:=
  byTotal 3 utilted107 utilted114
private theorem utilted116:Covers tilted 1 12 6 15:=
  byIndex 13 utilted106 utilted115
private theorem utilted117:Covers tilted 7 12 11 13:=
  checked 15 71306418400902540 rfl (by decide) (by unfold Allows; decide)
private theorem utilted118:Covers tilted 7 14 9 14:=
  checked 15 72435814194872880 rfl (by decide) (by unfold Allows; decide)
private theorem utilted119:Covers tilted 7 15 7 15:=
  checked 18 90399508417951168 rfl (by decide) (by unfold Allows; decide)
private theorem utilted120:Covers tilted 8 15 8 15:=
  checked 21 76887624690959760 rfl (by decide) (by unfold Allows; decide)
private theorem utilted121:Covers tilted 7 15 8 15:=
  byTotal 7 utilted119 utilted120
private theorem utilted122:Covers tilted 9 15 9 15:=
  checked 24 67236279171680182 rfl (by decide) (by unfold Allows; decide)
private theorem utilted123:Covers tilted 7 15 9 15:=
  byTotal 8 utilted121 utilted122
private theorem utilted124:Covers tilted 7 14 9 15:=
  byIndex 14 utilted118 utilted123
private theorem utilted125:Covers tilted 10 14 11 14:=
  checked 15 75421098808187840 rfl (by decide) (by unfold Allows; decide)
private theorem utilted126:Covers tilted 10 15 11 15:=
  checked 26 63823091258317398 rfl (by decide) (by unfold Allows; decide)
private theorem utilted127:Covers tilted 10 14 11 15:=
  byIndex 14 utilted125 utilted126
private theorem utilted128:Covers tilted 7 14 11 15:=
  byTotal 9 utilted124 utilted127
private theorem utilted129:Covers tilted 7 12 11 15:=
  byIndex 13 utilted117 utilted128
private theorem utilted130:Covers tilted 1 12 11 15:=
  byTotal 6 utilted116 utilted129
private theorem utilted131:Covers tilted 12 12 14 13:=
  checked 15 75784345320874980 rfl (by decide) (by unfold Allows; decide)
private theorem utilted132:Covers tilted 15 12 16 12:=
  checked 15 76727562525926080 rfl (by decide) (by unfold Allows; decide)
private theorem utilted133:Covers tilted 17 12 17 12:=
  checked 15 81204771247705880 rfl (by decide) (by unfold Allows; decide)
private theorem utilted134:Covers tilted 15 12 17 12:=
  byTotal 16 utilted132 utilted133
private theorem utilted135:Covers tilted 15 13 17 13:=
  checked 15 85736118657371840 rfl (by decide) (by unfold Allows; decide)
private theorem utilted136:Covers tilted 15 12 17 13:=
  byIndex 12 utilted134 utilted135
private theorem utilted137:Covers tilted 12 12 17 13:=
  byTotal 14 utilted131 utilted136
private theorem utilted138:Covers tilted 12 14 14 14:=
  checked 18 63919220582528224 rfl (by decide) (by unfold Allows; decide)
private theorem utilted139:Covers tilted 12 15 14 15:=
  checked 32 53513274256735332 rfl (by decide) (by unfold Allows; decide)
private theorem utilted140:Covers tilted 12 14 14 15:=
  byIndex 14 utilted138 utilted139
private theorem utilted141:Covers tilted 15 14 17 15:=
  checked 26 71123426432580396 rfl (by decide) (by unfold Allows; decide)
private theorem utilted142:Covers tilted 12 14 17 15:=
  byTotal 14 utilted140 utilted141
private theorem utilted143:Covers tilted 12 12 17 15:=
  byIndex 13 utilted137 utilted142
private theorem utilted144:Covers tilted 18 12 18 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted145:Covers tilted 19 12 19 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted146:Covers tilted 18 12 19 12:=
  byTotal 18 utilted144 utilted145
private theorem utilted147:Covers tilted 20 12 20 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted148:Covers tilted 18 12 20 12:=
  byTotal 19 utilted146 utilted147
private theorem utilted149:Covers tilted 18 13 20 13:=
  checked 21 66603540077677853 rfl (by decide) (by unfold Allows; decide)
private theorem utilted150:Covers tilted 18 12 20 13:=
  byIndex 12 utilted148 utilted149
private theorem utilted151:Covers tilted 21 12 21 12:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted152:Covers tilted 22 12 22 12:=
  checked 18 82872651885283904 rfl (by decide) (by unfold Allows; decide)
private theorem utilted153:Covers tilted 21 12 22 12:=
  byTotal 21 utilted151 utilted152
private theorem utilted154:Covers tilted 21 13 22 13:=
  checked 29 50469894348898495 rfl (by decide) (by unfold Allows; decide)
private theorem utilted155:Covers tilted 21 12 22 13:=
  byIndex 12 utilted153 utilted154
private theorem utilted156:Covers tilted 18 12 22 13:=
  byTotal 20 utilted150 utilted155
private theorem utilted157:Covers tilted 18 14 22 15:=
  checked 35 61943572459982535 rfl (by decide) (by unfold Allows; decide)
private theorem utilted158:Covers tilted 18 12 22 15:=
  byIndex 13 utilted156 utilted157
private theorem utilted159:Covers tilted 12 12 22 15:=
  byTotal 17 utilted143 utilted158
private theorem utilted160:Covers tilted 1 12 22 15:=
  byTotal 11 utilted130 utilted159
private theorem utilted161:Covers tilted 1 16 3 17:=
  empty_tile (by decide)
private theorem utilted162:Covers tilted 4 16 6 17:=
  checked 24 70464657693087177 rfl (by decide) (by unfold Allows; decide)
private theorem utilted163:Covers tilted 1 16 6 17:=
  byTotal 3 utilted161 utilted162
private theorem utilted164:Covers tilted 1 18 6 19:=
  checked 42 59482803137405378 rfl (by decide) (by unfold Allows; decide)
private theorem utilted165:Covers tilted 1 16 6 19:=
  byIndex 17 utilted163 utilted164
private theorem utilted166:Covers tilted 7 16 11 19:=
  checked 32 86941692347136446 rfl (by decide) (by unfold Allows; decide)
private theorem utilted167:Covers tilted 1 16 11 19:=
  byTotal 6 utilted165 utilted166
private theorem utilted168:Covers tilted 12 16 22 19:=
  checked 45 71971988767004925 rfl (by decide) (by unfold Allows; decide)
private theorem utilted169:Covers tilted 1 16 22 19:=
  byTotal 11 utilted167 utilted168
private theorem utilted170:Covers tilted 1 12 22 19:=
  byIndex 15 utilted160 utilted169
private theorem utilted171:Covers tilted 23 12 25 13:=
  checked 21 82347086143394453 rfl (by decide) (by unfold Allows; decide)
private theorem utilted172:Covers tilted 26 12 28 13:=
  checked 29 63549148003493824 rfl (by decide) (by unfold Allows; decide)
private theorem utilted173:Covers tilted 23 12 28 13:=
  byTotal 25 utilted171 utilted172
private theorem utilted174:Covers tilted 23 14 28 15:=
  checked 47 56496947264854210 rfl (by decide) (by unfold Allows; decide)
private theorem utilted175:Covers tilted 23 12 28 15:=
  byIndex 13 utilted173 utilted174
private theorem utilted176:Covers tilted 29 12 33 15:=
  checked 37 85458582757805061 rfl (by decide) (by unfold Allows; decide)
private theorem utilted177:Covers tilted 23 12 33 15:=
  byTotal 28 utilted175 utilted176
private theorem utilted178:Covers tilted 34 12 44 15:=
  checked 50 81467857634283043 rfl (by decide) (by unfold Allows; decide)
private theorem utilted179:Covers tilted 23 12 44 15:=
  byTotal 33 utilted177 utilted178
private theorem utilted180:Covers tilted 23 16 44 19:=
  checked 69 87574276245457323 rfl (by decide) (by unfold Allows; decide)
private theorem utilted181:Covers tilted 23 12 44 19:=
  byIndex 15 utilted179 utilted180
private theorem utilted182:Covers tilted 1 12 44 19:=
  byTotal 22 utilted170 utilted181
private theorem utilted183:Covers tilted 1 3 44 19:=
  byIndex 11 utilted105 utilted182
private theorem utilted184:Covers tilted 45 3 55 5:=
  checked 14 19301660072578669 rfl (by decide) (by unfold Allows; decide)
private theorem utilted185:Covers tilted 45 6 50 7:=
  checked 14 67880890998972392 rfl (by decide) (by unfold Allows; decide)
private theorem utilted186:Covers tilted 51 6 55 7:=
  checked 15 68429501010351460 rfl (by decide) (by unfold Allows; decide)
private theorem utilted187:Covers tilted 45 6 55 7:=
  byTotal 50 utilted185 utilted186
private theorem utilted188:Covers tilted 45 3 55 7:=
  byIndex 5 utilted184 utilted187
private theorem utilted189:Covers tilted 56 3 66 5:=
  checked 14 23186765432064349 rfl (by decide) (by unfold Allows; decide)
private theorem utilted190:Covers tilted 56 6 66 7:=
  checked 29 37883664485475544 rfl (by decide) (by unfold Allows; decide)
private theorem utilted191:Covers tilted 56 3 66 7:=
  byIndex 5 utilted189 utilted190
private theorem utilted192:Covers tilted 45 3 66 7:=
  byTotal 55 utilted188 utilted191
private theorem utilted193:Covers tilted 45 8 50 11:=
  checked 26 76271142794168233 rfl (by decide) (by unfold Allows; decide)
private theorem utilted194:Covers tilted 51 8 55 11:=
  checked 42 49420326603010609 rfl (by decide) (by unfold Allows; decide)
private theorem utilted195:Covers tilted 45 8 55 11:=
  byTotal 50 utilted193 utilted194
private theorem utilted196:Covers tilted 56 8 66 11:=
  checked 54 45261508522957087 rfl (by decide) (by unfold Allows; decide)
private theorem utilted197:Covers tilted 45 8 66 11:=
  byTotal 55 utilted195 utilted196
private theorem utilted198:Covers tilted 45 3 66 11:=
  byIndex 7 utilted192 utilted197
private theorem utilted199:Covers tilted 67 3 77 5:=
  checked 18 19852705247136688 rfl (by decide) (by unfold Allows; decide)
private theorem utilted200:Covers tilted 67 6 77 7:=
  checked 56 21675406436236052 rfl (by decide) (by unfold Allows; decide)
private theorem utilted201:Covers tilted 67 3 77 7:=
  byIndex 5 utilted199 utilted200
private theorem utilted202:Covers tilted 78 3 87 7:=
  checked 47 29493749167989845 rfl (by decide) (by unfold Allows; decide)
private theorem utilted203:Covers tilted 67 3 87 7:=
  byTotal 77 utilted201 utilted202
private theorem utilted204:Covers tilted 67 8 87 11:=
  checked 76 41583479977086272 rfl (by decide) (by unfold Allows; decide)
private theorem utilted205:Covers tilted 67 3 87 11:=
  byIndex 7 utilted203 utilted204
private theorem utilted206:Covers tilted 45 3 87 11:=
  byTotal 66 utilted198 utilted205
private theorem utilted207:Covers tilted 45 12 66 15:=
  checked 73 81082632841473785 rfl (by decide) (by unfold Allows; decide)
private theorem utilted208:Covers tilted 45 16 66 19:=
  checked 104 84524563724615443 rfl (by decide) (by unfold Allows; decide)
private theorem utilted209:Covers tilted 45 12 66 19:=
  byIndex 15 utilted207 utilted208
private theorem utilted210:Covers tilted 67 12 87 19:=
  checked 107 107391710393269677 rfl (by decide) (by unfold Allows; decide)
private theorem utilted211:Covers tilted 45 12 87 19:=
  byTotal 66 utilted209 utilted210
private theorem utilted212:Covers tilted 45 3 87 19:=
  byIndex 11 utilted206 utilted211
private theorem utilted213:Covers tilted 1 3 87 19:=
  byTotal 44 utilted183 utilted212
private theorem utilted214:Covers tilted 1 20 22 24:=
  checked 65 99086727258248438 rfl (by decide) (by unfold Allows; decide)
private theorem utilted215:Covers tilted 1 25 22 28:=
  checked 105 85160216377906920 rfl (by decide) (by unfold Allows; decide)
private theorem utilted216:Covers tilted 1 20 22 28:=
  byIndex 24 utilted214 utilted215
private theorem utilted217:Covers tilted 23 20 44 24:=
  checked 101 103152694198505123 rfl (by decide) (by unfold Allows; decide)
private theorem utilted218:Covers tilted 23 25 44 28:=
  checked 130 104349884035600507 rfl (by decide) (by unfold Allows; decide)
private theorem utilted219:Covers tilted 23 20 44 28:=
  byIndex 24 utilted217 utilted218
private theorem utilted220:Covers tilted 1 20 44 28:=
  byTotal 22 utilted216 utilted219
private theorem utilted221:Covers tilted 1 29 22 36:=
  checked 128 148911402556625717 rfl (by decide) (by unfold Allows; decide)
private theorem utilted222:Covers tilted 23 29 44 36:=
  checked 146 165502714070896420 rfl (by decide) (by unfold Allows; decide)
private theorem utilted223:Covers tilted 1 29 44 36:=
  byTotal 22 utilted221 utilted222
private theorem utilted224:Covers tilted 1 20 44 36:=
  byIndex 28 utilted220 utilted223
private theorem utilted225:Covers tilted 45 20 66 24:=
  checked 127 119650080551858779 rfl (by decide) (by unfold Allows; decide)
private theorem utilted226:Covers tilted 45 25 66 28:=
  checked 148 133674606139331028 rfl (by decide) (by unfold Allows; decide)
private theorem utilted227:Covers tilted 45 20 66 28:=
  byIndex 24 utilted225 utilted226
private theorem utilted228:Covers tilted 67 20 87 24:=
  checked 146 135310230401140326 rfl (by decide) (by unfold Allows; decide)
private theorem utilted229:Covers tilted 67 25 87 28:=
  checked 162 158707841210915497 rfl (by decide) (by unfold Allows; decide)
private theorem utilted230:Covers tilted 67 20 87 28:=
  byIndex 24 utilted228 utilted229
private theorem utilted231:Covers tilted 45 20 87 28:=
  byTotal 66 utilted227 utilted230
private theorem utilted232:Covers tilted 45 29 66 32:=
  checked 160 156500662698652919 rfl (by decide) (by unfold Allows; decide)
private theorem utilted233:Covers tilted 45 33 66 36:=
  checked 171 204190303977579377 rfl (by decide) (by unfold Allows; decide)
private theorem utilted234:Covers tilted 45 29 66 36:=
  byIndex 32 utilted232 utilted233
private theorem utilted235:Covers tilted 67 29 87 32:=
  checked 172 188956611484051964 rfl (by decide) (by unfold Allows; decide)
private theorem utilted236:Covers tilted 67 33 77 36:=
  checked 180 223856003086332818 rfl (by decide) (by unfold Allows; decide)
private theorem utilted237:Covers tilted 78 33 87 36:=
  checked 184 245621824605507651 rfl (by decide) (by unfold Allows; decide)
private theorem utilted238:Covers tilted 67 33 87 36:=
  byTotal 77 utilted236 utilted237
private theorem utilted239:Covers tilted 67 29 87 36:=
  byIndex 32 utilted235 utilted238
private theorem utilted240:Covers tilted 45 29 87 36:=
  byTotal 66 utilted234 utilted239
private theorem utilted241:Covers tilted 45 20 87 36:=
  byIndex 28 utilted231 utilted240
private theorem utilted242:Covers tilted 1 20 87 36:=
  byTotal 44 utilted224 utilted241
private theorem utilted243:Covers tilted 1 3 87 36:=
  byIndex 19 utilted213 utilted242
private theorem utilted244:Covers tilted 88 3 131 11:=
  checked 69 69081376165771040 rfl (by decide) (by unfold Allows; decide)
private theorem utilted245:Covers tilted 88 12 131 19:=
  checked 130 131361380227338578 rfl (by decide) (by unfold Allows; decide)
private theorem utilted246:Covers tilted 88 3 131 19:=
  byIndex 11 utilted244 utilted245
private theorem utilted247:Covers tilted 132 3 174 11:=
  checked 129 48004097816699765 rfl (by decide) (by unfold Allows; decide)
private theorem utilted248:Covers tilted 132 12 174 19:=
  checked 162 138815917846363915 rfl (by decide) (by unfold Allows; decide)
private theorem utilted249:Covers tilted 132 3 174 19:=
  byIndex 11 utilted247 utilted248
private theorem utilted250:Covers tilted 88 3 174 19:=
  byTotal 131 utilted246 utilted249
private theorem utilted251:Covers tilted 88 20 109 24:=
  checked 159 154339800668846495 rfl (by decide) (by unfold Allows; decide)
private theorem utilted252:Covers tilted 88 25 109 28:=
  checked 172 185591298048623069 rfl (by decide) (by unfold Allows; decide)
private theorem utilted253:Covers tilted 88 20 109 28:=
  byIndex 24 utilted251 utilted252
private theorem utilted254:Covers tilted 110 20 131 24:=
  checked 171 171456278936410951 rfl (by decide) (by unfold Allows; decide)
private theorem utilted255:Covers tilted 110 25 131 28:=
  checked 181 210647820156736143 rfl (by decide) (by unfold Allows; decide)
private theorem utilted256:Covers tilted 110 20 131 28:=
  byIndex 24 utilted254 utilted255
private theorem utilted257:Covers tilted 88 20 131 28:=
  byTotal 109 utilted253 utilted256
private theorem utilted258:Covers tilted 88 29 109 32:=
  checked 180 223996342936093204 rfl (by decide) (by unfold Allows; decide)
private theorem utilted259:Covers tilted 88 33 93 36:=
  checked 187 257383548249926470 rfl (by decide) (by unfold Allows; decide)
private theorem utilted260:Covers tilted 94 33 98 34:=
  checked 189 228427459578011500 rfl (by decide) (by unfold Allows; decide)
private theorem utilted261:Covers tilted 94 35 98 36:=
  checked 192 263365564717695547 rfl (by decide) (by unfold Allows; decide)
private theorem utilted262:Covers tilted 94 33 98 36:=
  byIndex 34 utilted260 utilted261
private theorem utilted263:Covers tilted 88 33 98 36:=
  byTotal 93 utilted259 utilted262
private theorem utilted264:Covers tilted 99 33 104 34:=
  checked 191 239224553306429449 rfl (by decide) (by unfold Allows; decide)
private theorem utilted265:Covers tilted 99 35 104 36:=
  checked 194 275796410241015938 rfl (by decide) (by unfold Allows; decide)
private theorem utilted266:Covers tilted 99 33 104 36:=
  byIndex 34 utilted264 utilted265
private theorem utilted267:Covers tilted 105 33 109 34:=
  checked 193 247613016517671409 rfl (by decide) (by unfold Allows; decide)
private theorem utilted268:Covers tilted 105 35 107 36:=
  checked 195 281914717022025192 rfl (by decide) (by unfold Allows; decide)
private theorem utilted269:Covers tilted 108 35 109 36:=
  checked 196 285464420775606384 rfl (by decide) (by unfold Allows; decide)
private theorem utilted270:Covers tilted 105 35 109 36:=
  byTotal 107 utilted268 utilted269
private theorem utilted271:Covers tilted 105 33 109 36:=
  byIndex 34 utilted267 utilted270
private theorem utilted272:Covers tilted 99 33 109 36:=
  byTotal 104 utilted266 utilted271
private theorem utilted273:Covers tilted 88 33 109 36:=
  byTotal 98 utilted263 utilted272
private theorem utilted274:Covers tilted 88 29 109 36:=
  byIndex 32 utilted258 utilted273
private theorem utilted275:Covers tilted 110 29 120 32:=
  checked 188 235157812860164079 rfl (by decide) (by unfold Allows; decide)
private theorem utilted276:Covers tilted 121 29 131 32:=
  checked 191 251920415205171342 rfl (by decide) (by unfold Allows; decide)
private theorem utilted277:Covers tilted 110 29 131 32:=
  byTotal 120 utilted275 utilted276
private theorem utilted278:Covers tilted 110 33 115 34:=
  checked 194 259336029730136990 rfl (by decide) (by unfold Allows; decide)
private theorem utilted279:Covers tilted 110 35 112 35:=
  checked 197 253915755392044160 rfl (by decide) (by unfold Allows; decide)
private theorem utilted280:Covers tilted 110 36 112 36:=
  checked 198 289975100112240128 rfl (by decide) (by unfold Allows; decide)
private theorem utilted281:Covers tilted 110 35 112 36:=
  byIndex 35 utilted279 utilted280
private theorem utilted282:Covers tilted 113 35 115 35:=
  checked 197 260451188438299239 rfl (by decide) (by unfold Allows; decide)
private theorem utilted283:Covers tilted 113 36 115 36:=
  checked 199 295896203235110294 rfl (by decide) (by unfold Allows; decide)
private theorem utilted284:Covers tilted 113 35 115 36:=
  byIndex 35 utilted282 utilted283
private theorem utilted285:Covers tilted 110 35 115 36:=
  byTotal 112 utilted281 utilted284
private theorem utilted286:Covers tilted 110 33 115 36:=
  byIndex 34 utilted278 utilted285
private theorem utilted287:Covers tilted 116 33 120 34:=
  checked 196 267385693239404126 rfl (by decide) (by unfold Allows; decide)
private theorem utilted288:Covers tilted 116 35 118 35:=
  checked 198 265617459323095065 rfl (by decide) (by unfold Allows; decide)
private theorem utilted289:Covers tilted 116 36 116 36:=
  checked 199 298363059208230690 rfl (by decide) (by unfold Allows; decide)
private theorem utilted290:Covers tilted 117 36 117 36:=
  checked 200 299302859774339152 rfl (by decide) (by unfold Allows; decide)
private theorem utilted291:Covers tilted 116 36 117 36:=
  byTotal 116 utilted289 utilted290
private theorem utilted292:Covers tilted 118 36 118 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted293:Covers tilted 116 36 118 36:=
  byTotal 117 utilted291 utilted292
private theorem utilted294:Covers tilted 116 35 118 36:=
  byIndex 35 utilted288 utilted293
private theorem utilted295:Covers tilted 119 35 120 35:=
  checked 199 268574764840063918 rfl (by decide) (by unfold Allows; decide)
private theorem utilted296:Covers tilted 119 36 119 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted297:Covers tilted 120 36 120 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted298:Covers tilted 119 36 120 36:=
  byTotal 119 utilted296 utilted297
private theorem utilted299:Covers tilted 119 35 120 36:=
  byIndex 35 utilted295 utilted298
private theorem utilted300:Covers tilted 116 35 120 36:=
  byTotal 118 utilted294 utilted299
private theorem utilted301:Covers tilted 116 33 120 36:=
  byIndex 34 utilted287 utilted300
private theorem utilted302:Covers tilted 110 33 120 36:=
  byTotal 115 utilted286 utilted301
private theorem utilted303:Covers tilted 121 33 126 34:=
  checked 197 278825501728369040 rfl (by decide) (by unfold Allows; decide)
private theorem utilted304:Covers tilted 121 35 123 35:=
  checked 199 275043509794010272 rfl (by decide) (by unfold Allows; decide)
private theorem utilted305:Covers tilted 121 36 121 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted306:Covers tilted 122 36 122 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted307:Covers tilted 121 36 122 36:=
  byTotal 121 utilted305 utilted306
private theorem utilted308:Covers tilted 123 36 123 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted309:Covers tilted 121 36 123 36:=
  byTotal 122 utilted307 utilted308
private theorem utilted310:Covers tilted 121 35 123 36:=
  byIndex 35 utilted304 utilted309
private theorem utilted311:Covers tilted 124 35 126 35:=
  checked 200 280083258530961922 rfl (by decide) (by unfold Allows; decide)
private theorem utilted312:Covers tilted 124 36 124 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted313:Covers tilted 125 36 125 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted314:Covers tilted 124 36 125 36:=
  byTotal 124 utilted312 utilted313
private theorem utilted315:Covers tilted 126 36 126 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted316:Covers tilted 124 36 126 36:=
  byTotal 125 utilted314 utilted315
private theorem utilted317:Covers tilted 124 35 126 36:=
  byIndex 35 utilted311 utilted316
private theorem utilted318:Covers tilted 121 35 126 36:=
  byTotal 123 utilted310 utilted317
private theorem utilted319:Covers tilted 121 33 126 36:=
  byIndex 34 utilted303 utilted318
private theorem utilted320:Covers tilted 127 33 131 34:=
  checked 198 288022586933602179 rfl (by decide) (by unfold Allows; decide)
private theorem utilted321:Covers tilted 127 35 129 35:=
  checked 201 285072100715015071 rfl (by decide) (by unfold Allows; decide)
private theorem utilted322:Covers tilted 127 36 127 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted323:Covers tilted 128 36 128 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted324:Covers tilted 127 36 128 36:=
  byTotal 127 utilted322 utilted323
private theorem utilted325:Covers tilted 129 36 129 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted326:Covers tilted 127 36 129 36:=
  byTotal 128 utilted324 utilted325
private theorem utilted327:Covers tilted 127 35 129 36:=
  byIndex 35 utilted321 utilted326
private theorem utilted328:Covers tilted 130 35 131 35:=
  checked 201 289341036778898860 rfl (by decide) (by unfold Allows; decide)
private theorem utilted329:Covers tilted 130 36 131 36:=
  extraCheck 272745710231482072 rfl (by decide) (by unfold Allows; decide)
private theorem utilted330:Covers tilted 130 35 131 36:=
  byIndex 35 utilted328 utilted329
private theorem utilted331:Covers tilted 127 35 131 36:=
  byTotal 129 utilted327 utilted330
private theorem utilted332:Covers tilted 127 33 131 36:=
  byIndex 34 utilted320 utilted331
private theorem utilted333:Covers tilted 121 33 131 36:=
  byTotal 126 utilted319 utilted332
private theorem utilted334:Covers tilted 110 33 131 36:=
  byTotal 120 utilted302 utilted333
private theorem utilted335:Covers tilted 110 29 131 36:=
  byIndex 32 utilted277 utilted334
private theorem utilted336:Covers tilted 88 29 131 36:=
  byTotal 109 utilted274 utilted335
private theorem utilted337:Covers tilted 88 20 131 36:=
  byIndex 28 utilted257 utilted336
private theorem utilted338:Covers tilted 132 20 153 24:=
  checked 180 189448027222000149 rfl (by decide) (by unfold Allows; decide)
private theorem utilted339:Covers tilted 132 25 153 28:=
  checked 189 234546745191294452 rfl (by decide) (by unfold Allows; decide)
private theorem utilted340:Covers tilted 132 20 153 28:=
  byIndex 24 utilted338 utilted339
private theorem utilted341:Covers tilted 154 20 174 24:=
  checked 188 205648939336360024 rfl (by decide) (by unfold Allows; decide)
private theorem utilted342:Covers tilted 154 25 174 28:=
  checked 195 257694913895381943 rfl (by decide) (by unfold Allows; decide)
private theorem utilted343:Covers tilted 154 20 174 28:=
  byIndex 24 utilted341 utilted342
private theorem utilted344:Covers tilted 132 20 174 28:=
  byTotal 153 utilted340 utilted343
private theorem utilted345:Covers tilted 132 29 142 32:=
  checked 195 266759795510489947 rfl (by decide) (by unfold Allows; decide)
private theorem utilted346:Covers tilted 143 29 148 32:=
  checked 197 274853675817622265 rfl (by decide) (by unfold Allows; decide)
private theorem utilted347:Covers tilted 149 29 153 32:=
  checked 199 280993486823754732 rfl (by decide) (by unfold Allows; decide)
private theorem utilted348:Covers tilted 143 29 153 32:=
  byTotal 148 utilted346 utilted347
private theorem utilted349:Covers tilted 132 29 153 32:=
  byTotal 142 utilted345 utilted348
private theorem utilted350:Covers tilted 132 33 134 34:=
  checked 200 291409942751785399 rfl (by decide) (by unfold Allows; decide)
private theorem utilted351:Covers tilted 135 33 137 33:=
  checked 200 291761181117426902 rfl (by decide) (by unfold Allows; decide)
private theorem utilted352:Covers tilted 135 34 137 34:=
  checked 201 296217742384601123 rfl (by decide) (by unfold Allows; decide)
private theorem utilted353:Covers tilted 135 33 137 34:=
  byIndex 33 utilted351 utilted352
private theorem utilted354:Covers tilted 132 33 137 34:=
  byTotal 134 utilted350 utilted353
private theorem utilted355:Covers tilted 132 35 134 35:=
  checked 202 294258287905504822 rfl (by decide) (by unfold Allows; decide)
private theorem utilted356:Covers tilted 132 36 134 36:=
  extraCheck 278764429369219801 rfl (by decide) (by unfold Allows; decide)
private theorem utilted357:Covers tilted 132 35 134 36:=
  byIndex 35 utilted355 utilted356
private theorem utilted358:Covers tilted 135 35 137 36:=
  extraCheck 284783148506957530 rfl (by decide) (by unfold Allows; decide)
private theorem utilted359:Covers tilted 132 35 137 36:=
  byTotal 134 utilted357 utilted358
private theorem utilted360:Covers tilted 132 33 137 36:=
  byIndex 34 utilted354 utilted359
private theorem utilted361:Covers tilted 138 33 140 33:=
  checked 201 296443369743728343 rfl (by decide) (by unfold Allows; decide)
private theorem utilted362:Covers tilted 138 34 140 34:=
  checked 202 300977222423117191 rfl (by decide) (by unfold Allows; decide)
private theorem utilted363:Covers tilted 138 33 140 34:=
  byIndex 33 utilted361 utilted362
private theorem utilted364:Covers tilted 141 33 142 33:=
  checked 202 299036902321649681 rfl (by decide) (by unfold Allows; decide)
private theorem utilted365:Covers tilted 141 34 142 34:=
  extraCheck 251964191323235907 rfl (by decide) (by unfold Allows; decide)
private theorem utilted366:Covers tilted 141 33 142 34:=
  byIndex 33 utilted364 utilted365
private theorem utilted367:Covers tilted 138 33 142 34:=
  byTotal 140 utilted363 utilted366
private theorem utilted368:Covers tilted 138 35 142 36:=
  extraCheck 294814347069853746 rfl (by decide) (by unfold Allows; decide)
private theorem utilted369:Covers tilted 138 33 142 36:=
  byIndex 34 utilted367 utilted368
private theorem utilted370:Covers tilted 132 33 142 36:=
  byTotal 137 utilted360 utilted369
private theorem utilted371:Covers tilted 143 33 144 33:=
  checked 202 303120100074162619 rfl (by decide) (by unfold Allows; decide)
private theorem utilted372:Covers tilted 145 33 145 33:=
  extraCheck 251979992079391695 rfl (by decide) (by unfold Allows; decide)
private theorem utilted373:Covers tilted 143 33 145 33:=
  byTotal 144 utilted371 utilted372
private theorem utilted374:Covers tilted 143 34 145 34:=
  extraCheck 257123337671988184 rfl (by decide) (by unfold Allows; decide)
private theorem utilted375:Covers tilted 143 33 145 34:=
  byIndex 33 utilted373 utilted374
private theorem utilted376:Covers tilted 146 33 148 34:=
  extraCheck 262282484020740461 rfl (by decide) (by unfold Allows; decide)
private theorem utilted377:Covers tilted 143 33 148 34:=
  byTotal 145 utilted375 utilted376
private theorem utilted378:Covers tilted 143 35 148 36:=
  extraCheck 306851785345329205 rfl (by decide) (by unfold Allows; decide)
private theorem utilted379:Covers tilted 143 33 148 36:=
  byIndex 34 utilted377 utilted378
private theorem utilted380:Covers tilted 149 33 153 34:=
  extraCheck 270881061268660922 rfl (by decide) (by unfold Allows; decide)
private theorem utilted381:Covers tilted 149 35 153 36:=
  extraCheck 316882983908225421 rfl (by decide) (by unfold Allows; decide)
private theorem utilted382:Covers tilted 149 33 153 36:=
  byIndex 34 utilted380 utilted381
private theorem utilted383:Covers tilted 143 33 153 36:=
  byTotal 148 utilted379 utilted382
private theorem utilted384:Covers tilted 132 33 153 36:=
  byTotal 142 utilted370 utilted383
private theorem utilted385:Covers tilted 132 29 153 36:=
  byIndex 32 utilted349 utilted384
private theorem utilted386:Covers tilted 154 29 159 30:=
  checked 200 277809825015212315 rfl (by decide) (by unfold Allows; decide)
private theorem utilted387:Covers tilted 154 31 159 32:=
  checked 202 287328923558093352 rfl (by decide) (by unfold Allows; decide)
private theorem utilted388:Covers tilted 154 29 159 32:=
  byIndex 30 utilted386 utilted387
private theorem utilted389:Covers tilted 160 29 164 30:=
  checked 201 284885731188746237 rfl (by decide) (by unfold Allows; decide)
private theorem utilted390:Covers tilted 160 31 164 32:=
  extraCheck 244529319904140187 rfl (by decide) (by unfold Allows; decide)
private theorem utilted391:Covers tilted 160 29 164 32:=
  byIndex 30 utilted389 utilted390
private theorem utilted392:Covers tilted 154 29 164 32:=
  byTotal 159 utilted388 utilted391
private theorem utilted393:Covers tilted 165 29 174 32:=
  extraCheck 259077953172498759 rfl (by decide) (by unfold Allows; decide)
private theorem utilted394:Covers tilted 154 29 174 32:=
  byTotal 164 utilted392 utilted393
private theorem utilted395:Covers tilted 154 33 159 34:=
  extraCheck 281199353966165476 rfl (by decide) (by unfold Allows; decide)
private theorem utilted396:Covers tilted 154 35 156 36:=
  extraCheck 322901703045963150 rfl (by decide) (by unfold Allows; decide)
private theorem utilted397:Covers tilted 157 35 159 35:=
  extraCheck 286817493988829202 rfl (by decide) (by unfold Allows; decide)
private theorem utilted398:Covers tilted 157 36 159 36:=
  extraCheck 328920422183700880 rfl (by decide) (by unfold Allows; decide)
private theorem utilted399:Covers tilted 157 35 159 36:=
  byIndex 35 utilted397 utilted398
private theorem utilted400:Covers tilted 154 35 159 36:=
  byTotal 156 utilted396 utilted399
private theorem utilted401:Covers tilted 154 33 159 36:=
  byIndex 34 utilted395 utilted400
private theorem utilted402:Covers tilted 160 33 164 34:=
  extraCheck 289797931214085937 rfl (by decide) (by unfold Allows; decide)
private theorem utilted403:Covers tilted 160 35 162 35:=
  extraCheck 292078382001167315 rfl (by decide) (by unfold Allows; decide)
private theorem utilted404:Covers tilted 160 36 161 36:=
  extraCheck 332932901608859366 rfl (by decide) (by unfold Allows; decide)
private theorem utilted405:Covers tilted 162 36 162 36:=
  extraCheck 334939141321438609 rfl (by decide) (by unfold Allows; decide)
private theorem utilted406:Covers tilted 160 36 162 36:=
  byTotal 161 utilted404 utilted405
private theorem utilted407:Covers tilted 160 35 162 36:=
  byIndex 35 utilted403 utilted406
private theorem utilted408:Covers tilted 163 35 164 35:=
  extraCheck 295585640676059391 rfl (by decide) (by unfold Allows; decide)
private theorem utilted409:Covers tilted 163 36 163 36:=
  extraCheck 336945381034017852 rfl (by decide) (by unfold Allows; decide)
private theorem utilted410:Covers tilted 164 36 164 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted411:Covers tilted 163 36 164 36:=
  byTotal 163 utilted409 utilted410
private theorem utilted412:Covers tilted 163 35 164 36:=
  byIndex 35 utilted408 utilted411
private theorem utilted413:Covers tilted 160 35 164 36:=
  byTotal 162 utilted407 utilted412
private theorem utilted414:Covers tilted 160 33 164 36:=
  byIndex 34 utilted402 utilted413
private theorem utilted415:Covers tilted 154 33 164 36:=
  byTotal 159 utilted401 utilted414
private theorem utilted416:Covers tilted 165 33 174 34:=
  extraCheck 306995085709926860 rfl (by decide) (by unfold Allows; decide)
private theorem utilted417:Covers tilted 165 35 167 35:=
  extraCheck 300846528688397505 rfl (by decide) (by unfold Allows; decide)
private theorem utilted418:Covers tilted 165 36 165 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted419:Covers tilted 166 36 166 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted420:Covers tilted 165 36 166 36:=
  byTotal 165 utilted418 utilted419
private theorem utilted421:Covers tilted 167 36 167 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted422:Covers tilted 165 36 167 36:=
  byTotal 166 utilted420 utilted421
private theorem utilted423:Covers tilted 165 35 167 36:=
  byIndex 35 utilted417 utilted422
private theorem utilted424:Covers tilted 168 35 169 35:=
  extraCheck 304353787363289580 rfl (by decide) (by unfold Allows; decide)
private theorem utilted425:Covers tilted 168 36 168 36:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted426:Covers tilted 169 36 169 36:=
  empty_tile (by decide)
private theorem utilted427:Covers tilted 168 36 169 36:=
  byTotal 168 utilted425 utilted426
private theorem utilted428:Covers tilted 168 35 169 36:=
  byIndex 35 utilted424 utilted427
private theorem utilted429:Covers tilted 165 35 169 36:=
  byTotal 167 utilted423 utilted428
private theorem utilted430:Covers tilted 170 35 172 35:=
  extraCheck 309614675375627694 rfl (by decide) (by unfold Allows; decide)
private theorem utilted431:Covers tilted 170 36 172 36:=
  empty_tile (by decide)
private theorem utilted432:Covers tilted 170 35 172 36:=
  byIndex 35 utilted430 utilted431
private theorem utilted433:Covers tilted 173 35 174 35:=
  extraCheck 313121934050519769 rfl (by decide) (by unfold Allows; decide)
private theorem utilted434:Covers tilted 173 36 174 36:=
  empty_tile (by decide)
private theorem utilted435:Covers tilted 173 35 174 36:=
  byIndex 35 utilted433 utilted434
private theorem utilted436:Covers tilted 170 35 174 36:=
  byTotal 172 utilted432 utilted435
private theorem utilted437:Covers tilted 165 35 174 36:=
  byTotal 169 utilted429 utilted436
private theorem utilted438:Covers tilted 165 33 174 36:=
  byIndex 34 utilted416 utilted437
private theorem utilted439:Covers tilted 154 33 174 36:=
  byTotal 164 utilted415 utilted438
private theorem utilted440:Covers tilted 154 29 174 36:=
  byIndex 32 utilted394 utilted439
private theorem utilted441:Covers tilted 132 29 174 36:=
  byTotal 153 utilted385 utilted440
private theorem utilted442:Covers tilted 132 20 174 36:=
  byIndex 28 utilted344 utilted441
private theorem utilted443:Covers tilted 88 20 174 36:=
  byTotal 131 utilted337 utilted442
private theorem utilted444:Covers tilted 88 3 174 36:=
  byIndex 19 utilted250 utilted443
private theorem utilted445:Covers tilted 1 3 174 36:=
  byTotal 87 utilted243 utilted444
private theorem utilted446:Covers tilted 1 37 22 41:=
  checked 158 156297768833488555 rfl (by decide) (by unfold Allows; decide)
private theorem utilted447:Covers tilted 1 42 22 45:=
  checked 171 206539767343842890 rfl (by decide) (by unfold Allows; decide)
private theorem utilted448:Covers tilted 1 37 22 45:=
  byIndex 41 utilted446 utilted447
private theorem utilted449:Covers tilted 23 37 44 41:=
  checked 170 173973562929275442 rfl (by decide) (by unfold Allows; decide)
private theorem utilted450:Covers tilted 23 42 44 45:=
  checked 180 227338271346363377 rfl (by decide) (by unfold Allows; decide)
private theorem utilted451:Covers tilted 23 37 44 45:=
  byIndex 41 utilted449 utilted450
private theorem utilted452:Covers tilted 1 37 44 45:=
  byTotal 22 utilted448 utilted451
private theorem utilted453:Covers tilted 1 46 22 49:=
  checked 180 239220154784676766 rfl (by decide) (by unfold Allows; decide)
private theorem utilted454:Covers tilted 1 50 22 53:=
  checked 187 277329831967892266 rfl (by decide) (by unfold Allows; decide)
private theorem utilted455:Covers tilted 1 46 22 53:=
  byIndex 49 utilted453 utilted454
private theorem utilted456:Covers tilted 23 46 44 49:=
  checked 187 264377515128580443 rfl (by decide) (by unfold Allows; decide)
private theorem utilted457:Covers tilted 23 50 44 53:=
  checked 193 306024905451445033 rfl (by decide) (by unfold Allows; decide)
private theorem utilted458:Covers tilted 23 46 44 53:=
  byIndex 49 utilted456 utilted457
private theorem utilted459:Covers tilted 1 46 44 53:=
  byTotal 22 utilted455 utilted458
private theorem utilted460:Covers tilted 1 37 44 53:=
  byIndex 45 utilted452 utilted459
private theorem utilted461:Covers tilted 45 37 66 41:=
  checked 179 238424148778226230 rfl (by decide) (by unfold Allows; decide)
private theorem utilted462:Covers tilted 45 42 55 45:=
  checked 188 250650462322481202 rfl (by decide) (by unfold Allows; decide)
private theorem utilted463:Covers tilted 56 42 61 45:=
  checked 191 270761534472877677 rfl (by decide) (by unfold Allows; decide)
private theorem utilted464:Covers tilted 62 42 66 45:=
  checked 193 287792259334750811 rfl (by decide) (by unfold Allows; decide)
private theorem utilted465:Covers tilted 56 42 66 45:=
  byTotal 61 utilted463 utilted464
private theorem utilted466:Covers tilted 45 42 66 45:=
  byTotal 55 utilted462 utilted465
private theorem utilted467:Covers tilted 45 37 66 45:=
  byIndex 41 utilted461 utilted466
private theorem utilted468:Covers tilted 67 37 77 41:=
  checked 187 263136862895963182 rfl (by decide) (by unfold Allows; decide)
private theorem utilted469:Covers tilted 78 37 82 39:=
  checked 191 263878490207514303 rfl (by decide) (by unfold Allows; decide)
private theorem utilted470:Covers tilted 83 37 87 39:=
  checked 192 277494070485375775 rfl (by decide) (by unfold Allows; decide)
private theorem utilted471:Covers tilted 78 37 87 39:=
  byTotal 82 utilted469 utilted470
private theorem utilted472:Covers tilted 78 40 87 41:=
  checked 195 282734060786138053 rfl (by decide) (by unfold Allows; decide)
private theorem utilted473:Covers tilted 78 37 87 41:=
  byIndex 39 utilted471 utilted472
private theorem utilted474:Covers tilted 67 37 87 41:=
  byTotal 77 utilted468 utilted473
private theorem utilted475:Covers tilted 67 42 72 43:=
  checked 195 271402225448519315 rfl (by decide) (by unfold Allows; decide)
private theorem utilted476:Covers tilted 67 44 72 45:=
  checked 197 305223516622910490 rfl (by decide) (by unfold Allows; decide)
private theorem utilted477:Covers tilted 67 42 72 45:=
  byIndex 43 utilted475 utilted476
private theorem utilted478:Covers tilted 73 42 77 43:=
  checked 196 287314971204601488 rfl (by decide) (by unfold Allows; decide)
private theorem utilted479:Covers tilted 73 44 75 44:=
  checked 199 280548966615098711 rfl (by decide) (by unfold Allows; decide)
private theorem utilted480:Covers tilted 73 45 75 45:=
  checked 200 312080094926221449 rfl (by decide) (by unfold Allows; decide)
private theorem utilted481:Covers tilted 73 44 75 45:=
  byIndex 44 utilted479 utilted480
private theorem utilted482:Covers tilted 76 44 77 44:=
  checked 199 287476763561371236 rfl (by decide) (by unfold Allows; decide)
private theorem utilted483:Covers tilted 76 45 76 45:=
  checked 200 315914978979725663 rfl (by decide) (by unfold Allows; decide)
private theorem utilted484:Covers tilted 77 45 77 45:=
  checked 201 318134964735082252 rfl (by decide) (by unfold Allows; decide)
private theorem utilted485:Covers tilted 76 45 77 45:=
  byTotal 76 utilted483 utilted484
private theorem utilted486:Covers tilted 76 44 77 45:=
  byIndex 44 utilted482 utilted485
private theorem utilted487:Covers tilted 73 44 77 45:=
  byTotal 75 utilted481 utilted486
private theorem utilted488:Covers tilted 73 42 77 45:=
  byIndex 43 utilted478 utilted487
private theorem utilted489:Covers tilted 67 42 77 45:=
  byTotal 72 utilted477 utilted488
private theorem utilted490:Covers tilted 78 42 82 43:=
  checked 197 303063668035363227 rfl (by decide) (by unfold Allows; decide)
private theorem utilted491:Covers tilted 83 42 85 42:=
  checked 199 305219078170721245 rfl (by decide) (by unfold Allows; decide)
private theorem utilted492:Covers tilted 83 43 85 43:=
  checked 200 308628877627837022 rfl (by decide) (by unfold Allows; decide)
private theorem utilted493:Covers tilted 83 42 85 43:=
  byIndex 42 utilted491 utilted492
private theorem utilted494:Covers tilted 86 42 86 42:=
  checked 199 308576735118753102 rfl (by decide) (by unfold Allows; decide)
private theorem utilted495:Covers tilted 87 42 87 42:=
  checked 200 310350968756801280 rfl (by decide) (by unfold Allows; decide)
private theorem utilted496:Covers tilted 86 42 87 42:=
  byTotal 86 utilted494 utilted495
private theorem utilted497:Covers tilted 86 43 87 43:=
  checked 200 315415805864126116 rfl (by decide) (by unfold Allows; decide)
private theorem utilted498:Covers tilted 86 42 87 43:=
  byIndex 42 utilted496 utilted497
private theorem utilted499:Covers tilted 83 42 87 43:=
  byTotal 85 utilted493 utilted498
private theorem utilted500:Covers tilted 78 42 87 43:=
  byTotal 82 utilted490 utilted499
private theorem utilted501:Covers tilted 78 44 80 44:=
  checked 200 296356436346359822 rfl (by decide) (by unfold Allows; decide)
private theorem utilted502:Covers tilted 78 45 78 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted503:Covers tilted 79 45 79 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted504:Covers tilted 78 45 79 45:=
  byTotal 78 utilted502 utilted503
private theorem utilted505:Covers tilted 80 45 80 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted506:Covers tilted 78 45 80 45:=
  byTotal 79 utilted504 utilted505
private theorem utilted507:Covers tilted 78 44 80 45:=
  byIndex 44 utilted501 utilted506
private theorem utilted508:Covers tilted 81 44 82 44:=
  checked 200 303249066810671573 rfl (by decide) (by unfold Allows; decide)
private theorem utilted509:Covers tilted 81 45 81 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted510:Covers tilted 82 45 82 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted511:Covers tilted 81 45 82 45:=
  byTotal 81 utilted509 utilted510
private theorem utilted512:Covers tilted 81 44 82 45:=
  byIndex 44 utilted508 utilted511
private theorem utilted513:Covers tilted 78 44 82 45:=
  byTotal 80 utilted507 utilted512
private theorem utilted514:Covers tilted 83 44 85 44:=
  checked 201 312004234666194053 rfl (by decide) (by unfold Allows; decide)
private theorem utilted515:Covers tilted 83 45 83 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted516:Covers tilted 84 45 84 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted517:Covers tilted 83 45 84 45:=
  byTotal 83 utilted515 utilted516
private theorem utilted518:Covers tilted 85 45 85 45:=
  extraCheck 286450208655057789 rfl (by decide) (by unfold Allows; decide)
private theorem utilted519:Covers tilted 83 45 85 45:=
  byTotal 84 utilted517 utilted518
private theorem utilted520:Covers tilted 83 44 85 45:=
  byIndex 44 utilted514 utilted519
private theorem utilted521:Covers tilted 86 44 87 44:=
  checked 202 317259731986813254 rfl (by decide) (by unfold Allows; decide)
private theorem utilted522:Covers tilted 86 45 87 45:=
  extraCheck 292719687149168412 rfl (by decide) (by unfold Allows; decide)
private theorem utilted523:Covers tilted 86 44 87 45:=
  byIndex 44 utilted521 utilted522
private theorem utilted524:Covers tilted 83 44 87 45:=
  byTotal 85 utilted520 utilted523
private theorem utilted525:Covers tilted 78 44 87 45:=
  byTotal 82 utilted513 utilted524
private theorem utilted526:Covers tilted 78 42 87 45:=
  byIndex 43 utilted500 utilted525
private theorem utilted527:Covers tilted 67 42 87 45:=
  byTotal 77 utilted489 utilted526
private theorem utilted528:Covers tilted 67 37 87 45:=
  byIndex 41 utilted474 utilted527
private theorem utilted529:Covers tilted 45 37 87 45:=
  byTotal 66 utilted467 utilted528
private theorem utilted530:Covers tilted 45 46 55 49:=
  checked 194 282440069385924565 rfl (by decide) (by unfold Allows; decide)
private theorem utilted531:Covers tilted 56 46 61 49:=
  checked 197 305024896369858473 rfl (by decide) (by unfold Allows; decide)
private theorem utilted532:Covers tilted 62 46 66 47:=
  checked 198 289059323278741148 rfl (by decide) (by unfold Allows; decide)
private theorem utilted533:Covers tilted 62 48 66 49:=
  checked 201 320869412954309783 rfl (by decide) (by unfold Allows; decide)
private theorem utilted534:Covers tilted 62 46 66 49:=
  byIndex 47 utilted532 utilted533
private theorem utilted535:Covers tilted 56 46 66 49:=
  byTotal 61 utilted531 utilted534
private theorem utilted536:Covers tilted 45 46 66 49:=
  byTotal 55 utilted530 utilted535
private theorem utilted537:Covers tilted 45 50 55 53:=
  checked 199 317118791774648592 rfl (by decide) (by unfold Allows; decide)
private theorem utilted538:Covers tilted 56 50 58 51:=
  checked 202 318576161119863273 rfl (by decide) (by unfold Allows; decide)
private theorem utilted539:Covers tilted 59 50 61 51:=
  checked 202 333204715205722997 rfl (by decide) (by unfold Allows; decide)
private theorem utilted540:Covers tilted 56 50 61 51:=
  byTotal 58 utilted538 utilted539
private theorem utilted541:Covers tilted 56 52 61 53:=
  extraCheck 282693978495236971 rfl (by decide) (by unfold Allows; decide)
private theorem utilted542:Covers tilted 56 50 61 53:=
  byIndex 51 utilted540 utilted541
private theorem utilted543:Covers tilted 62 50 66 53:=
  extraCheck 303350844434106218 rfl (by decide) (by unfold Allows; decide)
private theorem utilted544:Covers tilted 56 50 66 53:=
  byTotal 61 utilted542 utilted543
private theorem utilted545:Covers tilted 45 50 66 53:=
  byTotal 55 utilted537 utilted544
private theorem utilted546:Covers tilted 45 46 66 53:=
  byIndex 49 utilted536 utilted545
private theorem utilted547:Covers tilted 67 46 72 47:=
  checked 200 309813678751580190 rfl (by decide) (by unfold Allows; decide)
private theorem utilted548:Covers tilted 67 48 69 48:=
  checked 202 327652470178863261 rfl (by decide) (by unfold Allows; decide)
private theorem utilted549:Covers tilted 67 49 69 49:=
  extraCheck 274466938118148601 rfl (by decide) (by unfold Allows; decide)
private theorem utilted550:Covers tilted 67 48 69 49:=
  byIndex 48 utilted548 utilted549
private theorem utilted551:Covers tilted 70 48 72 49:=
  extraCheck 285315022439810327 rfl (by decide) (by unfold Allows; decide)
private theorem utilted552:Covers tilted 67 48 72 49:=
  byTotal 69 utilted550 utilted551
private theorem utilted553:Covers tilted 67 46 72 49:=
  byIndex 47 utilted547 utilted552
private theorem utilted554:Covers tilted 73 46 75 47:=
  checked 201 320033626522296385 rfl (by decide) (by unfold Allows; decide)
private theorem utilted555:Covers tilted 76 46 77 46:=
  checked 202 321389338259287842 rfl (by decide) (by unfold Allows; decide)
private theorem utilted556:Covers tilted 76 47 77 47:=
  extraCheck 269386861450831018 rfl (by decide) (by unfold Allows; decide)
private theorem utilted557:Covers tilted 76 46 77 47:=
  byIndex 46 utilted555 utilted556
private theorem utilted558:Covers tilted 73 46 77 47:=
  byTotal 75 utilted554 utilted557
private theorem utilted559:Covers tilted 73 48 77 49:=
  extraCheck 303395162975913203 rfl (by decide) (by unfold Allows; decide)
private theorem utilted560:Covers tilted 73 46 77 49:=
  byIndex 47 utilted558 utilted559
private theorem utilted561:Covers tilted 67 46 77 49:=
  byTotal 72 utilted553 utilted560
private theorem utilted562:Covers tilted 78 46 78 46:=
  checked 202 325241750162951475 rfl (by decide) (by unfold Allows; decide)
private theorem utilted563:Covers tilted 79 46 79 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted564:Covers tilted 78 46 79 46:=
  byTotal 78 utilted562 utilted563
private theorem utilted565:Covers tilted 80 46 80 46:=
  extraCheck 274922689709898213 rfl (by decide) (by unfold Allows; decide)
private theorem utilted566:Covers tilted 78 46 80 46:=
  byTotal 79 utilted564 utilted565
private theorem utilted567:Covers tilted 78 47 80 47:=
  extraCheck 279068867000015196 rfl (by decide) (by unfold Allows; decide)
private theorem utilted568:Covers tilted 78 46 80 47:=
  byIndex 46 utilted566 utilted567
private theorem utilted569:Covers tilted 81 46 82 47:=
  extraCheck 285523537366137981 rfl (by decide) (by unfold Allows; decide)
private theorem utilted570:Covers tilted 78 46 82 47:=
  byTotal 80 utilted568 utilted569
private theorem utilted571:Covers tilted 83 46 87 47:=
  extraCheck 301660213281444944 rfl (by decide) (by unfold Allows; decide)
private theorem utilted572:Covers tilted 78 46 87 47:=
  byTotal 82 utilted570 utilted571
private theorem utilted573:Covers tilted 78 48 82 49:=
  extraCheck 321475303512016080 rfl (by decide) (by unfold Allows; decide)
private theorem utilted574:Covers tilted 83 48 87 49:=
  extraCheck 339555444048118956 rfl (by decide) (by unfold Allows; decide)
private theorem utilted575:Covers tilted 78 48 87 49:=
  byTotal 82 utilted573 utilted574
private theorem utilted576:Covers tilted 78 46 87 49:=
  byIndex 47 utilted572 utilted575
private theorem utilted577:Covers tilted 67 46 87 49:=
  byTotal 77 utilted561 utilted576
private theorem utilted578:Covers tilted 67 50 72 53:=
  extraCheck 328139083560749313 rfl (by decide) (by unfold Allows; decide)
private theorem utilted579:Covers tilted 73 50 77 51:=
  extraCheck 339558134422121705 rfl (by decide) (by unfold Allows; decide)
private theorem utilted580:Covers tilted 73 52 77 53:=
  extraCheck 348795949499618560 rfl (by decide) (by unfold Allows; decide)
private theorem utilted581:Covers tilted 73 50 77 53:=
  byIndex 51 utilted579 utilted580
private theorem utilted582:Covers tilted 67 50 77 53:=
  byTotal 72 utilted578 utilted581
private theorem utilted583:Covers tilted 78 50 80 50:=
  extraCheck 318702309468403122 rfl (by decide) (by unfold Allows; decide)
private theorem utilted584:Covers tilted 78 51 80 51:=
  extraCheck 351637313937001726 rfl (by decide) (by unfold Allows; decide)
private theorem utilted585:Covers tilted 78 50 80 51:=
  byIndex 50 utilted583 utilted584
private theorem utilted586:Covers tilted 81 50 82 50:=
  extraCheck 326033153658920900 rfl (by decide) (by unfold Allows; decide)
private theorem utilted587:Covers tilted 81 51 81 51:=
  extraCheck 355663707108628400 rfl (by decide) (by unfold Allows; decide)
private theorem utilted588:Covers tilted 82 51 82 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted589:Covers tilted 81 51 82 51:=
  byTotal 81 utilted587 utilted588
private theorem utilted590:Covers tilted 81 50 82 51:=
  byIndex 50 utilted586 utilted589
private theorem utilted591:Covers tilted 78 50 82 51:=
  byTotal 80 utilted585 utilted590
private theorem utilted592:Covers tilted 83 50 85 50:=
  extraCheck 337029419944697568 rfl (by decide) (by unfold Allows; decide)
private theorem utilted593:Covers tilted 83 51 83 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted594:Covers tilted 84 51 84 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted595:Covers tilted 83 51 84 51:=
  byTotal 83 utilted593 utilted594
private theorem utilted596:Covers tilted 85 51 85 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted597:Covers tilted 83 51 85 51:=
  byTotal 84 utilted595 utilted596
private theorem utilted598:Covers tilted 83 50 85 51:=
  byIndex 50 utilted592 utilted597
private theorem utilted599:Covers tilted 86 50 87 50:=
  extraCheck 344360264135215347 rfl (by decide) (by unfold Allows; decide)
private theorem utilted600:Covers tilted 86 51 86 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted601:Covers tilted 87 51 87 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted602:Covers tilted 86 51 87 51:=
  byTotal 86 utilted600 utilted601
private theorem utilted603:Covers tilted 86 50 87 51:=
  byIndex 50 utilted599 utilted602
private theorem utilted604:Covers tilted 83 50 87 51:=
  byTotal 85 utilted598 utilted603
private theorem utilted605:Covers tilted 78 50 87 51:=
  byTotal 82 utilted591 utilted604
private theorem utilted606:Covers tilted 78 52 80 53:=
  extraCheck 361190069062940108 rfl (by decide) (by unfold Allows; decide)
private theorem utilted607:Covers tilted 81 52 81 52:=
  extraCheck 360492574679671179 rfl (by decide) (by unfold Allows; decide)
private theorem utilted608:Covers tilted 82 52 82 52:=
  extraCheck 364571457859371440 rfl (by decide) (by unfold Allows; decide)
private theorem utilted609:Covers tilted 81 52 82 52:=
  byTotal 81 utilted607 utilted608
private theorem utilted610:Covers tilted 81 53 82 53:=
  extraCheck 369452815438487806 rfl (by decide) (by unfold Allows; decide)
private theorem utilted611:Covers tilted 81 52 82 53:=
  byIndex 52 utilted609 utilted610
private theorem utilted612:Covers tilted 78 52 82 53:=
  byTotal 80 utilted606 utilted611
private theorem utilted613:Covers tilted 83 52 83 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted614:Covers tilted 84 52 84 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted615:Covers tilted 83 52 84 52:=
  byTotal 83 utilted613 utilted614
private theorem utilted616:Covers tilted 85 52 85 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted617:Covers tilted 83 52 85 52:=
  byTotal 84 utilted615 utilted616
private theorem utilted618:Covers tilted 83 53 83 53:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted619:Covers tilted 84 53 84 53:=
  empty_tile (by decide)
private theorem utilted620:Covers tilted 83 53 84 53:=
  byTotal 83 utilted618 utilted619
private theorem utilted621:Covers tilted 85 53 85 53:=
  empty_tile (by decide)
private theorem utilted622:Covers tilted 83 53 85 53:=
  byTotal 84 utilted620 utilted621
private theorem utilted623:Covers tilted 83 52 85 53:=
  byIndex 52 utilted617 utilted622
private theorem utilted624:Covers tilted 86 52 86 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted625:Covers tilted 87 52 87 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted626:Covers tilted 86 52 87 52:=
  byTotal 86 utilted624 utilted625
private theorem utilted627:Covers tilted 86 53 87 53:=
  empty_tile (by decide)
private theorem utilted628:Covers tilted 86 52 87 53:=
  byIndex 52 utilted626 utilted627
private theorem utilted629:Covers tilted 83 52 87 53:=
  byTotal 85 utilted623 utilted628
private theorem utilted630:Covers tilted 78 52 87 53:=
  byTotal 82 utilted612 utilted629
private theorem utilted631:Covers tilted 78 50 87 53:=
  byIndex 51 utilted605 utilted630
private theorem utilted632:Covers tilted 67 50 87 53:=
  byTotal 77 utilted582 utilted631
private theorem utilted633:Covers tilted 67 46 87 53:=
  byIndex 49 utilted577 utilted632
private theorem utilted634:Covers tilted 45 46 87 53:=
  byTotal 66 utilted546 utilted633
private theorem utilted635:Covers tilted 45 37 87 53:=
  byIndex 45 utilted529 utilted634
private theorem utilted636:Covers tilted 1 37 87 53:=
  byTotal 44 utilted460 utilted635
private theorem utilted637:Covers tilted 1 54 11 57:=
  empty_tile (by decide)
private theorem utilted638:Covers tilted 12 54 17 57:=
  empty_tile (by decide)
private theorem utilted639:Covers tilted 18 54 22 55:=
  checked 197 303997666545115392 rfl (by decide) (by unfold Allows; decide)
private theorem utilted640:Covers tilted 18 56 20 56:=
  checked 200 300381758515383094 rfl (by decide) (by unfold Allows; decide)
private theorem utilted641:Covers tilted 18 57 20 57:=
  checked 201 337749187863432864 rfl (by decide) (by unfold Allows; decide)
private theorem utilted642:Covers tilted 18 56 20 57:=
  byIndex 56 utilted640 utilted641
private theorem utilted643:Covers tilted 21 56 22 56:=
  checked 200 304063270197558824 rfl (by decide) (by unfold Allows; decide)
private theorem utilted644:Covers tilted 21 57 22 57:=
  checked 202 340112656527229364 rfl (by decide) (by unfold Allows; decide)
private theorem utilted645:Covers tilted 21 56 22 57:=
  byIndex 56 utilted643 utilted644
private theorem utilted646:Covers tilted 18 56 22 57:=
  byTotal 20 utilted642 utilted645
private theorem utilted647:Covers tilted 18 54 22 57:=
  byIndex 55 utilted639 utilted646
private theorem utilted648:Covers tilted 12 54 22 57:=
  byTotal 17 utilted638 utilted647
private theorem utilted649:Covers tilted 1 54 22 57:=
  byTotal 11 utilted637 utilted648
private theorem utilted650:Covers tilted 1 58 11 61:=
  empty_tile (by decide)
private theorem utilted651:Covers tilted 12 58 17 61:=
  empty_tile (by decide)
private theorem utilted652:Covers tilted 18 58 20 59:=
  checked 202 346394066629588984 rfl (by decide) (by unfold Allows; decide)
private theorem utilted653:Covers tilted 21 58 22 59:=
  extraCheck 289379662702270308 rfl (by decide) (by unfold Allows; decide)
private theorem utilted654:Covers tilted 18 58 22 59:=
  byTotal 20 utilted652 utilted653
private theorem utilted655:Covers tilted 18 60 22 61:=
  extraCheck 329709486189706321 rfl (by decide) (by unfold Allows; decide)
private theorem utilted656:Covers tilted 18 58 22 61:=
  byIndex 59 utilted654 utilted655
private theorem utilted657:Covers tilted 12 58 22 61:=
  byTotal 17 utilted651 utilted656
private theorem utilted658:Covers tilted 1 58 22 61:=
  byTotal 11 utilted650 utilted657
private theorem utilted659:Covers tilted 1 54 22 61:=
  byIndex 57 utilted649 utilted658
private theorem utilted660:Covers tilted 23 54 28 55:=
  checked 199 311996534254684912 rfl (by decide) (by unfold Allows; decide)
private theorem utilted661:Covers tilted 23 56 25 56:=
  checked 201 308021974399000084 rfl (by decide) (by unfold Allows; decide)
private theorem utilted662:Covers tilted 23 57 25 57:=
  checked 202 346203707672648482 rfl (by decide) (by unfold Allows; decide)
private theorem utilted663:Covers tilted 23 56 25 57:=
  byIndex 56 utilted661 utilted662
private theorem utilted664:Covers tilted 26 56 28 56:=
  checked 202 311940892628567563 rfl (by decide) (by unfold Allows; decide)
private theorem utilted665:Covers tilted 26 57 28 57:=
  extraCheck 290898991721142956 rfl (by decide) (by unfold Allows; decide)
private theorem utilted666:Covers tilted 26 56 28 57:=
  byIndex 56 utilted664 utilted665
private theorem utilted667:Covers tilted 23 56 28 57:=
  byTotal 25 utilted663 utilted666
private theorem utilted668:Covers tilted 23 54 28 57:=
  byIndex 55 utilted660 utilted667
private theorem utilted669:Covers tilted 29 54 33 55:=
  checked 200 319616574707562386 rfl (by decide) (by unfold Allows; decide)
private theorem utilted670:Covers tilted 29 56 31 56:=
  checked 202 317407659975717956 rfl (by decide) (by unfold Allows; decide)
private theorem utilted671:Covers tilted 29 57 31 57:=
  extraCheck 295928531878563721 rfl (by decide) (by unfold Allows; decide)
private theorem utilted672:Covers tilted 29 56 31 57:=
  byIndex 56 utilted670 utilted671
private theorem utilted673:Covers tilted 32 56 33 57:=
  extraCheck 299281558650177565 rfl (by decide) (by unfold Allows; decide)
private theorem utilted674:Covers tilted 29 56 33 57:=
  byTotal 31 utilted672 utilted673
private theorem utilted675:Covers tilted 29 54 33 57:=
  byIndex 55 utilted669 utilted674
private theorem utilted676:Covers tilted 23 54 33 57:=
  byTotal 28 utilted668 utilted675
private theorem utilted677:Covers tilted 34 54 39 55:=
  checked 201 328991104149270943 rfl (by decide) (by unfold Allows; decide)
private theorem utilted678:Covers tilted 34 56 39 57:=
  extraCheck 309340638965019096 rfl (by decide) (by unfold Allows; decide)
private theorem utilted679:Covers tilted 34 54 39 57:=
  byIndex 55 utilted677 utilted678
private theorem utilted680:Covers tilted 40 54 44 57:=
  extraCheck 317723205894053705 rfl (by decide) (by unfold Allows; decide)
private theorem utilted681:Covers tilted 34 54 44 57:=
  byTotal 39 utilted679 utilted680
private theorem utilted682:Covers tilted 23 54 44 57:=
  byTotal 33 utilted676 utilted681
private theorem utilted683:Covers tilted 23 58 33 61:=
  extraCheck 350143422750915564 rfl (by decide) (by unfold Allows; decide)
private theorem utilted684:Covers tilted 34 58 39 59:=
  extraCheck 317880390260987979 rfl (by decide) (by unfold Allows; decide)
private theorem utilted685:Covers tilted 34 60 39 61:=
  extraCheck 361289206329756968 rfl (by decide) (by unfold Allows; decide)
private theorem utilted686:Covers tilted 34 58 39 61:=
  byIndex 59 utilted684 utilted685
private theorem utilted687:Covers tilted 40 58 44 59:=
  extraCheck 326262957190022588 rfl (by decide) (by unfold Allows; decide)
private theorem utilted688:Covers tilted 40 60 44 61:=
  extraCheck 370577359312124806 rfl (by decide) (by unfold Allows; decide)
private theorem utilted689:Covers tilted 40 58 44 61:=
  byIndex 59 utilted687 utilted688
private theorem utilted690:Covers tilted 34 58 44 61:=
  byTotal 39 utilted686 utilted689
private theorem utilted691:Covers tilted 23 58 44 61:=
  byTotal 33 utilted683 utilted690
private theorem utilted692:Covers tilted 23 54 44 61:=
  byIndex 57 utilted682 utilted691
private theorem utilted693:Covers tilted 1 54 44 61:=
  byTotal 22 utilted659 utilted692
private theorem utilted694:Covers tilted 1 62 11 65:=
  empty_tile (by decide)
private theorem utilted695:Covers tilted 12 62 17 65:=
  empty_tile (by decide)
private theorem utilted696:Covers tilted 18 62 20 63:=
  empty_tile (by decide)
private theorem utilted697:Covers tilted 21 62 22 63:=
  extraCheck 373514983895666129 rfl (by decide) (by unfold Allows; decide)
private theorem utilted698:Covers tilted 18 62 22 63:=
  byTotal 20 utilted696 utilted697
private theorem utilted699:Covers tilted 18 64 20 65:=
  empty_tile (by decide)
private theorem utilted700:Covers tilted 21 64 22 65:=
  extraCheck 383920959412978169 rfl (by decide) (by unfold Allows; decide)
private theorem utilted701:Covers tilted 18 64 22 65:=
  byTotal 20 utilted699 utilted700
private theorem utilted702:Covers tilted 18 62 22 65:=
  byIndex 63 utilted698 utilted701
private theorem utilted703:Covers tilted 12 62 22 65:=
  byTotal 17 utilted695 utilted702
private theorem utilted704:Covers tilted 1 62 22 65:=
  byTotal 11 utilted694 utilted703
private theorem utilted705:Covers tilted 1 66 11 69:=
  empty_tile (by decide)
private theorem utilted706:Covers tilted 12 66 17 69:=
  empty_tile (by decide)
private theorem utilted707:Covers tilted 18 66 20 67:=
  empty_tile (by decide)
private theorem utilted708:Covers tilted 21 66 22 67:=
  empty_tile (by decide)
private theorem utilted709:Covers tilted 18 66 22 67:=
  byTotal 20 utilted707 utilted708
private theorem utilted710:Covers tilted 18 68 22 69:=
  empty_tile (by decide)
private theorem utilted711:Covers tilted 18 66 22 69:=
  byIndex 67 utilted709 utilted710
private theorem utilted712:Covers tilted 12 66 22 69:=
  byTotal 17 utilted706 utilted711
private theorem utilted713:Covers tilted 1 66 22 69:=
  byTotal 11 utilted705 utilted712
private theorem utilted714:Covers tilted 1 62 22 69:=
  byIndex 65 utilted704 utilted713
private theorem utilted715:Covers tilted 23 62 25 62:=
  extraCheck 340007306366626540 rfl (by decide) (by unfold Allows; decide)
private theorem utilted716:Covers tilted 23 63 25 63:=
  extraCheck 379659091497404231 rfl (by decide) (by unfold Allows; decide)
private theorem utilted717:Covers tilted 23 62 25 63:=
  byIndex 62 utilted715 utilted716
private theorem utilted718:Covers tilted 26 62 28 62:=
  extraCheck 345580198156047242 rfl (by decide) (by unfold Allows; decide)
private theorem utilted719:Covers tilted 26 63 26 63:=
  extraCheck 381707127364650265 rfl (by decide) (by unfold Allows; decide)
private theorem utilted720:Covers tilted 27 63 27 63:=
  extraCheck 383755163231896300 rfl (by decide) (by unfold Allows; decide)
private theorem utilted721:Covers tilted 26 63 27 63:=
  byTotal 26 utilted719 utilted720
private theorem utilted722:Covers tilted 28 63 28 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted723:Covers tilted 26 63 28 63:=
  byTotal 27 utilted721 utilted722
private theorem utilted724:Covers tilted 26 62 28 63:=
  byIndex 62 utilted718 utilted723
private theorem utilted725:Covers tilted 23 62 28 63:=
  byTotal 25 utilted717 utilted724
private theorem utilted726:Covers tilted 23 64 25 64:=
  extraCheck 384862079256060251 rfl (by decide) (by unfold Allows; decide)
private theorem utilted727:Covers tilted 23 65 25 65:=
  extraCheck 390065067014716272 rfl (by decide) (by unfold Allows; decide)
private theorem utilted728:Covers tilted 23 64 25 65:=
  byIndex 64 utilted726 utilted727
private theorem utilted729:Covers tilted 26 64 27 64:=
  extraCheck 388958150990552320 rfl (by decide) (by unfold Allows; decide)
private theorem utilted730:Covers tilted 28 64 28 64:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted731:Covers tilted 26 64 28 64:=
  byTotal 27 utilted729 utilted730
private theorem utilted732:Covers tilted 26 65 28 65:=
  empty_tile (by decide)
private theorem utilted733:Covers tilted 26 64 28 65:=
  byIndex 64 utilted731 utilted732
private theorem utilted734:Covers tilted 23 64 28 65:=
  byTotal 25 utilted728 utilted733
private theorem utilted735:Covers tilted 23 62 28 65:=
  byIndex 63 utilted725 utilted734
private theorem utilted736:Covers tilted 29 62 31 62:=
  extraCheck 351153089945467944 rfl (by decide) (by unfold Allows; decide)
private theorem utilted737:Covers tilted 29 63 29 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted738:Covers tilted 30 63 30 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted739:Covers tilted 29 63 30 63:=
  byTotal 29 utilted737 utilted738
private theorem utilted740:Covers tilted 31 63 31 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted741:Covers tilted 29 63 31 63:=
  byTotal 30 utilted739 utilted740
private theorem utilted742:Covers tilted 29 62 31 63:=
  byIndex 62 utilted736 utilted741
private theorem utilted743:Covers tilted 32 62 33 62:=
  extraCheck 354868351138415079 rfl (by decide) (by unfold Allows; decide)
private theorem utilted744:Covers tilted 32 63 32 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted745:Covers tilted 33 63 33 63:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted746:Covers tilted 32 63 33 63:=
  byTotal 32 utilted744 utilted745
private theorem utilted747:Covers tilted 32 62 33 63:=
  byIndex 62 utilted743 utilted746
private theorem utilted748:Covers tilted 29 62 33 63:=
  byTotal 31 utilted742 utilted747
private theorem utilted749:Covers tilted 29 64 33 65:=
  empty_tile (by decide)
private theorem utilted750:Covers tilted 29 62 33 65:=
  byIndex 63 utilted748 utilted749
private theorem utilted751:Covers tilted 23 62 33 65:=
  byTotal 28 utilted735 utilted750
private theorem utilted752:Covers tilted 34 62 36 62:=
  extraCheck 360441242927835782 rfl (by decide) (by unfold Allows; decide)
private theorem utilted753:Covers tilted 34 63 36 63:=
  empty_tile (by decide)
private theorem utilted754:Covers tilted 34 62 36 63:=
  byIndex 62 utilted752 utilted753
private theorem utilted755:Covers tilted 37 62 39 62:=
  extraCheck 366014134717256484 rfl (by decide) (by unfold Allows; decide)
private theorem utilted756:Covers tilted 37 63 39 63:=
  empty_tile (by decide)
private theorem utilted757:Covers tilted 37 62 39 63:=
  byIndex 62 utilted755 utilted756
private theorem utilted758:Covers tilted 34 62 39 63:=
  byTotal 36 utilted754 utilted757
private theorem utilted759:Covers tilted 34 64 39 65:=
  empty_tile (by decide)
private theorem utilted760:Covers tilted 34 62 39 65:=
  byIndex 63 utilted758 utilted759
private theorem utilted761:Covers tilted 40 62 44 65:=
  empty_tile (by decide)
private theorem utilted762:Covers tilted 34 62 44 65:=
  byTotal 39 utilted760 utilted761
private theorem utilted763:Covers tilted 23 62 44 65:=
  byTotal 33 utilted751 utilted762
private theorem utilted764:Covers tilted 23 66 44 69:=
  empty_tile (by decide)
private theorem utilted765:Covers tilted 23 62 44 69:=
  byIndex 65 utilted763 utilted764
private theorem utilted766:Covers tilted 1 62 44 69:=
  byTotal 22 utilted714 utilted765
private theorem utilted767:Covers tilted 1 54 44 69:=
  byIndex 61 utilted693 utilted766
private theorem utilted768:Covers tilted 45 54 55 57:=
  extraCheck 336164853137929845 rfl (by decide) (by unfold Allows; decide)
private theorem utilted769:Covers tilted 56 54 61 57:=
  extraCheck 348478865746962646 rfl (by decide) (by unfold Allows; decide)
private theorem utilted770:Covers tilted 62 54 66 55:=
  extraCheck 337499462864990515 rfl (by decide) (by unfold Allows; decide)
private theorem utilted771:Covers tilted 62 56 64 57:=
  extraCheck 363567377199366312 rfl (by decide) (by unfold Allows; decide)
private theorem utilted772:Covers tilted 65 56 66 57:=
  extraCheck 373626384834302090 rfl (by decide) (by unfold Allows; decide)
private theorem utilted773:Covers tilted 62 56 66 57:=
  byTotal 64 utilted771 utilted772
private theorem utilted774:Covers tilted 62 54 66 57:=
  byIndex 55 utilted770 utilted773
private theorem utilted775:Covers tilted 56 54 66 57:=
  byTotal 61 utilted769 utilted774
private theorem utilted776:Covers tilted 45 54 66 57:=
  byTotal 55 utilted768 utilted775
private theorem utilted777:Covers tilted 45 58 50 59:=
  extraCheck 336322037504864119 rfl (by decide) (by unfold Allows; decide)
private theorem utilted778:Covers tilted 45 60 47 61:=
  extraCheck 376150251101545508 rfl (by decide) (by unfold Allows; decide)
private theorem utilted779:Covers tilted 48 60 50 61:=
  extraCheck 381723142890966211 rfl (by decide) (by unfold Allows; decide)
private theorem utilted780:Covers tilted 45 60 50 61:=
  byTotal 47 utilted778 utilted779
private theorem utilted781:Covers tilted 45 58 50 61:=
  byIndex 59 utilted777 utilted780
private theorem utilted782:Covers tilted 51 58 55 59:=
  extraCheck 344704604433898728 rfl (by decide) (by unfold Allows; decide)
private theorem utilted783:Covers tilted 51 60 55 61:=
  empty_tile (by decide)
private theorem utilted784:Covers tilted 51 58 55 61:=
  byIndex 59 utilted782 utilted783
private theorem utilted785:Covers tilted 45 58 55 61:=
  byTotal 50 utilted781 utilted784
private theorem utilted786:Covers tilted 56 58 61 59:=
  extraCheck 357097547680566614 rfl (by decide) (by unfold Allows; decide)
private theorem utilted787:Covers tilted 56 60 61 61:=
  empty_tile (by decide)
private theorem utilted788:Covers tilted 56 58 61 61:=
  byIndex 59 utilted786 utilted787
private theorem utilted789:Covers tilted 62 58 66 61:=
  empty_tile (by decide)
private theorem utilted790:Covers tilted 56 58 66 61:=
  byTotal 61 utilted788 utilted789
private theorem utilted791:Covers tilted 45 58 66 61:=
  byTotal 55 utilted785 utilted790
private theorem utilted792:Covers tilted 45 54 66 61:=
  byIndex 57 utilted776 utilted791
private theorem utilted793:Covers tilted 67 54 69 55:=
  extraCheck 351208270162482748 rfl (by decide) (by unfold Allows; decide)
private theorem utilted794:Covers tilted 70 54 72 55:=
  extraCheck 364917077459974982 rfl (by decide) (by unfold Allows; decide)
private theorem utilted795:Covers tilted 67 54 72 55:=
  byTotal 69 utilted793 utilted794
private theorem utilted796:Covers tilted 67 56 69 56:=
  extraCheck 355694947319825250 rfl (by decide) (by unfold Allows; decide)
private theorem utilted797:Covers tilted 67 57 69 57:=
  empty_tile (by decide)
private theorem utilted798:Covers tilted 67 56 69 57:=
  byIndex 56 utilted796 utilted797
private theorem utilted799:Covers tilted 70 56 72 57:=
  empty_tile (by decide)
private theorem utilted800:Covers tilted 67 56 72 57:=
  byTotal 69 utilted798 utilted799
private theorem utilted801:Covers tilted 67 54 72 57:=
  byIndex 55 utilted795 utilted800
private theorem utilted802:Covers tilted 73 54 73 54:=
  extraCheck 364777658622694446 rfl (by decide) (by unfold Allows; decide)
private theorem utilted803:Covers tilted 74 54 74 54:=
  extraCheck 369291675027082996 rfl (by decide) (by unfold Allows; decide)
private theorem utilted804:Covers tilted 73 54 74 54:=
  byTotal 73 utilted802 utilted803
private theorem utilted805:Covers tilted 75 54 75 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted806:Covers tilted 73 54 75 54:=
  byTotal 74 utilted804 utilted805
private theorem utilted807:Covers tilted 73 55 74 55:=
  extraCheck 374056282324969804 rfl (by decide) (by unfold Allows; decide)
private theorem utilted808:Covers tilted 75 55 75 55:=
  empty_tile (by decide)
private theorem utilted809:Covers tilted 73 55 75 55:=
  byTotal 74 utilted807 utilted808
private theorem utilted810:Covers tilted 73 54 75 55:=
  byIndex 54 utilted806 utilted809
private theorem utilted811:Covers tilted 76 54 76 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted812:Covers tilted 77 54 77 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted813:Covers tilted 76 54 77 54:=
  byTotal 76 utilted811 utilted812
private theorem utilted814:Covers tilted 76 55 77 55:=
  empty_tile (by decide)
private theorem utilted815:Covers tilted 76 54 77 55:=
  byIndex 54 utilted813 utilted814
private theorem utilted816:Covers tilted 73 54 77 55:=
  byTotal 75 utilted810 utilted815
private theorem utilted817:Covers tilted 73 56 77 57:=
  empty_tile (by decide)
private theorem utilted818:Covers tilted 73 54 77 57:=
  byIndex 55 utilted816 utilted817
private theorem utilted819:Covers tilted 67 54 77 57:=
  byTotal 72 utilted801 utilted818
private theorem utilted820:Covers tilted 78 54 78 54:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted821:Covers tilted 79 54 79 54:=
  empty_tile (by decide)
private theorem utilted822:Covers tilted 78 54 79 54:=
  byTotal 78 utilted820 utilted821
private theorem utilted823:Covers tilted 80 54 80 54:=
  empty_tile (by decide)
private theorem utilted824:Covers tilted 78 54 80 54:=
  byTotal 79 utilted822 utilted823
private theorem utilted825:Covers tilted 78 55 80 55:=
  empty_tile (by decide)
private theorem utilted826:Covers tilted 78 54 80 55:=
  byIndex 54 utilted824 utilted825
private theorem utilted827:Covers tilted 81 54 82 55:=
  empty_tile (by decide)
private theorem utilted828:Covers tilted 78 54 82 55:=
  byTotal 80 utilted826 utilted827
private theorem utilted829:Covers tilted 83 54 87 55:=
  empty_tile (by decide)
private theorem utilted830:Covers tilted 78 54 87 55:=
  byTotal 82 utilted828 utilted829
private theorem utilted831:Covers tilted 78 56 87 57:=
  empty_tile (by decide)
private theorem utilted832:Covers tilted 78 54 87 57:=
  byIndex 55 utilted830 utilted831
private theorem utilted833:Covers tilted 67 54 87 57:=
  byTotal 77 utilted819 utilted832
private theorem utilted834:Covers tilted 67 58 87 61:=
  empty_tile (by decide)
private theorem utilted835:Covers tilted 67 54 87 61:=
  byIndex 57 utilted833 utilted834
private theorem utilted836:Covers tilted 45 54 87 61:=
  byTotal 66 utilted792 utilted835
private theorem utilted837:Covers tilted 45 62 87 69:=
  empty_tile (by decide)
private theorem utilted838:Covers tilted 45 54 87 69:=
  byIndex 61 utilted836 utilted837
private theorem utilted839:Covers tilted 1 54 87 69:=
  byTotal 44 utilted767 utilted838
private theorem utilted840:Covers tilted 1 37 87 69:=
  byIndex 53 utilted636 utilted839
private theorem utilted841:Covers tilted 88 37 93 38:=
  checked 193 258680610085544056 rfl (by decide) (by unfold Allows; decide)
private theorem utilted842:Covers tilted 88 39 93 39:=
  checked 196 289383663818673680 rfl (by decide) (by unfold Allows; decide)
private theorem utilted843:Covers tilted 88 37 93 39:=
  byIndex 38 utilted841 utilted842
private theorem utilted844:Covers tilted 94 37 98 38:=
  checked 195 269041815874706547 rfl (by decide) (by unfold Allows; decide)
private theorem utilted845:Covers tilted 94 39 96 39:=
  checked 198 295145543664810358 rfl (by decide) (by unfold Allows; decide)
private theorem utilted846:Covers tilted 97 39 98 39:=
  checked 198 300965488613986424 rfl (by decide) (by unfold Allows; decide)
private theorem utilted847:Covers tilted 94 39 98 39:=
  byTotal 96 utilted845 utilted846
private theorem utilted848:Covers tilted 94 37 98 39:=
  byIndex 38 utilted844 utilted847
private theorem utilted849:Covers tilted 88 37 98 39:=
  byTotal 93 utilted843 utilted848
private theorem utilted850:Covers tilted 88 40 93 41:=
  checked 197 297966978400965334 rfl (by decide) (by unfold Allows; decide)
private theorem utilted851:Covers tilted 94 40 96 41:=
  checked 199 303907759587814586 rfl (by decide) (by unfold Allows; decide)
private theorem utilted852:Covers tilted 97 40 98 40:=
  checked 200 303116097813592050 rfl (by decide) (by unfold Allows; decide)
private theorem utilted853:Covers tilted 97 41 98 41:=
  checked 201 306765011408221793 rfl (by decide) (by unfold Allows; decide)
private theorem utilted854:Covers tilted 97 40 98 41:=
  byIndex 40 utilted852 utilted853
private theorem utilted855:Covers tilted 94 40 98 41:=
  byTotal 96 utilted851 utilted854
private theorem utilted856:Covers tilted 88 40 98 41:=
  byTotal 93 utilted850 utilted855
private theorem utilted857:Covers tilted 88 37 98 41:=
  byIndex 39 utilted849 utilted856
private theorem utilted858:Covers tilted 99 37 104 38:=
  checked 196 283233595471357517 rfl (by decide) (by unfold Allows; decide)
private theorem utilted859:Covers tilted 99 39 99 39:=
  checked 199 302325076083020506 rfl (by decide) (by unfold Allows; decide)
private theorem utilted860:Covers tilted 100 39 100 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted861:Covers tilted 99 39 100 39:=
  byTotal 99 utilted859 utilted860
private theorem utilted862:Covers tilted 101 39 101 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted863:Covers tilted 99 39 101 39:=
  byTotal 100 utilted861 utilted862
private theorem utilted864:Covers tilted 102 39 102 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted865:Covers tilted 103 39 103 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted866:Covers tilted 102 39 103 39:=
  byTotal 102 utilted864 utilted865
private theorem utilted867:Covers tilted 104 39 104 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted868:Covers tilted 102 39 104 39:=
  byTotal 103 utilted866 utilted867
private theorem utilted869:Covers tilted 99 39 104 39:=
  byTotal 101 utilted863 utilted868
private theorem utilted870:Covers tilted 99 37 104 39:=
  byIndex 38 utilted858 utilted869
private theorem utilted871:Covers tilted 105 37 109 38:=
  checked 198 293183572603396344 rfl (by decide) (by unfold Allows; decide)
private theorem utilted872:Covers tilted 105 39 105 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted873:Covers tilted 106 39 106 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted874:Covers tilted 105 39 106 39:=
  byTotal 105 utilted872 utilted873
private theorem utilted875:Covers tilted 107 39 107 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted876:Covers tilted 105 39 107 39:=
  byTotal 106 utilted874 utilted875
private theorem utilted877:Covers tilted 108 39 108 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted878:Covers tilted 109 39 109 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted879:Covers tilted 108 39 109 39:=
  byTotal 108 utilted877 utilted878
private theorem utilted880:Covers tilted 105 39 109 39:=
  byTotal 107 utilted876 utilted879
private theorem utilted881:Covers tilted 105 37 109 39:=
  byIndex 38 utilted871 utilted880
private theorem utilted882:Covers tilted 99 37 109 39:=
  byTotal 104 utilted870 utilted881
private theorem utilted883:Covers tilted 99 40 100 40:=
  checked 200 308975084221474256 rfl (by decide) (by unfold Allows; decide)
private theorem utilted884:Covers tilted 101 40 101 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted885:Covers tilted 99 40 101 40:=
  byTotal 100 utilted883 utilted884
private theorem utilted886:Covers tilted 99 41 100 41:=
  checked 201 312692038578000865 rfl (by decide) (by unfold Allows; decide)
private theorem utilted887:Covers tilted 101 41 101 41:=
  checked 202 314069343358051755 rfl (by decide) (by unfold Allows; decide)
private theorem utilted888:Covers tilted 99 41 101 41:=
  byTotal 100 utilted886 utilted887
private theorem utilted889:Covers tilted 99 40 101 41:=
  byIndex 40 utilted885 utilted888
private theorem utilted890:Covers tilted 102 40 102 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted891:Covers tilted 103 40 103 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted892:Covers tilted 102 40 103 40:=
  byTotal 102 utilted890 utilted891
private theorem utilted893:Covers tilted 104 40 104 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted894:Covers tilted 102 40 104 40:=
  byTotal 103 utilted892 utilted893
private theorem utilted895:Covers tilted 102 41 102 41:=
  checked 202 317017964914876520 rfl (by decide) (by unfold Allows; decide)
private theorem utilted896:Covers tilted 103 41 103 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted897:Covers tilted 102 41 103 41:=
  byTotal 102 utilted895 utilted896
private theorem utilted898:Covers tilted 104 41 104 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted899:Covers tilted 102 41 104 41:=
  byTotal 103 utilted897 utilted898
private theorem utilted900:Covers tilted 102 40 104 41:=
  byIndex 40 utilted894 utilted899
private theorem utilted901:Covers tilted 99 40 104 41:=
  byTotal 101 utilted889 utilted900
private theorem utilted902:Covers tilted 105 40 105 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted903:Covers tilted 106 40 106 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted904:Covers tilted 105 40 106 40:=
  byTotal 105 utilted902 utilted903
private theorem utilted905:Covers tilted 107 40 107 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted906:Covers tilted 105 40 107 40:=
  byTotal 106 utilted904 utilted905
private theorem utilted907:Covers tilted 105 41 107 41:=
  extraCheck 273943790319921443 rfl (by decide) (by unfold Allows; decide)
private theorem utilted908:Covers tilted 105 40 107 41:=
  byIndex 40 utilted906 utilted907
private theorem utilted909:Covers tilted 108 40 108 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted910:Covers tilted 109 40 109 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted911:Covers tilted 108 40 109 40:=
  byTotal 108 utilted909 utilted910
private theorem utilted912:Covers tilted 108 41 109 41:=
  extraCheck 278813298119159021 rfl (by decide) (by unfold Allows; decide)
private theorem utilted913:Covers tilted 108 40 109 41:=
  byIndex 40 utilted911 utilted912
private theorem utilted914:Covers tilted 105 40 109 41:=
  byTotal 107 utilted908 utilted913
private theorem utilted915:Covers tilted 99 40 109 41:=
  byTotal 104 utilted901 utilted914
private theorem utilted916:Covers tilted 99 37 109 41:=
  byIndex 39 utilted882 utilted915
private theorem utilted917:Covers tilted 88 37 109 41:=
  byTotal 98 utilted857 utilted916
private theorem utilted918:Covers tilted 88 42 88 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted919:Covers tilted 89 42 89 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted920:Covers tilted 88 42 89 42:=
  byTotal 88 utilted918 utilted919
private theorem utilted921:Covers tilted 90 42 90 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted922:Covers tilted 88 42 90 42:=
  byTotal 89 utilted920 utilted921
private theorem utilted923:Covers tilted 88 43 88 43:=
  checked 201 317199122154077376 rfl (by decide) (by unfold Allows; decide)
private theorem utilted924:Covers tilted 89 43 89 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted925:Covers tilted 88 43 89 43:=
  byTotal 88 utilted923 utilted924
private theorem utilted926:Covers tilted 90 43 90 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted927:Covers tilted 88 43 90 43:=
  byTotal 89 utilted925 utilted926
private theorem utilted928:Covers tilted 88 42 90 43:=
  byIndex 42 utilted922 utilted927
private theorem utilted929:Covers tilted 91 42 91 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted930:Covers tilted 92 42 92 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted931:Covers tilted 91 42 92 42:=
  byTotal 91 utilted929 utilted930
private theorem utilted932:Covers tilted 93 42 93 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted933:Covers tilted 91 42 93 42:=
  byTotal 92 utilted931 utilted932
private theorem utilted934:Covers tilted 91 43 91 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted935:Covers tilted 92 43 92 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted936:Covers tilted 91 43 92 43:=
  byTotal 91 utilted934 utilted935
private theorem utilted937:Covers tilted 93 43 93 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted938:Covers tilted 91 43 93 43:=
  byTotal 92 utilted936 utilted937
private theorem utilted939:Covers tilted 91 42 93 43:=
  byIndex 42 utilted933 utilted938
private theorem utilted940:Covers tilted 88 42 93 43:=
  byTotal 90 utilted928 utilted939
private theorem utilted941:Covers tilted 88 44 88 44:=
  checked 202 320671410884977613 rfl (by decide) (by unfold Allows; decide)
private theorem utilted942:Covers tilted 89 44 89 44:=
  checked 202 324083089783141973 rfl (by decide) (by unfold Allows; decide)
private theorem utilted943:Covers tilted 88 44 89 44:=
  byTotal 88 utilted941 utilted942
private theorem utilted944:Covers tilted 90 44 90 44:=
  extraCheck 270420991566721826 rfl (by decide) (by unfold Allows; decide)
private theorem utilted945:Covers tilted 88 44 90 44:=
  byTotal 89 utilted943 utilted944
private theorem utilted946:Covers tilted 88 45 90 45:=
  extraCheck 302123904890334348 rfl (by decide) (by unfold Allows; decide)
private theorem utilted947:Covers tilted 88 44 90 45:=
  byIndex 44 utilted945 utilted946
private theorem utilted948:Covers tilted 91 44 93 45:=
  extraCheck 311528122631500284 rfl (by decide) (by unfold Allows; decide)
private theorem utilted949:Covers tilted 88 44 93 45:=
  byTotal 90 utilted947 utilted948
private theorem utilted950:Covers tilted 88 42 93 45:=
  byIndex 43 utilted940 utilted949
private theorem utilted951:Covers tilted 94 42 94 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted952:Covers tilted 95 42 95 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted953:Covers tilted 94 42 95 42:=
  byTotal 94 utilted951 utilted952
private theorem utilted954:Covers tilted 96 42 96 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted955:Covers tilted 94 42 96 42:=
  byTotal 95 utilted953 utilted954
private theorem utilted956:Covers tilted 94 43 94 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted957:Covers tilted 95 43 95 43:=
  extraCheck 280020801682276560 rfl (by decide) (by unfold Allows; decide)
private theorem utilted958:Covers tilted 94 43 95 43:=
  byTotal 94 utilted956 utilted957
private theorem utilted959:Covers tilted 96 43 96 43:=
  extraCheck 282794712185490152 rfl (by decide) (by unfold Allows; decide)
private theorem utilted960:Covers tilted 94 43 96 43:=
  byTotal 95 utilted958 utilted959
private theorem utilted961:Covers tilted 94 42 96 43:=
  byIndex 42 utilted955 utilted960
private theorem utilted962:Covers tilted 97 42 97 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted963:Covers tilted 98 42 98 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted964:Covers tilted 97 42 98 42:=
  byTotal 97 utilted962 utilted963
private theorem utilted965:Covers tilted 97 43 98 43:=
  extraCheck 288342533191917337 rfl (by decide) (by unfold Allows; decide)
private theorem utilted966:Covers tilted 97 42 98 43:=
  byIndex 42 utilted964 utilted965
private theorem utilted967:Covers tilted 94 42 98 43:=
  byTotal 96 utilted961 utilted966
private theorem utilted968:Covers tilted 94 44 98 45:=
  extraCheck 327201818866776843 rfl (by decide) (by unfold Allows; decide)
private theorem utilted969:Covers tilted 94 42 98 45:=
  byIndex 43 utilted967 utilted968
private theorem utilted970:Covers tilted 88 42 98 45:=
  byTotal 93 utilted950 utilted969
private theorem utilted971:Covers tilted 99 42 99 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted972:Covers tilted 100 42 100 42:=
  extraCheck 289188592318153627 rfl (by decide) (by unfold Allows; decide)
private theorem utilted973:Covers tilted 99 42 100 42:=
  byTotal 99 utilted971 utilted972
private theorem utilted974:Covers tilted 101 42 101 42:=
  extraCheck 291919300873399452 rfl (by decide) (by unfold Allows; decide)
private theorem utilted975:Covers tilted 99 42 101 42:=
  byTotal 100 utilted973 utilted974
private theorem utilted976:Covers tilted 99 43 101 43:=
  extraCheck 296664264701558114 rfl (by decide) (by unfold Allows; decide)
private theorem utilted977:Covers tilted 99 42 101 43:=
  byIndex 42 utilted975 utilted976
private theorem utilted978:Covers tilted 102 42 104 43:=
  extraCheck 304985996211198891 rfl (by decide) (by unfold Allows; decide)
private theorem utilted979:Covers tilted 99 42 104 43:=
  byTotal 101 utilted977 utilted978
private theorem utilted980:Covers tilted 99 44 101 44:=
  extraCheck 301409228529716775 rfl (by decide) (by unfold Allows; decide)
private theorem utilted981:Covers tilted 99 45 101 45:=
  extraCheck 336606036607942779 rfl (by decide) (by unfold Allows; decide)
private theorem utilted982:Covers tilted 99 44 101 45:=
  byIndex 44 utilted980 utilted981
private theorem utilted983:Covers tilted 102 44 104 44:=
  extraCheck 309860565883260852 rfl (by decide) (by unfold Allows; decide)
private theorem utilted984:Covers tilted 102 45 102 45:=
  extraCheck 339740775854998090 rfl (by decide) (by unfold Allows; decide)
private theorem utilted985:Covers tilted 103 45 103 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted986:Covers tilted 102 45 103 45:=
  byTotal 102 utilted984 utilted985
private theorem utilted987:Covers tilted 104 45 104 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted988:Covers tilted 102 45 104 45:=
  byTotal 103 utilted986 utilted987
private theorem utilted989:Covers tilted 102 44 104 45:=
  byIndex 44 utilted983 utilted988
private theorem utilted990:Covers tilted 99 44 104 45:=
  byTotal 101 utilted982 utilted989
private theorem utilted991:Covers tilted 99 42 104 45:=
  byIndex 43 utilted979 utilted990
private theorem utilted992:Covers tilted 105 42 109 43:=
  extraCheck 318855548727266853 rfl (by decide) (by unfold Allows; decide)
private theorem utilted993:Covers tilted 105 44 107 44:=
  extraCheck 318311903236804929 rfl (by decide) (by unfold Allows; decide)
private theorem utilted994:Covers tilted 105 45 105 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted995:Covers tilted 106 45 106 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted996:Covers tilted 105 45 106 45:=
  byTotal 105 utilted994 utilted995
private theorem utilted997:Covers tilted 107 45 107 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted998:Covers tilted 105 45 107 45:=
  byTotal 106 utilted996 utilted997
private theorem utilted999:Covers tilted 105 44 107 45:=
  byIndex 44 utilted993 utilted998
private theorem utilted1000:Covers tilted 108 44 109 44:=
  extraCheck 323946128139167647 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1001:Covers tilted 108 45 108 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1002:Covers tilted 109 45 109 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1003:Covers tilted 108 45 109 45:=
  byTotal 108 utilted1001 utilted1002
private theorem utilted1004:Covers tilted 108 44 109 45:=
  byIndex 44 utilted1000 utilted1003
private theorem utilted1005:Covers tilted 105 44 109 45:=
  byTotal 107 utilted999 utilted1004
private theorem utilted1006:Covers tilted 105 42 109 45:=
  byIndex 43 utilted992 utilted1005
private theorem utilted1007:Covers tilted 99 42 109 45:=
  byTotal 104 utilted991 utilted1006
private theorem utilted1008:Covers tilted 88 42 109 45:=
  byTotal 98 utilted970 utilted1007
private theorem utilted1009:Covers tilted 88 37 109 45:=
  byIndex 41 utilted917 utilted1008
private theorem utilted1010:Covers tilted 110 37 112 38:=
  checked 199 299361348452430913 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1011:Covers tilted 113 37 115 37:=
  checked 200 299935298908051392 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1012:Covers tilted 113 38 115 38:=
  checked 201 303933595634801166 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1013:Covers tilted 113 37 115 38:=
  byIndex 37 utilted1011 utilted1012
private theorem utilted1014:Covers tilted 110 37 115 38:=
  byTotal 112 utilted1010 utilted1013
private theorem utilted1015:Covers tilted 110 39 110 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1016:Covers tilted 111 39 111 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1017:Covers tilted 110 39 111 39:=
  byTotal 110 utilted1015 utilted1016
private theorem utilted1018:Covers tilted 112 39 112 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1019:Covers tilted 110 39 112 39:=
  byTotal 111 utilted1017 utilted1018
private theorem utilted1020:Covers tilted 113 39 113 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1021:Covers tilted 114 39 114 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1022:Covers tilted 113 39 114 39:=
  byTotal 113 utilted1020 utilted1021
private theorem utilted1023:Covers tilted 115 39 115 39:=
  extraCheck 283547008435629389 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1024:Covers tilted 113 39 115 39:=
  byTotal 114 utilted1022 utilted1023
private theorem utilted1025:Covers tilted 110 39 115 39:=
  byTotal 112 utilted1019 utilted1024
private theorem utilted1026:Covers tilted 110 37 115 39:=
  byIndex 38 utilted1014 utilted1025
private theorem utilted1027:Covers tilted 116 37 117 37:=
  checked 200 304934518791653701 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1028:Covers tilted 118 37 118 37:=
  checked 201 305881431113588922 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1029:Covers tilted 116 37 118 37:=
  byTotal 117 utilted1027 utilted1028
private theorem utilted1030:Covers tilted 116 38 118 38:=
  checked 202 309964218968365842 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1031:Covers tilted 116 37 118 38:=
  byIndex 37 utilted1029 utilted1030
private theorem utilted1032:Covers tilted 119 37 119 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1033:Covers tilted 120 37 120 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1034:Covers tilted 119 37 120 37:=
  byTotal 119 utilted1032 utilted1033
private theorem utilted1035:Covers tilted 119 38 119 38:=
  checked 202 312483528246446532 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1036:Covers tilted 120 38 120 38:=
  extraCheck 260106077458012104 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1037:Covers tilted 119 38 120 38:=
  byTotal 119 utilted1035 utilted1036
private theorem utilted1038:Covers tilted 119 37 120 38:=
  byIndex 37 utilted1034 utilted1037
private theorem utilted1039:Covers tilted 116 37 120 38:=
  byTotal 118 utilted1031 utilted1038
private theorem utilted1040:Covers tilted 116 39 120 39:=
  extraCheck 295319718654398403 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1041:Covers tilted 116 37 120 39:=
  byIndex 38 utilted1039 utilted1040
private theorem utilted1042:Covers tilted 110 37 120 39:=
  byTotal 115 utilted1026 utilted1041
private theorem utilted1043:Covers tilted 110 40 120 41:=
  extraCheck 305595591014965696 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1044:Covers tilted 110 37 120 41:=
  byIndex 39 utilted1042 utilted1043
private theorem utilted1045:Covers tilted 121 37 121 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1046:Covers tilted 122 37 122 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1047:Covers tilted 121 37 122 37:=
  byTotal 121 utilted1045 utilted1046
private theorem utilted1048:Covers tilted 123 37 123 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1049:Covers tilted 121 37 123 37:=
  byTotal 122 utilted1047 utilted1048
private theorem utilted1050:Covers tilted 121 38 123 38:=
  extraCheck 266346856043133149 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1051:Covers tilted 121 37 123 38:=
  byIndex 37 utilted1049 utilted1050
private theorem utilted1052:Covers tilted 124 37 124 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1053:Covers tilted 125 37 125 37:=
  extraCheck 265607823527943563 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1054:Covers tilted 124 37 125 37:=
  byTotal 124 utilted1052 utilted1053
private theorem utilted1055:Covers tilted 126 37 126 37:=
  extraCheck 267651073148420025 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1056:Covers tilted 124 37 126 37:=
  byTotal 125 utilted1054 utilted1055
private theorem utilted1057:Covers tilted 124 38 126 38:=
  extraCheck 272587634628254194 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1058:Covers tilted 124 37 126 38:=
  byIndex 37 utilted1056 utilted1057
private theorem utilted1059:Covers tilted 121 37 126 38:=
  byTotal 123 utilted1051 utilted1058
private theorem utilted1060:Covers tilted 121 39 126 39:=
  extraCheck 309446970916921220 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1061:Covers tilted 121 37 126 39:=
  byIndex 38 utilted1059 utilted1060
private theorem utilted1062:Covers tilted 127 37 131 38:=
  extraCheck 282988932270122603 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1063:Covers tilted 127 39 131 39:=
  extraCheck 321219681135690235 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1064:Covers tilted 127 37 131 39:=
  byIndex 38 utilted1062 utilted1063
private theorem utilted1065:Covers tilted 121 37 131 39:=
  byTotal 126 utilted1061 utilted1064
private theorem utilted1066:Covers tilted 121 40 126 41:=
  extraCheck 320204114412678429 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1067:Covers tilted 127 40 129 41:=
  extraCheck 327508376111534795 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1068:Covers tilted 130 40 131 41:=
  extraCheck 332377883910772372 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1069:Covers tilted 127 40 131 41:=
  byTotal 129 utilted1067 utilted1068
private theorem utilted1070:Covers tilted 121 40 131 41:=
  byTotal 126 utilted1066 utilted1069
private theorem utilted1071:Covers tilted 121 37 131 41:=
  byIndex 39 utilted1065 utilted1070
private theorem utilted1072:Covers tilted 110 37 131 41:=
  byTotal 120 utilted1044 utilted1071
private theorem utilted1073:Covers tilted 110 42 112 43:=
  extraCheck 327177280236907630 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1074:Covers tilted 113 42 115 42:=
  extraCheck 330149220646841013 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1075:Covers tilted 113 43 115 43:=
  extraCheck 335499011746548407 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1076:Covers tilted 113 42 115 43:=
  byIndex 42 utilted1074 utilted1075
private theorem utilted1077:Covers tilted 110 42 115 43:=
  byTotal 112 utilted1073 utilted1076
private theorem utilted1078:Covers tilted 110 44 112 44:=
  extraCheck 332397465492711724 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1079:Covers tilted 110 45 110 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1080:Covers tilted 111 45 111 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1081:Covers tilted 110 45 111 45:=
  byTotal 110 utilted1079 utilted1080
private theorem utilted1082:Covers tilted 112 45 112 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1083:Covers tilted 110 45 112 45:=
  byTotal 111 utilted1081 utilted1082
private theorem utilted1084:Covers tilted 110 44 112 45:=
  byIndex 44 utilted1078 utilted1083
private theorem utilted1085:Covers tilted 113 44 115 44:=
  extraCheck 340848802846255801 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1086:Covers tilted 113 45 113 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1087:Covers tilted 114 45 114 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1088:Covers tilted 113 45 114 45:=
  byTotal 113 utilted1086 utilted1087
private theorem utilted1089:Covers tilted 115 45 115 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1090:Covers tilted 113 45 115 45:=
  byTotal 114 utilted1088 utilted1089
private theorem utilted1091:Covers tilted 113 44 115 45:=
  byIndex 44 utilted1085 utilted1090
private theorem utilted1092:Covers tilted 110 44 115 45:=
  byTotal 112 utilted1084 utilted1091
private theorem utilted1093:Covers tilted 110 42 115 45:=
  byIndex 43 utilted1077 utilted1092
private theorem utilted1094:Covers tilted 116 42 116 42:=
  extraCheck 332879929202086838 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1095:Covers tilted 117 42 117 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1096:Covers tilted 116 42 117 42:=
  byTotal 116 utilted1094 utilted1095
private theorem utilted1097:Covers tilted 118 42 118 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1098:Covers tilted 116 42 118 42:=
  byTotal 117 utilted1096 utilted1097
private theorem utilted1099:Covers tilted 116 43 116 43:=
  extraCheck 338272922249761999 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1100:Covers tilted 117 43 117 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1101:Covers tilted 116 43 117 43:=
  byTotal 116 utilted1099 utilted1100
private theorem utilted1102:Covers tilted 118 43 118 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1103:Covers tilted 116 43 118 43:=
  byTotal 117 utilted1101 utilted1102
private theorem utilted1104:Covers tilted 116 42 118 43:=
  byIndex 42 utilted1098 utilted1103
private theorem utilted1105:Covers tilted 119 42 119 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1106:Covers tilted 120 42 120 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1107:Covers tilted 119 42 120 42:=
  byTotal 119 utilted1105 utilted1106
private theorem utilted1108:Covers tilted 119 43 119 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1109:Covers tilted 120 43 120 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1110:Covers tilted 119 43 120 43:=
  byTotal 119 utilted1108 utilted1109
private theorem utilted1111:Covers tilted 119 42 120 43:=
  byIndex 42 utilted1107 utilted1110
private theorem utilted1112:Covers tilted 116 42 120 43:=
  byTotal 118 utilted1104 utilted1111
private theorem utilted1113:Covers tilted 116 44 116 44:=
  extraCheck 343665915297437160 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1114:Covers tilted 117 44 117 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1115:Covers tilted 116 44 117 44:=
  byTotal 116 utilted1113 utilted1114
private theorem utilted1116:Covers tilted 118 44 118 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1117:Covers tilted 116 44 118 44:=
  byTotal 117 utilted1115 utilted1116
private theorem utilted1118:Covers tilted 116 45 116 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1119:Covers tilted 117 45 117 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1120:Covers tilted 116 45 117 45:=
  byTotal 116 utilted1118 utilted1119
private theorem utilted1121:Covers tilted 118 45 118 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1122:Covers tilted 116 45 118 45:=
  byTotal 117 utilted1120 utilted1121
private theorem utilted1123:Covers tilted 116 44 118 45:=
  byIndex 44 utilted1117 utilted1122
private theorem utilted1124:Covers tilted 119 44 119 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1125:Covers tilted 120 44 120 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1126:Covers tilted 119 44 120 44:=
  byTotal 119 utilted1124 utilted1125
private theorem utilted1127:Covers tilted 119 45 119 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1128:Covers tilted 120 45 120 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1129:Covers tilted 119 45 120 45:=
  byTotal 119 utilted1127 utilted1128
private theorem utilted1130:Covers tilted 119 44 120 45:=
  byIndex 44 utilted1126 utilted1129
private theorem utilted1131:Covers tilted 116 44 120 45:=
  byTotal 118 utilted1123 utilted1130
private theorem utilted1132:Covers tilted 116 42 120 45:=
  byIndex 43 utilted1112 utilted1131
private theorem utilted1133:Covers tilted 110 42 120 45:=
  byTotal 115 utilted1093 utilted1132
private theorem utilted1134:Covers tilted 121 42 121 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1135:Covers tilted 122 42 122 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1136:Covers tilted 121 42 122 42:=
  byTotal 121 utilted1134 utilted1135
private theorem utilted1137:Covers tilted 123 42 123 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1138:Covers tilted 121 42 123 42:=
  byTotal 122 utilted1136 utilted1137
private theorem utilted1139:Covers tilted 121 43 121 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1140:Covers tilted 122 43 122 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1141:Covers tilted 121 43 122 43:=
  byTotal 121 utilted1139 utilted1140
private theorem utilted1142:Covers tilted 123 43 123 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1143:Covers tilted 121 43 123 43:=
  byTotal 122 utilted1141 utilted1142
private theorem utilted1144:Covers tilted 121 42 123 43:=
  byIndex 42 utilted1138 utilted1143
private theorem utilted1145:Covers tilted 124 42 124 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1146:Covers tilted 125 42 125 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1147:Covers tilted 124 42 125 42:=
  byTotal 124 utilted1145 utilted1146
private theorem utilted1148:Covers tilted 126 42 126 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1149:Covers tilted 124 42 126 42:=
  byTotal 125 utilted1147 utilted1148
private theorem utilted1150:Covers tilted 124 43 124 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1151:Covers tilted 125 43 125 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1152:Covers tilted 124 43 125 43:=
  byTotal 124 utilted1150 utilted1151
private theorem utilted1153:Covers tilted 126 43 126 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1154:Covers tilted 124 43 126 43:=
  byTotal 125 utilted1152 utilted1153
private theorem utilted1155:Covers tilted 124 42 126 43:=
  byIndex 42 utilted1149 utilted1154
private theorem utilted1156:Covers tilted 121 42 126 43:=
  byTotal 123 utilted1144 utilted1155
private theorem utilted1157:Covers tilted 121 44 121 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1158:Covers tilted 122 44 122 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1159:Covers tilted 121 44 122 44:=
  byTotal 121 utilted1157 utilted1158
private theorem utilted1160:Covers tilted 123 44 123 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1161:Covers tilted 121 44 123 44:=
  byTotal 122 utilted1159 utilted1160
private theorem utilted1162:Covers tilted 121 45 121 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1163:Covers tilted 122 45 122 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1164:Covers tilted 121 45 122 45:=
  byTotal 121 utilted1162 utilted1163
private theorem utilted1165:Covers tilted 123 45 123 45:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1166:Covers tilted 121 45 123 45:=
  byTotal 122 utilted1164 utilted1165
private theorem utilted1167:Covers tilted 121 44 123 45:=
  byIndex 44 utilted1161 utilted1166
private theorem utilted1168:Covers tilted 124 44 124 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1169:Covers tilted 125 44 125 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1170:Covers tilted 124 44 125 44:=
  byTotal 124 utilted1168 utilted1169
private theorem utilted1171:Covers tilted 126 44 126 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1172:Covers tilted 124 44 126 44:=
  byTotal 125 utilted1170 utilted1171
private theorem utilted1173:Covers tilted 124 45 126 45:=
  empty_tile (by decide)
private theorem utilted1174:Covers tilted 124 44 126 45:=
  byIndex 44 utilted1172 utilted1173
private theorem utilted1175:Covers tilted 121 44 126 45:=
  byTotal 123 utilted1167 utilted1174
private theorem utilted1176:Covers tilted 121 42 126 45:=
  byIndex 43 utilted1156 utilted1175
private theorem utilted1177:Covers tilted 127 42 127 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1178:Covers tilted 128 42 128 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1179:Covers tilted 127 42 128 42:=
  byTotal 127 utilted1177 utilted1178
private theorem utilted1180:Covers tilted 129 42 129 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1181:Covers tilted 127 42 129 42:=
  byTotal 128 utilted1179 utilted1180
private theorem utilted1182:Covers tilted 127 43 127 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1183:Covers tilted 128 43 128 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1184:Covers tilted 127 43 128 43:=
  byTotal 127 utilted1182 utilted1183
private theorem utilted1185:Covers tilted 129 43 129 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1186:Covers tilted 127 43 129 43:=
  byTotal 128 utilted1184 utilted1185
private theorem utilted1187:Covers tilted 127 42 129 43:=
  byIndex 42 utilted1181 utilted1186
private theorem utilted1188:Covers tilted 130 42 130 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1189:Covers tilted 131 42 131 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1190:Covers tilted 130 42 131 42:=
  byTotal 130 utilted1188 utilted1189
private theorem utilted1191:Covers tilted 130 43 130 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1192:Covers tilted 131 43 131 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1193:Covers tilted 130 43 131 43:=
  byTotal 130 utilted1191 utilted1192
private theorem utilted1194:Covers tilted 130 42 131 43:=
  byIndex 42 utilted1190 utilted1193
private theorem utilted1195:Covers tilted 127 42 131 43:=
  byTotal 129 utilted1187 utilted1194
private theorem utilted1196:Covers tilted 127 44 127 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1197:Covers tilted 128 44 128 44:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1198:Covers tilted 127 44 128 44:=
  byTotal 127 utilted1196 utilted1197
private theorem utilted1199:Covers tilted 129 44 129 44:=
  empty_tile (by decide)
private theorem utilted1200:Covers tilted 127 44 129 44:=
  byTotal 128 utilted1198 utilted1199
private theorem utilted1201:Covers tilted 127 45 129 45:=
  empty_tile (by decide)
private theorem utilted1202:Covers tilted 127 44 129 45:=
  byIndex 44 utilted1200 utilted1201
private theorem utilted1203:Covers tilted 130 44 131 45:=
  empty_tile (by decide)
private theorem utilted1204:Covers tilted 127 44 131 45:=
  byTotal 129 utilted1202 utilted1203
private theorem utilted1205:Covers tilted 127 42 131 45:=
  byIndex 43 utilted1195 utilted1204
private theorem utilted1206:Covers tilted 121 42 131 45:=
  byTotal 126 utilted1176 utilted1205
private theorem utilted1207:Covers tilted 110 42 131 45:=
  byTotal 120 utilted1133 utilted1206
private theorem utilted1208:Covers tilted 110 37 131 45:=
  byIndex 41 utilted1072 utilted1207
private theorem utilted1209:Covers tilted 88 37 131 45:=
  byTotal 109 utilted1009 utilted1208
private theorem utilted1210:Covers tilted 88 46 93 47:=
  extraCheck 321024224379813299 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1211:Covers tilted 88 48 90 48:=
  extraCheck 345450526318569349 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1212:Covers tilted 88 49 90 49:=
  extraCheck 350403528369780682 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1213:Covers tilted 88 48 90 49:=
  byIndex 48 utilted1211 utilted1212
private theorem utilted1214:Covers tilted 91 48 91 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1215:Covers tilted 92 48 92 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1216:Covers tilted 91 48 92 48:=
  byTotal 91 utilted1214 utilted1215
private theorem utilted1217:Covers tilted 93 48 93 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1218:Covers tilted 91 48 93 48:=
  byTotal 92 utilted1216 utilted1217
private theorem utilted1219:Covers tilted 91 49 91 49:=
  extraCheck 354019556477001257 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1220:Covers tilted 92 49 92 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1221:Covers tilted 91 49 92 49:=
  byTotal 91 utilted1219 utilted1220
private theorem utilted1222:Covers tilted 93 49 93 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1223:Covers tilted 91 49 93 49:=
  byTotal 92 utilted1221 utilted1222
private theorem utilted1224:Covers tilted 91 48 93 49:=
  byIndex 48 utilted1218 utilted1223
private theorem utilted1225:Covers tilted 88 48 93 49:=
  byTotal 90 utilted1213 utilted1224
private theorem utilted1226:Covers tilted 88 46 93 49:=
  byIndex 47 utilted1210 utilted1225
private theorem utilted1227:Covers tilted 94 46 98 47:=
  extraCheck 337160900295120261 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1228:Covers tilted 94 48 94 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1229:Covers tilted 95 48 95 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1230:Covers tilted 94 48 95 48:=
  byTotal 94 utilted1228 utilted1229
private theorem utilted1231:Covers tilted 96 48 96 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1232:Covers tilted 94 48 96 48:=
  byTotal 95 utilted1230 utilted1231
private theorem utilted1233:Covers tilted 94 49 94 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1234:Covers tilted 95 49 95 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1235:Covers tilted 94 49 95 49:=
  byTotal 94 utilted1233 utilted1234
private theorem utilted1236:Covers tilted 96 49 96 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1237:Covers tilted 94 49 96 49:=
  byTotal 95 utilted1235 utilted1236
private theorem utilted1238:Covers tilted 94 48 96 49:=
  byIndex 48 utilted1232 utilted1237
private theorem utilted1239:Covers tilted 97 48 97 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1240:Covers tilted 98 48 98 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1241:Covers tilted 97 48 98 48:=
  byTotal 97 utilted1239 utilted1240
private theorem utilted1242:Covers tilted 97 49 97 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1243:Covers tilted 98 49 98 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1244:Covers tilted 97 49 98 49:=
  byTotal 97 utilted1242 utilted1243
private theorem utilted1245:Covers tilted 97 48 98 49:=
  byIndex 48 utilted1241 utilted1244
private theorem utilted1246:Covers tilted 94 48 98 49:=
  byTotal 96 utilted1238 utilted1245
private theorem utilted1247:Covers tilted 94 46 98 49:=
  byIndex 47 utilted1227 utilted1246
private theorem utilted1248:Covers tilted 88 46 98 49:=
  byTotal 93 utilted1226 utilted1247
private theorem utilted1249:Covers tilted 99 46 101 46:=
  extraCheck 341724471226123609 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1250:Covers tilted 99 47 101 47:=
  extraCheck 346842905844304439 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1251:Covers tilted 99 46 101 47:=
  byIndex 46 utilted1249 utilted1250
private theorem utilted1252:Covers tilted 102 46 102 46:=
  extraCheck 344905508441181961 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1253:Covers tilted 103 46 103 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1254:Covers tilted 102 46 103 46:=
  byTotal 102 utilted1252 utilted1253
private theorem utilted1255:Covers tilted 104 46 104 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1256:Covers tilted 102 46 104 46:=
  byTotal 103 utilted1254 utilted1255
private theorem utilted1257:Covers tilted 102 47 102 47:=
  extraCheck 350070241027365832 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1258:Covers tilted 103 47 103 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1259:Covers tilted 102 47 103 47:=
  byTotal 102 utilted1257 utilted1258
private theorem utilted1260:Covers tilted 104 47 104 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1261:Covers tilted 102 47 104 47:=
  byTotal 103 utilted1259 utilted1260
private theorem utilted1262:Covers tilted 102 46 104 47:=
  byIndex 46 utilted1256 utilted1261
private theorem utilted1263:Covers tilted 99 46 104 47:=
  byTotal 101 utilted1251 utilted1262
private theorem utilted1264:Covers tilted 99 48 99 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1265:Covers tilted 100 48 100 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1266:Covers tilted 99 48 100 48:=
  byTotal 99 utilted1264 utilted1265
private theorem utilted1267:Covers tilted 101 48 101 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1268:Covers tilted 99 48 101 48:=
  byTotal 100 utilted1266 utilted1267
private theorem utilted1269:Covers tilted 99 49 99 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1270:Covers tilted 100 49 100 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1271:Covers tilted 99 49 100 49:=
  byTotal 99 utilted1269 utilted1270
private theorem utilted1272:Covers tilted 101 49 101 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1273:Covers tilted 99 49 101 49:=
  byTotal 100 utilted1271 utilted1272
private theorem utilted1274:Covers tilted 99 48 101 49:=
  byIndex 48 utilted1268 utilted1273
private theorem utilted1275:Covers tilted 102 48 102 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1276:Covers tilted 103 48 103 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1277:Covers tilted 102 48 103 48:=
  byTotal 102 utilted1275 utilted1276
private theorem utilted1278:Covers tilted 104 48 104 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1279:Covers tilted 102 48 104 48:=
  byTotal 103 utilted1277 utilted1278
private theorem utilted1280:Covers tilted 102 49 102 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1281:Covers tilted 103 49 103 49:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1282:Covers tilted 102 49 103 49:=
  byTotal 102 utilted1280 utilted1281
private theorem utilted1283:Covers tilted 104 49 104 49:=
  empty_tile (by decide)
private theorem utilted1284:Covers tilted 102 49 104 49:=
  byTotal 103 utilted1282 utilted1283
private theorem utilted1285:Covers tilted 102 48 104 49:=
  byIndex 48 utilted1279 utilted1284
private theorem utilted1286:Covers tilted 99 48 104 49:=
  byTotal 101 utilted1274 utilted1285
private theorem utilted1287:Covers tilted 99 46 104 49:=
  byIndex 47 utilted1263 utilted1286
private theorem utilted1288:Covers tilted 105 46 105 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1289:Covers tilted 106 46 106 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1290:Covers tilted 105 46 106 46:=
  byTotal 105 utilted1288 utilted1289
private theorem utilted1291:Covers tilted 107 46 107 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1292:Covers tilted 105 46 107 46:=
  byTotal 106 utilted1290 utilted1291
private theorem utilted1293:Covers tilted 105 47 105 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1294:Covers tilted 106 47 106 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1295:Covers tilted 105 47 106 47:=
  byTotal 105 utilted1293 utilted1294
private theorem utilted1296:Covers tilted 107 47 107 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1297:Covers tilted 105 47 107 47:=
  byTotal 106 utilted1295 utilted1296
private theorem utilted1298:Covers tilted 105 46 107 47:=
  byIndex 46 utilted1292 utilted1297
private theorem utilted1299:Covers tilted 108 46 108 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1300:Covers tilted 109 46 109 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1301:Covers tilted 108 46 109 46:=
  byTotal 108 utilted1299 utilted1300
private theorem utilted1302:Covers tilted 108 47 108 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1303:Covers tilted 109 47 109 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1304:Covers tilted 108 47 109 47:=
  byTotal 108 utilted1302 utilted1303
private theorem utilted1305:Covers tilted 108 46 109 47:=
  byIndex 46 utilted1301 utilted1304
private theorem utilted1306:Covers tilted 105 46 109 47:=
  byTotal 107 utilted1298 utilted1305
private theorem utilted1307:Covers tilted 105 48 105 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1308:Covers tilted 106 48 106 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1309:Covers tilted 105 48 106 48:=
  byTotal 105 utilted1307 utilted1308
private theorem utilted1310:Covers tilted 107 48 107 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1311:Covers tilted 105 48 107 48:=
  byTotal 106 utilted1309 utilted1310
private theorem utilted1312:Covers tilted 105 49 107 49:=
  empty_tile (by decide)
private theorem utilted1313:Covers tilted 105 48 107 49:=
  byIndex 48 utilted1311 utilted1312
private theorem utilted1314:Covers tilted 108 48 108 48:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1315:Covers tilted 109 48 109 48:=
  empty_tile (by decide)
private theorem utilted1316:Covers tilted 108 48 109 48:=
  byTotal 108 utilted1314 utilted1315
private theorem utilted1317:Covers tilted 108 49 109 49:=
  empty_tile (by decide)
private theorem utilted1318:Covers tilted 108 48 109 49:=
  byIndex 48 utilted1316 utilted1317
private theorem utilted1319:Covers tilted 105 48 109 49:=
  byTotal 107 utilted1313 utilted1318
private theorem utilted1320:Covers tilted 105 46 109 49:=
  byIndex 47 utilted1306 utilted1319
private theorem utilted1321:Covers tilted 99 46 109 49:=
  byTotal 104 utilted1287 utilted1320
private theorem utilted1322:Covers tilted 88 46 109 49:=
  byTotal 98 utilted1248 utilted1321
private theorem utilted1323:Covers tilted 88 50 90 50:=
  extraCheck 355356530420992015 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1324:Covers tilted 88 51 88 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1325:Covers tilted 89 51 89 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1326:Covers tilted 88 51 89 51:=
  byTotal 88 utilted1324 utilted1325
private theorem utilted1327:Covers tilted 90 51 90 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1328:Covers tilted 88 51 90 51:=
  byTotal 89 utilted1326 utilted1327
private theorem utilted1329:Covers tilted 88 50 90 51:=
  byIndex 50 utilted1323 utilted1328
private theorem utilted1330:Covers tilted 91 50 91 50:=
  extraCheck 359021952516250904 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1331:Covers tilted 92 50 92 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1332:Covers tilted 91 50 92 50:=
  byTotal 91 utilted1330 utilted1331
private theorem utilted1333:Covers tilted 93 50 93 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1334:Covers tilted 91 50 93 50:=
  byTotal 92 utilted1332 utilted1333
private theorem utilted1335:Covers tilted 91 51 91 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1336:Covers tilted 92 51 92 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1337:Covers tilted 91 51 92 51:=
  byTotal 91 utilted1335 utilted1336
private theorem utilted1338:Covers tilted 93 51 93 51:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1339:Covers tilted 91 51 93 51:=
  byTotal 92 utilted1337 utilted1338
private theorem utilted1340:Covers tilted 91 50 93 51:=
  byIndex 50 utilted1334 utilted1339
private theorem utilted1341:Covers tilted 88 50 93 51:=
  byTotal 90 utilted1329 utilted1340
private theorem utilted1342:Covers tilted 88 52 88 52:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1343:Covers tilted 89 52 89 52:=
  empty_tile (by decide)
private theorem utilted1344:Covers tilted 88 52 89 52:=
  byTotal 88 utilted1342 utilted1343
private theorem utilted1345:Covers tilted 90 52 90 52:=
  empty_tile (by decide)
private theorem utilted1346:Covers tilted 88 52 90 52:=
  byTotal 89 utilted1344 utilted1345
private theorem utilted1347:Covers tilted 88 53 90 53:=
  empty_tile (by decide)
private theorem utilted1348:Covers tilted 88 52 90 53:=
  byIndex 52 utilted1346 utilted1347
private theorem utilted1349:Covers tilted 91 52 93 53:=
  empty_tile (by decide)
private theorem utilted1350:Covers tilted 88 52 93 53:=
  byTotal 90 utilted1348 utilted1349
private theorem utilted1351:Covers tilted 88 50 93 53:=
  byIndex 51 utilted1341 utilted1350
private theorem utilted1352:Covers tilted 94 50 94 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1353:Covers tilted 95 50 95 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1354:Covers tilted 94 50 95 50:=
  byTotal 94 utilted1352 utilted1353
private theorem utilted1355:Covers tilted 96 50 96 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1356:Covers tilted 94 50 96 50:=
  byTotal 95 utilted1354 utilted1355
private theorem utilted1357:Covers tilted 94 51 96 51:=
  empty_tile (by decide)
private theorem utilted1358:Covers tilted 94 50 96 51:=
  byIndex 50 utilted1356 utilted1357
private theorem utilted1359:Covers tilted 97 50 97 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1360:Covers tilted 98 50 98 50:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1361:Covers tilted 97 50 98 50:=
  byTotal 97 utilted1359 utilted1360
private theorem utilted1362:Covers tilted 97 51 98 51:=
  empty_tile (by decide)
private theorem utilted1363:Covers tilted 97 50 98 51:=
  byIndex 50 utilted1361 utilted1362
private theorem utilted1364:Covers tilted 94 50 98 51:=
  byTotal 96 utilted1358 utilted1363
private theorem utilted1365:Covers tilted 94 52 98 53:=
  empty_tile (by decide)
private theorem utilted1366:Covers tilted 94 50 98 53:=
  byIndex 51 utilted1364 utilted1365
private theorem utilted1367:Covers tilted 88 50 98 53:=
  byTotal 93 utilted1351 utilted1366
private theorem utilted1368:Covers tilted 99 50 109 53:=
  empty_tile (by decide)
private theorem utilted1369:Covers tilted 88 50 109 53:=
  byTotal 98 utilted1367 utilted1368
private theorem utilted1370:Covers tilted 88 46 109 53:=
  byIndex 49 utilted1322 utilted1369
private theorem utilted1371:Covers tilted 110 46 110 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1372:Covers tilted 111 46 111 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1373:Covers tilted 110 46 111 46:=
  byTotal 110 utilted1371 utilted1372
private theorem utilted1374:Covers tilted 112 46 112 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1375:Covers tilted 110 46 112 46:=
  byTotal 111 utilted1373 utilted1374
private theorem utilted1376:Covers tilted 110 47 110 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1377:Covers tilted 111 47 111 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1378:Covers tilted 110 47 111 47:=
  byTotal 110 utilted1376 utilted1377
private theorem utilted1379:Covers tilted 112 47 112 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1380:Covers tilted 110 47 112 47:=
  byTotal 111 utilted1378 utilted1379
private theorem utilted1381:Covers tilted 110 46 112 47:=
  byIndex 46 utilted1375 utilted1380
private theorem utilted1382:Covers tilted 113 46 113 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1383:Covers tilted 114 46 114 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1384:Covers tilted 113 46 114 46:=
  byTotal 113 utilted1382 utilted1383
private theorem utilted1385:Covers tilted 115 46 115 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1386:Covers tilted 113 46 115 46:=
  byTotal 114 utilted1384 utilted1385
private theorem utilted1387:Covers tilted 113 47 113 47:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1388:Covers tilted 114 47 114 47:=
  empty_tile (by decide)
private theorem utilted1389:Covers tilted 113 47 114 47:=
  byTotal 113 utilted1387 utilted1388
private theorem utilted1390:Covers tilted 115 47 115 47:=
  empty_tile (by decide)
private theorem utilted1391:Covers tilted 113 47 115 47:=
  byTotal 114 utilted1389 utilted1390
private theorem utilted1392:Covers tilted 113 46 115 47:=
  byIndex 46 utilted1386 utilted1391
private theorem utilted1393:Covers tilted 110 46 115 47:=
  byTotal 112 utilted1381 utilted1392
private theorem utilted1394:Covers tilted 110 48 115 49:=
  empty_tile (by decide)
private theorem utilted1395:Covers tilted 110 46 115 49:=
  byIndex 47 utilted1393 utilted1394
private theorem utilted1396:Covers tilted 116 46 116 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1397:Covers tilted 117 46 117 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1398:Covers tilted 116 46 117 46:=
  byTotal 116 utilted1396 utilted1397
private theorem utilted1399:Covers tilted 118 46 118 46:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1400:Covers tilted 116 46 118 46:=
  byTotal 117 utilted1398 utilted1399
private theorem utilted1401:Covers tilted 116 47 118 47:=
  empty_tile (by decide)
private theorem utilted1402:Covers tilted 116 46 118 47:=
  byIndex 46 utilted1400 utilted1401
private theorem utilted1403:Covers tilted 119 46 120 47:=
  empty_tile (by decide)
private theorem utilted1404:Covers tilted 116 46 120 47:=
  byTotal 118 utilted1402 utilted1403
private theorem utilted1405:Covers tilted 116 48 120 49:=
  empty_tile (by decide)
private theorem utilted1406:Covers tilted 116 46 120 49:=
  byIndex 47 utilted1404 utilted1405
private theorem utilted1407:Covers tilted 110 46 120 49:=
  byTotal 115 utilted1395 utilted1406
private theorem utilted1408:Covers tilted 121 46 131 49:=
  empty_tile (by decide)
private theorem utilted1409:Covers tilted 110 46 131 49:=
  byTotal 120 utilted1407 utilted1408
private theorem utilted1410:Covers tilted 110 50 131 53:=
  empty_tile (by decide)
private theorem utilted1411:Covers tilted 110 46 131 53:=
  byIndex 49 utilted1409 utilted1410
private theorem utilted1412:Covers tilted 88 46 131 53:=
  byTotal 109 utilted1370 utilted1411
private theorem utilted1413:Covers tilted 88 37 131 53:=
  byIndex 45 utilted1209 utilted1412
private theorem utilted1414:Covers tilted 132 37 137 38:=
  extraCheck 295470489440364693 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1415:Covers tilted 132 39 134 39:=
  extraCheck 328283307266951643 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1416:Covers tilted 135 39 135 39:=
  extraCheck 330637849310705446 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1417:Covers tilted 136 39 136 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1418:Covers tilted 135 39 136 39:=
  byTotal 135 utilted1416 utilted1417
private theorem utilted1419:Covers tilted 137 39 137 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1420:Covers tilted 135 39 137 39:=
  byTotal 136 utilted1418 utilted1419
private theorem utilted1421:Covers tilted 132 39 137 39:=
  byTotal 134 utilted1415 utilted1420
private theorem utilted1422:Covers tilted 132 37 137 39:=
  byIndex 38 utilted1414 utilted1421
private theorem utilted1423:Covers tilted 138 37 142 38:=
  extraCheck 305871787082233101 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1424:Covers tilted 138 39 138 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1425:Covers tilted 139 39 139 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1426:Covers tilted 138 39 139 39:=
  byTotal 138 utilted1424 utilted1425
private theorem utilted1427:Covers tilted 140 39 140 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1428:Covers tilted 138 39 140 39:=
  byTotal 139 utilted1426 utilted1427
private theorem utilted1429:Covers tilted 141 39 141 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1430:Covers tilted 142 39 142 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1431:Covers tilted 141 39 142 39:=
  byTotal 141 utilted1429 utilted1430
private theorem utilted1432:Covers tilted 138 39 142 39:=
  byTotal 140 utilted1428 utilted1431
private theorem utilted1433:Covers tilted 138 37 142 39:=
  byIndex 38 utilted1423 utilted1432
private theorem utilted1434:Covers tilted 132 37 142 39:=
  byTotal 137 utilted1422 utilted1433
private theorem utilted1435:Covers tilted 132 40 134 40:=
  extraCheck 333982726438290191 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1436:Covers tilted 132 41 134 41:=
  extraCheck 339682145609628738 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1437:Covers tilted 132 40 134 41:=
  byIndex 40 utilted1435 utilted1436
private theorem utilted1438:Covers tilted 135 40 135 40:=
  extraCheck 336377374409976486 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1439:Covers tilted 136 40 136 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1440:Covers tilted 135 40 136 40:=
  byTotal 135 utilted1438 utilted1439
private theorem utilted1441:Covers tilted 137 40 137 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1442:Covers tilted 135 40 137 40:=
  byTotal 136 utilted1440 utilted1441
private theorem utilted1443:Covers tilted 135 41 135 41:=
  extraCheck 342116899509247527 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1444:Covers tilted 136 41 136 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1445:Covers tilted 135 41 136 41:=
  byTotal 135 utilted1443 utilted1444
private theorem utilted1446:Covers tilted 137 41 137 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1447:Covers tilted 135 41 137 41:=
  byTotal 136 utilted1445 utilted1446
private theorem utilted1448:Covers tilted 135 40 137 41:=
  byIndex 40 utilted1442 utilted1447
private theorem utilted1449:Covers tilted 132 40 137 41:=
  byTotal 134 utilted1437 utilted1448
private theorem utilted1450:Covers tilted 138 40 138 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1451:Covers tilted 139 40 139 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1452:Covers tilted 138 40 139 40:=
  byTotal 138 utilted1450 utilted1451
private theorem utilted1453:Covers tilted 140 40 140 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1454:Covers tilted 138 40 140 40:=
  byTotal 139 utilted1452 utilted1453
private theorem utilted1455:Covers tilted 138 41 138 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1456:Covers tilted 139 41 139 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1457:Covers tilted 138 41 139 41:=
  byTotal 138 utilted1455 utilted1456
private theorem utilted1458:Covers tilted 140 41 140 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1459:Covers tilted 138 41 140 41:=
  byTotal 139 utilted1457 utilted1458
private theorem utilted1460:Covers tilted 138 40 140 41:=
  byIndex 40 utilted1454 utilted1459
private theorem utilted1461:Covers tilted 141 40 141 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1462:Covers tilted 142 40 142 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1463:Covers tilted 141 40 142 40:=
  byTotal 141 utilted1461 utilted1462
private theorem utilted1464:Covers tilted 141 41 141 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1465:Covers tilted 142 41 142 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1466:Covers tilted 141 41 142 41:=
  byTotal 141 utilted1464 utilted1465
private theorem utilted1467:Covers tilted 141 40 142 41:=
  byIndex 40 utilted1463 utilted1466
private theorem utilted1468:Covers tilted 138 40 142 41:=
  byTotal 140 utilted1460 utilted1467
private theorem utilted1469:Covers tilted 132 40 142 41:=
  byTotal 137 utilted1449 utilted1468
private theorem utilted1470:Covers tilted 132 37 142 41:=
  byIndex 39 utilted1434 utilted1469
private theorem utilted1471:Covers tilted 143 37 148 38:=
  extraCheck 318353344252475191 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1472:Covers tilted 143 39 143 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1473:Covers tilted 144 39 144 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1474:Covers tilted 143 39 144 39:=
  byTotal 143 utilted1472 utilted1473
private theorem utilted1475:Covers tilted 145 39 145 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1476:Covers tilted 143 39 145 39:=
  byTotal 144 utilted1474 utilted1475
private theorem utilted1477:Covers tilted 146 39 146 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1478:Covers tilted 147 39 147 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1479:Covers tilted 146 39 147 39:=
  byTotal 146 utilted1477 utilted1478
private theorem utilted1480:Covers tilted 148 39 148 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1481:Covers tilted 146 39 148 39:=
  byTotal 147 utilted1479 utilted1480
private theorem utilted1482:Covers tilted 143 39 148 39:=
  byTotal 145 utilted1476 utilted1481
private theorem utilted1483:Covers tilted 143 37 148 39:=
  byIndex 38 utilted1471 utilted1482
private theorem utilted1484:Covers tilted 149 37 153 38:=
  extraCheck 328754641894343599 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1485:Covers tilted 149 39 149 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1486:Covers tilted 150 39 150 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1487:Covers tilted 149 39 150 39:=
  byTotal 149 utilted1485 utilted1486
private theorem utilted1488:Covers tilted 151 39 151 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1489:Covers tilted 149 39 151 39:=
  byTotal 150 utilted1487 utilted1488
private theorem utilted1490:Covers tilted 152 39 152 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1491:Covers tilted 153 39 153 39:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1492:Covers tilted 152 39 153 39:=
  byTotal 152 utilted1490 utilted1491
private theorem utilted1493:Covers tilted 149 39 153 39:=
  byTotal 151 utilted1489 utilted1492
private theorem utilted1494:Covers tilted 149 37 153 39:=
  byIndex 38 utilted1484 utilted1493
private theorem utilted1495:Covers tilted 143 37 153 39:=
  byTotal 148 utilted1483 utilted1494
private theorem utilted1496:Covers tilted 143 40 143 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1497:Covers tilted 144 40 144 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1498:Covers tilted 143 40 144 40:=
  byTotal 143 utilted1496 utilted1497
private theorem utilted1499:Covers tilted 145 40 145 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1500:Covers tilted 143 40 145 40:=
  byTotal 144 utilted1498 utilted1499
private theorem utilted1501:Covers tilted 143 41 143 41:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1502:Covers tilted 144 41 144 41:=
  empty_tile (by decide)
private theorem utilted1503:Covers tilted 143 41 144 41:=
  byTotal 143 utilted1501 utilted1502
private theorem utilted1504:Covers tilted 145 41 145 41:=
  empty_tile (by decide)
private theorem utilted1505:Covers tilted 143 41 145 41:=
  byTotal 144 utilted1503 utilted1504
private theorem utilted1506:Covers tilted 143 40 145 41:=
  byIndex 40 utilted1500 utilted1505
private theorem utilted1507:Covers tilted 146 40 146 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1508:Covers tilted 147 40 147 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1509:Covers tilted 146 40 147 40:=
  byTotal 146 utilted1507 utilted1508
private theorem utilted1510:Covers tilted 148 40 148 40:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1511:Covers tilted 146 40 148 40:=
  byTotal 147 utilted1509 utilted1510
private theorem utilted1512:Covers tilted 146 41 148 41:=
  empty_tile (by decide)
private theorem utilted1513:Covers tilted 146 40 148 41:=
  byIndex 40 utilted1511 utilted1512
private theorem utilted1514:Covers tilted 143 40 148 41:=
  byTotal 145 utilted1506 utilted1513
private theorem utilted1515:Covers tilted 149 40 153 41:=
  empty_tile (by decide)
private theorem utilted1516:Covers tilted 143 40 153 41:=
  byTotal 148 utilted1514 utilted1515
private theorem utilted1517:Covers tilted 143 37 153 41:=
  byIndex 39 utilted1495 utilted1516
private theorem utilted1518:Covers tilted 132 37 153 41:=
  byTotal 142 utilted1470 utilted1517
private theorem utilted1519:Covers tilted 132 42 132 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1520:Covers tilted 133 42 133 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1521:Covers tilted 132 42 133 42:=
  byTotal 132 utilted1519 utilted1520
private theorem utilted1522:Covers tilted 134 42 134 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1523:Covers tilted 132 42 134 42:=
  byTotal 133 utilted1521 utilted1522
private theorem utilted1524:Covers tilted 132 43 132 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1525:Covers tilted 133 43 133 43:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1526:Covers tilted 132 43 133 43:=
  byTotal 132 utilted1524 utilted1525
private theorem utilted1527:Covers tilted 134 43 134 43:=
  empty_tile (by decide)
private theorem utilted1528:Covers tilted 132 43 134 43:=
  byTotal 133 utilted1526 utilted1527
private theorem utilted1529:Covers tilted 132 42 134 43:=
  byIndex 42 utilted1523 utilted1528
private theorem utilted1530:Covers tilted 135 42 135 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1531:Covers tilted 136 42 136 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1532:Covers tilted 135 42 136 42:=
  byTotal 135 utilted1530 utilted1531
private theorem utilted1533:Covers tilted 137 42 137 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1534:Covers tilted 135 42 137 42:=
  byTotal 136 utilted1532 utilted1533
private theorem utilted1535:Covers tilted 135 43 137 43:=
  empty_tile (by decide)
private theorem utilted1536:Covers tilted 135 42 137 43:=
  byIndex 42 utilted1534 utilted1535
private theorem utilted1537:Covers tilted 132 42 137 43:=
  byTotal 134 utilted1529 utilted1536
private theorem utilted1538:Covers tilted 132 44 137 45:=
  empty_tile (by decide)
private theorem utilted1539:Covers tilted 132 42 137 45:=
  byIndex 43 utilted1537 utilted1538
private theorem utilted1540:Covers tilted 138 42 138 42:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1541:Covers tilted 139 42 139 42:=
  empty_tile (by decide)
private theorem utilted1542:Covers tilted 138 42 139 42:=
  byTotal 138 utilted1540 utilted1541
private theorem utilted1543:Covers tilted 140 42 140 42:=
  empty_tile (by decide)
private theorem utilted1544:Covers tilted 138 42 140 42:=
  byTotal 139 utilted1542 utilted1543
private theorem utilted1545:Covers tilted 138 43 140 43:=
  empty_tile (by decide)
private theorem utilted1546:Covers tilted 138 42 140 43:=
  byIndex 42 utilted1544 utilted1545
private theorem utilted1547:Covers tilted 141 42 142 43:=
  empty_tile (by decide)
private theorem utilted1548:Covers tilted 138 42 142 43:=
  byTotal 140 utilted1546 utilted1547
private theorem utilted1549:Covers tilted 138 44 142 45:=
  empty_tile (by decide)
private theorem utilted1550:Covers tilted 138 42 142 45:=
  byIndex 43 utilted1548 utilted1549
private theorem utilted1551:Covers tilted 132 42 142 45:=
  byTotal 137 utilted1539 utilted1550
private theorem utilted1552:Covers tilted 143 42 153 45:=
  empty_tile (by decide)
private theorem utilted1553:Covers tilted 132 42 153 45:=
  byTotal 142 utilted1551 utilted1552
private theorem utilted1554:Covers tilted 132 37 153 45:=
  byIndex 41 utilted1518 utilted1553
private theorem utilted1555:Covers tilted 154 37 156 38:=
  extraCheck 334995420479464644 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1556:Covers tilted 157 37 159 37:=
  extraCheck 335078310624143284 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1557:Covers tilted 157 38 159 38:=
  extraCheck 341236199064585689 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1558:Covers tilted 157 37 159 38:=
  byIndex 37 utilted1556 utilted1557
private theorem utilted1559:Covers tilted 154 37 159 38:=
  byTotal 156 utilted1555 utilted1558
private theorem utilted1560:Covers tilted 154 39 159 39:=
  empty_tile (by decide)
private theorem utilted1561:Covers tilted 154 37 159 39:=
  byIndex 38 utilted1559 utilted1560
private theorem utilted1562:Covers tilted 160 37 161 37:=
  extraCheck 339164809865096209 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1563:Covers tilted 162 37 162 37:=
  extraCheck 341208059485572672 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1564:Covers tilted 160 37 162 37:=
  byTotal 161 utilted1562 utilted1563
private theorem utilted1565:Covers tilted 160 38 162 38:=
  empty_tile (by decide)
private theorem utilted1566:Covers tilted 160 37 162 38:=
  byIndex 37 utilted1564 utilted1565
private theorem utilted1567:Covers tilted 163 37 163 37:=
  separate91 rfl (by unfold ridge91;decide)
private theorem utilted1568:Covers tilted 164 37 164 37:=
  empty_tile (by decide)
private theorem utilted1569:Covers tilted 163 37 164 37:=
  byTotal 163 utilted1567 utilted1568
private theorem utilted1570:Covers tilted 163 38 164 38:=
  empty_tile (by decide)
private theorem utilted1571:Covers tilted 163 37 164 38:=
  byIndex 37 utilted1569 utilted1570
private theorem utilted1572:Covers tilted 160 37 164 38:=
  byTotal 162 utilted1566 utilted1571
private theorem utilted1573:Covers tilted 160 39 164 39:=
  empty_tile (by decide)
private theorem utilted1574:Covers tilted 160 37 164 39:=
  byIndex 38 utilted1572 utilted1573
private theorem utilted1575:Covers tilted 154 37 164 39:=
  byTotal 159 utilted1561 utilted1574
private theorem utilted1576:Covers tilted 154 40 164 41:=
  empty_tile (by decide)
private theorem utilted1577:Covers tilted 154 37 164 41:=
  byIndex 39 utilted1575 utilted1576
private theorem utilted1578:Covers tilted 165 37 174 41:=
  empty_tile (by decide)
private theorem utilted1579:Covers tilted 154 37 174 41:=
  byTotal 164 utilted1577 utilted1578
private theorem utilted1580:Covers tilted 154 42 174 45:=
  empty_tile (by decide)
private theorem utilted1581:Covers tilted 154 37 174 45:=
  byIndex 41 utilted1579 utilted1580
private theorem utilted1582:Covers tilted 132 37 174 45:=
  byTotal 153 utilted1554 utilted1581
private theorem utilted1583:Covers tilted 132 46 174 53:=
  empty_tile (by decide)
private theorem utilted1584:Covers tilted 132 37 174 53:=
  byIndex 45 utilted1582 utilted1583
private theorem utilted1585:Covers tilted 88 37 174 53:=
  byTotal 131 utilted1413 utilted1584
private theorem utilted1586:Covers tilted 88 54 174 69:=
  empty_tile (by decide)
private theorem utilted1587:Covers tilted 88 37 174 69:=
  byIndex 53 utilted1585 utilted1586
private theorem utilted1588:Covers tilted 1 37 174 69:=
  byTotal 87 utilted840 utilted1587
private theorem utilted1589:Covers tilted 1 3 174 69:=
  byIndex 36 utilted445 utilted1588
private theorem utilted1590:Covers tilted 175 3 218 11:=
  checked 160 48231166328138606 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1591:Covers tilted 175 12 218 19:=
  checked 181 154976900817661884 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1592:Covers tilted 175 3 218 19:=
  byIndex 11 utilted1590 utilted1591
private theorem utilted1593:Covers tilted 219 3 261 19:=
  checked 181 185251258394627408 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1594:Covers tilted 175 3 261 19:=
  byTotal 218 utilted1592 utilted1593
private theorem utilted1595:Covers tilted 175 20 196 24:=
  checked 194 223940836304730843 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1596:Covers tilted 175 25 196 28:=
  checked 200 282273127338046030 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1597:Covers tilted 175 20 196 28:=
  byIndex 24 utilted1595 utilted1596
private theorem utilted1598:Covers tilted 197 20 218 24:=
  checked 200 241118506046601916 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1599:Covers tilted 197 25 218 28:=
  extraCheck 256175056860069720 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1600:Covers tilted 197 20 218 28:=
  byIndex 24 utilted1598 utilted1599
private theorem utilted1601:Covers tilted 175 20 218 28:=
  byTotal 196 utilted1597 utilted1600
private theorem utilted1602:Covers tilted 175 29 196 32:=
  extraCheck 291084946362887619 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1603:Covers tilted 175 33 180 34:=
  extraCheck 317313378407431414 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1604:Covers tilted 175 35 180 36:=
  empty_tile (by decide)
private theorem utilted1605:Covers tilted 175 33 180 36:=
  byIndex 34 utilted1603 utilted1604
private theorem utilted1606:Covers tilted 181 33 185 34:=
  extraCheck 325911955655351875 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1607:Covers tilted 181 35 185 36:=
  empty_tile (by decide)
private theorem utilted1608:Covers tilted 181 33 185 36:=
  byIndex 34 utilted1606 utilted1607
private theorem utilted1609:Covers tilted 175 33 185 36:=
  byTotal 180 utilted1605 utilted1608
private theorem utilted1610:Covers tilted 186 33 196 36:=
  empty_tile (by decide)
private theorem utilted1611:Covers tilted 175 33 196 36:=
  byTotal 185 utilted1609 utilted1610
private theorem utilted1612:Covers tilted 175 29 196 36:=
  byIndex 32 utilted1602 utilted1611
private theorem utilted1613:Covers tilted 197 29 218 32:=
  extraCheck 323091939553276479 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1614:Covers tilted 197 33 218 36:=
  empty_tile (by decide)
private theorem utilted1615:Covers tilted 197 29 218 36:=
  byIndex 32 utilted1613 utilted1614
private theorem utilted1616:Covers tilted 175 29 218 36:=
  byTotal 196 utilted1612 utilted1615
private theorem utilted1617:Covers tilted 175 20 218 36:=
  byIndex 28 utilted1601 utilted1616
private theorem utilted1618:Covers tilted 219 20 240 28:=
  extraCheck 281612329132608038 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1619:Covers tilted 241 20 261 28:=
  extraCheck 305893361756394615 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1620:Covers tilted 219 20 261 28:=
  byTotal 240 utilted1618 utilted1619
private theorem utilted1621:Covers tilted 219 29 261 36:=
  empty_tile (by decide)
private theorem utilted1622:Covers tilted 219 20 261 36:=
  byIndex 28 utilted1620 utilted1621
private theorem utilted1623:Covers tilted 175 20 261 36:=
  byTotal 218 utilted1617 utilted1622
private theorem utilted1624:Covers tilted 175 3 261 36:=
  byIndex 19 utilted1594 utilted1623
private theorem utilted1625:Covers tilted 262 3 305 19:=
  checked 195 200462923969873081 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1626:Covers tilted 306 3 348 19:=
  extraCheck 182065215978902467 rfl (by decide) (by unfold Allows; decide)
private theorem utilted1627:Covers tilted 262 3 348 19:=
  byTotal 305 utilted1625 utilted1626
private theorem utilted1628:Covers tilted 262 20 348 36:=
  empty_tile (by decide)
private theorem utilted1629:Covers tilted 262 3 348 36:=
  byIndex 19 utilted1627 utilted1628
private theorem utilted1630:Covers tilted 175 3 348 36:=
  byTotal 261 utilted1624 utilted1629
private theorem utilted1631:Covers tilted 175 37 348 69:=
  empty_tile (by decide)
private theorem utilted1632:Covers tilted 175 3 348 69:=
  byIndex 36 utilted1630 utilted1631
private theorem utilted1633:Covers tilted 1 3 348 69:=
  byTotal 174 utilted1589 utilted1632
private theorem ltilted1:LowCovers tilted 1 2 87 35:=
  checkedLow 9614557469891361 rfl (by unfold Allows; decide)
private theorem ltilted2:LowCovers tilted 88 2 174 35:=
  checkedLow 21556401128957094 rfl (by unfold Allows; decide)
private theorem ltilted3:LowCovers tilted 1 2 174 35:=
  lowTotal 87 ltilted1 ltilted2
private theorem ltilted4:LowCovers tilted 1 36 174 69:=
  checkedLow 77498236872662193 rfl (by unfold Allows; decide)
private theorem ltilted5:LowCovers tilted 1 2 174 69:=
  lowIndex 35 ltilted3 ltilted4
private theorem ltilted6:LowCovers tilted 175 2 348 35:=
  checkedLow 45440088447088560 rfl (by unfold Allows; decide)
private theorem ltilted7:LowCovers tilted 175 36 348 69:=
  lowEmpty (by decide)
private theorem ltilted8:LowCovers tilted 175 2 348 69:=
  lowIndex 35 ltilted6 ltilted7
private theorem ltilted9:LowCovers tilted 1 2 348 69:=
  lowTotal 174 ltilted5 ltilted8
theorem tilted_cert:Certified tilted ∧ LowCertified tilted:=
  ⟨utilted1633,ltilted9⟩


end
end Koala6979.Proof08
