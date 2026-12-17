import ProximityPrize.SubmissionLower.Proof07Prefix
import ProximityPrize.SubmissionLower.Proof08Pricing
import ProximityPrize.SubmissionLower.Proof08Prefix

/-!
Exact retained pricing tables, allocation 01. Each leaf checks one natural
price and one charge comparison. The dissection proofs need no recursion
over a coordinate range. Prefix cases specify the number of preceding
layers, allowing direct comparison to Part27.rootBox.
-/
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2000000

namespace Koala6979.Proof08
noncomputable section

private theorem checked {p:Plan} {a i b j:ℕ} (e n:ℕ)
    (eq:fee p (cap p b j) e = n)
    (h:0 < a ∧ p.v ≤ 70 ∧ 10 < e ∧ (e ≤ floor85 i ∨ e ≤ corner a i ∨
      allowance < (a+5*i)*(Part28.mass-(e-1)*Part28.supportSize) +
        p.v*(Part28.mass-14*Part28.supportSize)))
    (hf:Allows p a i n):Covers p a i b j:=
  tile e h (by rw [eq]; exact hf)

private theorem extraCheck {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:fee p (cap p b j) 296 = n)
    (h:313 ≤ a+5*i ∧ p.cut.b = 0 ∧ p.cut.j = 0 ∧ p.cut.t = 0)
    (hf:Allows p a i n):Covers p a i b j:=
  EscapeTile h (by rw [eq]; exact hf)

private theorem checkedLow {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:lowerFee b j = n) (hf:Allows p a i n):LowCovers p a i b j:=
  lowTile (by rw [eq]; exact hf)

def prefixPlan (b j n limit:ℕ):Plan:=
  let s:=Part27.rootBox b j n
  pref b j s.b s.j s.t limit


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
private theorem ufull7:Covers full 12 8 17 11:=
  checked 14 55582153891425120 rfl (by decide) (by unfold Allows; decide)
private theorem ufull8:Covers full 18 8 22 9:=
  checked 14 62267026796346610 rfl (by decide) (by unfold Allows; decide)
private theorem ufull9:Covers full 18 10 22 11:=
  checked 14 71323649641565520 rfl (by decide) (by unfold Allows; decide)
private theorem ufull10:Covers full 18 8 22 11:=
  byIndex 9 ufull8 ufull9
private theorem ufull11:Covers full 12 8 22 11:=
  byTotal 17 ufull7 ufull10
private theorem ufull12:Covers full 1 8 22 11:=
  byTotal 11 ufull6 ufull11
private theorem ufull13:Covers full 1 3 22 11:=
  byIndex 7 ufull5 ufull12
private theorem ufull14:Covers full 23 3 33 5:=
  checked 14 11531449353607309 rfl (by decide) (by unfold Allows; decide)
private theorem ufull15:Covers full 23 6 33 7:=
  checked 14 44864680284356749 rfl (by decide) (by unfold Allows; decide)
private theorem ufull16:Covers full 23 3 33 7:=
  byIndex 5 ufull14 ufull15
private theorem ufull17:Covers full 34 3 44 5:=
  checked 14 15416554713092989 rfl (by decide) (by unfold Allows; decide)
private theorem ufull18:Covers full 34 6 36 6:=
  checked 14 44201378799478996 rfl (by decide) (by unfold Allows; decide)
private theorem ufull19:Covers full 34 7 36 7:=
  checked 14 48926364528112450 rfl (by decide) (by unfold Allows; decide)
private theorem ufull20:Covers full 34 6 36 7:=
  byIndex 6 ufull18 ufull19
private theorem ufull21:Covers full 37 6 39 6:=
  checked 15 43876646243410080 rfl (by decide) (by unfold Allows; decide)
private theorem ufull22:Covers full 37 7 39 7:=
  checked 21 32381585360586093 rfl (by decide) (by unfold Allows; decide)
private theorem ufull23:Covers full 37 6 39 7:=
  byIndex 6 ufull21 ufull22
private theorem ufull24:Covers full 34 6 39 7:=
  byTotal 36 ufull20 ufull23
private theorem ufull25:Covers full 40 6 42 6:=
  checked 15 47235361920631080 rfl (by decide) (by unfold Allows; decide)
private theorem ufull26:Covers full 40 7 42 7:=
  checked 32 21639553902478013 rfl (by decide) (by unfold Allows; decide)
private theorem ufull27:Covers full 40 6 42 7:=
  byIndex 6 ufull25 ufull26
private theorem ufull28:Covers full 43 6 44 7:=
  checked 25 29878761255730494 rfl (by decide) (by unfold Allows; decide)
private theorem ufull29:Covers full 40 6 44 7:=
  byTotal 42 ufull27 ufull28
private theorem ufull30:Covers full 34 6 44 7:=
  byTotal 39 ufull24 ufull29
private theorem ufull31:Covers full 34 3 44 7:=
  byIndex 5 ufull17 ufull30
private theorem ufull32:Covers full 23 3 44 7:=
  byTotal 33 ufull16 ufull31
private theorem ufull33:Covers full 23 8 25 8:=
  checked 14 37300528511421425 rfl (by decide) (by unfold Allows; decide)
private theorem ufull34:Covers full 23 9 25 9:=
  checked 14 70509676784582923 rfl (by decide) (by unfold Allows; decide)
private theorem ufull35:Covers full 23 8 25 9:=
  byIndex 8 ufull33 ufull34
private theorem ufull36:Covers full 26 8 28 8:=
  checked 14 41759843532873556 rfl (by decide) (by unfold Allows; decide)
private theorem ufull37:Covers full 26 9 28 9:=
  checked 17 61876828178643685 rfl (by decide) (by unfold Allows; decide)
private theorem ufull38:Covers full 26 8 28 9:=
  byIndex 8 ufull36 ufull37
private theorem ufull39:Covers full 23 8 28 9:=
  byTotal 25 ufull35 ufull38
private theorem ufull40:Covers full 23 10 28 11:=
  checked 25 45106722270867000 rfl (by decide) (by unfold Allows; decide)
private theorem ufull41:Covers full 23 8 28 11:=
  byIndex 9 ufull39 ufull40
private theorem ufull42:Covers full 29 8 31 8:=
  checked 14 46219158554325687 rfl (by decide) (by unfold Allows; decide)
private theorem ufull43:Covers full 29 9 31 9:=
  checked 29 36805567091215809 rfl (by decide) (by unfold Allows; decide)
private theorem ufull44:Covers full 29 8 31 9:=
  byIndex 8 ufull42 ufull43
private theorem ufull45:Covers full 32 8 33 9:=
  checked 21 56521713571408000 rfl (by decide) (by unfold Allows; decide)
private theorem ufull46:Covers full 29 8 33 9:=
  byTotal 31 ufull44 ufull45
private theorem ufull47:Covers full 29 10 33 11:=
  checked 46 27104752167688800 rfl (by decide) (by unfold Allows; decide)
private theorem ufull48:Covers full 29 8 33 11:=
  byIndex 9 ufull46 ufull47
private theorem ufull49:Covers full 23 8 33 11:=
  byTotal 28 ufull41 ufull48
private theorem ufull50:Covers full 34 8 44 11:=
  checked 29 59478790014000618 rfl (by decide) (by unfold Allows; decide)
private theorem ufull51:Covers full 23 8 44 11:=
  byTotal 33 ufull49 ufull50
private theorem ufull52:Covers full 23 3 44 11:=
  byIndex 7 ufull32 ufull51
private theorem ufull53:Covers full 1 3 44 11:=
  byTotal 22 ufull13 ufull52
private theorem ufull54:Covers full 1 12 3 13:=
  empty_tile (by decide)
private theorem ufull55:Covers full 4 12 6 12:=
  checked 15 68684380300274720 rfl (by decide) (by unfold Allows; decide)
private theorem ufull56:Covers full 4 13 6 13:=
  checked 15 74291703014217500 rfl (by decide) (by unfold Allows; decide)
private theorem ufull57:Covers full 4 12 6 13:=
  byIndex 12 ufull55 ufull56
private theorem ufull58:Covers full 1 12 6 13:=
  byTotal 3 ufull54 ufull57
private theorem ufull59:Covers full 1 14 3 15:=
  empty_tile (by decide)
private theorem ufull60:Covers full 4 14 6 15:=
  checked 29 60764214292820492 rfl (by decide) (by unfold Allows; decide)
private theorem ufull61:Covers full 1 14 6 15:=
  byTotal 3 ufull59 ufull60
private theorem ufull62:Covers full 1 12 6 15:=
  byIndex 13 ufull58 ufull61
private theorem ufull63:Covers full 7 12 11 13:=
  checked 15 74291703014217500 rfl (by decide) (by unfold Allows; decide)
private theorem ufull64:Covers full 7 14 11 15:=
  checked 40 42699177611171156 rfl (by decide) (by unfold Allows; decide)
private theorem ufull65:Covers full 7 12 11 15:=
  byIndex 13 ufull63 ufull64
private theorem ufull66:Covers full 1 12 11 15:=
  byTotal 6 ufull62 ufull65
private theorem ufull67:Covers full 12 12 17 13:=
  checked 21 57157412438247893 rfl (by decide) (by unfold Allows; decide)
private theorem ufull68:Covers full 12 14 17 15:=
  checked 56 30864883168855643 rfl (by decide) (by unfold Allows; decide)
private theorem ufull69:Covers full 12 12 17 15:=
  byIndex 13 ufull67 ufull68
private theorem ufull70:Covers full 18 12 22 15:=
  checked 43 49554857967986028 rfl (by decide) (by unfold Allows; decide)
private theorem ufull71:Covers full 12 12 22 15:=
  byTotal 17 ufull69 ufull70
private theorem ufull72:Covers full 1 12 22 15:=
  byTotal 11 ufull66 ufull71
private theorem ufull73:Covers full 1 16 22 19:=
  checked 53 60456470564284137 rfl (by decide) (by unfold Allows; decide)
private theorem ufull74:Covers full 1 12 22 19:=
  byIndex 15 ufull72 ufull73
private theorem ufull75:Covers full 23 12 44 15:=
  checked 59 68374809085916125 rfl (by decide) (by unfold Allows; decide)
private theorem ufull76:Covers full 23 16 44 19:=
  checked 107 55575983001924840 rfl (by decide) (by unfold Allows; decide)
private theorem ufull77:Covers full 23 12 44 19:=
  byIndex 15 ufull75 ufull76
private theorem ufull78:Covers full 1 12 44 19:=
  byTotal 22 ufull74 ufull77
private theorem ufull79:Covers full 1 3 44 19:=
  byIndex 11 ufull53 ufull78
private theorem ufull80:Covers full 45 3 55 5:=
  checked 14 19301660072578669 rfl (by decide) (by unfold Allows; decide)
private theorem ufull81:Covers full 45 6 55 7:=
  checked 32 28315655590490259 rfl (by decide) (by unfold Allows; decide)
private theorem ufull82:Covers full 45 3 55 7:=
  byIndex 5 ufull80 ufull81
private theorem ufull83:Covers full 56 3 66 5:=
  checked 17 18218172839479131 rfl (by decide) (by unfold Allows; decide)
private theorem ufull84:Covers full 56 6 66 7:=
  checked 68 15153465794190217 rfl (by decide) (by unfold Allows; decide)
private theorem ufull85:Covers full 56 3 66 7:=
  byIndex 5 ufull83 ufull84
private theorem ufull86:Covers full 45 3 66 7:=
  byTotal 55 ufull82 ufull85
private theorem ufull87:Covers full 45 8 66 11:=
  checked 65 37231240881787281 rfl (by decide) (by unfold Allows; decide)
private theorem ufull88:Covers full 45 3 66 11:=
  byIndex 7 ufull86 ufull87
private theorem ufull89:Covers full 67 3 77 7:=
  checked 56 21675406436236052 rfl (by decide) (by unfold Allows; decide)
private theorem ufull90:Covers full 78 3 88 7:=
  checked 86 15814672356851294 rfl (by decide) (by unfold Allows; decide)
private theorem ufull91:Covers full 67 3 88 7:=
  byTotal 77 ufull89 ufull90
private theorem ufull92:Covers full 67 8 88 11:=
  checked 115 27412726151585775 rfl (by decide) (by unfold Allows; decide)
private theorem ufull93:Covers full 67 3 88 11:=
  byIndex 7 ufull91 ufull92
private theorem ufull94:Covers full 45 3 88 11:=
  byTotal 66 ufull88 ufull93
private theorem ufull95:Covers full 45 12 66 19:=
  checked 111 79046119779501480 rfl (by decide) (by unfold Allows; decide)
private theorem ufull96:Covers full 67 12 88 19:=
  checked 145 79535631268817861 rfl (by decide) (by unfold Allows; decide)
private theorem ufull97:Covers full 45 12 88 19:=
  byTotal 66 ufull95 ufull96
private theorem ufull98:Covers full 45 3 88 19:=
  byIndex 11 ufull94 ufull97
private theorem ufull99:Covers full 1 3 88 19:=
  byTotal 44 ufull79 ufull98
private theorem ufull100:Covers full 1 20 22 28:=
  checked 103 92303049803995692 rfl (by decide) (by unfold Allows; decide)
private theorem ufull101:Covers full 23 20 44 28:=
  checked 140 96733104178987331 rfl (by decide) (by unfold Allows; decide)
private theorem ufull102:Covers full 1 20 44 28:=
  byTotal 22 ufull100 ufull101
private theorem ufull103:Covers full 1 29 44 36:=
  checked 166 145195632589804835 rfl (by decide) (by unfold Allows; decide)
private theorem ufull104:Covers full 1 20 44 36:=
  byIndex 28 ufull102 ufull103
private theorem ufull105:Covers full 45 20 88 28:=
  checked 165 157488892023979838 rfl (by decide) (by unfold Allows; decide)
private theorem ufull106:Covers full 45 29 66 36:=
  checked 199 175020260552210894 rfl (by decide) (by unfold Allows; decide)
private theorem ufull107:Covers full 67 29 88 36:=
  checked 210 217106541180330833 rfl (by decide) (by unfold Allows; decide)
private theorem ufull108:Covers full 45 29 88 36:=
  byTotal 66 ufull106 ufull107
private theorem ufull109:Covers full 45 20 88 36:=
  byIndex 28 ufull105 ufull108
private theorem ufull110:Covers full 1 20 88 36:=
  byTotal 44 ufull104 ufull109
private theorem ufull111:Covers full 1 3 88 36:=
  byIndex 19 ufull99 ufull110
private theorem ufull112:Covers full 89 3 110 7:=
  checked 109 15474154100141044 rfl (by decide) (by unfold Allows; decide)
private theorem ufull113:Covers full 89 8 110 11:=
  checked 147 26611900856141681 rfl (by decide) (by unfold Allows; decide)
private theorem ufull114:Covers full 89 3 110 11:=
  byIndex 7 ufull112 ufull113
private theorem ufull115:Covers full 111 3 132 7:=
  checked 144 13956757897952085 rfl (by decide) (by unfold Allows; decide)
private theorem ufull116:Covers full 111 8 132 11:=
  checked 171 27345250699947604 rfl (by decide) (by unfold Allows; decide)
private theorem ufull117:Covers full 111 3 132 11:=
  byIndex 7 ufull115 ufull116
private theorem ufull118:Covers full 89 3 132 11:=
  byTotal 110 ufull114 ufull117
private theorem ufull119:Covers full 89 12 110 19:=
  checked 169 84645411711795860 rfl (by decide) (by unfold Allows; decide)
private theorem ufull120:Covers full 111 12 132 19:=
  checked 187 91349005696435267 rfl (by decide) (by unfold Allows; decide)
private theorem ufull121:Covers full 89 12 132 19:=
  byTotal 110 ufull119 ufull120
private theorem ufull122:Covers full 89 3 132 19:=
  byIndex 11 ufull118 ufull121
private theorem ufull123:Covers full 133 3 154 7:=
  checked 168 13912396318833559 rfl (by decide) (by unfold Allows; decide)
private theorem ufull124:Covers full 133 8 154 11:=
  checked 188 28950759523772934 rfl (by decide) (by unfold Allows; decide)
private theorem ufull125:Covers full 133 3 154 11:=
  byIndex 7 ufull123 ufull124
private theorem ufull126:Covers full 155 3 175 7:=
  checked 186 14252978575829105 rfl (by decide) (by unfold Allows; decide)
private theorem ufull127:Covers full 155 8 175 11:=
  checked 201 30722967755325653 rfl (by decide) (by unfold Allows; decide)
private theorem ufull128:Covers full 155 3 175 11:=
  byIndex 7 ufull126 ufull127
private theorem ufull129:Covers full 133 3 175 11:=
  byTotal 154 ufull125 ufull128
private theorem ufull130:Covers full 133 12 154 15:=
  checked 200 66309463245028490 rfl (by decide) (by unfold Allows; decide)
private theorem ufull131:Covers full 133 16 154 19:=
  checked 210 94518336966811911 rfl (by decide) (by unfold Allows; decide)
private theorem ufull132:Covers full 133 12 154 19:=
  byIndex 15 ufull130 ufull131
private theorem ufull133:Covers full 155 12 175 15:=
  checked 211 71277952031442871 rfl (by decide) (by unfold Allows; decide)
private theorem ufull134:Covers full 155 16 175 19:=
  checked 219 102764132855759038 rfl (by decide) (by unfold Allows; decide)
private theorem ufull135:Covers full 155 12 175 19:=
  byIndex 15 ufull133 ufull134
private theorem ufull136:Covers full 133 12 175 19:=
  byTotal 154 ufull132 ufull135
private theorem ufull137:Covers full 133 3 175 19:=
  byIndex 11 ufull129 ufull136
private theorem ufull138:Covers full 89 3 175 19:=
  byTotal 132 ufull122 ufull137
private theorem ufull139:Covers full 89 20 110 28:=
  checked 198 162274785259315223 rfl (by decide) (by unfold Allows; decide)
private theorem ufull140:Covers full 111 20 132 24:=
  checked 209 140871591550298292 rfl (by decide) (by unfold Allows; decide)
private theorem ufull141:Covers full 111 25 132 28:=
  checked 220 174073574853678356 rfl (by decide) (by unfold Allows; decide)
private theorem ufull142:Covers full 111 20 132 28:=
  byIndex 24 ufull140 ufull141
private theorem ufull143:Covers full 89 20 132 28:=
  byTotal 110 ufull139 ufull142
private theorem ufull144:Covers full 89 29 110 32:=
  checked 219 185175809080814531 rfl (by decide) (by unfold Allows; decide)
private theorem ufull145:Covers full 89 33 110 36:=
  checked 226 249229313813558877 rfl (by decide) (by unfold Allows; decide)
private theorem ufull146:Covers full 89 29 110 36:=
  byIndex 32 ufull144 ufull145
private theorem ufull147:Covers full 111 29 132 32:=
  checked 227 212998482680087740 rfl (by decide) (by unfold Allows; decide)
private theorem ufull148:Covers full 111 33 121 36:=
  checked 232 265924360080660276 rfl (by decide) (by unfold Allows; decide)
private theorem ufull149:Covers full 122 33 127 34:=
  checked 235 234942236028678276 rfl (by decide) (by unfold Allows; decide)
private theorem ufull150:Covers full 122 35 127 36:=
  checked 238 271479579076003357 rfl (by decide) (by unfold Allows; decide)
private theorem ufull151:Covers full 122 33 127 36:=
  byIndex 34 ufull149 ufull150
private theorem ufull152:Covers full 128 33 132 34:=
  checked 237 241789982373513637 rfl (by decide) (by unfold Allows; decide)
private theorem ufull153:Covers full 128 35 132 36:=
  checked 239 280572965832706682 rfl (by decide) (by unfold Allows; decide)
private theorem ufull154:Covers full 128 33 132 36:=
  byIndex 34 ufull152 ufull153
private theorem ufull155:Covers full 122 33 132 36:=
  byTotal 127 ufull151 ufull154
private theorem ufull156:Covers full 111 33 132 36:=
  byTotal 121 ufull148 ufull155
private theorem ufull157:Covers full 111 29 132 36:=
  byIndex 32 ufull147 ufull156
private theorem ufull158:Covers full 89 29 132 36:=
  byTotal 110 ufull146 ufull157
private theorem ufull159:Covers full 89 20 132 36:=
  byIndex 28 ufull143 ufull158
private theorem ufull160:Covers full 133 20 154 24:=
  checked 219 156237008408974235 rfl (by decide) (by unfold Allows; decide)
private theorem ufull161:Covers full 133 25 154 28:=
  checked 227 196001555182722937 rfl (by decide) (by unfold Allows; decide)
private theorem ufull162:Covers full 133 20 154 28:=
  byIndex 24 ufull160 ufull161
private theorem ufull163:Covers full 155 20 165 24:=
  checked 226 161932810739134206 rfl (by decide) (by unfold Allows; decide)
private theorem ufull164:Covers full 166 20 175 22:=
  checked 230 132783726330359601 rfl (by decide) (by unfold Allows; decide)
private theorem ufull165:Covers full 166 23 175 24:=
  checked 234 165627475217623432 rfl (by decide) (by unfold Allows; decide)
private theorem ufull166:Covers full 166 20 175 24:=
  byIndex 22 ufull164 ufull165
private theorem ufull167:Covers full 155 20 175 24:=
  byTotal 165 ufull163 ufull166
private theorem ufull168:Covers full 155 25 165 28:=
  checked 234 203331340561778378 rfl (by decide) (by unfold Allows; decide)
private theorem ufull169:Covers full 166 25 175 26:=
  checked 236 173348246681532786 rfl (by decide) (by unfold Allows; decide)
private theorem ufull170:Covers full 166 27 175 28:=
  checked 239 210830835691790266 rfl (by decide) (by unfold Allows; decide)
private theorem ufull171:Covers full 166 25 175 28:=
  byIndex 26 ufull169 ufull170
private theorem ufull172:Covers full 155 25 175 28:=
  byTotal 165 ufull168 ufull171
private theorem ufull173:Covers full 155 20 175 28:=
  byIndex 24 ufull167 ufull172
private theorem ufull174:Covers full 133 20 175 28:=
  byTotal 154 ufull162 ufull173
private theorem ufull175:Covers full 133 29 143 32:=
  checked 233 224210881738180484 rfl (by decide) (by unfold Allows; decide)
private theorem ufull176:Covers full 144 29 154 32:=
  checked 236 237877019224134631 rfl (by decide) (by unfold Allows; decide)
private theorem ufull177:Covers full 133 29 154 32:=
  byTotal 143 ufull175 ufull176
private theorem ufull178:Covers full 133 33 138 34:=
  checked 238 251342827300003356 rfl (by decide) (by unfold Allows; decide)
private theorem ufull179:Covers full 133 35 135 36:=
  checked 240 285509414551534049 rfl (by decide) (by unfold Allows; decide)
private theorem ufull180:Covers full 136 35 138 35:=
  checked 241 253142428464258152 rfl (by decide) (by unfold Allows; decide)
private theorem ufull181:Covers full 136 36 138 36:=
  checked 242 289189299418026621 rfl (by decide) (by unfold Allows; decide)
private theorem ufull182:Covers full 136 35 138 36:=
  byIndex 35 ufull180 ufull181
private theorem ufull183:Covers full 133 35 138 36:=
  byTotal 135 ufull179 ufull182
private theorem ufull184:Covers full 133 33 138 36:=
  byIndex 34 ufull178 ufull183
private theorem ufull185:Covers full 139 33 143 34:=
  checked 239 259058565814617033 rfl (by decide) (by unfold Allows; decide)
private theorem ufull186:Covers full 139 35 143 36:=
  extraCheck 244142530425141128 rfl (by decide) (by unfold Allows; decide)
private theorem ufull187:Covers full 139 33 143 36:=
  byIndex 34 ufull185 ufull186
private theorem ufull188:Covers full 133 33 143 36:=
  byTotal 138 ufull184 ufull187
private theorem ufull189:Covers full 144 33 149 34:=
  checked 240 268457932794718216 rfl (by decide) (by unfold Allows; decide)
private theorem ufull190:Covers full 144 35 149 36:=
  extraCheck 254043631532272819 rfl (by decide) (by unfold Allows; decide)
private theorem ufull191:Covers full 144 33 149 36:=
  byIndex 34 ufull189 ufull190
private theorem ufull192:Covers full 150 33 154 36:=
  extraCheck 262294549121549229 rfl (by decide) (by unfold Allows; decide)
private theorem ufull193:Covers full 144 33 154 36:=
  byTotal 149 ufull191 ufull192
private theorem ufull194:Covers full 133 33 154 36:=
  byTotal 143 ufull188 ufull193
private theorem ufull195:Covers full 133 29 154 36:=
  byIndex 32 ufull177 ufull194
private theorem ufull196:Covers full 155 29 160 30:=
  checked 238 234316184584986434 rfl (by decide) (by unfold Allows; decide)
private theorem ufull197:Covers full 155 31 160 32:=
  checked 241 241718814495075708 rfl (by decide) (by unfold Allows; decide)
private theorem ufull198:Covers full 155 29 160 32:=
  byIndex 30 ufull196 ufull197
private theorem ufull199:Covers full 161 29 163 30:=
  checked 240 236589058759058098 rfl (by decide) (by unfold Allows; decide)
private theorem ufull200:Covers full 164 29 165 29:=
  checked 240 202981610673137295 rfl (by decide) (by unfold Allows; decide)
private theorem ufull201:Covers full 164 30 165 30:=
  checked 242 237419006798521928 rfl (by decide) (by unfold Allows; decide)
private theorem ufull202:Covers full 164 29 165 30:=
  byIndex 29 ufull200 ufull201
private theorem ufull203:Covers full 161 29 165 30:=
  byTotal 163 ufull199 ufull202
private theorem ufull204:Covers full 161 31 165 32:=
  checked 242 248042628278934003 rfl (by decide) (by unfold Allows; decide)
private theorem ufull205:Covers full 161 29 165 32:=
  byIndex 30 ufull203 ufull204
private theorem ufull206:Covers full 155 29 165 32:=
  byTotal 160 ufull198 ufull205
private theorem ufull207:Covers full 166 29 168 29:=
  checked 241 205725402905606004 rfl (by decide) (by unfold Allows; decide)
private theorem ufull208:Covers full 166 30 168 30:=
  checked 242 241633665996952711 rfl (by decide) (by unfold Allows; decide)
private theorem ufull209:Covers full 166 29 168 30:=
  byIndex 29 ufull207 ufull208
private theorem ufull210:Covers full 169 29 170 30:=
  extraCheck 199392429598026176 rfl (by decide) (by unfold Allows; decide)
private theorem ufull211:Covers full 166 29 170 30:=
  byTotal 168 ufull209 ufull210
private theorem ufull212:Covers full 171 29 175 30:=
  extraCheck 205122256380875762 rfl (by decide) (by unfold Allows; decide)
private theorem ufull213:Covers full 166 29 175 30:=
  byTotal 170 ufull211 ufull212
private theorem ufull214:Covers full 166 31 175 32:=
  extraCheck 214294910499452705 rfl (by decide) (by unfold Allows; decide)
private theorem ufull215:Covers full 166 29 175 32:=
  byIndex 30 ufull213 ufull214
private theorem ufull216:Covers full 155 29 175 32:=
  byTotal 165 ufull206 ufull215
private theorem ufull217:Covers full 155 33 160 34:=
  extraCheck 232708176550155788 rfl (by decide) (by unfold Allows; decide)
private theorem ufull218:Covers full 155 35 160 36:=
  extraCheck 272195650228680920 rfl (by decide) (by unfold Allows; decide)
private theorem ufull219:Covers full 155 33 160 36:=
  byIndex 34 ufull217 ufull218
private theorem ufull220:Covers full 161 33 165 34:=
  extraCheck 239780726436670570 rfl (by decide) (by unfold Allows; decide)
private theorem ufull221:Covers full 161 35 165 36:=
  extraCheck 280446567817957330 rfl (by decide) (by unfold Allows; decide)
private theorem ufull222:Covers full 161 33 165 36:=
  byIndex 34 ufull220 ufull221
private theorem ufull223:Covers full 155 33 165 36:=
  byTotal 160 ufull219 ufull222
private theorem ufull224:Covers full 166 33 175 34:=
  extraCheck 253925826209700135 rfl (by decide) (by unfold Allows; decide)
private theorem ufull225:Covers full 166 35 168 36:=
  extraCheck 285397118371523175 rfl (by decide) (by unfold Allows; decide)
private theorem ufull226:Covers full 169 35 170 35:=
  extraCheck 251781185750434416 rfl (by decide) (by unfold Allows; decide)
private theorem ufull227:Covers full 169 36 170 36:=
  extraCheck 288697485407233739 rfl (by decide) (by unfold Allows; decide)
private theorem ufull228:Covers full 169 35 170 36:=
  byIndex 35 ufull226 ufull227
private theorem ufull229:Covers full 166 35 170 36:=
  byTotal 168 ufull225 ufull228
private theorem ufull230:Covers full 171 35 173 35:=
  extraCheck 256108400804951431 rfl (by decide) (by unfold Allows; decide)
private theorem ufull231:Covers full 171 36 173 36:=
  empty_tile (by decide)
private theorem ufull232:Covers full 171 35 173 36:=
  byIndex 35 ufull230 ufull231
private theorem ufull233:Covers full 174 35 175 35:=
  extraCheck 258993210841296108 rfl (by decide) (by unfold Allows; decide)
private theorem ufull234:Covers full 174 36 175 36:=
  empty_tile (by decide)
private theorem ufull235:Covers full 174 35 175 36:=
  byIndex 35 ufull233 ufull234
private theorem ufull236:Covers full 171 35 175 36:=
  byTotal 173 ufull232 ufull235
private theorem ufull237:Covers full 166 35 175 36:=
  byTotal 170 ufull229 ufull236
private theorem ufull238:Covers full 166 33 175 36:=
  byIndex 34 ufull224 ufull237
private theorem ufull239:Covers full 155 33 175 36:=
  byTotal 165 ufull223 ufull238
private theorem ufull240:Covers full 155 29 175 36:=
  byIndex 32 ufull216 ufull239
private theorem ufull241:Covers full 133 29 175 36:=
  byTotal 154 ufull195 ufull240
private theorem ufull242:Covers full 133 20 175 36:=
  byIndex 28 ufull174 ufull241
private theorem ufull243:Covers full 89 20 175 36:=
  byTotal 132 ufull159 ufull242
private theorem ufull244:Covers full 89 3 175 36:=
  byIndex 19 ufull138 ufull243
private theorem ufull245:Covers full 1 3 175 36:=
  byTotal 88 ufull111 ufull244
private theorem ufull246:Covers full 1 37 44 45:=
  checked 196 209796378176467193 rfl (by decide) (by unfold Allows; decide)
private theorem ufull247:Covers full 1 46 22 49:=
  checked 218 232921280797959557 rfl (by decide) (by unfold Allows; decide)
private theorem ufull248:Covers full 1 50 22 53:=
  checked 225 275026308634353327 rfl (by decide) (by unfold Allows; decide)
private theorem ufull249:Covers full 1 46 22 53:=
  byIndex 49 ufull247 ufull248
private theorem ufull250:Covers full 23 46 44 53:=
  checked 226 273793006801912281 rfl (by decide) (by unfold Allows; decide)
private theorem ufull251:Covers full 1 46 44 53:=
  byTotal 22 ufull249 ufull250
private theorem ufull252:Covers full 1 37 44 53:=
  byIndex 45 ufull246 ufull251
private theorem ufull253:Covers full 45 37 66 45:=
  checked 218 254328043133035600 rfl (by decide) (by unfold Allows; decide)
private theorem ufull254:Covers full 67 37 88 41:=
  checked 225 247169889012372227 rfl (by decide) (by unfold Allows; decide)
private theorem ufull255:Covers full 67 42 88 45:=
  checked 233 310003985919521381 rfl (by decide) (by unfold Allows; decide)
private theorem ufull256:Covers full 67 37 88 45:=
  byIndex 41 ufull254 ufull255
private theorem ufull257:Covers full 45 37 88 45:=
  byTotal 66 ufull253 ufull256
private theorem ufull258:Covers full 45 46 66 49:=
  checked 232 277432942205036406 rfl (by decide) (by unfold Allows; decide)
private theorem ufull259:Covers full 45 50 66 53:=
  checked 237 312425442344528198 rfl (by decide) (by unfold Allows; decide)
private theorem ufull260:Covers full 45 46 66 53:=
  byIndex 49 ufull258 ufull259
private theorem ufull261:Covers full 67 46 77 49:=
  checked 238 311141422456149285 rfl (by decide) (by unfold Allows; decide)
private theorem ufull262:Covers full 78 46 83 49:=
  checked 240 330578105148675248 rfl (by decide) (by unfold Allows; decide)
private theorem ufull263:Covers full 84 46 88 49:=
  checked 242 346043199955802623 rfl (by decide) (by unfold Allows; decide)
private theorem ufull264:Covers full 78 46 88 49:=
  byTotal 83 ufull262 ufull263
private theorem ufull265:Covers full 67 46 88 49:=
  byTotal 77 ufull261 ufull264
private theorem ufull266:Covers full 67 50 88 53:=
  extraCheck 324273358874390947 rfl (by decide) (by unfold Allows; decide)
private theorem ufull267:Covers full 67 46 88 53:=
  byIndex 49 ufull265 ufull266
private theorem ufull268:Covers full 45 46 88 53:=
  byTotal 66 ufull260 ufull267
private theorem ufull269:Covers full 45 37 88 53:=
  byIndex 45 ufull257 ufull268
private theorem ufull270:Covers full 1 37 88 53:=
  byTotal 44 ufull252 ufull269
private theorem ufull271:Covers full 1 54 11 57:=
  empty_tile (by decide)
private theorem ufull272:Covers full 12 54 17 57:=
  empty_tile (by decide)
private theorem ufull273:Covers full 18 54 22 55:=
  checked 236 304473394989976814 rfl (by decide) (by unfold Allows; decide)
private theorem ufull274:Covers full 18 56 20 56:=
  checked 238 307361050436279189 rfl (by decide) (by unfold Allows; decide)
private theorem ufull275:Covers full 18 57 20 57:=
  checked 239 346711055331356055 rfl (by decide) (by unfold Allows; decide)
private theorem ufull276:Covers full 18 56 20 57:=
  byIndex 56 ufull274 ufull275
private theorem ufull277:Covers full 21 56 22 56:=
  checked 239 306058673103922073 rfl (by decide) (by unfold Allows; decide)
private theorem ufull278:Covers full 21 57 22 57:=
  checked 240 345248139486076071 rfl (by decide) (by unfold Allows; decide)
private theorem ufull279:Covers full 21 56 22 57:=
  byIndex 56 ufull277 ufull278
private theorem ufull280:Covers full 18 56 22 57:=
  byTotal 20 ufull276 ufull279
private theorem ufull281:Covers full 18 54 22 57:=
  byIndex 55 ufull273 ufull280
private theorem ufull282:Covers full 12 54 22 57:=
  byTotal 17 ufull272 ufull281
private theorem ufull283:Covers full 1 54 22 57:=
  byTotal 11 ufull271 ufull282
private theorem ufull284:Covers full 1 58 11 61:=
  empty_tile (by decide)
private theorem ufull285:Covers full 12 58 17 61:=
  empty_tile (by decide)
private theorem ufull286:Covers full 18 58 20 58:=
  checked 240 351294889516218344 rfl (by decide) (by unfold Allows; decide)
private theorem ufull287:Covers full 18 59 20 59:=
  checked 241 355840204086081790 rfl (by decide) (by unfold Allows; decide)
private theorem ufull288:Covers full 18 58 20 59:=
  byIndex 58 ufull286 ufull287
private theorem ufull289:Covers full 21 58 22 59:=
  checked 241 355840204086081790 rfl (by decide) (by unfold Allows; decide)
private theorem ufull290:Covers full 18 58 22 59:=
  byTotal 20 ufull288 ufull289
private theorem ufull291:Covers full 18 60 22 61:=
  extraCheck 330784491972608478 rfl (by decide) (by unfold Allows; decide)
private theorem ufull292:Covers full 18 58 22 61:=
  byIndex 59 ufull290 ufull291
private theorem ufull293:Covers full 12 58 22 61:=
  byTotal 17 ufull285 ufull292
private theorem ufull294:Covers full 1 58 22 61:=
  byTotal 11 ufull284 ufull293
private theorem ufull295:Covers full 1 54 22 61:=
  byIndex 57 ufull283 ufull294
private theorem ufull296:Covers full 23 54 28 55:=
  checked 237 303172226635318793 rfl (by decide) (by unfold Allows; decide)
private theorem ufull297:Covers full 23 56 28 57:=
  checked 239 346711055331356055 rfl (by decide) (by unfold Allows; decide)
private theorem ufull298:Covers full 23 54 28 57:=
  byIndex 55 ufull296 ufull297
private theorem ufull299:Covers full 29 54 33 55:=
  checked 238 301882132053891905 rfl (by decide) (by unfold Allows; decide)
private theorem ufull300:Covers full 29 56 33 57:=
  checked 240 345248139486076071 rfl (by decide) (by unfold Allows; decide)
private theorem ufull301:Covers full 29 54 33 57:=
  byIndex 55 ufull299 ufull300
private theorem ufull302:Covers full 23 54 33 57:=
  byTotal 28 ufull298 ufull301
private theorem ufull303:Covers full 34 54 44 57:=
  checked 239 346711055331356055 rfl (by decide) (by unfold Allows; decide)
private theorem ufull304:Covers full 23 54 44 57:=
  byTotal 33 ufull302 ufull303
private theorem ufull305:Covers full 23 58 44 61:=
  extraCheck 330784491972608478 rfl (by decide) (by unfold Allows; decide)
private theorem ufull306:Covers full 23 54 44 61:=
  byIndex 57 ufull304 ufull305
private theorem ufull307:Covers full 1 54 44 61:=
  byTotal 22 ufull295 ufull306
private theorem ufull308:Covers full 1 62 11 65:=
  empty_tile (by decide)
private theorem ufull309:Covers full 12 62 17 65:=
  empty_tile (by decide)
private theorem ufull310:Covers full 18 62 22 63:=
  extraCheck 376292674140319457 rfl (by decide) (by unfold Allows; decide)
private theorem ufull311:Covers full 18 64 22 65:=
  extraCheck 388220979217741949 rfl (by decide) (by unfold Allows; decide)
private theorem ufull312:Covers full 18 62 22 65:=
  byIndex 63 ufull310 ufull311
private theorem ufull313:Covers full 12 62 22 65:=
  byTotal 17 ufull309 ufull312
private theorem ufull314:Covers full 1 62 22 65:=
  byTotal 11 ufull308 ufull313
private theorem ufull315:Covers full 1 66 11 69:=
  empty_tile (by decide)
private theorem ufull316:Covers full 12 66 17 69:=
  empty_tile (by decide)
private theorem ufull317:Covers full 18 66 20 67:=
  empty_tile (by decide)
private theorem ufull318:Covers full 21 66 22 67:=
  empty_tile (by decide)
private theorem ufull319:Covers full 18 66 22 67:=
  byTotal 20 ufull317 ufull318
private theorem ufull320:Covers full 18 68 22 69:=
  empty_tile (by decide)
private theorem ufull321:Covers full 18 66 22 69:=
  byIndex 67 ufull319 ufull320
private theorem ufull322:Covers full 12 66 22 69:=
  byTotal 17 ufull316 ufull321
private theorem ufull323:Covers full 1 66 22 69:=
  byTotal 11 ufull315 ufull322
private theorem ufull324:Covers full 1 62 22 69:=
  byIndex 65 ufull314 ufull323
private theorem ufull325:Covers full 23 62 28 63:=
  extraCheck 376292674140319457 rfl (by decide) (by unfold Allows; decide)
private theorem ufull326:Covers full 23 64 28 65:=
  extraCheck 388220979217741949 rfl (by decide) (by unfold Allows; decide)
private theorem ufull327:Covers full 23 62 28 65:=
  byIndex 63 ufull325 ufull326
private theorem ufull328:Covers full 29 62 33 65:=
  extraCheck 388220979217741949 rfl (by decide) (by unfold Allows; decide)
private theorem ufull329:Covers full 23 62 33 65:=
  byTotal 28 ufull327 ufull328
private theorem ufull330:Covers full 34 62 44 65:=
  extraCheck 388220979217741949 rfl (by decide) (by unfold Allows; decide)
private theorem ufull331:Covers full 23 62 44 65:=
  byTotal 33 ufull329 ufull330
private theorem ufull332:Covers full 23 66 44 69:=
  empty_tile (by decide)
private theorem ufull333:Covers full 23 62 44 69:=
  byIndex 65 ufull331 ufull332
private theorem ufull334:Covers full 1 62 44 69:=
  byTotal 22 ufull324 ufull333
private theorem ufull335:Covers full 1 54 44 69:=
  byIndex 61 ufull307 ufull334
private theorem ufull336:Covers full 45 54 66 61:=
  extraCheck 346725977096678056 rfl (by decide) (by unfold Allows; decide)
private theorem ufull337:Covers full 67 54 77 57:=
  extraCheck 352823117287283880 rfl (by decide) (by unfold Allows; decide)
private theorem ufull338:Covers full 78 54 83 57:=
  extraCheck 377644491075879672 rfl (by decide) (by unfold Allows; decide)
private theorem ufull339:Covers full 84 54 88 57:=
  empty_tile (by decide)
private theorem ufull340:Covers full 78 54 88 57:=
  byTotal 83 ufull338 ufull339
private theorem ufull341:Covers full 67 54 88 57:=
  byTotal 77 ufull337 ufull340
private theorem ufull342:Covers full 67 58 88 61:=
  empty_tile (by decide)
private theorem ufull343:Covers full 67 54 88 61:=
  byIndex 57 ufull341 ufull342
private theorem ufull344:Covers full 45 54 88 61:=
  byTotal 66 ufull336 ufull343
private theorem ufull345:Covers full 45 62 88 69:=
  empty_tile (by decide)
private theorem ufull346:Covers full 45 54 88 69:=
  byIndex 61 ufull344 ufull345
private theorem ufull347:Covers full 1 54 88 69:=
  byTotal 44 ufull335 ufull346
private theorem ufull348:Covers full 1 37 88 69:=
  byIndex 53 ufull270 ufull347
private theorem ufull349:Covers full 89 37 110 41:=
  checked 232 295985941207534725 rfl (by decide) (by unfold Allows; decide)
private theorem ufull350:Covers full 89 42 94 45:=
  checked 238 322696807288220845 rfl (by decide) (by unfold Allows; decide)
private theorem ufull351:Covers full 95 42 99 45:=
  checked 240 335911858672715398 rfl (by decide) (by unfold Allows; decide)
private theorem ufull352:Covers full 89 42 99 45:=
  byTotal 94 ufull350 ufull351
private theorem ufull353:Covers full 100 42 105 43:=
  checked 241 311639233269636170 rfl (by decide) (by unfold Allows; decide)
private theorem ufull354:Covers full 100 44 105 45:=
  checked 243 350599764402814710 rfl (by decide) (by unfold Allows; decide)
private theorem ufull355:Covers full 100 42 105 45:=
  byIndex 43 ufull353 ufull354
private theorem ufull356:Covers full 106 42 110 45:=
  extraCheck 300072710748727580 rfl (by decide) (by unfold Allows; decide)
private theorem ufull357:Covers full 100 42 110 45:=
  byTotal 105 ufull355 ufull356
private theorem ufull358:Covers full 89 42 110 45:=
  byTotal 99 ufull352 ufull357
private theorem ufull359:Covers full 89 37 110 45:=
  byIndex 41 ufull349 ufull358
private theorem ufull360:Covers full 111 37 116 39:=
  checked 238 293201164534175955 rfl (by decide) (by unfold Allows; decide)
private theorem ufull361:Covers full 117 37 121 39:=
  checked 239 303980918763791024 rfl (by decide) (by unfold Allows; decide)
private theorem ufull362:Covers full 111 37 121 39:=
  byTotal 116 ufull360 ufull361
private theorem ufull363:Covers full 111 40 121 41:=
  checked 241 311913080354684290 rfl (by decide) (by unfold Allows; decide)
private theorem ufull364:Covers full 111 37 121 41:=
  byIndex 39 ufull362 ufull363
private theorem ufull365:Covers full 122 37 127 38:=
  checked 240 279303639205684887 rfl (by decide) (by unfold Allows; decide)
private theorem ufull366:Covers full 122 39 127 39:=
  checked 242 314410730642354312 rfl (by decide) (by unfold Allows; decide)
private theorem ufull367:Covers full 122 37 127 39:=
  byIndex 38 ufull365 ufull366
private theorem ufull368:Covers full 128 37 132 39:=
  extraCheck 266148081181727007 rfl (by decide) (by unfold Allows; decide)
private theorem ufull369:Covers full 122 37 132 39:=
  byTotal 127 ufull367 ufull368
private theorem ufull370:Covers full 122 40 132 41:=
  extraCheck 275391964888410477 rfl (by decide) (by unfold Allows; decide)
private theorem ufull371:Covers full 122 37 132 41:=
  byIndex 39 ufull369 ufull370
private theorem ufull372:Covers full 111 37 132 41:=
  byTotal 121 ufull364 ufull371
private theorem ufull373:Covers full 111 42 121 45:=
  extraCheck 328435146734883320 rfl (by decide) (by unfold Allows; decide)
private theorem ufull374:Covers full 122 42 127 45:=
  extraCheck 343905566363695542 rfl (by decide) (by unfold Allows; decide)
private theorem ufull375:Covers full 128 42 132 43:=
  extraCheck 314743935708478682 rfl (by decide) (by unfold Allows; decide)
private theorem ufull376:Covers full 128 44 132 45:=
  extraCheck 356797582721039060 rfl (by decide) (by unfold Allows; decide)
private theorem ufull377:Covers full 128 42 132 45:=
  byIndex 43 ufull375 ufull376
private theorem ufull378:Covers full 122 42 132 45:=
  byTotal 127 ufull374 ufull377
private theorem ufull379:Covers full 111 42 132 45:=
  byTotal 121 ufull373 ufull378
private theorem ufull380:Covers full 111 37 132 45:=
  byIndex 41 ufull372 ufull379
private theorem ufull381:Covers full 89 37 132 45:=
  byTotal 110 ufull359 ufull380
private theorem ufull382:Covers full 89 46 110 49:=
  extraCheck 347701385030444768 rfl (by decide) (by unfold Allows; decide)
private theorem ufull383:Covers full 89 50 99 53:=
  extraCheck 361653121061382327 rfl (by decide) (by unfold Allows; decide)
private theorem ufull384:Covers full 100 50 110 53:=
  empty_tile (by decide)
private theorem ufull385:Covers full 89 50 110 53:=
  byTotal 99 ufull383 ufull384
private theorem ufull386:Covers full 89 46 110 53:=
  byIndex 49 ufull382 ufull385
private theorem ufull387:Covers full 111 46 116 49:=
  extraCheck 365547039102256890 rfl (by decide) (by unfold Allows; decide)
private theorem ufull388:Covers full 117 46 121 47:=
  extraCheck 338378484269055569 rfl (by decide) (by unfold Allows; decide)
private theorem ufull389:Covers full 117 48 121 49:=
  empty_tile (by decide)
private theorem ufull390:Covers full 117 46 121 49:=
  byIndex 47 ufull388 ufull389
private theorem ufull391:Covers full 111 46 121 49:=
  byTotal 116 ufull387 ufull390
private theorem ufull392:Covers full 122 46 132 49:=
  empty_tile (by decide)
private theorem ufull393:Covers full 111 46 132 49:=
  byTotal 121 ufull391 ufull392
private theorem ufull394:Covers full 111 50 132 53:=
  empty_tile (by decide)
private theorem ufull395:Covers full 111 46 132 53:=
  byIndex 49 ufull393 ufull394
private theorem ufull396:Covers full 89 46 132 53:=
  byTotal 110 ufull386 ufull395
private theorem ufull397:Covers full 89 37 132 53:=
  byIndex 45 ufull381 ufull396
private theorem ufull398:Covers full 133 37 143 41:=
  extraCheck 297421086348783886 rfl (by decide) (by unfold Allows; decide)
private theorem ufull399:Covers full 144 37 149 39:=
  extraCheck 299071489895922673 rfl (by decide) (by unfold Allows; decide)
private theorem ufull400:Covers full 150 37 154 38:=
  extraCheck 272120174890357900 rfl (by decide) (by unfold Allows; decide)
private theorem ufull401:Covers full 150 39 154 39:=
  extraCheck 308754845400097869 rfl (by decide) (by unfold Allows; decide)
private theorem ufull402:Covers full 150 37 154 39:=
  byIndex 38 ufull400 ufull401
private theorem ufull403:Covers full 144 37 154 39:=
  byTotal 149 ufull399 ufull402
private theorem ufull404:Covers full 144 40 154 41:=
  extraCheck 319450207809157295 rfl (by decide) (by unfold Allows; decide)
private theorem ufull405:Covers full 144 37 154 41:=
  byIndex 39 ufull403 ufull404
private theorem ufull406:Covers full 133 37 154 41:=
  byTotal 143 ufull398 ufull405
private theorem ufull407:Covers full 133 42 138 43:=
  extraCheck 328433610069048152 rfl (by decide) (by unfold Allows; decide)
private theorem ufull408:Covers full 133 44 138 45:=
  empty_tile (by decide)
private theorem ufull409:Covers full 133 42 138 45:=
  byIndex 43 ufull407 ufull408
private theorem ufull410:Covers full 139 42 143 43:=
  extraCheck 339841672036189376 rfl (by decide) (by unfold Allows; decide)
private theorem ufull411:Covers full 139 44 143 45:=
  empty_tile (by decide)
private theorem ufull412:Covers full 139 42 143 45:=
  byIndex 43 ufull410 ufull411
private theorem ufull413:Covers full 133 42 143 45:=
  byTotal 138 ufull409 ufull412
private theorem ufull414:Covers full 144 42 154 45:=
  empty_tile (by decide)
private theorem ufull415:Covers full 133 42 154 45:=
  byTotal 143 ufull413 ufull414
private theorem ufull416:Covers full 133 37 154 45:=
  byIndex 41 ufull406 ufull415
private theorem ufull417:Covers full 155 37 160 38:=
  extraCheck 282386575156666240 rfl (by decide) (by unfold Allows; decide)
private theorem ufull418:Covers full 155 39 160 39:=
  empty_tile (by decide)
private theorem ufull419:Covers full 155 37 160 39:=
  byIndex 38 ufull417 ufull418
private theorem ufull420:Covers full 161 37 165 38:=
  extraCheck 290941908711923190 rfl (by decide) (by unfold Allows; decide)
private theorem ufull421:Covers full 161 39 165 39:=
  empty_tile (by decide)
private theorem ufull422:Covers full 161 37 165 39:=
  byIndex 38 ufull420 ufull421
private theorem ufull423:Covers full 155 37 165 39:=
  byTotal 160 ufull419 ufull422
private theorem ufull424:Covers full 155 40 165 41:=
  empty_tile (by decide)
private theorem ufull425:Covers full 155 37 165 41:=
  byIndex 39 ufull423 ufull424
private theorem ufull426:Covers full 166 37 175 41:=
  empty_tile (by decide)
private theorem ufull427:Covers full 155 37 175 41:=
  byTotal 165 ufull425 ufull426
private theorem ufull428:Covers full 155 42 175 45:=
  empty_tile (by decide)
private theorem ufull429:Covers full 155 37 175 45:=
  byIndex 41 ufull427 ufull428
private theorem ufull430:Covers full 133 37 175 45:=
  byTotal 154 ufull416 ufull429
private theorem ufull431:Covers full 133 46 175 53:=
  empty_tile (by decide)
private theorem ufull432:Covers full 133 37 175 53:=
  byIndex 45 ufull430 ufull431
private theorem ufull433:Covers full 89 37 175 53:=
  byTotal 132 ufull397 ufull432
private theorem ufull434:Covers full 89 54 175 69:=
  empty_tile (by decide)
private theorem ufull435:Covers full 89 37 175 69:=
  byIndex 53 ufull433 ufull434
private theorem ufull436:Covers full 1 37 175 69:=
  byTotal 88 ufull348 ufull435
private theorem ufull437:Covers full 1 3 175 69:=
  byIndex 36 ufull245 ufull436
private theorem ufull438:Covers full 176 3 197 7:=
  checked 199 14979273512107242 rfl (by decide) (by unfold Allows; decide)
private theorem ufull439:Covers full 176 8 197 11:=
  checked 212 32751368468235764 rfl (by decide) (by unfold Allows; decide)
private theorem ufull440:Covers full 176 3 197 11:=
  byIndex 7 ufull438 ufull439
private theorem ufull441:Covers full 198 3 219 7:=
  checked 210 15766087620141608 rfl (by decide) (by unfold Allows; decide)
private theorem ufull442:Covers full 198 8 219 11:=
  checked 221 34894148642972798 rfl (by decide) (by unfold Allows; decide)
private theorem ufull443:Covers full 198 3 219 11:=
  byIndex 7 ufull441 ufull442
private theorem ufull444:Covers full 176 3 219 11:=
  byTotal 197 ufull440 ufull443
private theorem ufull445:Covers full 176 12 197 15:=
  checked 220 76832299597382392 rfl (by decide) (by unfold Allows; decide)
private theorem ufull446:Covers full 176 16 197 19:=
  checked 227 111402372325133611 rfl (by decide) (by unfold Allows; decide)
private theorem ufull447:Covers full 176 12 197 19:=
  byIndex 15 ufull445 ufull446
private theorem ufull448:Covers full 198 12 219 15:=
  checked 227 82675910726445718 rfl (by decide) (by unfold Allows; decide)
private theorem ufull449:Covers full 198 16 219 19:=
  checked 233 120483522194851762 rfl (by decide) (by unfold Allows; decide)
private theorem ufull450:Covers full 198 12 219 19:=
  byIndex 15 ufull448 ufull449
private theorem ufull451:Covers full 176 12 219 19:=
  byTotal 197 ufull447 ufull450
private theorem ufull452:Covers full 176 3 219 19:=
  byIndex 11 ufull444 ufull451
private theorem ufull453:Covers full 220 3 241 7:=
  checked 219 16626030862803732 rfl (by decide) (by unfold Allows; decide)
private theorem ufull454:Covers full 220 8 241 11:=
  checked 228 37194723548777179 rfl (by decide) (by unfold Allows; decide)
private theorem ufull455:Covers full 220 3 241 11:=
  byIndex 7 ufull453 ufull454
private theorem ufull456:Covers full 242 3 262 7:=
  checked 227 17428448005066050 rfl (by decide) (by unfold Allows; decide)
private theorem ufull457:Covers full 242 8 262 11:=
  checked 234 39376925983252605 rfl (by decide) (by unfold Allows; decide)
private theorem ufull458:Covers full 242 3 262 11:=
  byIndex 7 ufull456 ufull457
private theorem ufull459:Covers full 220 3 262 11:=
  byTotal 241 ufull455 ufull458
private theorem ufull460:Covers full 220 12 241 15:=
  checked 234 88165363605262783 rfl (by decide) (by unfold Allows; decide)
private theorem ufull461:Covers full 220 16 241 19:=
  checked 238 129652292803412263 rfl (by decide) (by unfold Allows; decide)
private theorem ufull462:Covers full 220 12 241 19:=
  byIndex 15 ufull460 ufull461
private theorem ufull463:Covers full 242 12 262 15:=
  checked 239 93767155746123760 rfl (by decide) (by unfold Allows; decide)
private theorem ufull464:Covers full 242 16 262 19:=
  extraCheck 112969439431794431 rfl (by decide) (by unfold Allows; decide)
private theorem ufull465:Covers full 242 12 262 19:=
  byIndex 15 ufull463 ufull464
private theorem ufull466:Covers full 220 12 262 19:=
  byTotal 241 ufull462 ufull465
private theorem ufull467:Covers full 220 3 262 19:=
  byIndex 11 ufull459 ufull466
private theorem ufull468:Covers full 176 3 262 19:=
  byTotal 219 ufull452 ufull467
private theorem ufull469:Covers full 176 20 186 22:=
  checked 232 139776395659005745 rfl (by decide) (by unfold Allows; decide)
private theorem ufull470:Covers full 176 23 186 24:=
  checked 236 174350943149182430 rfl (by decide) (by unfold Allows; decide)
private theorem ufull471:Covers full 176 20 186 24:=
  byIndex 22 ufull469 ufull470
private theorem ufull472:Covers full 187 20 197 22:=
  checked 235 146015876443245698 rfl (by decide) (by unfold Allows; decide)
private theorem ufull473:Covers full 187 23 197 24:=
  checked 239 182150816662067794 rfl (by decide) (by unfold Allows; decide)
private theorem ufull474:Covers full 187 20 197 24:=
  byIndex 22 ufull472 ufull473
private theorem ufull475:Covers full 176 20 197 24:=
  byTotal 186 ufull471 ufull474
private theorem ufull476:Covers full 176 25 181 26:=
  checked 239 176909819317518229 rfl (by decide) (by unfold Allows; decide)
private theorem ufull477:Covers full 176 27 181 28:=
  checked 241 216084032585535804 rfl (by decide) (by unfold Allows; decide)
private theorem ufull478:Covers full 176 25 181 28:=
  byIndex 26 ufull476 ufull477
private theorem ufull479:Covers full 182 25 186 26:=
  checked 240 180947386472778922 rfl (by decide) (by unfold Allows; decide)
private theorem ufull480:Covers full 182 27 186 28:=
  checked 242 221009491766122888 rfl (by decide) (by unfold Allows; decide)
private theorem ufull481:Covers full 182 25 186 28:=
  byIndex 26 ufull479 ufull480
private theorem ufull482:Covers full 176 25 186 28:=
  byTotal 181 ufull478 ufull481
private theorem ufull483:Covers full 187 25 192 26:=
  checked 241 185903808723469611 rfl (by decide) (by unfold Allows; decide)
private theorem ufull484:Covers full 187 27 192 28:=
  extraCheck 185983587249823852 rfl (by decide) (by unfold Allows; decide)
private theorem ufull485:Covers full 187 25 192 28:=
  byIndex 26 ufull483 ufull484
private theorem ufull486:Covers full 193 25 197 28:=
  extraCheck 190738770788205589 rfl (by decide) (by unfold Allows; decide)
private theorem ufull487:Covers full 187 25 197 28:=
  byTotal 192 ufull485 ufull486
private theorem ufull488:Covers full 176 25 197 28:=
  byTotal 186 ufull482 ufull487
private theorem ufull489:Covers full 176 20 197 28:=
  byIndex 24 ufull475 ufull488
private theorem ufull490:Covers full 198 20 208 22:=
  checked 238 152096051335122077 rfl (by decide) (by unfold Allows; decide)
private theorem ufull491:Covers full 198 23 208 24:=
  extraCheck 154782988773844685 rfl (by decide) (by unfold Allows; decide)
private theorem ufull492:Covers full 198 20 208 24:=
  byIndex 22 ufull490 ufull491
private theorem ufull493:Covers full 209 20 219 22:=
  checked 240 158689707985967824 rfl (by decide) (by unfold Allows; decide)
private theorem ufull494:Covers full 209 23 219 24:=
  extraCheck 162850643990528962 rfl (by decide) (by unfold Allows; decide)
private theorem ufull495:Covers full 209 20 219 24:=
  byIndex 22 ufull493 ufull494
private theorem ufull496:Covers full 198 20 219 24:=
  byTotal 208 ufull492 ufull495
private theorem ufull497:Covers full 198 25 208 28:=
  extraCheck 201200174572645409 rfl (by decide) (by unfold Allows; decide)
private theorem ufull498:Covers full 209 25 214 26:=
  checked 245 203445804589622719 rfl (by decide) (by unfold Allows; decide)
private theorem ufull499:Covers full 209 27 214 28:=
  extraCheck 206906394818703493 rfl (by decide) (by unfold Allows; decide)
private theorem ufull500:Covers full 209 25 214 28:=
  byIndex 26 ufull498 ufull499
private theorem ufull501:Covers full 215 25 219 26:=
  extraCheck 171903405958372015 rfl (by decide) (by unfold Allows; decide)
private theorem ufull502:Covers full 215 27 219 28:=
  empty_tile (by decide)
private theorem ufull503:Covers full 215 25 219 28:=
  byIndex 26 ufull501 ufull502
private theorem ufull504:Covers full 209 25 219 28:=
  byTotal 214 ufull500 ufull503
private theorem ufull505:Covers full 198 25 219 28:=
  byTotal 208 ufull497 ufull504
private theorem ufull506:Covers full 198 20 219 28:=
  byIndex 24 ufull496 ufull505
private theorem ufull507:Covers full 176 20 219 28:=
  byTotal 197 ufull489 ufull506
private theorem ufull508:Covers full 176 29 186 32:=
  extraCheck 227458196094817407 rfl (by decide) (by unfold Allows; decide)
private theorem ufull509:Covers full 187 29 192 32:=
  extraCheck 234638170055925426 rfl (by decide) (by unfold Allows; decide)
private theorem ufull510:Covers full 193 29 197 30:=
  extraCheck 230333494225413942 rfl (by decide) (by unfold Allows; decide)
private theorem ufull511:Covers full 193 31 197 32:=
  extraCheck 240621481690182108 rfl (by decide) (by unfold Allows; decide)
private theorem ufull512:Covers full 193 29 197 32:=
  byIndex 30 ufull510 ufull511
private theorem ufull513:Covers full 187 29 197 32:=
  byTotal 192 ufull509 ufull512
private theorem ufull514:Covers full 176 29 197 32:=
  byTotal 186 ufull508 ufull513
private theorem ufull515:Covers full 176 33 181 34:=
  extraCheck 262412886073517873 rfl (by decide) (by unfold Allows; decide)
private theorem ufull516:Covers full 176 35 181 36:=
  empty_tile (by decide)
private theorem ufull517:Covers full 176 33 181 36:=
  byIndex 34 ufull515 ufull516
private theorem ufull518:Covers full 182 33 186 34:=
  extraCheck 269485435960032656 rfl (by decide) (by unfold Allows; decide)
private theorem ufull519:Covers full 182 35 186 36:=
  empty_tile (by decide)
private theorem ufull520:Covers full 182 33 186 36:=
  byIndex 34 ufull518 ufull519
private theorem ufull521:Covers full 176 33 186 36:=
  byTotal 181 ufull517 ufull520
private theorem ufull522:Covers full 187 33 197 36:=
  empty_tile (by decide)
private theorem ufull523:Covers full 176 33 197 36:=
  byTotal 186 ufull521 ufull522
private theorem ufull524:Covers full 176 29 197 36:=
  byIndex 32 ufull514 ufull523
private theorem ufull525:Covers full 198 29 203 30:=
  extraCheck 237209286364833446 rfl (by decide) (by unfold Allows; decide)
private theorem ufull526:Covers full 198 31 203 32:=
  empty_tile (by decide)
private theorem ufull527:Covers full 198 29 203 32:=
  byIndex 30 ufull525 ufull526
private theorem ufull528:Covers full 204 29 206 29:=
  extraCheck 204113874665106841 rfl (by decide) (by unfold Allows; decide)
private theorem ufull529:Covers full 204 30 206 30:=
  empty_tile (by decide)
private theorem ufull530:Covers full 204 29 206 30:=
  byIndex 29 ufull528 ufull529
private theorem ufull531:Covers full 207 29 208 30:=
  empty_tile (by decide)
private theorem ufull532:Covers full 204 29 208 30:=
  byTotal 206 ufull530 ufull531
private theorem ufull533:Covers full 204 31 208 32:=
  empty_tile (by decide)
private theorem ufull534:Covers full 204 29 208 32:=
  byIndex 30 ufull532 ufull533
private theorem ufull535:Covers full 198 29 208 32:=
  byTotal 203 ufull527 ufull534
private theorem ufull536:Covers full 209 29 219 32:=
  empty_tile (by decide)
private theorem ufull537:Covers full 198 29 219 32:=
  byTotal 208 ufull535 ufull536
private theorem ufull538:Covers full 198 33 219 36:=
  empty_tile (by decide)
private theorem ufull539:Covers full 198 29 219 36:=
  byIndex 32 ufull537 ufull538
private theorem ufull540:Covers full 176 29 219 36:=
  byTotal 197 ufull524 ufull539
private theorem ufull541:Covers full 176 20 219 36:=
  byIndex 28 ufull507 ufull540
private theorem ufull542:Covers full 220 20 230 22:=
  extraCheck 134731568333088944 rfl (by decide) (by unfold Allows; decide)
private theorem ufull543:Covers full 220 23 230 24:=
  extraCheck 170918299207213240 rfl (by decide) (by unfold Allows; decide)
private theorem ufull544:Covers full 220 20 230 24:=
  byIndex 22 ufull542 ufull543
private theorem ufull545:Covers full 231 20 241 22:=
  extraCheck 141103202220190262 rfl (by decide) (by unfold Allows; decide)
private theorem ufull546:Covers full 231 23 241 24:=
  extraCheck 178985954423897517 rfl (by decide) (by unfold Allows; decide)
private theorem ufull547:Covers full 231 20 241 24:=
  byIndex 22 ufull545 ufull546
private theorem ufull548:Covers full 220 20 241 24:=
  byTotal 230 ufull544 ufull547
private theorem ufull549:Covers full 220 25 225 26:=
  extraCheck 176547009651672912 rfl (by decide) (by unfold Allows; decide)
private theorem ufull550:Covers full 220 27 225 28:=
  empty_tile (by decide)
private theorem ufull551:Covers full 220 25 225 28:=
  byIndex 26 ufull549 ufull550
private theorem ufull552:Covers full 226 25 230 28:=
  empty_tile (by decide)
private theorem ufull553:Covers full 220 25 230 28:=
  byTotal 225 ufull551 ufull552
private theorem ufull554:Covers full 231 25 241 28:=
  empty_tile (by decide)
private theorem ufull555:Covers full 220 25 241 28:=
  byTotal 230 ufull553 ufull554
private theorem ufull556:Covers full 220 20 241 28:=
  byIndex 24 ufull548 ufull555
private theorem ufull557:Covers full 242 20 252 22:=
  extraCheck 147474836107291580 rfl (by decide) (by unfold Allows; decide)
private theorem ufull558:Covers full 242 23 252 24:=
  empty_tile (by decide)
private theorem ufull559:Covers full 242 20 252 24:=
  byIndex 22 ufull557 ufull558
private theorem ufull560:Covers full 253 20 262 24:=
  empty_tile (by decide)
private theorem ufull561:Covers full 242 20 262 24:=
  byTotal 252 ufull559 ufull560
private theorem ufull562:Covers full 242 25 262 28:=
  empty_tile (by decide)
private theorem ufull563:Covers full 242 20 262 28:=
  byIndex 24 ufull561 ufull562
private theorem ufull564:Covers full 220 20 262 28:=
  byTotal 241 ufull556 ufull563
private theorem ufull565:Covers full 220 29 262 36:=
  empty_tile (by decide)
private theorem ufull566:Covers full 220 20 262 36:=
  byIndex 28 ufull564 ufull565
private theorem ufull567:Covers full 176 20 262 36:=
  byTotal 219 ufull541 ufull566
private theorem ufull568:Covers full 176 3 262 36:=
  byIndex 19 ufull468 ufull567
private theorem ufull569:Covers full 263 3 284 7:=
  checked 233 18398325574482993 rfl (by decide) (by unfold Allows; decide)
private theorem ufull570:Covers full 263 8 284 11:=
  checked 239 41771009730670115 rfl (by decide) (by unfold Allows; decide)
private theorem ufull571:Covers full 263 3 284 11:=
  byIndex 7 ufull569 ufull570
private theorem ufull572:Covers full 285 3 306 7:=
  checked 238 19401095366499496 rfl (by decide) (by unfold Allows; decide)
private theorem ufull573:Covers full 285 8 306 11:=
  checked 244 44065753903505986 rfl (by decide) (by unfold Allows; decide)
private theorem ufull574:Covers full 285 3 306 11:=
  byIndex 7 ufull572 ufull573
private theorem ufull575:Covers full 263 3 306 11:=
  byTotal 284 ufull571 ufull574
private theorem ufull576:Covers full 263 12 284 15:=
  extraCheck 81828818246338120 rfl (by decide) (by unfold Allows; decide)
private theorem ufull577:Covers full 263 16 284 19:=
  extraCheck 122379264360074214 rfl (by decide) (by unfold Allows; decide)
private theorem ufull578:Covers full 263 12 284 19:=
  byIndex 15 ufull576 ufull577
private theorem ufull579:Covers full 285 12 306 15:=
  extraCheck 88131872820030482 rfl (by decide) (by unfold Allows; decide)
private theorem ufull580:Covers full 285 16 306 19:=
  empty_tile (by decide)
private theorem ufull581:Covers full 285 12 306 19:=
  byIndex 15 ufull579 ufull580
private theorem ufull582:Covers full 263 12 306 19:=
  byTotal 284 ufull578 ufull581
private theorem ufull583:Covers full 263 3 306 19:=
  byIndex 11 ufull575 ufull582
private theorem ufull584:Covers full 307 3 328 7:=
  checked 243 20362083083848646 rfl (by decide) (by unfold Allows; decide)
private theorem ufull585:Covers full 307 8 328 11:=
  checked 248 46456061571639746 rfl (by decide) (by unfold Allows; decide)
private theorem ufull586:Covers full 307 3 328 11:=
  byIndex 7 ufull584 ufull585
private theorem ufull587:Covers full 329 3 349 7:=
  checked 247 21310039454478951 rfl (by decide) (by unfold Allows; decide)
private theorem ufull588:Covers full 329 8 349 11:=
  empty_tile (by decide)
private theorem ufull589:Covers full 329 3 349 11:=
  byIndex 7 ufull587 ufull588
private theorem ufull590:Covers full 307 3 349 11:=
  byTotal 328 ufull586 ufull589
private theorem ufull591:Covers full 307 12 349 19:=
  empty_tile (by decide)
private theorem ufull592:Covers full 307 3 349 19:=
  byIndex 11 ufull590 ufull591
private theorem ufull593:Covers full 263 3 349 19:=
  byTotal 306 ufull583 ufull592
private theorem ufull594:Covers full 263 20 349 36:=
  empty_tile (by decide)
private theorem ufull595:Covers full 263 3 349 36:=
  byIndex 19 ufull593 ufull594
private theorem ufull596:Covers full 176 3 349 36:=
  byTotal 262 ufull568 ufull595
private theorem ufull597:Covers full 176 37 349 69:=
  empty_tile (by decide)
private theorem ufull598:Covers full 176 3 349 69:=
  byIndex 36 ufull596 ufull597
private theorem ufull599:Covers full 1 3 349 69:=
  byTotal 175 ufull437 ufull598
private theorem lfull1:LowCovers full 1 2 88 35:=
  checkedLow 9751820040685220 rfl (by unfold Allows; decide)
private theorem lfull2:LowCovers full 89 2 175 18:=
  checkedLow 5622920550032022 rfl (by unfold Allows; decide)
private theorem lfull3:LowCovers full 89 19 175 35:=
  checkedLow 21693663699750953 rfl (by unfold Allows; decide)
private theorem lfull4:LowCovers full 89 2 175 35:=
  lowIndex 18 lfull2 lfull3
private theorem lfull5:LowCovers full 1 2 175 35:=
  lowTotal 88 lfull1 lfull4
private theorem lfull6:LowCovers full 1 36 175 69:=
  checkedLow 78051633341383338 rfl (by unfold Allows; decide)
private theorem lfull7:LowCovers full 1 2 175 69:=
  lowIndex 35 lfull5 lfull6
private theorem lfull8:LowCovers full 176 2 262 18:=
  checkedLow 8560096588753119 rfl (by unfold Allows; decide)
private theorem lfull9:LowCovers full 176 19 262 35:=
  checkedLow 33635507358816686 rfl (by unfold Allows; decide)
private theorem lfull10:LowCovers full 176 2 262 35:=
  lowIndex 18 lfull8 lfull9
private theorem lfull11:LowCovers full 263 2 349 18:=
  checkedLow 11497272627474216 rfl (by unfold Allows; decide)
private theorem lfull12:LowCovers full 263 19 349 35:=
  lowEmpty (by decide)
private theorem lfull13:LowCovers full 263 2 349 35:=
  lowIndex 18 lfull11 lfull12
private theorem lfull14:LowCovers full 176 2 349 35:=
  lowTotal 262 lfull10 lfull13
private theorem lfull15:LowCovers full 176 36 349 69:=
  lowEmpty (by decide)
private theorem lfull16:LowCovers full 176 2 349 69:=
  lowIndex 35 lfull14 lfull15
private theorem lfull17:LowCovers full 1 2 349 69:=
  lowTotal 175 lfull7 lfull16

theorem full_cert:Certified full ∧ LowCertified full:=
  ⟨ufull599,lfull17⟩

private theorem udivided1:Covers divided 1 3 10 6:=
  checked 14 12446248760298632 rfl (by decide) (by unfold Allows; decide)
private theorem udivided2:Covers divided 11 3 20 6:=
  checked 14 24659760313829541 rfl (by decide) (by unfold Allows; decide)
private theorem udivided3:Covers divided 1 3 20 6:=
  byTotal 10 udivided1 udivided2
private theorem udivided4:Covers divided 1 7 10 10:=
  checked 14 36085775889786741 rfl (by decide) (by unfold Allows; decide)
private theorem udivided5:Covers divided 11 7 20 8:=
  checked 14 29868336809001207 rfl (by decide) (by unfold Allows; decide)
private theorem udivided6:Covers divided 11 9 20 10:=
  checked 23 33494718990067068 rfl (by decide) (by unfold Allows; decide)
private theorem udivided7:Covers divided 11 7 20 10:=
  byIndex 8 udivided5 udivided6
private theorem udivided8:Covers divided 1 7 20 10:=
  byTotal 10 udivided4 udivided7
private theorem udivided9:Covers divided 1 3 20 10:=
  byIndex 6 udivided3 udivided8
private theorem udivided10:Covers divided 21 3 30 4:=
  checked 14 8986503579345709 rfl (by decide) (by unfold Allows; decide)
private theorem udivided11:Covers divided 21 5 30 6:=
  checked 14 36873271867360450 rfl (by decide) (by unfold Allows; decide)
private theorem udivided12:Covers divided 21 3 30 6:=
  byIndex 4 udivided10 udivided11
private theorem udivided13:Covers divided 31 3 39 4:=
  checked 14 11705610122690945 rfl (by decide) (by unfold Allows; decide)
private theorem udivided14:Covers divided 31 5 39 6:=
  checked 23 26325987746046048 rfl (by decide) (by unfold Allows; decide)
private theorem udivided15:Covers divided 31 3 39 6:=
  byIndex 4 udivided13 udivided14
private theorem udivided16:Covers divided 21 3 39 6:=
  byTotal 30 udivided12 udivided15
private theorem udivided17:Covers divided 21 7 30 10:=
  checked 23 49708304141860908 rfl (by decide) (by unfold Allows; decide)
private theorem udivided18:Covers divided 31 7 39 10:=
  checked 66 20412866913801702 rfl (by decide) (by unfold Allows; decide)
private theorem udivided19:Covers divided 21 7 39 10:=
  byTotal 30 udivided17 udivided18
private theorem udivided20:Covers divided 21 3 39 10:=
  byIndex 6 udivided16 udivided19
private theorem udivided21:Covers divided 1 3 39 10:=
  byTotal 20 udivided9 udivided20
private theorem udivided22:Covers divided 1 11 10 14:=
  checked 23 47939415436896168 rfl (by decide) (by unfold Allows; decide)
private theorem udivided23:Covers divided 1 15 10 17:=
  checked 98 18816722225293899 rfl (by decide) (by unfold Allows; decide)
private theorem udivided24:Covers divided 1 11 10 17:=
  byIndex 14 udivided22 udivided23
private theorem udivided25:Covers divided 11 11 20 17:=
  checked 66 31405409705396716 rfl (by decide) (by unfold Allows; decide)
private theorem udivided26:Covers divided 1 11 20 17:=
  byTotal 10 udivided24 udivided25
private theorem udivided27:Covers divided 21 11 39 17:=
  checked 98 39094351549539594 rfl (by decide) (by unfold Allows; decide)
private theorem udivided28:Covers divided 1 11 39 17:=
  byTotal 20 udivided26 udivided27
private theorem udivided29:Covers divided 1 3 39 17:=
  byIndex 10 udivided21 udivided28
private theorem udivided30:Covers divided 40 3 49 4:=
  checked 18 10799682384550960 rfl (by decide) (by unfold Allows; decide)
private theorem udivided31:Covers divided 40 5 49 6:=
  checked 62 11201159017114592 rfl (by decide) (by unfold Allows; decide)
private theorem udivided32:Covers divided 40 3 49 6:=
  byIndex 4 udivided30 udivided31
private theorem udivided33:Covers divided 50 3 59 6:=
  checked 62 13478254391501711 rfl (by decide) (by unfold Allows; decide)
private theorem udivided34:Covers divided 40 3 59 6:=
  byTotal 49 udivided32 udivided33
private theorem udivided35:Covers divided 40 7 59 10:=
  checked 95 21027761104796313 rfl (by decide) (by unfold Allows; decide)
private theorem udivided36:Covers divided 40 3 59 10:=
  byIndex 6 udivided34 udivided35
private theorem udivided37:Covers divided 60 3 78 6:=
  checked 95 11418254353993445 rfl (by decide) (by unfold Allows; decide)
private theorem udivided38:Covers divided 60 7 78 10:=
  checked 140 18618031075981217 rfl (by decide) (by unfold Allows; decide)
private theorem udivided39:Covers divided 60 3 78 10:=
  byIndex 6 udivided37 udivided38
private theorem udivided40:Covers divided 40 3 78 10:=
  byTotal 59 udivided36 udivided39
private theorem udivided41:Covers divided 40 11 78 17:=
  checked 140 53110559120938700 rfl (by decide) (by unfold Allows; decide)
private theorem udivided42:Covers divided 40 3 78 17:=
  byIndex 10 udivided40 udivided41
private theorem udivided43:Covers divided 1 3 78 17:=
  byTotal 39 udivided29 udivided42
private theorem udivided44:Covers divided 1 18 39 32:=
  checked 132 117083785860213838 rfl (by decide) (by unfold Allows; decide)
private theorem udivided45:Covers divided 40 18 78 25:=
  checked 185 98377721649843580 rfl (by decide) (by unfold Allows; decide)
private theorem udivided46:Covers divided 40 26 78 32:=
  checked 213 137038422785227654 rfl (by decide) (by unfold Allows; decide)
private theorem udivided47:Covers divided 40 18 78 32:=
  byIndex 25 udivided45 udivided46
private theorem udivided48:Covers divided 1 18 78 32:=
  byTotal 39 udivided44 udivided47
private theorem udivided49:Covers divided 1 3 78 32:=
  byIndex 17 udivided43 udivided48
private theorem udivided50:Covers divided 79 3 98 10:=
  checked 138 23697878988749484 rfl (by decide) (by unfold Allows; decide)
private theorem udivided51:Covers divided 99 3 117 10:=
  checked 167 23264206702739916 rfl (by decide) (by unfold Allows; decide)
private theorem udivided52:Covers divided 79 3 117 10:=
  byTotal 98 udivided50 udivided51
private theorem udivided53:Covers divided 79 11 117 17:=
  checked 188 58585566496924012 rfl (by decide) (by unfold Allows; decide)
private theorem udivided54:Covers divided 79 3 117 17:=
  byIndex 10 udivided52 udivided53
private theorem udivided55:Covers divided 118 3 137 10:=
  checked 187 24260181007179890 rfl (by decide) (by unfold Allows; decide)
private theorem udivided56:Covers divided 138 3 156 6:=
  checked 203 10491993459301744 rfl (by decide) (by unfold Allows; decide)
private theorem udivided57:Covers divided 138 7 156 10:=
  checked 215 23962214816458801 rfl (by decide) (by unfold Allows; decide)
private theorem udivided58:Covers divided 138 3 156 10:=
  byIndex 6 udivided56 udivided57
private theorem udivided59:Covers divided 118 3 156 10:=
  byTotal 137 udivided55 udivided58
private theorem udivided60:Covers divided 118 11 156 17:=
  checked 215 67926948133458880 rfl (by decide) (by unfold Allows; decide)
private theorem udivided61:Covers divided 118 3 156 17:=
  byIndex 10 udivided59 udivided60
private theorem udivided62:Covers divided 79 3 156 17:=
  byTotal 117 udivided54 udivided61
private theorem udivided63:Covers divided 79 18 117 25:=
  checked 213 126271573424206077 rfl (by decide) (by unfold Allows; decide)
private theorem udivided64:Covers divided 79 26 117 32:=
  checked 231 186194426288719429 rfl (by decide) (by unfold Allows; decide)
private theorem udivided65:Covers divided 79 18 117 32:=
  byIndex 25 udivided63 udivided64
private theorem udivided66:Covers divided 118 18 137 25:=
  checked 231 135673626621736692 rfl (by decide) (by unfold Allows; decide)
private theorem udivided67:Covers divided 138 18 156 21:=
  checked 237 111489376659774163 rfl (by decide) (by unfold Allows; decide)
private theorem udivided68:Covers divided 138 22 156 25:=
  checked 243 146372147907895921 rfl (by decide) (by unfold Allows; decide)
private theorem udivided69:Covers divided 138 18 156 25:=
  byIndex 21 udivided67 udivided68
private theorem udivided70:Covers divided 118 18 156 25:=
  byTotal 137 udivided66 udivided69
private theorem udivided71:Covers divided 118 26 137 32:=
  checked 243 206103210121570258 rfl (by decide) (by unfold Allows; decide)
private theorem udivided72:Covers divided 138 26 156 29:=
  checked 248 185871956096046810 rfl (by decide) (by unfold Allows; decide)
private theorem udivided73:Covers divided 138 30 156 32:=
  checked 252 225407990372523101 rfl (by decide) (by unfold Allows; decide)
private theorem udivided74:Covers divided 138 26 156 32:=
  byIndex 29 udivided72 udivided73
private theorem udivided75:Covers divided 118 26 156 32:=
  byTotal 137 udivided71 udivided74
private theorem udivided76:Covers divided 118 18 156 32:=
  byIndex 25 udivided70 udivided75
private theorem udivided77:Covers divided 79 18 156 32:=
  byTotal 117 udivided65 udivided76
private theorem udivided78:Covers divided 79 3 156 32:=
  byIndex 17 udivided62 udivided77
private theorem udivided79:Covers divided 1 3 156 32:=
  byTotal 78 udivided49 udivided78
private theorem udivided80:Covers divided 1 33 39 47:=
  checked 211 203298006022197123 rfl (by decide) (by unfold Allows; decide)
private theorem udivided81:Covers divided 40 33 78 40:=
  checked 229 213148973653759683 rfl (by decide) (by unfold Allows; decide)
private theorem udivided82:Covers divided 40 41 78 47:=
  checked 242 274895486982293184 rfl (by decide) (by unfold Allows; decide)
private theorem udivided83:Covers divided 40 33 78 47:=
  byIndex 40 udivided81 udivided82
private theorem udivided84:Covers divided 1 33 78 47:=
  byTotal 39 udivided80 udivided83
private theorem udivided85:Covers divided 1 48 39 55:=
  checked 241 298076895095229402 rfl (by decide) (by unfold Allows; decide)
private theorem udivided86:Covers divided 1 56 10 62:=
  empty_tile (by decide)
private theorem udivided87:Covers divided 11 56 20 62:=
  checked 252 395607441217316454 rfl (by decide) (by unfold Allows; decide)
private theorem udivided88:Covers divided 1 56 20 62:=
  byTotal 10 udivided86 udivided87
private theorem udivided89:Covers divided 21 56 39 62:=
  checked 254 392455190689688435 rfl (by decide) (by unfold Allows; decide)
private theorem udivided90:Covers divided 1 56 39 62:=
  byTotal 20 udivided88 udivided89
private theorem udivided91:Covers divided 1 48 39 62:=
  byIndex 55 udivided85 udivided90
private theorem udivided92:Covers divided 40 48 78 55:=
  checked 250 382804294677106182 rfl (by decide) (by unfold Allows; decide)
private theorem udivided93:Covers divided 40 56 78 62:=
  empty_tile (by decide)
private theorem udivided94:Covers divided 40 48 78 62:=
  byIndex 55 udivided92 udivided93
private theorem udivided95:Covers divided 1 48 78 62:=
  byTotal 39 udivided91 udivided94
private theorem udivided96:Covers divided 1 33 78 62:=
  byIndex 47 udivided84 udivided95
private theorem udivided97:Covers divided 79 33 98 40:=
  checked 242 249848833762667924 rfl (by decide) (by unfold Allows; decide)
private theorem udivided98:Covers divided 99 33 117 36:=
  checked 247 241650259735839397 rfl (by decide) (by unfold Allows; decide)
private theorem udivided99:Covers divided 99 37 117 40:=
  checked 251 284995823917859606 rfl (by decide) (by unfold Allows; decide)
private theorem udivided100:Covers divided 99 33 117 40:=
  byIndex 36 udivided98 udivided99
private theorem udivided101:Covers divided 79 33 117 40:=
  byTotal 98 udivided97 udivided100
private theorem udivided102:Covers divided 79 41 98 47:=
  checked 251 327644261980338641 rfl (by decide) (by unfold Allows; decide)
private theorem udivided103:Covers divided 99 41 117 44:=
  checked 255 331358768600861361 rfl (by decide) (by unfold Allows; decide)
private theorem udivided104:Covers divided 99 45 117 47:=
  empty_tile (by decide)
private theorem udivided105:Covers divided 99 41 117 47:=
  byIndex 44 udivided103 udivided104
private theorem udivided106:Covers divided 79 41 117 47:=
  byTotal 98 udivided102 udivided105
private theorem udivided107:Covers divided 79 33 117 47:=
  byIndex 40 udivided101 udivided106
private theorem udivided108:Covers divided 118 33 127 36:=
  checked 251 257248794688954794 rfl (by decide) (by unfold Allows; decide)
private theorem udivided109:Covers divided 128 33 137 34:=
  checked 253 234604451968604089 rfl (by decide) (by unfold Allows; decide)
private theorem udivided110:Covers divided 128 35 137 36:=
  checked 255 272352138056257003 rfl (by decide) (by unfold Allows; decide)
private theorem udivided111:Covers divided 128 33 137 36:=
  byIndex 34 udivided109 udivided110
private theorem udivided112:Covers divided 118 33 137 36:=
  byTotal 127 udivided108 udivided111
private theorem udivided113:Covers divided 118 37 127 40:=
  checked 255 303373277553147440 rfl (by decide) (by unfold Allows; decide)
private theorem udivided114:Covers divided 128 37 137 40:=
  empty_tile (by decide)
private theorem udivided115:Covers divided 118 37 137 40:=
  byTotal 127 udivided113 udivided114
private theorem udivided116:Covers divided 118 33 137 40:=
  byIndex 36 udivided112 udivided115
private theorem udivided117:Covers divided 138 33 147 34:=
  checked 255 249188996927177320 rfl (by decide) (by unfold Allows; decide)
private theorem udivided118:Covers divided 138 35 147 36:=
  empty_tile (by decide)
private theorem udivided119:Covers divided 138 33 147 36:=
  byIndex 34 udivided117 udivided118
private theorem udivided120:Covers divided 148 33 156 36:=
  empty_tile (by decide)
private theorem udivided121:Covers divided 138 33 156 36:=
  byTotal 147 udivided119 udivided120
private theorem udivided122:Covers divided 138 37 156 40:=
  empty_tile (by decide)
private theorem udivided123:Covers divided 138 33 156 40:=
  byIndex 36 udivided121 udivided122
private theorem udivided124:Covers divided 118 33 156 40:=
  byTotal 137 udivided116 udivided123
private theorem udivided125:Covers divided 118 41 156 47:=
  empty_tile (by decide)
private theorem udivided126:Covers divided 118 33 156 47:=
  byIndex 40 udivided124 udivided125
private theorem udivided127:Covers divided 79 33 156 47:=
  byTotal 117 udivided107 udivided126
private theorem udivided128:Covers divided 79 48 156 62:=
  empty_tile (by decide)
private theorem udivided129:Covers divided 79 33 156 62:=
  byIndex 47 udivided127 udivided128
private theorem udivided130:Covers divided 1 33 156 62:=
  byTotal 78 udivided96 udivided129
private theorem udivided131:Covers divided 1 3 156 62:=
  byIndex 32 udivided79 udivided130
private theorem udivided132:Covers divided 157 3 176 6:=
  checked 215 11165546915273721 rfl (by decide) (by unfold Allows; decide)
private theorem udivided133:Covers divided 157 7 176 10:=
  checked 224 25920963561814567 rfl (by decide) (by unfold Allows; decide)
private theorem udivided134:Covers divided 157 3 176 10:=
  byIndex 6 udivided132 udivided133
private theorem udivided135:Covers divided 177 3 195 6:=
  checked 224 11865874830347624 rfl (by decide) (by unfold Allows; decide)
private theorem udivided136:Covers divided 177 7 195 10:=
  checked 232 27705891628511726 rfl (by decide) (by unfold Allows; decide)
private theorem udivided137:Covers divided 177 3 195 10:=
  byIndex 6 udivided135 udivided136
private theorem udivided138:Covers divided 157 3 195 10:=
  byTotal 176 udivided134 udivided137
private theorem udivided139:Covers divided 157 11 195 17:=
  checked 232 78439721426443769 rfl (by decide) (by unfold Allows; decide)
private theorem udivided140:Covers divided 157 3 195 17:=
  byIndex 10 udivided138 udivided139
private theorem udivided141:Covers divided 196 3 215 6:=
  checked 232 12624696906919235 rfl (by decide) (by unfold Allows; decide)
private theorem udivided142:Covers divided 196 7 215 10:=
  checked 238 29758266336174208 rfl (by decide) (by unfold Allows; decide)
private theorem udivided143:Covers divided 196 3 215 10:=
  byIndex 6 udivided141 udivided142
private theorem udivided144:Covers divided 216 3 234 6:=
  checked 238 13388587162354472 rfl (by decide) (by unfold Allows; decide)
private theorem udivided145:Covers divided 216 7 234 10:=
  checked 244 31573895538461016 rfl (by decide) (by unfold Allows; decide)
private theorem udivided146:Covers divided 216 3 234 10:=
  byIndex 6 udivided144 udivided145
private theorem udivided147:Covers divided 196 3 234 10:=
  byTotal 215 udivided143 udivided146
private theorem udivided148:Covers divided 196 11 234 17:=
  checked 244 89314852319576612 rfl (by decide) (by unfold Allows; decide)
private theorem udivided149:Covers divided 196 3 234 17:=
  byIndex 10 udivided147 udivided148
private theorem udivided150:Covers divided 157 3 234 17:=
  byTotal 195 udivided140 udivided149
private theorem udivided151:Covers divided 157 18 176 21:=
  checked 243 122412848369436709 rfl (by decide) (by unfold Allows; decide)
private theorem udivided152:Covers divided 157 22 176 25:=
  checked 248 161411722239051880 rfl (by decide) (by unfold Allows; decide)
private theorem udivided153:Covers divided 157 18 176 25:=
  byIndex 21 udivided151 udivided152
private theorem udivided154:Covers divided 177 18 195 21:=
  checked 248 132673977981341156 rfl (by decide) (by unfold Allows; decide)
private theorem udivided155:Covers divided 177 22 195 25:=
  checked 252 175669078621312312 rfl (by decide) (by unfold Allows; decide)
private theorem udivided156:Covers divided 177 18 195 25:=
  byIndex 21 udivided154 udivided155
private theorem udivided157:Covers divided 157 18 195 25:=
  byTotal 176 udivided153 udivided156
private theorem udivided158:Covers divided 157 26 166 29:=
  checked 252 194345286948596127 rfl (by decide) (by unfold Allows; decide)
private theorem udivided159:Covers divided 157 30 166 32:=
  checked 255 236638135795367731 rfl (by decide) (by unfold Allows; decide)
private theorem udivided160:Covers divided 157 26 166 32:=
  byIndex 29 udivided158 udivided159
private theorem udivided161:Covers divided 167 26 176 29:=
  checked 254 204164636083145031 rfl (by decide) (by unfold Allows; decide)
private theorem udivided162:Covers divided 167 30 176 32:=
  empty_tile (by decide)
private theorem udivided163:Covers divided 167 26 176 32:=
  byIndex 29 udivided161 udivided162
private theorem udivided164:Covers divided 157 26 176 32:=
  byTotal 166 udivided160 udivided163
private theorem udivided165:Covers divided 177 26 186 29:=
  checked 255 214677265331501468 rfl (by decide) (by unfold Allows; decide)
private theorem udivided166:Covers divided 187 26 195 29:=
  empty_tile (by decide)
private theorem udivided167:Covers divided 177 26 195 29:=
  byTotal 186 udivided165 udivided166
private theorem udivided168:Covers divided 177 30 195 32:=
  empty_tile (by decide)
private theorem udivided169:Covers divided 177 26 195 32:=
  byIndex 29 udivided167 udivided168
private theorem udivided170:Covers divided 157 26 195 32:=
  byTotal 176 udivided164 udivided169
private theorem udivided171:Covers divided 157 18 195 32:=
  byIndex 25 udivided157 udivided170
private theorem udivided172:Covers divided 196 18 215 21:=
  checked 251 144337476111718707 rfl (by decide) (by unfold Allows; decide)
private theorem udivided173:Covers divided 196 22 205 25:=
  checked 255 182340788896996470 rfl (by decide) (by unfold Allows; decide)
private theorem udivided174:Covers divided 206 22 215 25:=
  empty_tile (by decide)
private theorem udivided175:Covers divided 196 22 215 25:=
  byTotal 205 udivided173 udivided174
private theorem udivided176:Covers divided 196 18 215 25:=
  byIndex 21 udivided172 udivided175
private theorem udivided177:Covers divided 216 18 225 21:=
  checked 255 148575312741448680 rfl (by decide) (by unfold Allows; decide)
private theorem udivided178:Covers divided 226 18 234 21:=
  empty_tile (by decide)
private theorem udivided179:Covers divided 216 18 234 21:=
  byTotal 225 udivided177 udivided178
private theorem udivided180:Covers divided 216 22 234 25:=
  empty_tile (by decide)
private theorem udivided181:Covers divided 216 18 234 25:=
  byIndex 21 udivided179 udivided180
private theorem udivided182:Covers divided 196 18 234 25:=
  byTotal 215 udivided176 udivided181
private theorem udivided183:Covers divided 196 26 234 32:=
  empty_tile (by decide)
private theorem udivided184:Covers divided 196 18 234 32:=
  byIndex 25 udivided182 udivided183
private theorem udivided185:Covers divided 157 18 234 32:=
  byTotal 195 udivided171 udivided184
private theorem udivided186:Covers divided 157 3 234 32:=
  byIndex 17 udivided150 udivided185
private theorem udivided187:Covers divided 235 3 254 6:=
  checked 243 14229230155545754 rfl (by decide) (by unfold Allows; decide)
private theorem udivided188:Covers divided 235 7 254 10:=
  checked 248 33705519309554524 rfl (by decide) (by unfold Allows; decide)
private theorem udivided189:Covers divided 235 3 254 10:=
  byIndex 6 udivided187 udivided188
private theorem udivided190:Covers divided 255 3 273 6:=
  checked 248 14980725015509293 rfl (by decide) (by unfold Allows; decide)
private theorem udivided191:Covers divided 255 7 273 10:=
  checked 252 35638427576743069 rfl (by decide) (by unfold Allows; decide)
private theorem udivided192:Covers divided 255 3 273 10:=
  byIndex 6 udivided190 udivided191
private theorem udivided193:Covers divided 235 3 273 10:=
  byTotal 254 udivided189 udivided192
private theorem udivided194:Covers divided 235 11 244 17:=
  checked 252 90113492840626504 rfl (by decide) (by unfold Allows; decide)
private theorem udivided195:Covers divided 245 11 254 14:=
  checked 254 60616792807177325 rfl (by decide) (by unfold Allows; decide)
private theorem udivided196:Covers divided 245 15 254 17:=
  empty_tile (by decide)
private theorem udivided197:Covers divided 245 11 254 17:=
  byIndex 14 udivided195 udivided196
private theorem udivided198:Covers divided 235 11 254 17:=
  byTotal 244 udivided194 udivided197
private theorem udivided199:Covers divided 255 11 273 14:=
  checked 256 64615527698915988 rfl (by decide) (by unfold Allows; decide)
private theorem udivided200:Covers divided 255 15 273 17:=
  empty_tile (by decide)
private theorem udivided201:Covers divided 255 11 273 17:=
  byIndex 14 udivided199 udivided200
private theorem udivided202:Covers divided 235 11 273 17:=
  byTotal 254 udivided198 udivided201
private theorem udivided203:Covers divided 235 3 273 17:=
  byIndex 10 udivided193 udivided202
private theorem udivided204:Covers divided 274 3 293 6:=
  checked 252 15819176236857256 rfl (by decide) (by unfold Allows; decide)
private theorem udivided205:Covers divided 274 7 293 10:=
  checked 256 37638386848540624 rfl (by decide) (by unfold Allows; decide)
private theorem udivided206:Covers divided 274 3 293 10:=
  byIndex 6 udivided204 udivided205
private theorem udivided207:Covers divided 294 3 312 6:=
  checked 256 16578012942475308 rfl (by decide) (by unfold Allows; decide)
private theorem udivided208:Covers divided 294 7 312 10:=
  empty_tile (by decide)
private theorem udivided209:Covers divided 294 3 312 10:=
  byIndex 6 udivided207 udivided208
private theorem udivided210:Covers divided 274 3 312 10:=
  byTotal 293 udivided206 udivided209
private theorem udivided211:Covers divided 274 11 312 17:=
  empty_tile (by decide)
private theorem udivided212:Covers divided 274 3 312 17:=
  byIndex 10 udivided210 udivided211
private theorem udivided213:Covers divided 235 3 312 17:=
  byTotal 273 udivided203 udivided212
private theorem udivided214:Covers divided 235 18 312 32:=
  empty_tile (by decide)
private theorem udivided215:Covers divided 235 3 312 32:=
  byIndex 17 udivided213 udivided214
private theorem udivided216:Covers divided 157 3 312 32:=
  byTotal 234 udivided186 udivided215
private theorem udivided217:Covers divided 157 33 312 62:=
  empty_tile (by decide)
private theorem udivided218:Covers divided 157 3 312 62:=
  byIndex 32 udivided216 udivided217
private theorem udivided219:Covers divided 1 3 312 62:=
  byTotal 156 udivided131 udivided218
private theorem ldivided1:LowCovers divided 1 2 78 32:=
  checkedLow 7125968404402662 rfl (by unfold Allows; decide)
private theorem ldivided2:LowCovers divided 79 2 156 32:=
  checkedLow 16012671526186188 rfl (by unfold Allows; decide)
private theorem ldivided3:LowCovers divided 1 2 156 32:=
  lowTotal 78 ldivided1 ldivided2
private theorem ldivided4:LowCovers divided 1 33 156 62:=
  checkedLow 55856866543755633 rfl (by unfold Allows; decide)
private theorem ldivided5:LowCovers divided 1 2 156 62:=
  lowIndex 32 ldivided3 ldivided4
private theorem ldivided6:LowCovers divided 157 2 234 17:=
  checkedLow 6746156841884517 rfl (by unfold Allows; decide)
private theorem ldivided7:LowCovers divided 157 18 234 32:=
  checkedLow 24899374647969714 rfl (by unfold Allows; decide)
private theorem ldivided8:LowCovers divided 157 2 234 32:=
  lowIndex 17 ldivided6 ldivided7
private theorem ldivided9:LowCovers divided 235 2 312 17:=
  checkedLow 9073926099648363 rfl (by unfold Allows; decide)
private theorem ldivided10:LowCovers divided 235 18 312 32:=
  lowEmpty (by decide)
private theorem ldivided11:LowCovers divided 235 2 312 32:=
  lowIndex 17 ldivided9 ldivided10
private theorem ldivided12:LowCovers divided 157 2 312 32:=
  lowTotal 234 ldivided8 ldivided11
private theorem ldivided13:LowCovers divided 157 33 312 62:=
  lowEmpty (by decide)
private theorem ldivided14:LowCovers divided 157 2 312 62:=
  lowIndex 32 ldivided12 ldivided13
private theorem ldivided15:LowCovers divided 1 2 312 62:=
  lowTotal 156 ldivided5 ldivided14

theorem divided_cert:Certified divided ∧ LowCertified divided:=
  ⟨udivided219,ldivided15⟩

private theorem uboosted1:Covers boosted 1 3 10 6:=
  checked 14 12446248760298632 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted2:Covers boosted 11 3 20 4:=
  checked 14 5965274086739890 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted3:Covers boosted 11 5 20 6:=
  checked 76 3643264381233651 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted4:Covers boosted 11 3 20 6:=
  byIndex 4 uboosted2 uboosted3
private theorem uboosted5:Covers boosted 1 3 20 6:=
  byTotal 10 uboosted1 uboosted4
private theorem uboosted6:Covers boosted 1 7 20 10:=
  checked 76 9008025404851417 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted7:Covers boosted 1 3 20 10:=
  byIndex 6 uboosted5 uboosted6
private theorem uboosted8:Covers boosted 21 3 39 10:=
  checked 76 17262003662236084 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted9:Covers boosted 1 3 39 10:=
  byTotal 20 uboosted7 uboosted8
private theorem uboosted10:Covers boosted 1 11 39 17:=
  checked 159 22749219568018193 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted11:Covers boosted 1 3 39 17:=
  byIndex 10 uboosted9 uboosted10
private theorem uboosted12:Covers boosted 40 3 78 10:=
  checked 156 15866432992973833 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted13:Covers boosted 40 11 78 17:=
  checked 220 31241916664158935 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted14:Covers boosted 40 3 78 17:=
  byIndex 10 uboosted12 uboosted13
private theorem uboosted15:Covers boosted 1 3 78 17:=
  byTotal 39 uboosted11 uboosted14
private theorem uboosted16:Covers boosted 1 18 39 32:=
  checked 216 67124372831692197 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted17:Covers boosted 40 18 78 25:=
  checked 243 69156343610720336 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted18:Covers boosted 40 26 78 32:=
  checked 258 104342645931087736 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted19:Covers boosted 40 18 78 32:=
  byIndex 25 uboosted17 uboosted18
private theorem uboosted20:Covers boosted 1 18 78 32:=
  byTotal 39 uboosted16 uboosted19
private theorem uboosted21:Covers boosted 1 3 78 32:=
  byIndex 17 uboosted15 uboosted20
private theorem uboosted22:Covers boosted 79 3 117 10:=
  checked 219 16414205163879549 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted23:Covers boosted 79 11 117 17:=
  checked 245 41270577957698228 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted24:Covers boosted 79 3 117 17:=
  byIndex 10 uboosted22 uboosted23
private theorem uboosted25:Covers boosted 118 3 137 10:=
  checked 245 16969183195718376 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted26:Covers boosted 138 3 156 6:=
  checked 253 7692793972577676 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted27:Covers boosted 138 7 156 10:=
  checked 259 18153733395832369 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted28:Covers boosted 138 3 156 10:=
  byIndex 6 uboosted26 uboosted27
private theorem uboosted29:Covers boosted 118 3 156 10:=
  byTotal 137 uboosted25 uboosted28
private theorem uboosted30:Covers boosted 118 11 156 17:=
  checked 259 51509205429966429 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted31:Covers boosted 118 3 156 17:=
  byIndex 10 uboosted29 uboosted30
private theorem uboosted32:Covers boosted 79 3 156 17:=
  byTotal 117 uboosted24 uboosted31
private theorem uboosted33:Covers boosted 79 18 117 25:=
  checked 258 95570752310002740 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted34:Covers boosted 79 26 117 32:=
  checked 267 147578408777251392 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted35:Covers boosted 79 18 117 32:=
  byIndex 25 uboosted33 uboosted34
private theorem uboosted36:Covers boosted 118 18 137 25:=
  checked 267 107224193654164827 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted37:Covers boosted 138 18 156 21:=
  checked 271 88808910065106047 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted38:Covers boosted 138 22 156 25:=
  checked 274 118225146915821332 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted39:Covers boosted 138 18 156 25:=
  byIndex 21 uboosted37 uboosted38
private theorem uboosted40:Covers boosted 118 18 156 25:=
  byTotal 137 uboosted36 uboosted39
private theorem uboosted41:Covers boosted 118 26 127 32:=
  checked 274 155141474494268117 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted42:Covers boosted 128 26 137 29:=
  checked 275 134691126622658419 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted43:Covers boosted 128 30 137 32:=
  checked 277 164867289473932513 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted44:Covers boosted 128 26 137 32:=
  byIndex 29 uboosted42 uboosted43
private theorem uboosted45:Covers boosted 118 26 137 32:=
  byTotal 127 uboosted41 uboosted44
private theorem uboosted46:Covers boosted 138 26 156 29:=
  checked 276 152141816565544603 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted47:Covers boosted 138 30 147 32:=
  checked 278 175751043113570416 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted48:Covers boosted 148 30 152 32:=
  checked 279 180798703575119474 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted49:Covers boosted 153 30 156 32:=
  checked 280 184660360570199992 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted50:Covers boosted 148 30 156 32:=
  byTotal 152 uboosted48 uboosted49
private theorem uboosted51:Covers boosted 138 30 156 32:=
  byTotal 147 uboosted47 uboosted50
private theorem uboosted52:Covers boosted 138 26 156 32:=
  byIndex 29 uboosted46 uboosted51
private theorem uboosted53:Covers boosted 118 26 156 32:=
  byTotal 137 uboosted45 uboosted52
private theorem uboosted54:Covers boosted 118 18 156 32:=
  byIndex 25 uboosted40 uboosted53
private theorem uboosted55:Covers boosted 79 18 156 32:=
  byTotal 117 uboosted35 uboosted54
private theorem uboosted56:Covers boosted 79 3 156 32:=
  byIndex 17 uboosted32 uboosted55
private theorem uboosted57:Covers boosted 1 3 156 32:=
  byTotal 78 uboosted21 uboosted56
private theorem uboosted58:Covers boosted 1 33 39 47:=
  checked 257 156470948363927236 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted59:Covers boosted 40 33 78 40:=
  checked 267 168786119299854798 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted60:Covers boosted 40 41 78 47:=
  checked 273 225234949925289040 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted61:Covers boosted 40 33 78 47:=
  byIndex 40 uboosted59 uboosted60
private theorem uboosted62:Covers boosted 1 33 78 47:=
  byTotal 39 uboosted58 uboosted61
private theorem uboosted63:Covers boosted 1 48 20 51:=
  checked 273 203684597451573058 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted64:Covers boosted 1 52 20 55:=
  checked 275 244003456111008723 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted65:Covers boosted 1 48 20 55:=
  byIndex 51 uboosted63 uboosted64
private theorem uboosted66:Covers boosted 21 48 39 55:=
  checked 275 244003456111008723 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted67:Covers boosted 1 48 39 55:=
  byTotal 20 uboosted65 uboosted66
private theorem uboosted68:Covers boosted 1 56 10 62:=
  empty_tile (by decide)
private theorem uboosted69:Covers boosted 11 56 20 57:=
  checked 279 277065961078106069 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted70:Covers boosted 11 58 20 59:=
  checked 280 285664999288470529 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted71:Covers boosted 11 56 20 59:=
  byIndex 57 uboosted69 uboosted70
private theorem uboosted72:Covers boosted 11 60 15 62:=
  empty_tile (by decide)
private theorem uboosted73:Covers boosted 16 60 20 62:=
  empty_tile (by decide)
private theorem uboosted74:Covers boosted 11 60 20 62:=
  byTotal 15 uboosted72 uboosted73
private theorem uboosted75:Covers boosted 11 56 20 62:=
  byIndex 59 uboosted71 uboosted74
private theorem uboosted76:Covers boosted 1 56 20 62:=
  byTotal 10 uboosted68 uboosted75
private theorem uboosted77:Covers boosted 21 56 39 59:=
  checked 280 285664999288470529 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted78:Covers boosted 21 60 39 62:=
  empty_tile (by decide)
private theorem uboosted79:Covers boosted 21 56 39 62:=
  byIndex 59 uboosted77 uboosted78
private theorem uboosted80:Covers boosted 1 56 39 62:=
  byTotal 20 uboosted76 uboosted79
private theorem uboosted81:Covers boosted 1 48 39 62:=
  byIndex 55 uboosted67 uboosted80
private theorem uboosted82:Covers boosted 40 48 59 55:=
  checked 277 250972198577883370 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted83:Covers boosted 60 48 78 51:=
  checked 279 277778143919503939 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted84:Covers boosted 60 52 78 55:=
  empty_tile (by decide)
private theorem uboosted85:Covers boosted 60 48 78 55:=
  byIndex 51 uboosted83 uboosted84
private theorem uboosted86:Covers boosted 40 48 78 55:=
  byTotal 59 uboosted82 uboosted85
private theorem uboosted87:Covers boosted 40 56 78 62:=
  empty_tile (by decide)
private theorem uboosted88:Covers boosted 40 48 78 62:=
  byIndex 55 uboosted86 uboosted87
private theorem uboosted89:Covers boosted 1 48 78 62:=
  byTotal 39 uboosted81 uboosted88
private theorem uboosted90:Covers boosted 1 33 78 62:=
  byIndex 47 uboosted62 uboosted89
private theorem uboosted91:Covers boosted 79 33 98 36:=
  checked 273 169430566115098185 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted92:Covers boosted 79 37 98 40:=
  checked 276 201053707375796203 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted93:Covers boosted 79 33 98 40:=
  byIndex 36 uboosted91 uboosted92
private theorem uboosted94:Covers boosted 99 33 117 36:=
  checked 276 197882508893518364 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted95:Covers boosted 99 37 108 40:=
  checked 278 218454502205729125 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted96:Covers boosted 109 37 117 38:=
  checked 279 202935534815312718 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted97:Covers boosted 109 39 117 40:=
  checked 280 233689620330581705 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted98:Covers boosted 109 37 117 40:=
  byIndex 38 uboosted96 uboosted97
private theorem uboosted99:Covers boosted 99 37 117 40:=
  byTotal 108 uboosted95 uboosted98
private theorem uboosted100:Covers boosted 99 33 117 40:=
  byIndex 36 uboosted94 uboosted99
private theorem uboosted101:Covers boosted 79 33 117 40:=
  byTotal 98 uboosted93 uboosted100
private theorem uboosted102:Covers boosted 79 41 88 47:=
  checked 278 246399646306634271 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted103:Covers boosted 89 41 98 44:=
  checked 279 235168833758027553 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted104:Covers boosted 89 45 98 47:=
  empty_tile (by decide)
private theorem uboosted105:Covers boosted 89 41 98 47:=
  byIndex 44 uboosted103 uboosted104
private theorem uboosted106:Covers boosted 79 41 98 47:=
  byTotal 88 uboosted102 uboosted105
private theorem uboosted107:Covers boosted 99 41 108 42:=
  checked 280 248290337353995404 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted108:Covers boosted 99 43 108 44:=
  empty_tile (by decide)
private theorem uboosted109:Covers boosted 99 41 108 44:=
  byIndex 42 uboosted107 uboosted108
private theorem uboosted110:Covers boosted 109 41 117 44:=
  empty_tile (by decide)
private theorem uboosted111:Covers boosted 99 41 117 44:=
  byTotal 108 uboosted109 uboosted110
private theorem uboosted112:Covers boosted 99 45 117 47:=
  empty_tile (by decide)
private theorem uboosted113:Covers boosted 99 41 117 47:=
  byIndex 44 uboosted111 uboosted112
private theorem uboosted114:Covers boosted 79 41 117 47:=
  byTotal 98 uboosted106 uboosted113
private theorem uboosted115:Covers boosted 79 33 117 47:=
  byIndex 40 uboosted101 uboosted114
private theorem uboosted116:Covers boosted 118 33 127 34:=
  checked 278 181187310305555250 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted117:Covers boosted 118 35 127 36:=
  checked 279 211377997886871142 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted118:Covers boosted 118 33 127 36:=
  byIndex 34 uboosted116 uboosted117
private theorem uboosted119:Covers boosted 128 33 137 34:=
  checked 279 194054784525166717 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted120:Covers boosted 128 35 130 36:=
  checked 280 215276915083297289 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted121:Covers boosted 131 35 132 35:=
  checked 280 190276817884875746 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted122:Covers boosted 131 36 132 36:=
  checked 280 218434488908057333 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted123:Covers boosted 131 35 132 36:=
  byIndex 35 uboosted121 uboosted122
private theorem uboosted124:Covers boosted 128 35 132 36:=
  byTotal 130 uboosted120 uboosted123
private theorem uboosted125:Covers boosted 133 35 135 35:=
  checked 280 194417176299702871 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted126:Covers boosted 133 36 135 36:=
  empty_tile (by decide)
private theorem uboosted127:Covers boosted 133 35 135 36:=
  byIndex 35 uboosted125 uboosted126
private theorem uboosted128:Covers boosted 136 35 137 35:=
  checked 280 197177415242920955 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted129:Covers boosted 136 36 137 36:=
  empty_tile (by decide)
private theorem uboosted130:Covers boosted 136 35 137 36:=
  byIndex 35 uboosted128 uboosted129
private theorem uboosted131:Covers boosted 133 35 137 36:=
  byTotal 135 uboosted127 uboosted130
private theorem uboosted132:Covers boosted 128 35 137 36:=
  byTotal 132 uboosted124 uboosted131
private theorem uboosted133:Covers boosted 128 33 137 36:=
  byIndex 34 uboosted119 uboosted132
private theorem uboosted134:Covers boosted 118 33 137 36:=
  byTotal 127 uboosted118 uboosted133
private theorem uboosted135:Covers boosted 118 37 127 38:=
  checked 280 218503938957256689 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted136:Covers boosted 118 39 127 40:=
  empty_tile (by decide)
private theorem uboosted137:Covers boosted 118 37 127 40:=
  byIndex 38 uboosted135 uboosted136
private theorem uboosted138:Covers boosted 128 37 137 40:=
  empty_tile (by decide)
private theorem uboosted139:Covers boosted 118 37 137 40:=
  byTotal 127 uboosted137 uboosted138
private theorem uboosted140:Covers boosted 118 33 137 40:=
  byIndex 36 uboosted134 uboosted139
private theorem uboosted141:Covers boosted 138 33 142 34:=
  checked 280 200051735145219785 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted142:Covers boosted 143 33 145 33:=
  checked 280 200005352728128243 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted143:Covers boosted 143 34 145 34:=
  empty_tile (by decide)
private theorem uboosted144:Covers boosted 143 33 145 34:=
  byIndex 33 uboosted142 uboosted143
private theorem uboosted145:Covers boosted 146 33 147 33:=
  checked 280 202658616087231468 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted146:Covers boosted 146 34 147 34:=
  empty_tile (by decide)
private theorem uboosted147:Covers boosted 146 33 147 34:=
  byIndex 33 uboosted145 uboosted146
private theorem uboosted148:Covers boosted 143 33 147 34:=
  byTotal 145 uboosted144 uboosted147
private theorem uboosted149:Covers boosted 138 33 147 34:=
  byTotal 142 uboosted141 uboosted148
private theorem uboosted150:Covers boosted 138 35 147 36:=
  empty_tile (by decide)
private theorem uboosted151:Covers boosted 138 33 147 36:=
  byIndex 34 uboosted149 uboosted150
private theorem uboosted152:Covers boosted 148 33 156 36:=
  empty_tile (by decide)
private theorem uboosted153:Covers boosted 138 33 156 36:=
  byTotal 147 uboosted151 uboosted152
private theorem uboosted154:Covers boosted 138 37 156 40:=
  empty_tile (by decide)
private theorem uboosted155:Covers boosted 138 33 156 40:=
  byIndex 36 uboosted153 uboosted154
private theorem uboosted156:Covers boosted 118 33 156 40:=
  byTotal 137 uboosted140 uboosted155
private theorem uboosted157:Covers boosted 118 41 156 47:=
  empty_tile (by decide)
private theorem uboosted158:Covers boosted 118 33 156 47:=
  byIndex 40 uboosted156 uboosted157
private theorem uboosted159:Covers boosted 79 33 156 47:=
  byTotal 117 uboosted115 uboosted158
private theorem uboosted160:Covers boosted 79 48 156 62:=
  empty_tile (by decide)
private theorem uboosted161:Covers boosted 79 33 156 62:=
  byIndex 47 uboosted159 uboosted160
private theorem uboosted162:Covers boosted 1 33 156 62:=
  byTotal 78 uboosted90 uboosted161
private theorem uboosted163:Covers boosted 1 3 156 62:=
  byIndex 32 uboosted57 uboosted162
private theorem uboosted164:Covers boosted 157 3 176 6:=
  checked 259 8453770534662161 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted165:Covers boosted 157 7 176 10:=
  checked 264 20036197531523703 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted166:Covers boosted 157 3 176 10:=
  byIndex 6 uboosted164 uboosted165
private theorem uboosted167:Covers boosted 177 3 195 6:=
  checked 264 9167311480362450 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted168:Covers boosted 177 7 195 10:=
  checked 268 21818722052815176 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted169:Covers boosted 177 3 195 10:=
  byIndex 6 uboosted167 uboosted168
private theorem uboosted170:Covers boosted 157 3 195 10:=
  byTotal 176 uboosted166 uboosted169
private theorem uboosted171:Covers boosted 157 11 195 17:=
  checked 268 61814138287921229 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted172:Covers boosted 157 3 195 17:=
  byIndex 10 uboosted170 uboosted171
private theorem uboosted173:Covers boosted 196 3 215 6:=
  checked 268 9937740570083214 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted174:Covers boosted 196 7 215 10:=
  checked 271 23748593532119428 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted175:Covers boosted 196 3 215 10:=
  byIndex 6 uboosted173 uboosted174
private theorem uboosted176:Covers boosted 216 3 234 6:=
  checked 271 10680859893085546 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted177:Covers boosted 216 7 234 10:=
  checked 274 25522033374161584 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted178:Covers boosted 216 3 234 10:=
  byIndex 6 uboosted176 uboosted177
private theorem uboosted179:Covers boosted 196 3 234 10:=
  byTotal 215 uboosted175 uboosted178
private theorem uboosted180:Covers boosted 196 11 215 17:=
  checked 274 66422450385295241 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted181:Covers boosted 216 11 234 14:=
  checked 276 46665643945208862 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted182:Covers boosted 216 15 234 17:=
  checked 279 70787073400695132 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted183:Covers boosted 216 11 234 17:=
  byIndex 14 uboosted181 uboosted182
private theorem uboosted184:Covers boosted 196 11 234 17:=
  byTotal 215 uboosted180 uboosted183
private theorem uboosted185:Covers boosted 196 3 234 17:=
  byIndex 10 uboosted179 uboosted184
private theorem uboosted186:Covers boosted 157 3 234 17:=
  byTotal 195 uboosted172 uboosted185
private theorem uboosted187:Covers boosted 157 18 176 21:=
  checked 273 99139848112203534 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted188:Covers boosted 157 22 176 25:=
  checked 276 131929695363999909 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted189:Covers boosted 157 18 176 25:=
  byIndex 21 uboosted187 uboosted188
private theorem uboosted190:Covers boosted 177 18 195 21:=
  checked 276 108313856227307990 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted191:Covers boosted 177 22 186 23:=
  checked 278 109112378415132495 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted192:Covers boosted 177 24 186 25:=
  checked 279 137589867972180315 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted193:Covers boosted 177 22 186 25:=
  byIndex 23 uboosted191 uboosted192
private theorem uboosted194:Covers boosted 187 22 195 23:=
  checked 279 113838179249466418 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted195:Covers boosted 187 24 195 25:=
  checked 280 143532109684390657 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted196:Covers boosted 187 22 195 25:=
  byIndex 23 uboosted194 uboosted195
private theorem uboosted197:Covers boosted 177 22 195 25:=
  byTotal 186 uboosted193 uboosted196
private theorem uboosted198:Covers boosted 177 18 195 25:=
  byIndex 21 uboosted190 uboosted197
private theorem uboosted199:Covers boosted 157 18 195 25:=
  byTotal 176 uboosted189 uboosted198
private theorem uboosted200:Covers boosted 157 26 166 27:=
  checked 278 152701590877169049 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted201:Covers boosted 157 28 166 29:=
  checked 279 159677895419116018 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted202:Covers boosted 157 26 166 29:=
  byIndex 27 uboosted200 uboosted201
private theorem uboosted203:Covers boosted 157 30 159 31:=
  checked 280 184044682124053403 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted204:Covers boosted 160 30 161 30:=
  checked 280 182186755009443955 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted205:Covers boosted 160 31 161 31:=
  empty_tile (by decide)
private theorem uboosted206:Covers boosted 160 30 161 31:=
  byIndex 30 uboosted204 uboosted205
private theorem uboosted207:Covers boosted 157 30 161 31:=
  byTotal 159 uboosted203 uboosted206
private theorem uboosted208:Covers boosted 157 32 161 32:=
  empty_tile (by decide)
private theorem uboosted209:Covers boosted 157 30 161 32:=
  byIndex 31 uboosted207 uboosted208
private theorem uboosted210:Covers boosted 162 30 164 30:=
  checked 281 184740756257391015 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted211:Covers boosted 162 31 164 31:=
  empty_tile (by decide)
private theorem uboosted212:Covers boosted 162 30 164 31:=
  byIndex 30 uboosted210 uboosted211
private theorem uboosted213:Covers boosted 165 30 166 31:=
  empty_tile (by decide)
private theorem uboosted214:Covers boosted 162 30 166 31:=
  byTotal 164 uboosted212 uboosted213
private theorem uboosted215:Covers boosted 162 32 166 32:=
  empty_tile (by decide)
private theorem uboosted216:Covers boosted 162 30 166 32:=
  byIndex 31 uboosted214 uboosted215
private theorem uboosted217:Covers boosted 157 30 166 32:=
  byTotal 161 uboosted209 uboosted216
private theorem uboosted218:Covers boosted 157 26 166 32:=
  byIndex 29 uboosted202 uboosted217
private theorem uboosted219:Covers boosted 167 26 171 27:=
  checked 279 156550259086755278 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted220:Covers boosted 172 26 174 27:=
  checked 280 158591412978958285 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted221:Covers boosted 175 26 176 26:=
  checked 280 133363843735612447 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted222:Covers boosted 175 27 176 27:=
  checked 280 160367614626960502 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted223:Covers boosted 175 26 176 27:=
  byIndex 26 uboosted221 uboosted222
private theorem uboosted224:Covers boosted 172 26 176 27:=
  byTotal 174 uboosted220 uboosted223
private theorem uboosted225:Covers boosted 167 26 176 27:=
  byTotal 171 uboosted219 uboosted224
private theorem uboosted226:Covers boosted 167 28 176 29:=
  checked 280 168361012280804059 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted227:Covers boosted 167 26 176 29:=
  byIndex 27 uboosted225 uboosted226
private theorem uboosted228:Covers boosted 167 30 176 32:=
  empty_tile (by decide)
private theorem uboosted229:Covers boosted 167 26 176 32:=
  byIndex 29 uboosted227 uboosted228
private theorem uboosted230:Covers boosted 157 26 176 32:=
  byTotal 166 uboosted218 uboosted229
private theorem uboosted231:Covers boosted 177 26 179 26:=
  checked 280 135585629642217567 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted232:Covers boosted 177 27 179 27:=
  checked 281 162384885325523577 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted233:Covers boosted 177 26 179 27:=
  byIndex 26 uboosted231 uboosted232
private theorem uboosted234:Covers boosted 180 26 181 26:=
  checked 280 137066820246620980 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted235:Covers boosted 180 27 181 27:=
  empty_tile (by decide)
private theorem uboosted236:Covers boosted 180 26 181 27:=
  byIndex 26 uboosted234 uboosted235
private theorem uboosted237:Covers boosted 177 26 181 27:=
  byTotal 179 uboosted233 uboosted236
private theorem uboosted238:Covers boosted 182 26 184 26:=
  checked 281 138735530605106916 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted239:Covers boosted 182 27 184 27:=
  empty_tile (by decide)
private theorem uboosted240:Covers boosted 182 26 184 27:=
  byIndex 26 uboosted238 uboosted239
private theorem uboosted241:Covers boosted 185 26 186 27:=
  empty_tile (by decide)
private theorem uboosted242:Covers boosted 182 26 186 27:=
  byTotal 184 uboosted240 uboosted241
private theorem uboosted243:Covers boosted 177 26 186 27:=
  byTotal 181 uboosted237 uboosted242
private theorem uboosted244:Covers boosted 177 28 186 29:=
  empty_tile (by decide)
private theorem uboosted245:Covers boosted 177 26 186 29:=
  byIndex 27 uboosted243 uboosted244
private theorem uboosted246:Covers boosted 187 26 195 29:=
  empty_tile (by decide)
private theorem uboosted247:Covers boosted 177 26 195 29:=
  byTotal 186 uboosted245 uboosted246
private theorem uboosted248:Covers boosted 177 30 195 32:=
  empty_tile (by decide)
private theorem uboosted249:Covers boosted 177 26 195 32:=
  byIndex 29 uboosted247 uboosted248
private theorem uboosted250:Covers boosted 157 26 195 32:=
  byTotal 176 uboosted230 uboosted249
private theorem uboosted251:Covers boosted 157 18 195 32:=
  byIndex 25 uboosted199 uboosted250
private theorem uboosted252:Covers boosted 196 18 205 19:=
  checked 278 85754060261762414 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted253:Covers boosted 196 20 205 21:=
  checked 279 112409115933461228 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted254:Covers boosted 196 18 205 21:=
  byIndex 19 uboosted252 uboosted253
private theorem uboosted255:Covers boosted 206 18 215 19:=
  checked 279 89520388578776386 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted256:Covers boosted 206 20 215 21:=
  checked 280 117333489250545719 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted257:Covers boosted 206 18 215 21:=
  byIndex 19 uboosted255 uboosted256
private theorem uboosted258:Covers boosted 196 18 215 21:=
  byTotal 205 uboosted254 uboosted257
private theorem uboosted259:Covers boosted 196 22 205 23:=
  checked 280 119097061766078498 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted260:Covers boosted 196 24 205 25:=
  empty_tile (by decide)
private theorem uboosted261:Covers boosted 196 22 205 25:=
  byIndex 23 uboosted259 uboosted260
private theorem uboosted262:Covers boosted 206 22 215 25:=
  empty_tile (by decide)
private theorem uboosted263:Covers boosted 196 22 215 25:=
  byTotal 205 uboosted261 uboosted262
private theorem uboosted264:Covers boosted 196 18 215 25:=
  byIndex 21 uboosted258 uboosted263
private theorem uboosted265:Covers boosted 216 18 225 19:=
  checked 280 93256281905993858 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted266:Covers boosted 216 20 225 21:=
  empty_tile (by decide)
private theorem uboosted267:Covers boosted 216 18 225 21:=
  byIndex 19 uboosted265 uboosted266
private theorem uboosted268:Covers boosted 226 18 234 21:=
  empty_tile (by decide)
private theorem uboosted269:Covers boosted 216 18 234 21:=
  byTotal 225 uboosted267 uboosted268
private theorem uboosted270:Covers boosted 216 22 234 25:=
  empty_tile (by decide)
private theorem uboosted271:Covers boosted 216 18 234 25:=
  byIndex 21 uboosted269 uboosted270
private theorem uboosted272:Covers boosted 196 18 234 25:=
  byTotal 215 uboosted264 uboosted271
private theorem uboosted273:Covers boosted 196 26 234 32:=
  empty_tile (by decide)
private theorem uboosted274:Covers boosted 196 18 234 32:=
  byIndex 25 uboosted272 uboosted273
private theorem uboosted275:Covers boosted 157 18 234 32:=
  byTotal 195 uboosted251 uboosted274
private theorem uboosted276:Covers boosted 157 3 234 32:=
  byIndex 17 uboosted186 uboosted275
private theorem uboosted277:Covers boosted 235 3 254 6:=
  checked 274 11450530079612118 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted278:Covers boosted 235 7 254 10:=
  checked 276 27469951348744918 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted279:Covers boosted 235 3 254 10:=
  byIndex 6 uboosted277 uboosted278
private theorem uboosted280:Covers boosted 255 3 273 6:=
  checked 276 12206055228023995 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted281:Covers boosted 255 7 273 10:=
  checked 278 29279329904634901 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted282:Covers boosted 255 3 273 10:=
  byIndex 6 uboosted280 uboosted281
private theorem uboosted283:Covers boosted 235 3 273 10:=
  byTotal 254 uboosted279 uboosted282
private theorem uboosted284:Covers boosted 235 11 244 14:=
  checked 278 48255051515835675 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted285:Covers boosted 235 15 244 17:=
  checked 280 73488546213469712 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted286:Covers boosted 235 11 244 17:=
  byIndex 14 uboosted284 uboosted285
private theorem uboosted287:Covers boosted 245 11 254 14:=
  checked 279 50018217651992222 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted288:Covers boosted 245 15 254 17:=
  empty_tile (by decide)
private theorem uboosted289:Covers boosted 245 11 254 17:=
  byIndex 14 uboosted287 uboosted288
private theorem uboosted290:Covers boosted 235 11 254 17:=
  byTotal 244 uboosted286 uboosted289
private theorem uboosted291:Covers boosted 255 11 273 14:=
  checked 280 53520931417386271 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted292:Covers boosted 255 15 273 17:=
  empty_tile (by decide)
private theorem uboosted293:Covers boosted 255 11 273 17:=
  byIndex 14 uboosted291 uboosted292
private theorem uboosted294:Covers boosted 235 11 273 17:=
  byTotal 254 uboosted290 uboosted293
private theorem uboosted295:Covers boosted 235 3 273 17:=
  byIndex 10 uboosted283 uboosted294
private theorem uboosted296:Covers boosted 274 3 293 6:=
  checked 278 12993557816339869 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted297:Covers boosted 274 7 293 10:=
  checked 280 31165417081890797 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted298:Covers boosted 274 3 293 10:=
  byIndex 6 uboosted296 uboosted297
private theorem uboosted299:Covers boosted 294 3 312 6:=
  checked 280 13724384580289788 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted300:Covers boosted 294 7 312 10:=
  empty_tile (by decide)
private theorem uboosted301:Covers boosted 294 3 312 10:=
  byIndex 6 uboosted299 uboosted300
private theorem uboosted302:Covers boosted 274 3 312 10:=
  byTotal 293 uboosted298 uboosted301
private theorem uboosted303:Covers boosted 274 11 312 17:=
  empty_tile (by decide)
private theorem uboosted304:Covers boosted 274 3 312 17:=
  byIndex 10 uboosted302 uboosted303
private theorem uboosted305:Covers boosted 235 3 312 17:=
  byTotal 273 uboosted295 uboosted304
private theorem uboosted306:Covers boosted 235 18 312 32:=
  empty_tile (by decide)
private theorem uboosted307:Covers boosted 235 3 312 32:=
  byIndex 17 uboosted305 uboosted306
private theorem uboosted308:Covers boosted 157 3 312 32:=
  byTotal 234 uboosted276 uboosted307
private theorem uboosted309:Covers boosted 157 33 312 62:=
  empty_tile (by decide)
private theorem uboosted310:Covers boosted 157 3 312 62:=
  byIndex 32 uboosted308 uboosted309
private theorem uboosted311:Covers boosted 1 3 312 62:=
  byTotal 156 uboosted163 uboosted310
private theorem lboosted1:LowCovers boosted 1 2 78 32:=
  checkedLow 7125968404402662 rfl (by unfold Allows; decide)
private theorem lboosted2:LowCovers boosted 79 2 156 17:=
  checkedLow 4418387584120671 rfl (by unfold Allows; decide)
private theorem lboosted3:LowCovers boosted 79 18 156 32:=
  checkedLow 16012671526186188 rfl (by unfold Allows; decide)
private theorem lboosted4:LowCovers boosted 79 2 156 32:=
  lowIndex 17 lboosted2 lboosted3
private theorem lboosted5:LowCovers boosted 1 2 156 32:=
  lowTotal 78 lboosted1 lboosted4
private theorem lboosted6:LowCovers boosted 1 33 156 62:=
  checkedLow 55856866543755633 rfl (by unfold Allows; decide)
private theorem lboosted7:LowCovers boosted 1 2 156 62:=
  lowIndex 32 lboosted5 lboosted6
private theorem lboosted8:LowCovers boosted 157 2 234 17:=
  checkedLow 6746156841884517 rfl (by unfold Allows; decide)
private theorem lboosted9:LowCovers boosted 157 18 234 32:=
  checkedLow 24899374647969714 rfl (by unfold Allows; decide)
private theorem lboosted10:LowCovers boosted 157 2 234 32:=
  lowIndex 17 lboosted8 lboosted9
private theorem lboosted11:LowCovers boosted 235 2 312 17:=
  checkedLow 9073926099648363 rfl (by unfold Allows; decide)
private theorem lboosted12:LowCovers boosted 235 18 312 32:=
  lowEmpty (by decide)
private theorem lboosted13:LowCovers boosted 235 2 312 32:=
  lowIndex 17 lboosted11 lboosted12
private theorem lboosted14:LowCovers boosted 157 2 312 32:=
  lowTotal 234 lboosted10 lboosted13
private theorem lboosted15:LowCovers boosted 157 33 312 62:=
  lowEmpty (by decide)
private theorem lboosted16:LowCovers boosted 157 2 312 62:=
  lowIndex 32 lboosted14 lboosted15
private theorem lboosted17:LowCovers boosted 1 2 312 62:=
  lowTotal 156 lboosted7 lboosted16

theorem boosted_cert:Certified boosted ∧ LowCertified boosted:=
  ⟨uboosted311,lboosted17⟩

private def state01:=pref 16 9 79 30 12 99410039341354607
private theorem ustate011:Covers state01 1 3 40 9:=
  checked 135 8617673187942407 rfl (by decide) (by unfold Allows; decide)
private theorem ustate012:Covers state01 1 10 40 16:=
  checked 253 12497035956883850 rfl (by decide) (by unfold Allows; decide)
private theorem ustate013:Covers state01 1 3 40 16:=
  byIndex 9 ustate011 ustate012
private theorem ustate014:Covers state01 41 3 79 9:=
  checked 258 7991569891557311 rfl (by decide) (by unfold Allows; decide)
private theorem ustate015:Covers state01 41 10 79 16:=
  checked 277 21570879970532520 rfl (by decide) (by unfold Allows; decide)
private theorem ustate016:Covers state01 41 3 79 16:=
  byIndex 9 ustate014 ustate015
private theorem ustate017:Covers state01 1 3 79 16:=
  byTotal 40 ustate013 ustate016
private theorem ustate018:Covers state01 1 17 40 30:=
  checked 275 46257907535635108 rfl (by decide) (by unfold Allows; decide)
private theorem ustate019:Covers state01 41 17 79 23:=
  checked 285 42199904223003337 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0110:Covers state01 41 24 60 30:=
  checked 290 62626647566208633 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0111:Covers state01 61 24 79 27:=
  checked 292 64517055322354966 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0112:Covers state01 61 28 79 30:=
  checked 293 79879319230933235 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0113:Covers state01 61 24 79 30:=
  byIndex 27 ustate0111 ustate0112
private theorem ustate0114:Covers state01 41 24 79 30:=
  byTotal 60 ustate0110 ustate0113
private theorem ustate0115:Covers state01 41 17 79 30:=
  byIndex 23 ustate019 ustate0114
private theorem ustate0116:Covers state01 1 17 79 30:=
  byTotal 40 ustate018 ustate0115
private theorem ustate0117:Covers state01 1 3 79 30:=
  byIndex 16 ustate017 ustate0116
private theorem lstate011:LowCovers state01 1 2 79 30:=
  checkedLow 6427814012857386 rfl (by unfold Allows; decide)

theorem state01_cert:Certified (prefixPlan 16 9 570 99410039341354607) ∧ LowCertified (prefixPlan 16 9 570 99410039341354607):=
  ⟨ustate0117,lstate011⟩

private def state02:=pref 17 9 74 29 12 90002589845274025
private theorem ustate021:Covers state02 1 3 37 9:=
  checked 153 6936112095941600 rfl (by decide) (by unfold Allows; decide)
private theorem ustate022:Covers state02 1 10 37 16:=
  checked 259 11256561564494002 rfl (by decide) (by unfold Allows; decide)
private theorem ustate023:Covers state02 1 3 37 16:=
  byIndex 9 ustate021 ustate022
private theorem ustate024:Covers state02 38 3 74 9:=
  checked 261 7381841336090583 rfl (by decide) (by unfold Allows; decide)
private theorem ustate025:Covers state02 38 10 74 16:=
  checked 279 20034911513858265 rfl (by decide) (by unfold Allows; decide)
private theorem ustate026:Covers state02 38 3 74 16:=
  byIndex 9 ustate024 ustate025
private theorem ustate027:Covers state02 1 3 74 16:=
  byTotal 37 ustate023 ustate026
private theorem ustate028:Covers state02 1 17 37 29:=
  checked 279 35475596661670143 rfl (by decide) (by unfold Allows; decide)
private theorem ustate029:Covers state02 38 17 74 23:=
  checked 287 39216304560562126 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0210:Covers state02 38 24 74 29:=
  checked 292 63550818963595668 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0211:Covers state02 38 17 74 29:=
  byIndex 23 ustate029 ustate0210
private theorem ustate0212:Covers state02 1 17 74 29:=
  byTotal 37 ustate028 ustate0211
private theorem ustate0213:Covers state02 1 3 74 29:=
  byIndex 16 ustate027 ustate0212
private theorem lstate021:LowCovers state02 1 2 74 29:=
  checkedLow 5570678998538293 rfl (by unfold Allows; decide)

theorem state02_cert:Certified (prefixPlan 17 9 586 90002589845274025) ∧ LowCertified (prefixPlan 17 9 586 90002589845274025):=
  ⟨ustate0213,lstate021⟩

private def state03:=pref 18 9 69 27 12 80595138997642845
private theorem ustate031:Covers state03 1 3 35 9:=
  checked 172 5749521630087865 rfl (by decide) (by unfold Allows; decide)
private theorem ustate032:Covers state03 1 10 35 15:=
  checked 265 9911477750591802 rfl (by decide) (by unfold Allows; decide)
private theorem ustate033:Covers state03 1 3 35 15:=
  byIndex 9 ustate031 ustate032
private theorem ustate034:Covers state03 36 3 69 9:=
  checked 265 6757186756667150 rfl (by decide) (by unfold Allows; decide)
private theorem ustate035:Covers state03 36 10 69 15:=
  checked 282 17652602357808064 rfl (by decide) (by unfold Allows; decide)
private theorem ustate036:Covers state03 36 3 69 15:=
  byIndex 9 ustate034 ustate035
private theorem ustate037:Covers state03 1 3 69 15:=
  byTotal 35 ustate033 ustate036
private theorem ustate038:Covers state03 1 16 35 27:=
  checked 280 31789862910590121 rfl (by decide) (by unfold Allows; decide)
private theorem ustate039:Covers state03 36 16 69 21:=
  checked 288 34224135171854427 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0310:Covers state03 36 22 69 27:=
  checked 292 56458239336652833 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0311:Covers state03 36 16 69 27:=
  byIndex 21 ustate039 ustate0310
private theorem ustate0312:Covers state03 1 16 69 27:=
  byTotal 35 ustate038 ustate0311
private theorem ustate0313:Covers state03 1 3 69 27:=
  byIndex 15 ustate037 ustate0312
private theorem lstate031:LowCovers state03 1 2 69 27:=
  checkedLow 4476625492810947 rfl (by unfold Allows; decide)

theorem state03_cert:Certified (prefixPlan 18 9 605 80595138997642845) ∧ LowCertified (prefixPlan 18 9 605 80595138997642845):=
  ⟨ustate0313,lstate031⟩

private def state04:=pref 19 9 63 25 11 71187686634778471
private theorem ustate041:Covers state04 1 3 32 8:=
  checked 190 2505510051494242 rfl (by decide) (by unfold Allows; decide)
private theorem ustate042:Covers state04 1 9 32 14:=
  checked 266 6334159918981845 rfl (by decide) (by unfold Allows; decide)
private theorem ustate043:Covers state04 1 3 32 14:=
  byIndex 8 ustate041 ustate042
private theorem ustate044:Covers state04 33 3 63 8:=
  checked 268 3277887937958567 rfl (by decide) (by unfold Allows; decide)
private theorem ustate045:Covers state04 33 9 63 14:=
  checked 283 11336878663845994 rfl (by decide) (by unfold Allows; decide)
private theorem ustate046:Covers state04 33 3 63 14:=
  byIndex 8 ustate044 ustate045
private theorem ustate047:Covers state04 1 3 63 14:=
  byTotal 32 ustate043 ustate046
private theorem ustate048:Covers state04 1 15 32 25:=
  checked 282 23181194642559666 rfl (by decide) (by unfold Allows; decide)
private theorem ustate049:Covers state04 33 15 63 25:=
  checked 290 42004208202215875 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0410:Covers state04 1 15 63 25:=
  byTotal 32 ustate048 ustate049
private theorem ustate0411:Covers state04 1 3 63 25:=
  byIndex 14 ustate047 ustate0410
private theorem lstate041:LowCovers state04 1 2 63 25:=
  checkedLow 3468045584608990 rfl (by unfold Allows; decide)

theorem state04_cert:Certified (prefixPlan 19 9 628 71187686634778471) ∧ LowCertified (prefixPlan 19 9 628 71187686634778471):=
  ⟨ustate0411,lstate041⟩

private def state05:=pref 20 9 57 24 11 61780232583645012
private theorem ustate051:Covers state05 1 3 29 13:=
  checked 208 7310600995224648 rfl (by decide) (by unfold Allows; decide)
private theorem ustate052:Covers state05 30 3 57 8:=
  checked 272 2910986043187586 rfl (by decide) (by unfold Allows; decide)
private theorem ustate053:Covers state05 30 9 57 13:=
  checked 286 9621736038408755 rfl (by decide) (by unfold Allows; decide)
private theorem ustate054:Covers state05 30 3 57 13:=
  byIndex 8 ustate052 ustate053
private theorem ustate055:Covers state05 1 3 57 13:=
  byTotal 29 ustate051 ustate054
private theorem ustate056:Covers state05 1 14 29 24:=
  checked 285 20235153928518205 rfl (by decide) (by unfold Allows; decide)
private theorem ustate057:Covers state05 30 14 57 19:=
  checked 291 21170752997950694 rfl (by decide) (by unfold Allows; decide)
private theorem ustate058:Covers state05 30 20 57 24:=
  checked 295 36258389108545035 rfl (by decide) (by unfold Allows; decide)
private theorem ustate059:Covers state05 30 14 57 24:=
  byIndex 19 ustate057 ustate058
private theorem ustate0510:Covers state05 1 14 57 24:=
  byTotal 29 ustate056 ustate059
private theorem ustate0511:Covers state05 1 3 57 24:=
  byIndex 13 ustate055 ustate0510
private theorem lstate051:LowCovers state05 1 2 57 24:=
  checkedLow 2839082906595045 rfl (by unfold Allows; decide)

theorem state05_cert:Certified (prefixPlan 20 9 654 61780232583645012) ∧ LowCertified (prefixPlan 20 9 654 61780232583645012):=
  ⟨ustate0511,lstate051⟩

private def state06:=pref 21 9 50 22 10 52372776661853289
private theorem ustate061:Covers state06 1 3 25 12:=
  checked 227 5405672758819212 rfl (by decide) (by unfold Allows; decide)
private theorem ustate062:Covers state06 26 3 50 7:=
  checked 276 2281587120524596 rfl (by decide) (by unfold Allows; decide)
private theorem ustate063:Covers state06 26 8 50 12:=
  checked 288 7934174227447768 rfl (by decide) (by unfold Allows; decide)
private theorem ustate064:Covers state06 26 3 50 12:=
  byIndex 7 ustate062 ustate063
private theorem ustate065:Covers state06 1 3 50 12:=
  byTotal 25 ustate061 ustate064
private theorem ustate066:Covers state06 1 13 50 22:=
  checked 288 25765988655445032 rfl (by decide) (by unfold Allows; decide)
private theorem ustate067:Covers state06 1 3 50 22:=
  byIndex 12 ustate065 ustate066
private theorem lstate061:LowCovers state06 1 2 50 22:=
  checkedLow 2050358019872811 rfl (by unfold Allows; decide)

theorem state06_cert:Certified (prefixPlan 21 9 688 52372776661853289) ∧ LowCertified (prefixPlan 21 9 688 52372776661853289):=
  ⟨ustate067,lstate061⟩

private def state07:=pref 22 9 43 19 9 42965318677660827
private theorem ustate071:Covers state07 1 3 43 11:=
  checked 245 5319402139204670 rfl (by decide) (by unfold Allows; decide)
private theorem ustate072:Covers state07 1 12 43 19:=
  checked 291 16061097192964041 rfl (by decide) (by unfold Allows; decide)
private theorem ustate073:Covers state07 1 3 43 19:=
  byIndex 11 ustate071 ustate072
private theorem lstate071:LowCovers state07 1 2 43 19:=
  checkedLow 1291217234781773 rfl (by unfold Allows; decide)

theorem state07_cert:Certified (prefixPlan 22 9 733 42965318677660827) ∧ LowCertified (prefixPlan 22 9 733 42965318677660827):=
  ⟨ustate073,lstate071⟩

private def state08:=pref 23 9 33 16 8 33557858429971865
private theorem ustate081:Covers state08 1 3 33 9:=
  checked 263 3272852164378441 rfl (by decide) (by unfold Allows; decide)
private theorem ustate082:Covers state08 1 10 33 16:=
  checked 293 8516976469385684 rfl (by decide) (by unfold Allows; decide)
private theorem ustate083:Covers state08 1 3 33 16:=
  byIndex 9 ustate081 ustate082
private theorem lstate081:LowCovers state08 1 2 33 16:=
  checkedLow 668682331688581 rfl (by unfold Allows; decide)

theorem state08_cert:Certified (prefixPlan 23 9 802 33557858429971865) ∧ LowCertified (prefixPlan 23 9 802 33557858429971865):=
  ⟨ustate083,lstate081⟩

private def state09:=pref 24 9 18 10 6 24150395708337347
private theorem ustate091:Covers state09 1 3 18 10:=
  checked 281 1781413838421856 rfl (by decide) (by unfold Allows; decide)
private theorem lstate091:LowCovers state09 1 2 18 10:=
  checkedLow 124456141803547 rfl (by unfold Allows; decide)

theorem state09_cert:Certified (prefixPlan 24 9 967 24150395708337347) ∧ LowCertified (prefixPlan 24 9 967 24150395708337347):=
  ⟨ustate091,lstate091⟩

private def state10:=pref 5 10 115 34 14 198598950577801238
private theorem ustate101:Covers state10 1 3 15 6:=
  checked 25 9222413147182260 rfl (by decide) (by unfold Allows; decide)
private theorem ustate102:Covers state10 1 7 15 10:=
  checked 182 2620955473939662 rfl (by decide) (by unfold Allows; decide)
private theorem ustate103:Covers state10 1 3 15 10:=
  byIndex 6 ustate101 ustate102
private theorem ustate104:Covers state10 16 3 29 10:=
  checked 162 5537381996387552 rfl (by decide) (by unfold Allows; decide)
private theorem ustate105:Covers state10 1 3 29 10:=
  byTotal 15 ustate103 ustate104
private theorem ustate106:Covers state10 1 11 29 18:=
  checked 227 15110755006145956 rfl (by decide) (by unfold Allows; decide)
private theorem ustate107:Covers state10 1 3 29 18:=
  byIndex 10 ustate105 ustate106
private theorem ustate108:Covers state10 30 3 58 10:=
  checked 207 8171410098656157 rfl (by decide) (by unfold Allows; decide)
private theorem ustate109:Covers state10 30 11 58 18:=
  checked 254 24858111894827147 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1010:Covers state10 30 3 58 18:=
  byIndex 10 ustate108 ustate109
private theorem ustate1011:Covers state10 1 3 58 18:=
  byTotal 29 ustate107 ustate1010
private theorem ustate1012:Covers state10 1 19 58 34:=
  checked 260 88742089670390374 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1013:Covers state10 1 3 58 34:=
  byIndex 18 ustate1011 ustate1012
private theorem ustate1014:Covers state10 59 3 87 10:=
  checked 246 9893207349362558 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1015:Covers state10 59 11 87 18:=
  checked 268 34136812695975270 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1016:Covers state10 59 3 87 18:=
  byIndex 10 ustate1014 ustate1015
private theorem ustate1017:Covers state10 88 3 115 10:=
  checked 263 11994951912534323 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1018:Covers state10 88 11 115 18:=
  checked 276 43004801445287050 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1019:Covers state10 88 3 115 18:=
  byIndex 10 ustate1017 ustate1018
private theorem ustate1020:Covers state10 59 3 115 18:=
  byTotal 87 ustate1016 ustate1019
private theorem ustate1021:Covers state10 59 19 87 26:=
  checked 278 62565475805864245 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1022:Covers state10 59 27 87 34:=
  checked 284 114566416625730657 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1023:Covers state10 59 19 87 34:=
  byIndex 26 ustate1021 ustate1022
private theorem ustate1024:Covers state10 88 19 115 26:=
  checked 283 79531865781461080 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1025:Covers state10 88 27 115 34:=
  checked 287 145984914166457098 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1026:Covers state10 88 19 115 34:=
  byIndex 26 ustate1024 ustate1025
private theorem ustate1027:Covers state10 59 19 115 34:=
  byTotal 87 ustate1023 ustate1026
private theorem ustate1028:Covers state10 59 3 115 34:=
  byIndex 18 ustate1020 ustate1027
private theorem ustate1029:Covers state10 1 3 115 34:=
  byTotal 58 ustate1013 ustate1028
private theorem lstate101:LowCovers state10 1 2 58 34:=
  checkedLow 5369495102060795 rfl (by unfold Allows; decide)
private theorem lstate102:LowCovers state10 59 2 115 18:=
  checkedLow 3597281902638162 rfl (by unfold Allows; decide)
private theorem lstate103:LowCovers state10 59 19 115 34:=
  checkedLow 12736433492947730 rfl (by unfold Allows; decide)
private theorem lstate104:LowCovers state10 59 2 115 34:=
  lowIndex 18 lstate102 lstate103
private theorem lstate105:LowCovers state10 1 2 115 34:=
  lowTotal 58 lstate101 lstate104

theorem state10_cert:Certified (prefixPlan 5 10 504 198598950577801238) ∧ LowCertified (prefixPlan 5 10 504 198598950577801238):=
  ⟨ustate1029,lstate105⟩

private def state11:=pref 14 10 70 22 11 68640215785413003
private theorem ustate111:Covers state11 1 3 35 12:=
  checked 190 9207750880901346 rfl (by decide) (by unfold Allows; decide)
private theorem ustate112:Covers state11 1 13 35 22:=
  checked 279 19483164767869875 rfl (by decide) (by unfold Allows; decide)
private theorem ustate113:Covers state11 1 3 35 22:=
  byIndex 12 ustate111 ustate112
private theorem ustate114:Covers state11 36 3 53 12:=
  checked 270 9030848920051008 rfl (by decide) (by unfold Allows; decide)
private theorem ustate115:Covers state11 54 3 70 7:=
  checked 280 3083826885878140 rfl (by decide) (by unfold Allows; decide)
private theorem ustate116:Covers state11 54 8 70 12:=
  checked 287 10960642609630439 rfl (by decide) (by unfold Allows; decide)
private theorem ustate117:Covers state11 54 3 70 12:=
  byIndex 7 ustate115 ustate116
private theorem ustate118:Covers state11 36 3 70 12:=
  byTotal 53 ustate114 ustate117
private theorem ustate119:Covers state11 36 13 70 22:=
  checked 289 35342602128312868 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1110:Covers state11 36 3 70 22:=
  byIndex 12 ustate118 ustate119
private theorem ustate1111:Covers state11 1 3 70 22:=
  byTotal 35 ustate113 ustate1110
private theorem lstate111:LowCovers state11 1 2 70 22:=
  checkedLow 3087209008025351 rfl (by unfold Allows; decide)

theorem state11_cert:Certified (prefixPlan 14 10 649 68640215785413003) ∧ LowCertified (prefixPlan 14 10 649 68640215785413003):=
  ⟨ustate1111,lstate111⟩

private def state12:=pref 15 10 64 20 10 55947198070230282
private theorem ustate121:Covers state12 1 3 32 11:=
  checked 208 4820611863570645 rfl (by decide) (by unfold Allows; decide)
private theorem ustate122:Covers state12 1 12 32 20:=
  checked 281 13340859140990461 rfl (by decide) (by unfold Allows; decide)
private theorem ustate123:Covers state12 1 3 32 20:=
  byIndex 11 ustate121 ustate122
private theorem ustate124:Covers state12 33 3 64 11:=
  checked 274 6799482191367023 rfl (by decide) (by unfold Allows; decide)
private theorem ustate125:Covers state12 33 12 64 20:=
  checked 290 24446517023572364 rfl (by decide) (by unfold Allows; decide)
private theorem ustate126:Covers state12 33 3 64 20:=
  byIndex 11 ustate124 ustate125
private theorem ustate127:Covers state12 1 3 64 20:=
  byTotal 32 ustate123 ustate126
private theorem lstate121:LowCovers state12 1 2 64 20:=
  checkedLow 2308552455149156 rfl (by unfold Allows; decide)

theorem state12_cert:Certified (prefixPlan 15 10 678 55947198070230282) ∧ LowCertified (prefixPlan 15 10 678 55947198070230282):=
  ⟨ustate127,lstate121⟩

private def state13:=pref 16 10 57 18 9 43254179302802288
private theorem ustate131:Covers state13 1 3 29 10:=
  checked 227 3692080687354344 rfl (by decide) (by unfold Allows; decide)
private theorem ustate132:Covers state13 1 11 29 18:=
  checked 284 11138107842947115 rfl (by decide) (by unfold Allows; decide)
private theorem ustate133:Covers state13 1 3 29 18:=
  byIndex 10 ustate131 ustate132
private theorem ustate134:Covers state13 30 3 57 10:=
  checked 278 5569911492155857 rfl (by decide) (by unfold Allows; decide)
private theorem ustate135:Covers state13 30 11 57 18:=
  checked 292 20140717219319015 rfl (by decide) (by unfold Allows; decide)
private theorem ustate136:Covers state13 30 3 57 18:=
  byIndex 10 ustate134 ustate135
private theorem ustate137:Covers state13 1 3 57 18:=
  byTotal 29 ustate133 ustate136
private theorem lstate131:LowCovers state13 1 2 57 18:=
  checkedLow 1639164543490764 rfl (by unfold Allows; decide)

theorem state13_cert:Certified (prefixPlan 16 10 715 43254179302802288) ∧ LowCertified (prefixPlan 16 10 715 43254179302802288):=
  ⟨ustate137,lstate131⟩

private def state14:=pref 17 10 49 16 9 30561159338153004
private theorem ustate141:Covers state14 1 3 25 9:=
  checked 245 2714040488843093 rfl (by decide) (by unfold Allows; decide)
private theorem ustate142:Covers state14 1 10 25 16:=
  checked 288 6771833779330164 rfl (by decide) (by unfold Allows; decide)
private theorem ustate143:Covers state14 1 3 25 16:=
  byIndex 9 ustate141 ustate142
private theorem ustate144:Covers state14 26 3 49 9:=
  checked 283 4367919959544902 rfl (by decide) (by unfold Allows; decide)
private theorem ustate145:Covers state14 26 10 49 16:=
  checked 294 12380584324786972 rfl (by decide) (by unfold Allows; decide)
private theorem ustate146:Covers state14 26 3 49 16:=
  byIndex 9 ustate144 ustate145
private theorem ustate147:Covers state14 1 3 49 16:=
  byTotal 25 ustate143 ustate146
private theorem lstate141:LowCovers state14 1 2 49 16:=
  checkedLow 1087353663297749 rfl (by unfold Allows; decide)

theorem state14_cert:Certified (prefixPlan 17 10 768 30561159338153004) ∧ LowCertified (prefixPlan 17 10 768 30561159338153004):=
  ⟨ustate147,lstate141⟩

private def state15:=pref 18 10 38 12 8 17868138021953123
private theorem ustate151:Covers state15 1 3 19 12:=
  checked 263 3494228084176175 rfl (by decide) (by unfold Allows; decide)
private theorem ustate152:Covers state15 20 3 38 7:=
  checked 287 1625731011603756 rfl (by decide) (by unfold Allows; decide)
private theorem ustate153:Covers state15 20 8 38 12:=
  checked 295 5826850578431811 rfl (by decide) (by unfold Allows; decide)
private theorem ustate154:Covers state15 20 3 38 12:=
  byIndex 7 ustate152 ustate153
private theorem ustate155:Covers state15 1 3 38 12:=
  byTotal 19 ustate151 ustate154
private theorem lstate151:LowCovers state15 1 2 38 12:=
  checkedLow 451744182762042 rfl (by unfold Allows; decide)

theorem state15_cert:Certified (prefixPlan 18 10 857 17868138021953123) ∧ LowCertified (prefixPlan 18 10 857 17868138021953123):=
  ⟨ustate155,lstate151⟩

private def state16:=pref 5 11 99 25 12 191036277120438975
private theorem ustate161:Covers state16 1 3 25 14:=
  checked 117 12917929946212748 rfl (by decide) (by unfold Allows; decide)
private theorem ustate162:Covers state16 26 3 50 14:=
  checked 233 11335551240480566 rfl (by decide) (by unfold Allows; decide)
private theorem ustate163:Covers state16 1 3 50 14:=
  byTotal 25 ustate161 ustate162
private theorem ustate164:Covers state16 1 15 50 25:=
  checked 267 38049372056613970 rfl (by decide) (by unfold Allows; decide)
private theorem ustate165:Covers state16 1 3 50 25:=
  byIndex 14 ustate163 ustate164
private theorem ustate166:Covers state16 51 3 99 14:=
  checked 261 19013348917012392 rfl (by decide) (by unfold Allows; decide)
private theorem ustate167:Covers state16 51 15 99 25:=
  checked 283 65935666960279639 rfl (by decide) (by unfold Allows; decide)
private theorem ustate168:Covers state16 51 3 99 25:=
  byIndex 14 ustate166 ustate167
private theorem ustate169:Covers state16 1 3 99 25:=
  byTotal 50 ustate165 ustate168
private theorem lstate161:LowCovers state16 1 2 99 25:=
  checkedLow 5913766610868274 rfl (by unfold Allows; decide)

theorem state16_cert:Certified (prefixPlan 5 11 581 191036277120438975) ∧ LowCertified (prefixPlan 5 11 581 191036277120438975):=
  ⟨ustate169,lstate161⟩

set_option maxHeartbeats 16000000 in
private theorem short01:Part27.prefixBound 16 9 570 < Part27.mass:=
  projected_short 570 570 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short02:Part27.prefixBound 17 9 586 < Part27.mass:=
  projected_short 586 586 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short03:Part27.prefixBound 18 9 605 < Part27.mass:=
  projected_short 605 605 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short04:Part27.prefixBound 19 9 628 < Part27.mass:=
  projected_short 628 628 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short05:Part27.prefixBound 20 9 654 < Part27.mass:=
  projected_short 654 654 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short06:Part27.prefixBound 21 9 688 < Part27.mass:=
  projected_short 688 688 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short07:Part27.prefixBound 22 9 733 < Part27.mass:=
  projected_short 733 733 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short08:Part27.prefixBound 23 9 802 < Part27.mass:=
  projected_short 802 802 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short09:Part27.prefixBound 24 9 967 < Part27.mass:=
  projected_short 967 967 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short10:Part27.prefixBound 5 10 504 < Part27.mass:=
  short_rect (by decide) (by intros; omega)
set_option maxHeartbeats 16000000 in
private theorem short11:Part27.prefixBound 14 10 649 < Part27.mass:=
  projected_short 649 649 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short12:Part27.prefixBound 15 10 678 < Part27.mass:=
  projected_short 678 678 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short13:Part27.prefixBound 16 10 715 < Part27.mass:=
  projected_short 715 715 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short14:Part27.prefixBound 17 10 768 < Part27.mass:=
  projected_short 768 768 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short15:Part27.prefixBound 18 10 857 < Part27.mass:=
  projected_short 857 857 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short16:Part27.prefixBound 5 11 581 < Part27.mass:=
  short_rect (by decide) (by intros; omega)
set_option maxHeartbeats 16000000 in
theorem end19_10:Part27.prefixBound 19 10 1158 < Part27.mass:=
  projected_short 1158 1069 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
theorem end12_11:Part27.prefixBound 12 11 1069 < Part27.mass:=
  projected_short 1069 993 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
theorem end13_11:Part27.prefixBound 13 11 1069 < Part27.mass:=
  projected_short 1069 993 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
theorem end5_12:Part27.prefixBound 5 12 993 < Part27.mass:=
  by rw [Proof07.Prefix.prefix_eq]; decide +kernel
inductive PrefixCase:ℕ → ℕ → ℕ → ℕ → Prop where
  | row01:PrefixCase 16 9 570 99410039341354607
  | row02:PrefixCase 17 9 586 90002589845274025
  | row03:PrefixCase 18 9 605 80595138997642845
  | row04:PrefixCase 19 9 628 71187686634778471
  | row05:PrefixCase 20 9 654 61780232583645012
  | row06:PrefixCase 21 9 688 52372776661853289
  | row07:PrefixCase 22 9 733 42965318677660827
  | row08:PrefixCase 23 9 802 33557858429971865
  | row09:PrefixCase 24 9 967 24150395708337347
  | row10:PrefixCase 5 10 504 198598950577801238
  | row11:PrefixCase 14 10 649 68640215785413003
  | row12:PrefixCase 15 10 678 55947198070230282
  | row13:PrefixCase 16 10 715 43254179302802288
  | row14:PrefixCase 17 10 768 30561159338153004
  | row15:PrefixCase 18 10 857 17868138021953123
  | row16:PrefixCase 5 11 581 191036277120438975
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
theorem PrefixCase.small {b j n limit:ℕ} (h:PrefixCase b j n limit) :
    (prefixPlan b j n limit).«Z» < K1.p:=by
  cases h <;> decide

end
end Koala6979.Proof08
