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
    (h:0 < a ∧ p.v ≤ 71 ∧ 10 < e ∧ (e ≤ floor85 i ∨ e ≤ corner a i ∨
      allowance < (a+5*i)*(Part28.mass-(e-1)*Part28.supportSize) +
        p.v*(Part28.mass-14*Part28.supportSize)))
    (hf:Allows p a i n):Covers p a i b j:=
  tile e h (by rw [eq]; exact hf)

private theorem extraCheck {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:fee p (cap p b j) 286 = n)
    (h:300 ≤ a+5*i ∧ p.cut.b = 0 ∧ p.cut.j = 0 ∧ p.cut.t = 0)
    (hf:Allows p a i n):Covers p a i b j:=
  EscapeTile h (by rw [eq]; exact hf)

private theorem checkedLow {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:lowerFee b j = n) (hf:Allows p a i n):LowCovers p a i b j:=
  lowTile (by rw [eq]; exact hf)

def prefixPlan (b j n limit:ℕ):Plan:=
  let s:=Part27.rootBox b j n
  pref b j s.b s.j s.t limit



private theorem ufull1:Covers full 1 3 11 6:=
  checked 14 13667599915651723 rfl (by decide) (by unfold Allows; decide)
private theorem ufull2:Covers full 12 3 21 6:=
  checked 14 25881111469182632 rfl (by decide) (by unfold Allows; decide)
private theorem ufull3:Covers full 1 3 21 6:=
  byTotal 11 ufull1 ufull2
private theorem ufull4:Covers full 1 7 11 10:=
  checked 14 37001886769538945 rfl (by decide) (by unfold Allows; decide)
private theorem ufull5:Covers full 12 7 21 8:=
  checked 14 31354775149485250 rfl (by decide) (by unfold Allows; decide)
private theorem ufull6:Covers full 12 9 16 10:=
  checked 14 49107790780635512 rfl (by decide) (by unfold Allows; decide)
private theorem ufull7:Covers full 17 9 21 10:=
  checked 14 63847413645902640 rfl (by decide) (by unfold Allows; decide)
private theorem ufull8:Covers full 12 9 21 10:=
  byTotal 16 ufull6 ufull7
private theorem ufull9:Covers full 12 7 21 10:=
  byIndex 8 ufull5 ufull8
private theorem ufull10:Covers full 1 7 21 10:=
  byTotal 11 ufull4 ufull9
private theorem ufull11:Covers full 1 3 21 10:=
  byIndex 6 ufull3 ufull10
private theorem ufull12:Covers full 22 3 27 6:=
  checked 14 33209218401301178 rfl (by decide) (by unfold Allows; decide)
private theorem ufull13:Covers full 28 3 32 6:=
  checked 14 39315974178066632 rfl (by decide) (by unfold Allows; decide)
private theorem ufull14:Covers full 22 3 32 6:=
  byTotal 27 ufull12 ufull13
private theorem ufull15:Covers full 33 3 42 4:=
  checked 14 12611978970472690 rfl (by decide) (by unfold Allows; decide)
private theorem ufull16:Covers full 33 5 42 6:=
  checked 14 51529485731597541 rfl (by decide) (by unfold Allows; decide)
private theorem ufull17:Covers full 33 3 42 6:=
  byIndex 4 ufull15 ufull16
private theorem ufull18:Covers full 22 3 42 6:=
  byTotal 32 ufull14 ufull17
private theorem ufull19:Covers full 22 7 27 8:=
  checked 14 40273405192389512 rfl (by decide) (by unfold Allows; decide)
private theorem ufull20:Covers full 22 9 24 9:=
  checked 14 67762126788504152 rfl (by decide) (by unfold Allows; decide)
private theorem ufull21:Covers full 22 10 24 10:=
  checked 17 57114504358263720 rfl (by decide) (by unfold Allows; decide)
private theorem ufull22:Covers full 22 9 24 10:=
  byIndex 9 ufull20 ufull21
private theorem ufull23:Covers full 25 9 25 9:=
  checked 14 70509676784582923 rfl (by decide) (by unfold Allows; decide)
private theorem ufull24:Covers full 26 9 26 9:=
  checked 15 67152457882273220 rfl (by decide) (by unfold Allows; decide)
private theorem ufull25:Covers full 25 9 26 9:=
  byTotal 25 ufull23 ufull24
private theorem ufull26:Covers full 27 9 27 9:=
  checked 17 59718038896010365 rfl (by decide) (by unfold Allows; decide)
private theorem ufull27:Covers full 25 9 27 9:=
  byTotal 26 ufull25 ufull26
private theorem ufull28:Covers full 25 10 27 10:=
  checked 29 34495560458709812 rfl (by decide) (by unfold Allows; decide)
private theorem ufull29:Covers full 25 9 27 10:=
  byIndex 9 ufull27 ufull28
private theorem ufull30:Covers full 22 9 27 10:=
  byTotal 24 ufull22 ufull29
private theorem ufull31:Covers full 22 7 27 10:=
  byIndex 8 ufull19 ufull30
private theorem ufull32:Covers full 28 7 32 8:=
  checked 14 47705596894809730 rfl (by decide) (by unfold Allows; decide)
private theorem ufull33:Covers full 28 9 32 10:=
  checked 21 58834467969132973 rfl (by decide) (by unfold Allows; decide)
private theorem ufull34:Covers full 28 7 32 10:=
  byIndex 8 ufull32 ufull33
private theorem ufull35:Covers full 22 7 32 10:=
  byTotal 27 ufull31 ufull34
private theorem ufull36:Covers full 33 7 42 8:=
  checked 15 57355815274679320 rfl (by decide) (by unfold Allows; decide)
private theorem ufull37:Covers full 33 9 42 10:=
  checked 39 38424781291118620 rfl (by decide) (by unfold Allows; decide)
private theorem ufull38:Covers full 33 7 42 10:=
  byIndex 8 ufull36 ufull37
private theorem ufull39:Covers full 22 7 42 10:=
  byTotal 32 ufull35 ufull38
private theorem ufull40:Covers full 22 3 42 10:=
  byIndex 6 ufull18 ufull39
private theorem ufull41:Covers full 1 3 42 10:=
  byTotal 21 ufull11 ufull40
private theorem ufull42:Covers full 1 11 3 12:=
  empty_tile (by decide)
private theorem ufull43:Covers full 4 11 6 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem ufull44:Covers full 4 12 6 12:=
  checked 15 68684380300274720 rfl (by decide) (by unfold Allows; decide)
private theorem ufull45:Covers full 4 11 6 12:=
  byIndex 11 ufull43 ufull44
private theorem ufull46:Covers full 1 11 6 12:=
  byTotal 3 ufull42 ufull45
private theorem ufull47:Covers full 1 13 3 14:=
  empty_tile (by decide)
private theorem ufull48:Covers full 4 13 6 13:=
  checked 15 74291703014217500 rfl (by decide) (by unfold Allows; decide)
private theorem ufull49:Covers full 4 14 6 14:=
  checked 25 43581286760814698 rfl (by decide) (by unfold Allows; decide)
private theorem ufull50:Covers full 4 13 6 14:=
  byIndex 13 ufull48 ufull49
private theorem ufull51:Covers full 1 13 6 14:=
  byTotal 3 ufull47 ufull50
private theorem ufull52:Covers full 1 11 6 14:=
  byIndex 12 ufull46 ufull51
private theorem ufull53:Covers full 7 11 9 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem ufull54:Covers full 7 12 9 12:=
  checked 15 68684380300274720 rfl (by decide) (by unfold Allows; decide)
private theorem ufull55:Covers full 7 11 9 12:=
  byIndex 11 ufull53 ufull54
private theorem ufull56:Covers full 10 11 11 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem ufull57:Covers full 10 12 11 12:=
  checked 15 68684380300274720 rfl (by decide) (by unfold Allows; decide)
private theorem ufull58:Covers full 10 11 11 12:=
  byIndex 11 ufull56 ufull57
private theorem ufull59:Covers full 7 11 11 12:=
  byTotal 9 ufull55 ufull58
private theorem ufull60:Covers full 7 13 11 14:=
  checked 17 68484879195565954 rfl (by decide) (by unfold Allows; decide)
private theorem ufull61:Covers full 7 11 11 14:=
  byIndex 12 ufull59 ufull60
private theorem ufull62:Covers full 1 11 11 14:=
  byTotal 6 ufull52 ufull61
private theorem ufull63:Covers full 12 11 14 11:=
  checked 14 46137256441340880 rfl (by decide) (by unfold Allows; decide)
private theorem ufull64:Covers full 12 12 14 12:=
  checked 17 61431141354505440 rfl (by decide) (by unfold Allows; decide)
private theorem ufull65:Covers full 12 11 14 12:=
  byIndex 11 ufull63 ufull64
private theorem ufull66:Covers full 15 11 16 11:=
  checked 14 52433854741397040 rfl (by decide) (by unfold Allows; decide)
private theorem ufull67:Covers full 15 12 16 12:=
  checked 29 35412721165812036 rfl (by decide) (by unfold Allows; decide)
private theorem ufull68:Covers full 15 11 16 12:=
  byIndex 11 ufull66 ufull67
private theorem ufull69:Covers full 12 11 16 12:=
  byTotal 14 ufull65 ufull68
private theorem ufull70:Covers full 17 11 19 11:=
  checked 17 48619019579021005 rfl (by decide) (by unfold Allows; decide)
private theorem ufull71:Covers full 17 12 19 12:=
  checked 36 32785159524096538 rfl (by decide) (by unfold Allows; decide)
private theorem ufull72:Covers full 17 11 19 12:=
  byIndex 11 ufull70 ufull71
private theorem ufull73:Covers full 20 11 21 12:=
  checked 29 45744741292996190 rfl (by decide) (by unfold Allows; decide)
private theorem ufull74:Covers full 17 11 21 12:=
  byTotal 19 ufull72 ufull73
private theorem ufull75:Covers full 12 11 21 12:=
  byTotal 16 ufull69 ufull74
private theorem ufull76:Covers full 12 13 21 14:=
  checked 36 40052051540959432 rfl (by decide) (by unfold Allows; decide)
private theorem ufull77:Covers full 12 11 21 14:=
  byIndex 12 ufull75 ufull76
private theorem ufull78:Covers full 1 11 21 14:=
  byTotal 11 ufull62 ufull77
private theorem ufull79:Covers full 1 15 6 16:=
  checked 32 58059623845107815 rfl (by decide) (by unfold Allows; decide)
private theorem ufull80:Covers full 1 17 6 18:=
  checked 64 44187909824043123 rfl (by decide) (by unfold Allows; decide)
private theorem ufull81:Covers full 1 15 6 18:=
  byIndex 16 ufull79 ufull80
private theorem ufull82:Covers full 7 15 11 18:=
  checked 52 55009438760543480 rfl (by decide) (by unfold Allows; decide)
private theorem ufull83:Covers full 1 15 11 18:=
  byTotal 6 ufull81 ufull82
private theorem ufull84:Covers full 12 15 21 18:=
  checked 66 44703973852246331 rfl (by decide) (by unfold Allows; decide)
private theorem ufull85:Covers full 1 15 21 18:=
  byTotal 11 ufull83 ufull84
private theorem ufull86:Covers full 1 11 21 18:=
  byIndex 14 ufull78 ufull85
private theorem ufull87:Covers full 22 11 42 14:=
  checked 36 77996523275742472 rfl (by decide) (by unfold Allows; decide)
private theorem ufull88:Covers full 22 15 42 18:=
  checked 91 60561875274646434 rfl (by decide) (by unfold Allows; decide)
private theorem ufull89:Covers full 22 11 42 18:=
  byIndex 14 ufull87 ufull88
private theorem ufull90:Covers full 1 11 42 18:=
  byTotal 21 ufull86 ufull89
private theorem ufull91:Covers full 1 3 42 18:=
  byIndex 10 ufull41 ufull90
private theorem ufull92:Covers full 43 3 48 4:=
  checked 14 14424716666036181 rfl (by decide) (by unfold Allows; decide)
private theorem ufull93:Covers full 43 5 48 6:=
  checked 14 58857592663716087 rfl (by decide) (by unfold Allows; decide)
private theorem ufull94:Covers full 43 3 48 6:=
  byIndex 4 ufull92 ufull93
private theorem ufull95:Covers full 49 3 53 4:=
  checked 14 15935331412339090 rfl (by decide) (by unfold Allows; decide)
private theorem ufull96:Covers full 49 5 53 6:=
  checked 25 32482174220240770 rfl (by decide) (by unfold Allows; decide)
private theorem ufull97:Covers full 49 3 53 6:=
  byIndex 4 ufull95 ufull96
private theorem ufull98:Covers full 43 3 53 6:=
  byTotal 48 ufull94 ufull97
private theorem ufull99:Covers full 54 3 63 4:=
  checked 14 18956560904944909 rfl (by decide) (by unfold Allows; decide)
private theorem ufull100:Covers full 54 5 63 6:=
  checked 42 21768114357285563 rfl (by decide) (by unfold Allows; decide)
private theorem ufull101:Covers full 54 3 63 6:=
  byIndex 4 ufull99 ufull100
private theorem ufull102:Covers full 43 3 63 6:=
  byTotal 53 ufull98 ufull101
private theorem ufull103:Covers full 43 7 63 10:=
  checked 39 57340630634878100 rfl (by decide) (by unfold Allows; decide)
private theorem ufull104:Covers full 43 3 63 10:=
  byIndex 6 ufull102 ufull103
private theorem ufull105:Covers full 64 3 84 10:=
  checked 42 70390596903357766 rfl (by decide) (by unfold Allows; decide)
private theorem ufull106:Covers full 43 3 84 10:=
  byTotal 63 ufull104 ufull105
private theorem ufull107:Covers full 43 11 63 18:=
  checked 93 87421206326734080 rfl (by decide) (by unfold Allows; decide)
private theorem ufull108:Covers full 64 11 84 18:=
  checked 130 81939937910576757 rfl (by decide) (by unfold Allows; decide)
private theorem ufull109:Covers full 43 11 84 18:=
  byTotal 63 ufull107 ufull108
private theorem ufull110:Covers full 43 3 84 18:=
  byIndex 10 ufull106 ufull109
private theorem ufull111:Covers full 1 3 84 18:=
  byTotal 42 ufull91 ufull110
private theorem ufull112:Covers full 1 19 21 26:=
  checked 89 79153372458019607 rfl (by decide) (by unfold Allows; decide)
private theorem ufull113:Covers full 22 19 42 26:=
  checked 127 82505721151263673 rfl (by decide) (by unfold Allows; decide)
private theorem ufull114:Covers full 1 19 42 26:=
  byTotal 21 ufull112 ufull113
private theorem ufull115:Covers full 1 27 42 34:=
  checked 152 129384079019618991 rfl (by decide) (by unfold Allows; decide)
private theorem ufull116:Covers full 1 19 42 34:=
  byIndex 26 ufull114 ufull115
private theorem ufull117:Covers full 43 19 84 26:=
  checked 154 130826096673621428 rfl (by decide) (by unfold Allows; decide)
private theorem ufull118:Covers full 43 27 63 34:=
  checked 187 152074498175371308 rfl (by decide) (by unfold Allows; decide)
private theorem ufull119:Covers full 64 27 84 34:=
  checked 200 186219226165550313 rfl (by decide) (by unfold Allows; decide)
private theorem ufull120:Covers full 43 27 84 34:=
  byTotal 63 ufull118 ufull119
private theorem ufull121:Covers full 43 19 84 34:=
  byIndex 26 ufull117 ufull120
private theorem ufull122:Covers full 1 19 84 34:=
  byTotal 42 ufull116 ufull121
private theorem ufull123:Covers full 1 3 84 34:=
  byIndex 18 ufull111 ufull122
private theorem ufull124:Covers full 85 3 126 10:=
  checked 97 43693345021081228 rfl (by decide) (by unfold Allows; decide)
private theorem ufull125:Covers full 85 11 126 18:=
  checked 156 101198034020376536 rfl (by decide) (by unfold Allows; decide)
private theorem ufull126:Covers full 85 3 126 18:=
  byIndex 10 ufull124 ufull125
private theorem ufull127:Covers full 127 3 167 18:=
  checked 158 131866755349368427 rfl (by decide) (by unfold Allows; decide)
private theorem ufull128:Covers full 85 3 167 18:=
  byTotal 126 ufull126 ufull127
private theorem ufull129:Covers full 85 19 126 26:=
  checked 189 157412751466005246 rfl (by decide) (by unfold Allows; decide)
private theorem ufull130:Covers full 85 27 105 34:=
  checked 210 219268924854871994 rfl (by decide) (by unfold Allows; decide)
private theorem ufull131:Covers full 106 27 126 30:=
  checked 218 203014867420103703 rfl (by decide) (by unfold Allows; decide)
private theorem ufull132:Covers full 106 31 126 34:=
  checked 224 244760847671056985 rfl (by decide) (by unfold Allows; decide)
private theorem ufull133:Covers full 106 27 126 34:=
  byIndex 30 ufull131 ufull132
private theorem ufull134:Covers full 85 27 126 34:=
  byTotal 105 ufull130 ufull133
private theorem ufull135:Covers full 85 19 126 34:=
  byIndex 26 ufull129 ufull134
private theorem ufull136:Covers full 127 19 167 26:=
  checked 210 186357682611663070 rfl (by decide) (by unfold Allows; decide)
private theorem ufull137:Covers full 127 27 147 30:=
  checked 225 228375321325662149 rfl (by decide) (by unfold Allows; decide)
private theorem ufull138:Covers full 127 31 147 34:=
  checked 230 276632719055721078 rfl (by decide) (by unfold Allows; decide)
private theorem ufull139:Covers full 127 27 147 34:=
  byIndex 30 ufull137 ufull138
private theorem ufull140:Covers full 148 27 167 30:=
  checked 230 252928098342716794 rfl (by decide) (by unfold Allows; decide)
private theorem ufull141:Covers full 148 31 167 34:=
  extraCheck 251182528949272119 rfl (by decide) (by unfold Allows; decide)
private theorem ufull142:Covers full 148 27 167 34:=
  byIndex 30 ufull140 ufull141
private theorem ufull143:Covers full 127 27 167 34:=
  byTotal 147 ufull139 ufull142
private theorem ufull144:Covers full 127 19 167 34:=
  byIndex 26 ufull136 ufull143
private theorem ufull145:Covers full 85 19 167 34:=
  byTotal 126 ufull135 ufull144
private theorem ufull146:Covers full 85 3 167 34:=
  byIndex 18 ufull128 ufull145
private theorem ufull147:Covers full 1 3 167 34:=
  byTotal 84 ufull123 ufull146
private theorem ufull148:Covers full 1 35 42 42:=
  checked 186 180238040413251575 rfl (by decide) (by unfold Allows; decide)
private theorem ufull149:Covers full 1 43 21 46:=
  checked 208 201894356684573585 rfl (by decide) (by unfold Allows; decide)
private theorem ufull150:Covers full 1 47 21 50:=
  checked 216 239896255300423312 rfl (by decide) (by unfold Allows; decide)
private theorem ufull151:Covers full 1 43 21 50:=
  byIndex 46 ufull149 ufull150
private theorem ufull152:Covers full 22 43 42 50:=
  checked 216 239896255300423312 rfl (by decide) (by unfold Allows; decide)
private theorem ufull153:Covers full 1 43 42 50:=
  byTotal 21 ufull151 ufull152
private theorem ufull154:Covers full 1 35 42 50:=
  byIndex 42 ufull148 ufull153
private theorem ufull155:Covers full 43 35 63 42:=
  checked 209 220120012434699010 rfl (by decide) (by unfold Allows; decide)
private theorem ufull156:Covers full 64 35 84 38:=
  checked 217 208585200930891846 rfl (by decide) (by unfold Allows; decide)
private theorem ufull157:Covers full 64 39 84 42:=
  checked 224 267714201627362534 rfl (by decide) (by unfold Allows; decide)
private theorem ufull158:Covers full 64 35 84 42:=
  byIndex 38 ufull156 ufull157
private theorem ufull159:Covers full 43 35 84 42:=
  byTotal 63 ufull155 ufull158
private theorem ufull160:Covers full 43 43 63 46:=
  checked 223 241925721590870001 rfl (by decide) (by unfold Allows; decide)
private theorem ufull161:Covers full 43 47 63 50:=
  checked 229 273407178131015411 rfl (by decide) (by unfold Allows; decide)
private theorem ufull162:Covers full 43 43 63 50:=
  byIndex 46 ufull160 ufull161
private theorem ufull163:Covers full 64 43 74 46:=
  checked 229 272816762863323416 rfl (by decide) (by unfold Allows; decide)
private theorem ufull164:Covers full 75 43 84 46:=
  checked 232 302720035351099217 rfl (by decide) (by unfold Allows; decide)
private theorem ufull165:Covers full 64 43 84 46:=
  byTotal 74 ufull163 ufull164
private theorem ufull166:Covers full 64 47 74 50:=
  checked 234 309554355983293500 rfl (by decide) (by unfold Allows; decide)
private theorem ufull167:Covers full 75 47 84 50:=
  extraCheck 283889482267543186 rfl (by decide) (by unfold Allows; decide)
private theorem ufull168:Covers full 64 47 84 50:=
  byTotal 74 ufull166 ufull167
private theorem ufull169:Covers full 64 43 84 50:=
  byIndex 46 ufull165 ufull168
private theorem ufull170:Covers full 43 43 84 50:=
  byTotal 63 ufull162 ufull169
private theorem ufull171:Covers full 43 35 84 50:=
  byIndex 42 ufull159 ufull170
private theorem ufull172:Covers full 1 35 84 50:=
  byTotal 42 ufull154 ufull171
private theorem ufull173:Covers full 1 51 11 54:=
  empty_tile (by decide)
private theorem ufull174:Covers full 12 51 21 52:=
  checked 226 268636975845457606 rfl (by decide) (by unfold Allows; decide)
private theorem ufull175:Covers full 12 53 16 54:=
  empty_tile (by decide)
private theorem ufull176:Covers full 17 53 19 53:=
  checked 230 268968460426548188 rfl (by decide) (by unfold Allows; decide)
private theorem ufull177:Covers full 17 54 19 54:=
  checked 231 305503312336857833 rfl (by decide) (by unfold Allows; decide)
private theorem ufull178:Covers full 17 53 19 54:=
  byIndex 53 ufull176 ufull177
private theorem ufull179:Covers full 20 53 21 54:=
  checked 231 305503312336857833 rfl (by decide) (by unfold Allows; decide)
private theorem ufull180:Covers full 17 53 21 54:=
  byTotal 19 ufull178 ufull179
private theorem ufull181:Covers full 12 53 21 54:=
  byTotal 16 ufull175 ufull180
private theorem ufull182:Covers full 12 51 21 54:=
  byIndex 52 ufull174 ufull181
private theorem ufull183:Covers full 1 51 21 54:=
  byTotal 11 ufull173 ufull182
private theorem ufull184:Covers full 1 55 11 58:=
  empty_tile (by decide)
private theorem ufull185:Covers full 12 55 16 56:=
  empty_tile (by decide)
private theorem ufull186:Covers full 17 55 21 56:=
  checked 233 314042812402285258 rfl (by decide) (by unfold Allows; decide)
private theorem ufull187:Covers full 12 55 21 56:=
  byTotal 16 ufull185 ufull186
private theorem ufull188:Covers full 12 57 16 58:=
  empty_tile (by decide)
private theorem ufull189:Covers full 17 57 21 58:=
  extraCheck 294193953411108648 rfl (by decide) (by unfold Allows; decide)
private theorem ufull190:Covers full 12 57 21 58:=
  byTotal 16 ufull188 ufull189
private theorem ufull191:Covers full 12 55 21 58:=
  byIndex 56 ufull187 ufull190
private theorem ufull192:Covers full 1 55 21 58:=
  byTotal 11 ufull184 ufull191
private theorem ufull193:Covers full 1 51 21 58:=
  byIndex 54 ufull183 ufull192
private theorem ufull194:Covers full 22 51 27 52:=
  checked 229 265070998289986930 rfl (by decide) (by unfold Allows; decide)
private theorem ufull195:Covers full 22 53 27 54:=
  checked 231 305503312336857833 rfl (by decide) (by unfold Allows; decide)
private theorem ufull196:Covers full 22 51 27 54:=
  byIndex 52 ufull194 ufull195
private theorem ufull197:Covers full 28 51 32 52:=
  checked 230 263903284641132362 rfl (by decide) (by unfold Allows; decide)
private theorem ufull198:Covers full 28 53 32 54:=
  checked 233 302846761794798200 rfl (by decide) (by unfold Allows; decide)
private theorem ufull199:Covers full 28 51 32 54:=
  byIndex 52 ufull197 ufull198
private theorem ufull200:Covers full 22 51 32 54:=
  byTotal 27 ufull196 ufull199
private theorem ufull201:Covers full 33 51 42 54:=
  checked 232 304169236737133563 rfl (by decide) (by unfold Allows; decide)
private theorem ufull202:Covers full 22 51 42 54:=
  byTotal 32 ufull200 ufull201
private theorem ufull203:Covers full 22 55 27 56:=
  checked 234 312683319707903071 rfl (by decide) (by unfold Allows; decide)
private theorem ufull204:Covers full 22 57 27 58:=
  extraCheck 294193953411108648 rfl (by decide) (by unfold Allows; decide)
private theorem ufull205:Covers full 22 55 27 58:=
  byIndex 56 ufull203 ufull204
private theorem ufull206:Covers full 28 55 32 58:=
  extraCheck 294193953411108648 rfl (by decide) (by unfold Allows; decide)
private theorem ufull207:Covers full 22 55 32 58:=
  byTotal 27 ufull205 ufull206
private theorem ufull208:Covers full 33 55 42 58:=
  extraCheck 294193953411108648 rfl (by decide) (by unfold Allows; decide)
private theorem ufull209:Covers full 22 55 42 58:=
  byTotal 32 ufull207 ufull208
private theorem ufull210:Covers full 22 51 42 58:=
  byIndex 54 ufull202 ufull209
private theorem ufull211:Covers full 1 51 42 58:=
  byTotal 21 ufull193 ufull210
private theorem ufull212:Covers full 1 59 11 62:=
  empty_tile (by decide)
private theorem ufull213:Covers full 12 59 16 60:=
  empty_tile (by decide)
private theorem ufull214:Covers full 17 59 21 60:=
  extraCheck 336867347819211205 rfl (by decide) (by unfold Allows; decide)
private theorem ufull215:Covers full 12 59 21 60:=
  byTotal 16 ufull213 ufull214
private theorem ufull216:Covers full 12 61 16 62:=
  empty_tile (by decide)
private theorem ufull217:Covers full 17 61 21 62:=
  extraCheck 348078632025130025 rfl (by decide) (by unfold Allows; decide)
private theorem ufull218:Covers full 12 61 21 62:=
  byTotal 16 ufull216 ufull217
private theorem ufull219:Covers full 12 59 21 62:=
  byIndex 60 ufull215 ufull218
private theorem ufull220:Covers full 1 59 21 62:=
  byTotal 11 ufull212 ufull219
private theorem ufull221:Covers full 1 63 11 66:=
  empty_tile (by decide)
private theorem ufull222:Covers full 12 63 16 64:=
  empty_tile (by decide)
private theorem ufull223:Covers full 17 63 19 64:=
  empty_tile (by decide)
private theorem ufull224:Covers full 20 63 21 64:=
  empty_tile (by decide)
private theorem ufull225:Covers full 17 63 21 64:=
  byTotal 19 ufull223 ufull224
private theorem ufull226:Covers full 12 63 21 64:=
  byTotal 16 ufull222 ufull225
private theorem ufull227:Covers full 12 65 21 66:=
  empty_tile (by decide)
private theorem ufull228:Covers full 12 63 21 66:=
  byIndex 64 ufull226 ufull227
private theorem ufull229:Covers full 1 63 21 66:=
  byTotal 11 ufull221 ufull228
private theorem ufull230:Covers full 1 59 21 66:=
  byIndex 62 ufull220 ufull229
private theorem ufull231:Covers full 22 59 27 60:=
  extraCheck 336867347819211205 rfl (by decide) (by unfold Allows; decide)
private theorem ufull232:Covers full 22 61 27 62:=
  extraCheck 348078632025130025 rfl (by decide) (by unfold Allows; decide)
private theorem ufull233:Covers full 22 59 27 62:=
  byIndex 60 ufull231 ufull232
private theorem ufull234:Covers full 28 59 32 62:=
  extraCheck 348078632025130025 rfl (by decide) (by unfold Allows; decide)
private theorem ufull235:Covers full 22 59 32 62:=
  byTotal 27 ufull233 ufull234
private theorem ufull236:Covers full 33 59 42 62:=
  extraCheck 348078632025130025 rfl (by decide) (by unfold Allows; decide)
private theorem ufull237:Covers full 22 59 42 62:=
  byTotal 32 ufull235 ufull236
private theorem ufull238:Covers full 22 63 42 66:=
  empty_tile (by decide)
private theorem ufull239:Covers full 22 59 42 66:=
  byIndex 62 ufull237 ufull238
private theorem ufull240:Covers full 1 59 42 66:=
  byTotal 21 ufull230 ufull239
private theorem ufull241:Covers full 1 51 42 66:=
  byIndex 58 ufull211 ufull240
private theorem ufull242:Covers full 43 51 53 54:=
  checked 234 301535736851963576 rfl (by decide) (by unfold Allows; decide)
private theorem ufull243:Covers full 54 51 63 54:=
  extraCheck 272200127892201260 rfl (by decide) (by unfold Allows; decide)
private theorem ufull244:Covers full 43 51 63 54:=
  byTotal 53 ufull242 ufull243
private theorem ufull245:Covers full 43 55 63 58:=
  extraCheck 309097043834778344 rfl (by decide) (by unfold Allows; decide)
private theorem ufull246:Covers full 43 51 63 58:=
  byIndex 54 ufull244 ufull245
private theorem ufull247:Covers full 64 51 74 54:=
  extraCheck 314485136683840996 rfl (by decide) (by unfold Allows; decide)
private theorem ufull248:Covers full 75 51 84 52:=
  extraCheck 317412519564395912 rfl (by decide) (by unfold Allows; decide)
private theorem ufull249:Covers full 75 53 84 54:=
  empty_tile (by decide)
private theorem ufull250:Covers full 75 51 84 54:=
  byIndex 52 ufull248 ufull249
private theorem ufull251:Covers full 64 51 84 54:=
  byTotal 74 ufull247 ufull250
private theorem ufull252:Covers full 64 55 84 58:=
  empty_tile (by decide)
private theorem ufull253:Covers full 64 51 84 58:=
  byIndex 54 ufull251 ufull252
private theorem ufull254:Covers full 43 51 84 58:=
  byTotal 63 ufull246 ufull253
private theorem ufull255:Covers full 43 59 84 66:=
  empty_tile (by decide)
private theorem ufull256:Covers full 43 51 84 66:=
  byIndex 58 ufull254 ufull255
private theorem ufull257:Covers full 1 51 84 66:=
  byTotal 42 ufull241 ufull256
private theorem ufull258:Covers full 1 35 84 66:=
  byIndex 50 ufull172 ufull257
private theorem ufull259:Covers full 85 35 105 38:=
  checked 224 249617314354344154 rfl (by decide) (by unfold Allows; decide)
private theorem ufull260:Covers full 85 39 95 42:=
  checked 230 292528400614994731 rfl (by decide) (by unfold Allows; decide)
private theorem ufull261:Covers full 96 39 105 40:=
  checked 232 278400185141975611 rfl (by decide) (by unfold Allows; decide)
private theorem ufull262:Covers full 96 41 105 42:=
  extraCheck 257897365928431958 rfl (by decide) (by unfold Allows; decide)
private theorem ufull263:Covers full 96 39 105 42:=
  byIndex 40 ufull261 ufull262
private theorem ufull264:Covers full 85 39 105 42:=
  byTotal 95 ufull260 ufull263
private theorem ufull265:Covers full 85 35 105 42:=
  byIndex 38 ufull259 ufull264
private theorem ufull266:Covers full 106 35 126 38:=
  checked 230 289399206807970312 rfl (by decide) (by unfold Allows; decide)
private theorem ufull267:Covers full 106 39 126 42:=
  extraCheck 306731698077192113 rfl (by decide) (by unfold Allows; decide)
private theorem ufull268:Covers full 106 35 126 42:=
  byIndex 38 ufull266 ufull267
private theorem ufull269:Covers full 85 35 126 42:=
  byTotal 105 ufull265 ufull268
private theorem ufull270:Covers full 85 43 105 46:=
  extraCheck 301844937953399439 rfl (by decide) (by unfold Allows; decide)
private theorem ufull271:Covers full 85 47 95 50:=
  extraCheck 318225291364826986 rfl (by decide) (by unfold Allows; decide)
private theorem ufull272:Covers full 96 47 105 48:=
  extraCheck 339741905242470273 rfl (by decide) (by unfold Allows; decide)
private theorem ufull273:Covers full 96 49 105 50:=
  empty_tile (by decide)
private theorem ufull274:Covers full 96 47 105 50:=
  byIndex 48 ufull272 ufull273
private theorem ufull275:Covers full 85 47 105 50:=
  byTotal 95 ufull271 ufull274
private theorem ufull276:Covers full 85 43 105 50:=
  byIndex 46 ufull270 ufull275
private theorem ufull277:Covers full 106 43 116 46:=
  extraCheck 331643275964423084 rfl (by decide) (by unfold Allows; decide)
private theorem ufull278:Covers full 117 43 126 44:=
  extraCheck 316652744148513890 rfl (by decide) (by unfold Allows; decide)
private theorem ufull279:Covers full 117 45 126 46:=
  empty_tile (by decide)
private theorem ufull280:Covers full 117 43 126 46:=
  byIndex 44 ufull278 ufull279
private theorem ufull281:Covers full 106 43 126 46:=
  byTotal 116 ufull277 ufull280
private theorem ufull282:Covers full 106 47 126 50:=
  empty_tile (by decide)
private theorem ufull283:Covers full 106 43 126 50:=
  byIndex 46 ufull281 ufull282
private theorem ufull284:Covers full 85 43 126 50:=
  byTotal 105 ufull276 ufull283
private theorem ufull285:Covers full 85 35 126 50:=
  byIndex 42 ufull269 ufull284
private theorem ufull286:Covers full 127 35 147 38:=
  extraCheck 269335029747379730 rfl (by decide) (by unfold Allows; decide)
private theorem ufull287:Covers full 127 39 137 42:=
  extraCheck 332311586345590290 rfl (by decide) (by unfold Allows; decide)
private theorem ufull288:Covers full 138 39 147 40:=
  extraCheck 310926746172866080 rfl (by decide) (by unfold Allows; decide)
private theorem ufull289:Covers full 138 41 147 42:=
  empty_tile (by decide)
private theorem ufull290:Covers full 138 39 147 42:=
  byIndex 40 ufull288 ufull289
private theorem ufull291:Covers full 127 39 147 42:=
  byTotal 137 ufull287 ufull290
private theorem ufull292:Covers full 127 35 147 42:=
  byIndex 38 ufull286 ufull291
private theorem ufull293:Covers full 148 35 167 38:=
  extraCheck 304765598393178831 rfl (by decide) (by unfold Allows; decide)
private theorem ufull294:Covers full 148 39 167 42:=
  empty_tile (by decide)
private theorem ufull295:Covers full 148 35 167 42:=
  byIndex 38 ufull293 ufull294
private theorem ufull296:Covers full 127 35 167 42:=
  byTotal 147 ufull292 ufull295
private theorem ufull297:Covers full 127 43 167 50:=
  empty_tile (by decide)
private theorem ufull298:Covers full 127 35 167 50:=
  byIndex 42 ufull296 ufull297
private theorem ufull299:Covers full 85 35 167 50:=
  byTotal 126 ufull285 ufull298
private theorem ufull300:Covers full 85 51 167 66:=
  empty_tile (by decide)
private theorem ufull301:Covers full 85 35 167 66:=
  byIndex 50 ufull299 ufull300
private theorem ufull302:Covers full 1 35 167 66:=
  byTotal 84 ufull258 ufull301
private theorem ufull303:Covers full 1 3 167 66:=
  byIndex 34 ufull147 ufull302
private theorem ufull304:Covers full 168 3 251 18:=
  checked 191 162729793936706542 rfl (by decide) (by unfold Allows; decide)
private theorem ufull305:Covers full 168 19 209 26:=
  checked 225 216666988628713494 rfl (by decide) (by unfold Allows; decide)
private theorem ufull306:Covers full 168 27 188 34:=
  extraCheck 281936874851551592 rfl (by decide) (by unfold Allows; decide)
private theorem ufull307:Covers full 189 27 209 34:=
  extraCheck 312691220753831066 rfl (by decide) (by unfold Allows; decide)
private theorem ufull308:Covers full 168 27 209 34:=
  byTotal 188 ufull306 ufull307
private theorem ufull309:Covers full 168 19 209 34:=
  byIndex 26 ufull305 ufull308
private theorem ufull310:Covers full 210 19 251 26:=
  extraCheck 203618737281040762 rfl (by decide) (by unfold Allows; decide)
private theorem ufull311:Covers full 210 27 251 34:=
  empty_tile (by decide)
private theorem ufull312:Covers full 210 19 251 34:=
  byIndex 26 ufull310 ufull311
private theorem ufull313:Covers full 168 19 251 34:=
  byTotal 209 ufull309 ufull312
private theorem ufull314:Covers full 168 3 251 34:=
  byIndex 18 ufull304 ufull313
private theorem ufull315:Covers full 252 3 334 18:=
  checked 226 182180162442195911 rfl (by decide) (by unfold Allows; decide)
private theorem ufull316:Covers full 252 19 334 34:=
  empty_tile (by decide)
private theorem ufull317:Covers full 252 3 334 34:=
  byIndex 18 ufull315 ufull316
private theorem ufull318:Covers full 168 3 334 34:=
  byTotal 251 ufull314 ufull317
private theorem ufull319:Covers full 168 35 334 66:=
  empty_tile (by decide)
private theorem ufull320:Covers full 168 3 334 66:=
  byIndex 34 ufull318 ufull319
private theorem ufull321:Covers full 1 3 334 66:=
  byTotal 167 ufull303 ufull320
private theorem lfull1:LowCovers full 1 2 84 34:=
  checkedLow 8729852964570625 rfl (by unfold Allows; decide)
private theorem lfull2:LowCovers full 85 2 167 34:=
  checkedLow 19457149217967390 rfl (by unfold Allows; decide)
private theorem lfull3:LowCovers full 1 2 167 34:=
  lowTotal 84 lfull1 lfull2
private theorem lfull4:LowCovers full 1 35 167 66:=
  checkedLow 68005555361947038 rfl (by unfold Allows; decide)
private theorem lfull5:LowCovers full 1 2 167 66:=
  lowIndex 34 lfull3 lfull4
private theorem lfull6:LowCovers full 168 2 334 66:=
  checkedLow 152417785275975879 rfl (by unfold Allows; decide)
private theorem lfull7:LowCovers full 1 2 334 66:=
  lowTotal 167 lfull5 lfull6

theorem full_cert:Certified full ∧ LowCertified full:=
  ⟨ufull321,lfull7⟩

private theorem udivided1:Covers divided 1 3 11 6:=
  checked 14 13667599915651723 rfl (by decide) (by unfold Allows; decide)
private theorem udivided2:Covers divided 12 3 21 4:=
  checked 14 6267397036000472 rfl (by decide) (by unfold Allows; decide)
private theorem udivided3:Covers divided 12 5 21 6:=
  checked 14 25881111469182632 rfl (by decide) (by unfold Allows; decide)
private theorem udivided4:Covers divided 12 3 21 6:=
  byIndex 4 udivided2 udivided3
private theorem udivided5:Covers divided 1 3 21 6:=
  byTotal 11 udivided1 udivided4
private theorem udivided6:Covers divided 1 7 11 10:=
  checked 14 37001886769538945 rfl (by decide) (by unfold Allows; decide)
private theorem udivided7:Covers divided 12 7 21 8:=
  checked 14 31354775149485250 rfl (by decide) (by unfold Allows; decide)
private theorem udivided8:Covers divided 12 9 21 10:=
  checked 14 63847413645902640 rfl (by decide) (by unfold Allows; decide)
private theorem udivided9:Covers divided 12 7 21 10:=
  byIndex 8 udivided7 udivided8
private theorem udivided10:Covers divided 1 7 21 10:=
  byTotal 11 udivided6 udivided9
private theorem udivided11:Covers divided 1 3 21 10:=
  byIndex 6 udivided5 udivided10
private theorem udivided12:Covers divided 22 3 27 4:=
  checked 14 8080134731563963 rfl (by decide) (by unfold Allows; decide)
private theorem udivided13:Covers divided 22 5 27 6:=
  checked 14 33209218401301178 rfl (by decide) (by unfold Allows; decide)
private theorem udivided14:Covers divided 22 3 27 6:=
  byIndex 4 udivided12 udivided13
private theorem udivided15:Covers divided 28 3 32 4:=
  checked 14 9590749477866872 rfl (by decide) (by unfold Allows; decide)
private theorem udivided16:Covers divided 28 5 30 6:=
  checked 14 36873271867360450 rfl (by decide) (by unfold Allows; decide)
private theorem udivided17:Covers divided 31 5 32 5:=
  checked 14 11178257957290429 rfl (by decide) (by unfold Allows; decide)
private theorem udivided18:Covers divided 31 6 32 6:=
  checked 14 39315974178066632 rfl (by decide) (by unfold Allows; decide)
private theorem udivided19:Covers divided 31 5 32 6:=
  byIndex 5 udivided17 udivided18
private theorem udivided20:Covers divided 28 5 32 6:=
  byTotal 30 udivided16 udivided19
private theorem udivided21:Covers divided 28 3 32 6:=
  byIndex 4 udivided15 udivided20
private theorem udivided22:Covers divided 22 3 32 6:=
  byTotal 27 udivided14 udivided21
private theorem udivided23:Covers divided 33 3 42 4:=
  checked 14 12611978970472690 rfl (by decide) (by unfold Allows; decide)
private theorem udivided24:Covers divided 33 5 35 5:=
  checked 14 12237832146241069 rfl (by decide) (by unfold Allows; decide)
private theorem udivided25:Covers divided 33 6 35 6:=
  checked 14 42980027644125905 rfl (by decide) (by unfold Allows; decide)
private theorem udivided26:Covers divided 33 5 35 6:=
  byIndex 5 udivided24 udivided25
private theorem udivided27:Covers divided 36 5 37 5:=
  checked 14 12944214938874829 rfl (by decide) (by unfold Allows; decide)
private theorem udivided28:Covers divided 36 6 37 6:=
  checked 15 41637502458596080 rfl (by decide) (by unfold Allows; decide)
private theorem udivided29:Covers divided 36 5 37 6:=
  byIndex 5 udivided27 udivided28
private theorem udivided30:Covers divided 33 5 37 6:=
  byTotal 35 udivided26 udivided29
private theorem udivided31:Covers divided 38 5 40 5:=
  checked 14 14003789127825469 rfl (by decide) (by unfold Allows; decide)
private theorem udivided32:Covers divided 38 6 40 6:=
  checked 15 44996218135817080 rfl (by decide) (by unfold Allows; decide)
private theorem udivided33:Covers divided 38 5 40 6:=
  byIndex 5 udivided31 udivided32
private theorem udivided34:Covers divided 41 5 42 5:=
  checked 14 14710171920459229 rfl (by decide) (by unfold Allows; decide)
private theorem udivided35:Covers divided 41 6 41 6:=
  checked 15 46115790028224080 rfl (by decide) (by unfold Allows; decide)
private theorem udivided36:Covers divided 42 6 42 6:=
  checked 17 40487453074826640 rfl (by decide) (by unfold Allows; decide)
private theorem udivided37:Covers divided 41 6 42 6:=
  byTotal 41 udivided35 udivided36
private theorem udivided38:Covers divided 41 5 42 6:=
  byIndex 5 udivided34 udivided37
private theorem udivided39:Covers divided 38 5 42 6:=
  byTotal 40 udivided33 udivided38
private theorem udivided40:Covers divided 33 5 42 6:=
  byTotal 37 udivided30 udivided39
private theorem udivided41:Covers divided 33 3 42 6:=
  byIndex 4 udivided23 udivided40
private theorem udivided42:Covers divided 22 3 42 6:=
  byTotal 32 udivided22 udivided41
private theorem udivided43:Covers divided 22 7 27 8:=
  checked 14 40273405192389512 rfl (by decide) (by unfold Allows; decide)
private theorem udivided44:Covers divided 22 9 24 9:=
  checked 14 67762126788504152 rfl (by decide) (by unfold Allows; decide)
private theorem udivided45:Covers divided 22 10 24 10:=
  checked 17 57114504358263720 rfl (by decide) (by unfold Allows; decide)
private theorem udivided46:Covers divided 22 9 24 10:=
  byIndex 9 udivided44 udivided45
private theorem udivided47:Covers divided 25 9 25 9:=
  checked 14 70509676784582923 rfl (by decide) (by unfold Allows; decide)
private theorem udivided48:Covers divided 26 9 26 9:=
  checked 15 67152457882273220 rfl (by decide) (by unfold Allows; decide)
private theorem udivided49:Covers divided 25 9 26 9:=
  byTotal 25 udivided47 udivided48
private theorem udivided50:Covers divided 27 9 27 9:=
  checked 17 59718038896010365 rfl (by decide) (by unfold Allows; decide)
private theorem udivided51:Covers divided 25 9 27 9:=
  byTotal 26 udivided49 udivided50
private theorem udivided52:Covers divided 25 10 27 10:=
  checked 29 34495560458709812 rfl (by decide) (by unfold Allows; decide)
private theorem udivided53:Covers divided 25 9 27 10:=
  byIndex 9 udivided51 udivided52
private theorem udivided54:Covers divided 22 9 27 10:=
  byTotal 24 udivided46 udivided53
private theorem udivided55:Covers divided 22 7 27 10:=
  byIndex 8 udivided43 udivided54
private theorem udivided56:Covers divided 28 7 32 8:=
  checked 14 47705596894809730 rfl (by decide) (by unfold Allows; decide)
private theorem udivided57:Covers divided 28 9 32 10:=
  checked 21 58834467969132973 rfl (by decide) (by unfold Allows; decide)
private theorem udivided58:Covers divided 28 7 32 10:=
  byIndex 8 udivided56 udivided57
private theorem udivided59:Covers divided 22 7 32 10:=
  byTotal 27 udivided55 udivided58
private theorem udivided60:Covers divided 33 7 37 8:=
  checked 15 50542972880794120 rfl (by decide) (by unfold Allows; decide)
private theorem udivided61:Covers divided 38 7 42 8:=
  checked 21 38237210183119546 rfl (by decide) (by unfold Allows; decide)
private theorem udivided62:Covers divided 33 7 42 8:=
  byTotal 37 udivided60 udivided61
private theorem udivided63:Covers divided 33 9 42 10:=
  checked 39 38424781291118620 rfl (by decide) (by unfold Allows; decide)
private theorem udivided64:Covers divided 33 7 42 10:=
  byIndex 8 udivided62 udivided63
private theorem udivided65:Covers divided 22 7 42 10:=
  byTotal 32 udivided59 udivided64
private theorem udivided66:Covers divided 22 3 42 10:=
  byIndex 6 udivided42 udivided65
private theorem udivided67:Covers divided 1 3 42 10:=
  byTotal 21 udivided11 udivided66
private theorem udivided68:Covers divided 1 11 6 12:=
  checked 14 74928414873026967 rfl (by decide) (by unfold Allows; decide)
private theorem udivided69:Covers divided 1 13 6 14:=
  checked 15 79899025728160280 rfl (by decide) (by unfold Allows; decide)
private theorem udivided70:Covers divided 1 11 6 14:=
  byIndex 12 udivided68 udivided69
private theorem udivided71:Covers divided 7 11 11 12:=
  checked 14 74928414873026967 rfl (by decide) (by unfold Allows; decide)
private theorem udivided72:Covers divided 7 13 11 14:=
  checked 17 68484879195565954 rfl (by decide) (by unfold Allows; decide)
private theorem udivided73:Covers divided 7 11 11 14:=
  byIndex 12 udivided71 udivided72
private theorem udivided74:Covers divided 1 11 11 14:=
  byTotal 6 udivided70 udivided73
private theorem udivided75:Covers divided 12 11 16 12:=
  checked 14 83702795482828450 rfl (by decide) (by unfold Allows; decide)
private theorem udivided76:Covers divided 17 11 21 12:=
  checked 17 84954519544135782 rfl (by decide) (by unfold Allows; decide)
private theorem udivided77:Covers divided 12 11 21 12:=
  byTotal 16 udivided75 udivided76
private theorem udivided78:Covers divided 12 13 21 14:=
  checked 36 40052051540959432 rfl (by decide) (by unfold Allows; decide)
private theorem udivided79:Covers divided 12 11 21 14:=
  byIndex 12 udivided77 udivided78
private theorem udivided80:Covers divided 1 11 21 14:=
  byTotal 11 udivided74 udivided79
private theorem udivided81:Covers divided 1 15 21 18:=
  checked 32 97115529403155823 rfl (by decide) (by unfold Allows; decide)
private theorem udivided82:Covers divided 1 11 21 18:=
  byIndex 14 udivided80 udivided81
private theorem udivided83:Covers divided 22 11 42 14:=
  checked 36 77996523275742472 rfl (by decide) (by unfold Allows; decide)
private theorem udivided84:Covers divided 22 15 42 18:=
  checked 91 60561875274646434 rfl (by decide) (by unfold Allows; decide)
private theorem udivided85:Covers divided 22 11 42 18:=
  byIndex 14 udivided83 udivided84
private theorem udivided86:Covers divided 1 11 42 18:=
  byTotal 21 udivided82 udivided85
private theorem udivided87:Covers divided 1 3 42 18:=
  byIndex 10 udivided67 udivided86
private theorem udivided88:Covers divided 43 3 48 4:=
  checked 14 14424716666036181 rfl (by decide) (by unfold Allows; decide)
private theorem udivided89:Covers divided 43 5 45 5:=
  checked 14 15769746109409869 rfl (by decide) (by unfold Allows; decide)
private theorem udivided90:Covers divided 43 6 45 6:=
  checked 21 33729385065234720 rfl (by decide) (by unfold Allows; decide)
private theorem udivided91:Covers divided 43 5 45 6:=
  byIndex 5 udivided89 udivided90
private theorem udivided92:Covers divided 46 5 48 5:=
  checked 14 16829320298360509 rfl (by decide) (by unfold Allows; decide)
private theorem udivided93:Covers divided 46 6 48 6:=
  checked 32 22325293768995757 rfl (by decide) (by unfold Allows; decide)
private theorem udivided94:Covers divided 46 5 48 6:=
  byIndex 5 udivided92 udivided93
private theorem udivided95:Covers divided 43 5 48 6:=
  byTotal 45 udivided91 udivided94
private theorem udivided96:Covers divided 43 3 48 6:=
  byIndex 4 udivided88 udivided95
private theorem udivided97:Covers divided 49 3 53 4:=
  checked 14 15935331412339090 rfl (by decide) (by unfold Allows; decide)
private theorem udivided98:Covers divided 49 5 53 6:=
  checked 25 32482174220240770 rfl (by decide) (by unfold Allows; decide)
private theorem udivided99:Covers divided 49 3 53 6:=
  byIndex 4 udivided97 udivided98
private theorem udivided100:Covers divided 43 3 53 6:=
  byTotal 48 udivided96 udivided99
private theorem udivided101:Covers divided 54 3 63 4:=
  checked 14 18956560904944909 rfl (by decide) (by unfold Allows; decide)
private theorem udivided102:Covers divided 54 5 63 6:=
  checked 42 21768114357285563 rfl (by decide) (by unfold Allows; decide)
private theorem udivided103:Covers divided 54 3 63 6:=
  byIndex 4 udivided101 udivided102
private theorem udivided104:Covers divided 43 3 63 6:=
  byTotal 53 udivided100 udivided103
private theorem udivided105:Covers divided 43 7 53 10:=
  checked 39 48333083328325966 rfl (by decide) (by unfold Allows; decide)
private theorem udivided106:Covers divided 54 7 63 10:=
  checked 72 29916850766023356 rfl (by decide) (by unfold Allows; decide)
private theorem udivided107:Covers divided 43 7 63 10:=
  byTotal 53 udivided105 udivided106
private theorem udivided108:Covers divided 43 3 63 10:=
  byIndex 6 udivided104 udivided107
private theorem udivided109:Covers divided 64 3 69 4:=
  checked 42 5858007297579292 rfl (by decide) (by unfold Allows; decide)
private theorem udivided110:Covers divided 64 5 69 6:=
  checked 72 13471965741846970 rfl (by decide) (by unfold Allows; decide)
private theorem udivided111:Covers divided 64 3 69 6:=
  byIndex 4 udivided109 udivided110
private theorem udivided112:Covers divided 70 3 74 6:=
  checked 61 17185171547101051 rfl (by decide) (by unfold Allows; decide)
private theorem udivided113:Covers divided 64 3 74 6:=
  byTotal 69 udivided111 udivided112
private theorem udivided114:Covers divided 75 3 84 6:=
  checked 74 15930825025643675 rfl (by decide) (by unfold Allows; decide)
private theorem udivided115:Covers divided 64 3 84 6:=
  byTotal 74 udivided113 udivided114
private theorem udivided116:Covers divided 64 7 84 10:=
  checked 95 29839492165553835 rfl (by decide) (by unfold Allows; decide)
private theorem udivided117:Covers divided 64 3 84 10:=
  byIndex 6 udivided115 udivided116
private theorem udivided118:Covers divided 43 3 84 10:=
  byTotal 63 udivided108 udivided117
private theorem udivided119:Covers divided 43 11 63 14:=
  checked 93 42511698170526021 rfl (by decide) (by unfold Allows; decide)
private theorem udivided120:Covers divided 43 15 63 18:=
  checked 129 62443718804810057 rfl (by decide) (by unfold Allows; decide)
private theorem udivided121:Covers divided 43 11 63 18:=
  byIndex 14 udivided119 udivided120
private theorem udivided122:Covers divided 64 11 84 18:=
  checked 130 81939937910576757 rfl (by decide) (by unfold Allows; decide)
private theorem udivided123:Covers divided 43 11 84 18:=
  byTotal 63 udivided121 udivided122
private theorem udivided124:Covers divided 43 3 84 18:=
  byIndex 10 udivided118 udivided123
private theorem udivided125:Covers divided 1 3 84 18:=
  byTotal 42 udivided87 udivided124
private theorem udivided126:Covers divided 1 19 42 26:=
  checked 89 118961737473915064 rfl (by decide) (by unfold Allows; decide)
private theorem udivided127:Covers divided 1 27 42 34:=
  checked 152 129384079019618991 rfl (by decide) (by unfold Allows; decide)
private theorem udivided128:Covers divided 1 19 42 34:=
  byIndex 26 udivided126 udivided127
private theorem udivided129:Covers divided 43 19 84 26:=
  checked 154 130826096673621428 rfl (by decide) (by unfold Allows; decide)
private theorem udivided130:Covers divided 43 27 84 34:=
  checked 187 199376019318551150 rfl (by decide) (by unfold Allows; decide)
private theorem udivided131:Covers divided 43 19 84 34:=
  byIndex 26 udivided129 udivided130
private theorem udivided132:Covers divided 1 19 84 34:=
  byTotal 42 udivided128 udivided131
private theorem udivided133:Covers divided 1 3 84 34:=
  byIndex 18 udivided125 udivided132
private theorem udivided134:Covers divided 85 3 105 6:=
  checked 97 15034262699013457 rfl (by decide) (by unfold Allows; decide)
private theorem udivided135:Covers divided 85 7 105 10:=
  checked 132 26559719810901505 rfl (by decide) (by unfold Allows; decide)
private theorem udivided136:Covers divided 85 3 105 10:=
  byIndex 6 udivided134 udivided135
private theorem udivided137:Covers divided 106 3 126 6:=
  checked 133 13041175466106376 rfl (by decide) (by unfold Allows; decide)
private theorem udivided138:Covers divided 106 7 126 10:=
  checked 157 26669963844036593 rfl (by decide) (by unfold Allows; decide)
private theorem udivided139:Covers divided 106 3 126 10:=
  byIndex 6 udivided137 udivided138
private theorem udivided140:Covers divided 85 3 126 10:=
  byTotal 105 udivided136 udivided139
private theorem udivided141:Covers divided 85 11 105 18:=
  checked 156 84606769018826334 rfl (by decide) (by unfold Allows; decide)
private theorem udivided142:Covers divided 106 11 126 14:=
  checked 175 44084625215644551 rfl (by decide) (by unfold Allows; decide)
private theorem udivided143:Covers divided 106 15 126 18:=
  checked 189 83243544113535538 rfl (by decide) (by unfold Allows; decide)
private theorem udivided144:Covers divided 106 11 126 18:=
  byIndex 14 udivided142 udivided143
private theorem udivided145:Covers divided 85 11 126 18:=
  byTotal 105 udivided141 udivided144
private theorem udivided146:Covers divided 85 3 126 18:=
  byIndex 10 udivided140 udivided145
private theorem udivided147:Covers divided 127 3 147 6:=
  checked 158 12757967274067051 rfl (by decide) (by unfold Allows; decide)
private theorem udivided148:Covers divided 127 7 147 10:=
  checked 176 27677138776629923 rfl (by decide) (by unfold Allows; decide)
private theorem udivided149:Covers divided 127 3 147 10:=
  byIndex 6 udivided147 udivided148
private theorem udivided150:Covers divided 148 3 167 6:=
  checked 177 12909092998034902 rfl (by decide) (by unfold Allows; decide)
private theorem udivided151:Covers divided 148 7 167 10:=
  checked 191 28918555395897501 rfl (by decide) (by unfold Allows; decide)
private theorem udivided152:Covers divided 148 3 167 10:=
  byIndex 6 udivided150 udivided151
private theorem udivided153:Covers divided 127 3 167 10:=
  byTotal 147 udivided149 udivided152
private theorem udivided154:Covers divided 127 11 147 14:=
  checked 190 47244508579351354 rfl (by decide) (by unfold Allows; decide)
private theorem udivided155:Covers divided 127 15 147 18:=
  checked 201 91019003789670661 rfl (by decide) (by unfold Allows; decide)
private theorem udivided156:Covers divided 127 11 147 18:=
  byIndex 14 udivided154 udivided155
private theorem udivided157:Covers divided 148 11 167 14:=
  checked 202 50388259520476088 rfl (by decide) (by unfold Allows; decide)
private theorem udivided158:Covers divided 148 15 167 18:=
  checked 211 98266091726692818 rfl (by decide) (by unfold Allows; decide)
private theorem udivided159:Covers divided 148 11 167 18:=
  byIndex 14 udivided157 udivided158
private theorem udivided160:Covers divided 127 11 167 18:=
  byTotal 147 udivided156 udivided159
private theorem udivided161:Covers divided 127 3 167 18:=
  byIndex 10 udivided153 udivided160
private theorem udivided162:Covers divided 85 3 167 18:=
  byTotal 126 udivided146 udivided161
private theorem udivided163:Covers divided 85 19 105 26:=
  checked 189 131810517124714547 rfl (by decide) (by unfold Allows; decide)
private theorem udivided164:Covers divided 106 19 126 26:=
  checked 201 147872584710489776 rfl (by decide) (by unfold Allows; decide)
private theorem udivided165:Covers divided 85 19 126 26:=
  byTotal 105 udivided163 udivided164
private theorem udivided166:Covers divided 85 27 105 30:=
  checked 210 176797447615205773 rfl (by decide) (by unfold Allows; decide)
private theorem udivided167:Covers divided 85 31 105 34:=
  checked 217 212096576845600480 rfl (by decide) (by unfold Allows; decide)
private theorem udivided168:Covers divided 85 27 105 34:=
  byIndex 30 udivided166 udivided167
private theorem udivided169:Covers divided 106 27 126 30:=
  checked 218 203014867420103703 rfl (by decide) (by unfold Allows; decide)
private theorem udivided170:Covers divided 106 31 116 34:=
  checked 224 226007389600931816 rfl (by decide) (by unfold Allows; decide)
private theorem udivided171:Covers divided 117 31 126 34:=
  checked 227 241482800604033901 rfl (by decide) (by unfold Allows; decide)
private theorem udivided172:Covers divided 106 31 126 34:=
  byTotal 116 udivided170 udivided171
private theorem udivided173:Covers divided 106 27 126 34:=
  byIndex 30 udivided169 udivided172
private theorem udivided174:Covers divided 85 27 126 34:=
  byTotal 105 udivided168 udivided173
private theorem udivided175:Covers divided 85 19 126 34:=
  byIndex 26 udivided165 udivided174
private theorem udivided176:Covers divided 127 19 147 22:=
  checked 210 122656161720302463 rfl (by decide) (by unfold Allows; decide)
private theorem udivided177:Covers divided 127 23 147 26:=
  checked 218 158329243535614167 rfl (by decide) (by unfold Allows; decide)
private theorem udivided178:Covers divided 127 19 147 26:=
  byIndex 22 udivided176 udivided177
private theorem udivided179:Covers divided 148 19 167 22:=
  checked 218 133879854044626822 rfl (by decide) (by unfold Allows; decide)
private theorem udivided180:Covers divided 148 23 167 26:=
  checked 225 173765947300064214 rfl (by decide) (by unfold Allows; decide)
private theorem udivided181:Covers divided 148 19 167 26:=
  byIndex 22 udivided179 udivided180
private theorem udivided182:Covers divided 127 19 167 26:=
  byTotal 147 udivided178 udivided181
private theorem udivided183:Covers divided 127 27 132 30:=
  checked 225 205688304469244192 rfl (by decide) (by unfold Allows; decide)
private theorem udivided184:Covers divided 133 27 137 28:=
  checked 226 175637822959614583 rfl (by decide) (by unfold Allows; decide)
private theorem udivided185:Covers divided 133 29 137 30:=
  checked 229 209476295750208581 rfl (by decide) (by unfold Allows; decide)
private theorem udivided186:Covers divided 133 27 137 30:=
  byIndex 28 udivided184 udivided185
private theorem udivided187:Covers divided 127 27 137 30:=
  byTotal 132 udivided183 udivided186
private theorem udivided188:Covers divided 138 27 147 28:=
  checked 228 186461209215492220 rfl (by decide) (by unfold Allows; decide)
private theorem udivided189:Covers divided 138 29 147 30:=
  checked 230 223345027904392057 rfl (by decide) (by unfold Allows; decide)
private theorem udivided190:Covers divided 138 27 147 30:=
  byIndex 28 udivided188 udivided189
private theorem udivided191:Covers divided 127 27 147 30:=
  byTotal 137 udivided187 udivided190
private theorem udivided192:Covers divided 127 31 132 32:=
  checked 230 210183524759205523 rfl (by decide) (by unfold Allows; decide)
private theorem udivided193:Covers divided 127 33 132 34:=
  checked 233 245995025545226918 rfl (by decide) (by unfold Allows; decide)
private theorem udivided194:Covers divided 127 31 132 34:=
  byIndex 32 udivided192 udivided193
private theorem udivided195:Covers divided 133 31 137 32:=
  checked 232 216003364319549615 rfl (by decide) (by unfold Allows; decide)
private theorem udivided196:Covers divided 133 33 137 34:=
  checked 234 253900922043943820 rfl (by decide) (by unfold Allows; decide)
private theorem udivided197:Covers divided 133 31 137 34:=
  byIndex 32 udivided195 udivided196
private theorem udivided198:Covers divided 127 31 137 34:=
  byTotal 132 udivided194 udivided197
private theorem udivided199:Covers divided 138 31 147 32:=
  checked 233 230308656725440338 rfl (by decide) (by unfold Allows; decide)
private theorem udivided200:Covers divided 138 33 147 34:=
  extraCheck 221892675709005953 rfl (by decide) (by unfold Allows; decide)
private theorem udivided201:Covers divided 138 31 147 34:=
  byIndex 32 udivided199 udivided200
private theorem udivided202:Covers divided 127 31 147 34:=
  byTotal 137 udivided198 udivided201
private theorem udivided203:Covers divided 127 27 147 34:=
  byIndex 30 udivided191 udivided202
private theorem udivided204:Covers divided 148 27 157 28:=
  checked 230 197093875008711221 rfl (by decide) (by unfold Allows; decide)
private theorem udivided205:Covers divided 148 29 150 30:=
  checked 233 224811412533573714 rfl (by decide) (by unfold Allows; decide)
private theorem udivided206:Covers divided 151 29 152 30:=
  checked 234 226745283903341670 rfl (by decide) (by unfold Allows; decide)
private theorem udivided207:Covers divided 148 29 152 30:=
  byTotal 150 udivided205 udivided206
private theorem udivided208:Covers divided 153 29 155 29:=
  checked 234 195901707891188622 rfl (by decide) (by unfold Allows; decide)
private theorem udivided209:Covers divided 153 30 155 30:=
  extraCheck 188641216007409481 rfl (by decide) (by unfold Allows; decide)
private theorem udivided210:Covers divided 153 29 155 30:=
  byIndex 29 udivided208 udivided209
private theorem udivided211:Covers divided 156 29 157 30:=
  extraCheck 191014133671543656 rfl (by decide) (by unfold Allows; decide)
private theorem udivided212:Covers divided 153 29 157 30:=
  byTotal 155 udivided210 udivided211
private theorem udivided213:Covers divided 148 29 157 30:=
  byTotal 152 udivided207 udivided212
private theorem udivided214:Covers divided 148 27 157 30:=
  byIndex 28 udivided204 udivided213
private theorem udivided215:Covers divided 158 27 167 28:=
  checked 233 206638466002039760 rfl (by decide) (by unfold Allows; decide)
private theorem udivided216:Covers divided 158 29 167 30:=
  extraCheck 202878721992214531 rfl (by decide) (by unfold Allows; decide)
private theorem udivided217:Covers divided 158 27 167 30:=
  byIndex 28 udivided215 udivided216
private theorem udivided218:Covers divided 148 27 167 30:=
  byTotal 157 udivided214 udivided217
private theorem udivided219:Covers divided 148 31 157 34:=
  extraCheck 236537602329139036 rfl (by decide) (by unfold Allows; decide)
private theorem udivided220:Covers divided 158 31 167 32:=
  extraCheck 211955591103180600 rfl (by decide) (by unfold Allows; decide)
private theorem udivided221:Covers divided 158 33 167 34:=
  extraCheck 251182528949272119 rfl (by decide) (by unfold Allows; decide)
private theorem udivided222:Covers divided 158 31 167 34:=
  byIndex 32 udivided220 udivided221
private theorem udivided223:Covers divided 148 31 167 34:=
  byTotal 157 udivided219 udivided222
private theorem udivided224:Covers divided 148 27 167 34:=
  byIndex 30 udivided218 udivided223
private theorem udivided225:Covers divided 127 27 167 34:=
  byTotal 147 udivided203 udivided224
private theorem udivided226:Covers divided 127 19 167 34:=
  byIndex 26 udivided182 udivided225
private theorem udivided227:Covers divided 85 19 167 34:=
  byTotal 126 udivided175 udivided226
private theorem udivided228:Covers divided 85 3 167 34:=
  byIndex 18 udivided162 udivided227
private theorem udivided229:Covers divided 1 3 167 34:=
  byTotal 84 udivided133 udivided228
private theorem udivided230:Covers divided 1 35 42 42:=
  checked 186 180238040413251575 rfl (by decide) (by unfold Allows; decide)
private theorem udivided231:Covers divided 1 43 42 50:=
  checked 208 249258060385317880 rfl (by decide) (by unfold Allows; decide)
private theorem udivided232:Covers divided 1 35 42 50:=
  byIndex 42 udivided230 udivided231
private theorem udivided233:Covers divided 43 35 63 42:=
  checked 209 220120012434699010 rfl (by decide) (by unfold Allows; decide)
private theorem udivided234:Covers divided 64 35 84 38:=
  checked 217 208585200930891846 rfl (by decide) (by unfold Allows; decide)
private theorem udivided235:Covers divided 64 39 84 42:=
  checked 224 267714201627362534 rfl (by decide) (by unfold Allows; decide)
private theorem udivided236:Covers divided 64 35 84 42:=
  byIndex 38 udivided234 udivided235
private theorem udivided237:Covers divided 43 35 84 42:=
  byTotal 63 udivided233 udivided236
private theorem udivided238:Covers divided 43 43 63 50:=
  checked 223 280863737534588559 rfl (by decide) (by unfold Allows; decide)
private theorem udivided239:Covers divided 64 43 84 46:=
  checked 229 306738442900007614 rfl (by decide) (by unfold Allows; decide)
private theorem udivided240:Covers divided 64 47 84 50:=
  checked 234 347795339747682778 rfl (by decide) (by unfold Allows; decide)
private theorem udivided241:Covers divided 64 43 84 50:=
  byIndex 46 udivided239 udivided240
private theorem udivided242:Covers divided 43 43 84 50:=
  byTotal 63 udivided238 udivided241
private theorem udivided243:Covers divided 43 35 84 50:=
  byIndex 42 udivided237 udivided242
private theorem udivided244:Covers divided 1 35 84 50:=
  byTotal 42 udivided232 udivided243
private theorem udivided245:Covers divided 1 51 42 58:=
  checked 223 378440403706107943 rfl (by decide) (by unfold Allows; decide)
private theorem udivided246:Covers divided 1 59 21 62:=
  checked 234 426433995078406048 rfl (by decide) (by unfold Allows; decide)
private theorem udivided247:Covers divided 1 63 21 66:=
  extraCheck 447543245637562921 rfl (by decide) (by unfold Allows; decide)
private theorem udivided248:Covers divided 1 59 21 66:=
  byIndex 62 udivided246 udivided247
private theorem udivided249:Covers divided 22 59 42 66:=
  extraCheck 447543245637562921 rfl (by decide) (by unfold Allows; decide)
private theorem udivided250:Covers divided 1 59 42 66:=
  byTotal 21 udivided248 udivided249
private theorem udivided251:Covers divided 1 51 42 66:=
  byIndex 58 udivided245 udivided250
private theorem udivided252:Covers divided 43 51 63 58:=
  checked 234 378677330758624551 rfl (by decide) (by unfold Allows; decide)
private theorem udivided253:Covers divided 64 51 84 54:=
  extraCheck 352926053767149847 rfl (by decide) (by unfold Allows; decide)
private theorem udivided254:Covers divided 64 55 84 58:=
  empty_tile (by decide)
private theorem udivided255:Covers divided 64 51 84 58:=
  byIndex 54 udivided253 udivided254
private theorem udivided256:Covers divided 43 51 84 58:=
  byTotal 63 udivided252 udivided255
private theorem udivided257:Covers divided 43 59 84 66:=
  empty_tile (by decide)
private theorem udivided258:Covers divided 43 51 84 66:=
  byIndex 58 udivided256 udivided257
private theorem udivided259:Covers divided 1 51 84 66:=
  byTotal 42 udivided251 udivided258
private theorem udivided260:Covers divided 1 35 84 66:=
  byIndex 50 udivided244 udivided259
private theorem udivided261:Covers divided 85 35 105 38:=
  checked 224 249617314354344154 rfl (by decide) (by unfold Allows; decide)
private theorem udivided262:Covers divided 85 39 95 42:=
  checked 230 292528400614994731 rfl (by decide) (by unfold Allows; decide)
private theorem udivided263:Covers divided 96 39 105 40:=
  checked 232 278400185141975611 rfl (by decide) (by unfold Allows; decide)
private theorem udivided264:Covers divided 96 41 105 42:=
  extraCheck 257897365928431958 rfl (by decide) (by unfold Allows; decide)
private theorem udivided265:Covers divided 96 39 105 42:=
  byIndex 40 udivided263 udivided264
private theorem udivided266:Covers divided 85 39 105 42:=
  byTotal 95 udivided262 udivided265
private theorem udivided267:Covers divided 85 35 105 42:=
  byIndex 38 udivided261 udivided266
private theorem udivided268:Covers divided 106 35 116 38:=
  checked 230 267313632079421533 rfl (by decide) (by unfold Allows; decide)
private theorem udivided269:Covers divided 117 35 121 36:=
  checked 233 264768167210744362 rfl (by decide) (by unfold Allows; decide)
private theorem udivided270:Covers divided 122 35 126 36:=
  checked 234 274087434251641521 rfl (by decide) (by unfold Allows; decide)
private theorem udivided271:Covers divided 117 35 126 36:=
  byTotal 121 udivided269 udivided270
private theorem udivided272:Covers divided 117 37 126 38:=
  extraCheck 232132932669290674 rfl (by decide) (by unfold Allows; decide)
private theorem udivided273:Covers divided 117 35 126 38:=
  byIndex 36 udivided271 udivided272
private theorem udivided274:Covers divided 106 35 126 38:=
  byTotal 116 udivided268 udivided273
private theorem udivided275:Covers divided 106 39 116 42:=
  extraCheck 283477254196830134 rfl (by decide) (by unfold Allows; decide)
private theorem udivided276:Covers divided 117 39 126 40:=
  extraCheck 268102317251649320 rfl (by decide) (by unfold Allows; decide)
private theorem udivided277:Covers divided 117 41 126 42:=
  extraCheck 306731698077192113 rfl (by decide) (by unfold Allows; decide)
private theorem udivided278:Covers divided 117 39 126 42:=
  byIndex 40 udivided276 udivided277
private theorem udivided279:Covers divided 106 39 126 42:=
  byTotal 116 udivided275 udivided278
private theorem udivided280:Covers divided 106 35 126 42:=
  byIndex 38 udivided274 udivided279
private theorem udivided281:Covers divided 85 35 126 42:=
  byTotal 105 udivided267 udivided280
private theorem udivided282:Covers divided 85 43 105 46:=
  extraCheck 301844937953399439 rfl (by decide) (by unfold Allows; decide)
private theorem udivided283:Covers divided 85 47 105 50:=
  extraCheck 349439663271448623 rfl (by decide) (by unfold Allows; decide)
private theorem udivided284:Covers divided 85 43 105 50:=
  byIndex 46 udivided282 udivided283
private theorem udivided285:Covers divided 106 43 116 46:=
  extraCheck 331643275964423084 rfl (by decide) (by unfold Allows; decide)
private theorem udivided286:Covers divided 117 43 126 44:=
  extraCheck 316652744148513890 rfl (by decide) (by unfold Allows; decide)
private theorem udivided287:Covers divided 117 45 126 46:=
  empty_tile (by decide)
private theorem udivided288:Covers divided 117 43 126 46:=
  byIndex 44 udivided286 udivided287
private theorem udivided289:Covers divided 106 43 126 46:=
  byTotal 116 udivided285 udivided288
private theorem udivided290:Covers divided 106 47 126 50:=
  empty_tile (by decide)
private theorem udivided291:Covers divided 106 43 126 50:=
  byIndex 46 udivided289 udivided290
private theorem udivided292:Covers divided 85 43 126 50:=
  byTotal 105 udivided284 udivided291
private theorem udivided293:Covers divided 85 35 126 50:=
  byIndex 42 udivided281 udivided292
private theorem udivided294:Covers divided 127 35 147 38:=
  extraCheck 269335029747379730 rfl (by decide) (by unfold Allows; decide)
private theorem udivided295:Covers divided 127 39 132 40:=
  extraCheck 280337868371996966 rfl (by decide) (by unfold Allows; decide)
private theorem udivided296:Covers divided 127 41 132 42:=
  extraCheck 320684364405409300 rfl (by decide) (by unfold Allows; decide)
private theorem udivided297:Covers divided 127 39 132 42:=
  byIndex 40 udivided295 udivided296
private theorem udivided298:Covers divided 133 39 137 40:=
  extraCheck 290534160972286671 rfl (by decide) (by unfold Allows; decide)
private theorem udivided299:Covers divided 133 41 137 42:=
  empty_tile (by decide)
private theorem udivided300:Covers divided 133 39 137 42:=
  byIndex 40 udivided298 udivided299
private theorem udivided301:Covers divided 127 39 137 42:=
  byTotal 132 udivided297 udivided300
private theorem udivided302:Covers divided 138 39 142 40:=
  extraCheck 300730453572576375 rfl (by decide) (by unfold Allows; decide)
private theorem udivided303:Covers divided 143 39 147 40:=
  empty_tile (by decide)
private theorem udivided304:Covers divided 138 39 147 40:=
  byTotal 142 udivided302 udivided303
private theorem udivided305:Covers divided 138 41 147 42:=
  empty_tile (by decide)
private theorem udivided306:Covers divided 138 39 147 42:=
  byIndex 40 udivided304 udivided305
private theorem udivided307:Covers divided 127 39 147 42:=
  byTotal 137 udivided301 udivided306
private theorem udivided308:Covers divided 127 35 147 42:=
  byIndex 38 udivided294 udivided307
private theorem udivided309:Covers divided 148 35 152 36:=
  extraCheck 268145919968730491 rfl (by decide) (by unfold Allows; decide)
private theorem udivided310:Covers divided 153 35 155 36:=
  extraCheck 273271401637263327 rfl (by decide) (by unfold Allows; decide)
private theorem udivided311:Covers divided 156 35 157 35:=
  extraCheck 241264193323882853 rfl (by decide) (by unfold Allows; decide)
private theorem udivided312:Covers divided 156 36 157 36:=
  empty_tile (by decide)
private theorem udivided313:Covers divided 156 35 157 36:=
  byIndex 35 udivided311 udivided312
private theorem udivided314:Covers divided 153 35 157 36:=
  byTotal 155 udivided310 udivided313
private theorem udivided315:Covers divided 148 35 157 36:=
  byTotal 152 udivided309 udivided314
private theorem udivided316:Covers divided 148 37 157 38:=
  extraCheck 287050314070279281 rfl (by decide) (by unfold Allows; decide)
private theorem udivided317:Covers divided 148 35 157 38:=
  byIndex 36 udivided315 udivided316
private theorem udivided318:Covers divided 158 35 160 35:=
  extraCheck 245744313504001176 rfl (by decide) (by unfold Allows; decide)
private theorem udivided319:Covers divided 158 36 160 36:=
  empty_tile (by decide)
private theorem udivided320:Covers divided 158 35 160 36:=
  byIndex 35 udivided318 udivided319
private theorem udivided321:Covers divided 161 35 162 36:=
  empty_tile (by decide)
private theorem udivided322:Covers divided 158 35 162 36:=
  byTotal 160 udivided320 udivided321
private theorem udivided323:Covers divided 163 35 167 36:=
  empty_tile (by decide)
private theorem udivided324:Covers divided 158 35 167 36:=
  byTotal 162 udivided322 udivided323
private theorem udivided325:Covers divided 158 37 167 38:=
  empty_tile (by decide)
private theorem udivided326:Covers divided 158 35 167 38:=
  byIndex 36 udivided324 udivided325
private theorem udivided327:Covers divided 148 35 167 38:=
  byTotal 157 udivided317 udivided326
private theorem udivided328:Covers divided 148 39 167 42:=
  empty_tile (by decide)
private theorem udivided329:Covers divided 148 35 167 42:=
  byIndex 38 udivided327 udivided328
private theorem udivided330:Covers divided 127 35 167 42:=
  byTotal 147 udivided308 udivided329
private theorem udivided331:Covers divided 127 43 167 50:=
  empty_tile (by decide)
private theorem udivided332:Covers divided 127 35 167 50:=
  byIndex 42 udivided330 udivided331
private theorem udivided333:Covers divided 85 35 167 50:=
  byTotal 126 udivided293 udivided332
private theorem udivided334:Covers divided 85 51 167 66:=
  empty_tile (by decide)
private theorem udivided335:Covers divided 85 35 167 66:=
  byIndex 50 udivided333 udivided334
private theorem udivided336:Covers divided 1 35 167 66:=
  byTotal 84 udivided260 udivided335
private theorem udivided337:Covers divided 1 3 167 66:=
  byIndex 34 udivided229 udivided336
private theorem udivided338:Covers divided 168 3 188 6:=
  checked 191 13448480311407643 rfl (by decide) (by unfold Allows; decide)
private theorem udivided339:Covers divided 168 7 188 10:=
  checked 202 30742004978914932 rfl (by decide) (by unfold Allows; decide)
private theorem udivided340:Covers divided 168 3 188 10:=
  byIndex 6 udivided338 udivided339
private theorem udivided341:Covers divided 189 3 209 6:=
  checked 202 14122846308699502 rfl (by decide) (by unfold Allows; decide)
private theorem udivided342:Covers divided 189 7 209 10:=
  checked 211 32685719072977946 rfl (by decide) (by unfold Allows; decide)
private theorem udivided343:Covers divided 189 3 209 10:=
  byIndex 6 udivided341 udivided342
private theorem udivided344:Covers divided 168 3 209 10:=
  byTotal 188 udivided340 udivided343
private theorem udivided345:Covers divided 168 11 188 14:=
  checked 211 54228034672223951 rfl (by decide) (by unfold Allows; decide)
private theorem udivided346:Covers divided 168 15 188 18:=
  checked 218 106873537787857149 rfl (by decide) (by unfold Allows; decide)
private theorem udivided347:Covers divided 168 11 188 18:=
  byIndex 14 udivided345 udivided346
private theorem udivided348:Covers divided 189 11 209 14:=
  checked 219 58016661014214917 rfl (by decide) (by unfold Allows; decide)
private theorem udivided349:Covers divided 189 15 209 18:=
  checked 225 114938171935254361 rfl (by decide) (by unfold Allows; decide)
private theorem udivided350:Covers divided 189 11 209 18:=
  byIndex 14 udivided348 udivided349
private theorem udivided351:Covers divided 168 11 209 18:=
  byTotal 188 udivided347 udivided350
private theorem udivided352:Covers divided 168 3 209 18:=
  byIndex 10 udivided344 udivided351
private theorem udivided353:Covers divided 210 3 230 6:=
  checked 212 14797026470419928 rfl (by decide) (by unfold Allows; decide)
private theorem udivided354:Covers divided 210 7 230 10:=
  checked 219 34627778442383121 rfl (by decide) (by unfold Allows; decide)
private theorem udivided355:Covers divided 210 3 230 10:=
  byIndex 6 udivided353 udivided354
private theorem udivided356:Covers divided 231 3 251 6:=
  checked 219 15623660412983004 rfl (by decide) (by unfold Allows; decide)
private theorem udivided357:Covers divided 231 7 251 10:=
  checked 226 36594487533318813 rfl (by decide) (by unfold Allows; decide)
private theorem udivided358:Covers divided 231 3 251 10:=
  byIndex 6 udivided356 udivided357
private theorem udivided359:Covers divided 210 3 251 10:=
  byTotal 230 udivided355 udivided358
private theorem udivided360:Covers divided 210 11 230 14:=
  checked 225 62089037596028209 rfl (by decide) (by unfold Allows; decide)
private theorem udivided361:Covers divided 210 15 215 18:=
  checked 231 115094515211691503 rfl (by decide) (by unfold Allows; decide)
private theorem udivided362:Covers divided 216 15 220 18:=
  checked 232 117231203277139700 rfl (by decide) (by unfold Allows; decide)
private theorem udivided363:Covers divided 210 15 220 18:=
  byTotal 215 udivided361 udivided362
private theorem udivided364:Covers divided 221 15 230 16:=
  checked 234 87883828535646149 rfl (by decide) (by unfold Allows; decide)
private theorem udivided365:Covers divided 221 17 230 18:=
  extraCheck 99133348815772611 rfl (by decide) (by unfold Allows; decide)
private theorem udivided366:Covers divided 221 15 230 18:=
  byIndex 16 udivided364 udivided365
private theorem udivided367:Covers divided 210 15 230 18:=
  byTotal 220 udivided363 udivided366
private theorem udivided368:Covers divided 210 11 230 18:=
  byIndex 14 udivided360 udivided367
private theorem udivided369:Covers divided 231 11 251 14:=
  checked 231 65947078568272381 rfl (by decide) (by unfold Allows; decide)
private theorem udivided370:Covers divided 231 15 251 18:=
  extraCheck 108103184664667244 rfl (by decide) (by unfold Allows; decide)
private theorem udivided371:Covers divided 231 11 251 18:=
  byIndex 14 udivided369 udivided370
private theorem udivided372:Covers divided 210 11 251 18:=
  byTotal 230 udivided368 udivided371
private theorem udivided373:Covers divided 210 3 251 18:=
  byIndex 10 udivided359 udivided372
private theorem udivided374:Covers divided 168 3 251 18:=
  byTotal 209 udivided352 udivided373
private theorem udivided375:Covers divided 168 19 188 22:=
  checked 225 145712742884060952 rfl (by decide) (by unfold Allows; decide)
private theorem udivided376:Covers divided 168 23 173 26:=
  checked 230 175932229879962195 rfl (by decide) (by unfold Allows; decide)
private theorem udivided377:Covers divided 174 23 178 26:=
  checked 232 179346853353125418 rfl (by decide) (by unfold Allows; decide)
private theorem udivided378:Covers divided 168 23 178 26:=
  byTotal 173 udivided376 udivided377
private theorem udivided379:Covers divided 179 23 188 24:=
  checked 233 178493720651514448 rfl (by decide) (by unfold Allows; decide)
private theorem udivided380:Covers divided 179 25 188 26:=
  extraCheck 153138006671711397 rfl (by decide) (by unfold Allows; decide)
private theorem udivided381:Covers divided 179 23 188 26:=
  byIndex 24 udivided379 udivided380
private theorem udivided382:Covers divided 168 23 188 26:=
  byTotal 178 udivided378 udivided381
private theorem udivided383:Covers divided 168 19 188 26:=
  byIndex 22 udivided375 udivided382
private theorem udivided384:Covers divided 189 19 194 22:=
  checked 231 146344437996970081 rfl (by decide) (by unfold Allows; decide)
private theorem udivided385:Covers divided 195 19 199 20:=
  checked 232 113982828967338019 rfl (by decide) (by unfold Allows; decide)
private theorem udivided386:Covers divided 195 21 199 22:=
  extraCheck 120901475792163313 rfl (by decide) (by unfold Allows; decide)
private theorem udivided387:Covers divided 195 19 199 22:=
  byIndex 20 udivided385 udivided386
private theorem udivided388:Covers divided 189 19 199 22:=
  byTotal 194 udivided384 udivided387
private theorem udivided389:Covers divided 200 19 209 20:=
  checked 233 119129177628537155 rfl (by decide) (by unfold Allows; decide)
private theorem udivided390:Covers divided 200 21 209 22:=
  extraCheck 126898548483845569 rfl (by decide) (by unfold Allows; decide)
private theorem udivided391:Covers divided 200 19 209 22:=
  byIndex 20 udivided389 udivided390
private theorem udivided392:Covers divided 189 19 209 22:=
  byTotal 199 udivided388 udivided391
private theorem udivided393:Covers divided 189 23 209 26:=
  extraCheck 169964916874821186 rfl (by decide) (by unfold Allows; decide)
private theorem udivided394:Covers divided 189 19 209 26:=
  byIndex 22 udivided392 udivided393
private theorem udivided395:Covers divided 168 19 209 26:=
  byTotal 188 udivided383 udivided394
private theorem udivided396:Covers divided 168 27 173 30:=
  extraCheck 209997474984617056 rfl (by decide) (by unfold Allows; decide)
private theorem udivided397:Covers divided 174 27 178 28:=
  extraCheck 178770454025830431 rfl (by decide) (by unfold Allows; decide)
private theorem udivided398:Covers divided 174 29 178 30:=
  extraCheck 215929769144952493 rfl (by decide) (by unfold Allows; decide)
private theorem udivided399:Covers divided 174 27 178 30:=
  byIndex 28 udivided397 udivided398
private theorem udivided400:Covers divided 168 27 178 30:=
  byTotal 173 udivided396 udivided399
private theorem udivided401:Covers divided 179 27 188 28:=
  extraCheck 188616876476331130 rfl (by decide) (by unfold Allows; decide)
private theorem udivided402:Covers divided 179 29 183 30:=
  extraCheck 221862063305287931 rfl (by decide) (by unfold Allows; decide)
private theorem udivided403:Covers divided 184 29 186 30:=
  extraCheck 225421439801489193 rfl (by decide) (by unfold Allows; decide)
private theorem udivided404:Covers divided 187 29 188 29:=
  extraCheck 193177880935944040 rfl (by decide) (by unfold Allows; decide)
private theorem udivided405:Covers divided 187 30 188 30:=
  empty_tile (by decide)
private theorem udivided406:Covers divided 187 29 188 30:=
  byIndex 29 udivided404 udivided405
private theorem udivided407:Covers divided 184 29 188 30:=
  byTotal 186 udivided403 udivided406
private theorem udivided408:Covers divided 179 29 188 30:=
  byTotal 183 udivided402 udivided407
private theorem udivided409:Covers divided 179 27 188 30:=
  byIndex 28 udivided401 udivided408
private theorem udivided410:Covers divided 168 27 188 30:=
  byTotal 178 udivided400 udivided409
private theorem udivided411:Covers divided 168 31 173 32:=
  extraCheck 219389274391536252 rfl (by decide) (by unfold Allows; decide)
private theorem udivided412:Covers divided 168 33 170 34:=
  extraCheck 255576006935312043 rfl (by decide) (by unfold Allows; decide)
private theorem udivided413:Covers divided 171 33 173 34:=
  empty_tile (by decide)
private theorem udivided414:Covers divided 168 33 173 34:=
  byTotal 170 udivided412 udivided413
private theorem udivided415:Covers divided 168 31 173 34:=
  byIndex 32 udivided411 udivided414
private theorem udivided416:Covers divided 174 31 178 32:=
  extraCheck 225584010465165962 rfl (by decide) (by unfold Allows; decide)
private theorem udivided417:Covers divided 174 33 178 34:=
  empty_tile (by decide)
private theorem udivided418:Covers divided 174 31 178 34:=
  byIndex 32 udivided416 udivided417
private theorem udivided419:Covers divided 168 31 178 34:=
  byTotal 173 udivided415 udivided418
private theorem udivided420:Covers divided 179 31 188 32:=
  extraCheck 237973482612425383 rfl (by decide) (by unfold Allows; decide)
private theorem udivided421:Covers divided 179 33 188 34:=
  empty_tile (by decide)
private theorem udivided422:Covers divided 179 31 188 34:=
  byIndex 32 udivided420 udivided421
private theorem udivided423:Covers divided 168 31 188 34:=
  byTotal 178 udivided419 udivided422
private theorem udivided424:Covers divided 168 27 188 34:=
  byIndex 30 udivided410 udivided423
private theorem udivided425:Covers divided 189 27 194 28:=
  extraCheck 194524729946631549 rfl (by decide) (by unfold Allows; decide)
private theorem udivided426:Covers divided 189 29 191 29:=
  extraCheck 196202630624992415 rfl (by decide) (by unfold Allows; decide)
private theorem udivided427:Covers divided 189 30 191 30:=
  empty_tile (by decide)
private theorem udivided428:Covers divided 189 29 191 30:=
  byIndex 29 udivided426 udivided427
private theorem udivided429:Covers divided 192 29 194 30:=
  empty_tile (by decide)
private theorem udivided430:Covers divided 189 29 194 30:=
  byTotal 191 udivided428 udivided429
private theorem udivided431:Covers divided 189 27 194 30:=
  byIndex 28 udivided425 udivided430
private theorem udivided432:Covers divided 195 27 199 28:=
  extraCheck 199447941171881898 rfl (by decide) (by unfold Allows; decide)
private theorem udivided433:Covers divided 195 29 199 30:=
  empty_tile (by decide)
private theorem udivided434:Covers divided 195 27 199 30:=
  byIndex 28 udivided432 udivided433
private theorem udivided435:Covers divided 189 27 199 30:=
  byTotal 194 udivided431 udivided434
private theorem udivided436:Covers divided 200 27 209 30:=
  empty_tile (by decide)
private theorem udivided437:Covers divided 189 27 209 30:=
  byTotal 199 udivided435 udivided436
private theorem udivided438:Covers divided 189 31 209 34:=
  empty_tile (by decide)
private theorem udivided439:Covers divided 189 27 209 34:=
  byIndex 30 udivided437 udivided438
private theorem udivided440:Covers divided 168 27 209 34:=
  byTotal 188 udivided424 udivided439
private theorem udivided441:Covers divided 168 19 209 34:=
  byIndex 26 udivided395 udivided440
private theorem udivided442:Covers divided 210 19 230 22:=
  extraCheck 139492401136378306 rfl (by decide) (by unfold Allows; decide)
private theorem udivided443:Covers divided 210 23 220 26:=
  extraCheck 178779012695497741 rfl (by decide) (by unfold Allows; decide)
private theorem udivided444:Covers divided 221 23 230 26:=
  empty_tile (by decide)
private theorem udivided445:Covers divided 210 23 230 26:=
  byTotal 220 udivided443 udivided444
private theorem udivided446:Covers divided 210 19 230 26:=
  byIndex 22 udivided442 udivided445
private theorem udivided447:Covers divided 231 19 241 22:=
  extraCheck 146089181097228787 rfl (by decide) (by unfold Allows; decide)
private theorem udivided448:Covers divided 242 19 251 22:=
  empty_tile (by decide)
private theorem udivided449:Covers divided 231 19 251 22:=
  byTotal 241 udivided447 udivided448
private theorem udivided450:Covers divided 231 23 251 26:=
  empty_tile (by decide)
private theorem udivided451:Covers divided 231 19 251 26:=
  byIndex 22 udivided449 udivided450
private theorem udivided452:Covers divided 210 19 251 26:=
  byTotal 230 udivided446 udivided451
private theorem udivided453:Covers divided 210 27 251 34:=
  empty_tile (by decide)
private theorem udivided454:Covers divided 210 19 251 34:=
  byIndex 26 udivided452 udivided453
private theorem udivided455:Covers divided 168 19 251 34:=
  byTotal 209 udivided441 udivided454
private theorem udivided456:Covers divided 168 3 251 34:=
  byIndex 18 udivided374 udivided455
private theorem udivided457:Covers divided 252 3 272 6:=
  checked 226 16398398054219250 rfl (by decide) (by unfold Allows; decide)
private theorem udivided458:Covers divided 252 7 272 10:=
  checked 231 38778689896076476 rfl (by decide) (by unfold Allows; decide)
private theorem udivided459:Covers divided 252 3 272 10:=
  byIndex 6 udivided457 udivided458
private theorem udivided460:Covers divided 273 3 293 6:=
  checked 232 17200763681124266 rfl (by decide) (by unfold Allows; decide)
private theorem udivided461:Covers divided 273 7 293 10:=
  extraCheck 33648451846928544 rfl (by decide) (by unfold Allows; decide)
private theorem udivided462:Covers divided 273 3 293 10:=
  byIndex 6 udivided460 udivided461
private theorem udivided463:Covers divided 252 3 293 10:=
  byTotal 272 udivided459 udivided462
private theorem udivided464:Covers divided 252 11 272 14:=
  extraCheck 57555128907469763 rfl (by decide) (by unfold Allows; decide)
private theorem udivided465:Covers divided 252 15 272 18:=
  extraCheck 117073020513561876 rfl (by decide) (by unfold Allows; decide)
private theorem udivided466:Covers divided 252 11 272 18:=
  byIndex 14 udivided464 udivided465
private theorem udivided467:Covers divided 273 11 293 14:=
  extraCheck 61979749286437397 rfl (by decide) (by unfold Allows; decide)
private theorem udivided468:Covers divided 273 15 293 18:=
  empty_tile (by decide)
private theorem udivided469:Covers divided 273 11 293 18:=
  byIndex 14 udivided467 udivided468
private theorem udivided470:Covers divided 252 11 293 18:=
  byTotal 272 udivided466 udivided469
private theorem udivided471:Covers divided 252 3 293 18:=
  byIndex 10 udivided463 udivided470
private theorem udivided472:Covers divided 294 3 314 6:=
  extraCheck 14915572437682052 rfl (by decide) (by unfold Allows; decide)
private theorem udivided473:Covers divided 294 7 314 10:=
  extraCheck 36054708300551658 rfl (by decide) (by unfold Allows; decide)
private theorem udivided474:Covers divided 294 3 314 10:=
  byIndex 6 udivided472 udivided473
private theorem udivided475:Covers divided 315 3 334 6:=
  extraCheck 15865032699793996 rfl (by decide) (by unfold Allows; decide)
private theorem udivided476:Covers divided 315 7 334 10:=
  empty_tile (by decide)
private theorem udivided477:Covers divided 315 3 334 10:=
  byIndex 6 udivided475 udivided476
private theorem udivided478:Covers divided 294 3 334 10:=
  byTotal 314 udivided474 udivided477
private theorem udivided479:Covers divided 294 11 334 18:=
  empty_tile (by decide)
private theorem udivided480:Covers divided 294 3 334 18:=
  byIndex 10 udivided478 udivided479
private theorem udivided481:Covers divided 252 3 334 18:=
  byTotal 293 udivided471 udivided480
private theorem udivided482:Covers divided 252 19 334 34:=
  empty_tile (by decide)
private theorem udivided483:Covers divided 252 3 334 34:=
  byIndex 18 udivided481 udivided482
private theorem udivided484:Covers divided 168 3 334 34:=
  byTotal 251 udivided456 udivided483
private theorem udivided485:Covers divided 168 35 334 66:=
  empty_tile (by decide)
private theorem udivided486:Covers divided 168 3 334 66:=
  byIndex 34 udivided484 udivided485
private theorem udivided487:Covers divided 1 3 334 66:=
  byTotal 167 udivided337 udivided486
private theorem ldivided1:LowCovers divided 1 2 84 34:=
  checkedLow 8729852964570625 rfl (by unfold Allows; decide)
private theorem ldivided2:LowCovers divided 85 2 167 18:=
  checkedLow 5352835397046174 rfl (by unfold Allows; decide)
private theorem ldivided3:LowCovers divided 85 19 167 34:=
  checkedLow 19457149217967390 rfl (by unfold Allows; decide)
private theorem ldivided4:LowCovers divided 85 2 167 34:=
  lowIndex 18 ldivided2 ldivided3
private theorem ldivided5:LowCovers divided 1 2 167 34:=
  lowTotal 84 ldivided1 ldivided4
private theorem ldivided6:LowCovers divided 1 35 167 66:=
  checkedLow 68005555361947038 rfl (by unfold Allows; decide)
private theorem ldivided7:LowCovers divided 1 2 167 66:=
  lowIndex 34 ldivided5 ldivided6
private theorem ldivided8:LowCovers divided 168 2 251 18:=
  checkedLow 8188729503397578 rfl (by unfold Allows; decide)
private theorem ldivided9:LowCovers divided 168 19 251 34:=
  checkedLow 30313690004537610 rfl (by unfold Allows; decide)
private theorem ldivided10:LowCovers divided 168 2 251 34:=
  lowIndex 18 ldivided8 ldivided9
private theorem ldivided11:LowCovers divided 252 2 334 18:=
  checkedLow 10990862965625751 rfl (by unfold Allows; decide)
private theorem ldivided12:LowCovers divided 252 19 334 34:=
  lowEmpty (by decide)
private theorem ldivided13:LowCovers divided 252 2 334 34:=
  lowIndex 18 ldivided11 ldivided12
private theorem ldivided14:LowCovers divided 168 2 334 34:=
  lowTotal 251 ldivided10 ldivided13
private theorem ldivided15:LowCovers divided 168 35 334 66:=
  lowEmpty (by decide)
private theorem ldivided16:LowCovers divided 168 2 334 66:=
  lowIndex 34 ldivided14 ldivided15
private theorem ldivided17:LowCovers divided 1 2 334 66:=
  lowTotal 167 ldivided7 ldivided16

theorem divided_cert:Certified divided ∧ LowCertified divided:=
  ⟨udivided487,ldivided17⟩

private theorem uboosted1:Covers boosted 1 3 10 6:=
  checked 14 12446248760298632 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted2:Covers boosted 11 3 20 4:=
  checked 14 5965274086739890 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted3:Covers boosted 11 5 20 6:=
  checked 68 4103803349602891 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted4:Covers boosted 11 3 20 6:=
  byIndex 4 uboosted2 uboosted3
private theorem uboosted5:Covers boosted 1 3 20 6:=
  byTotal 10 uboosted1 uboosted4
private theorem uboosted6:Covers boosted 1 7 20 10:=
  checked 68 10147143526434596 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted7:Covers boosted 1 3 20 10:=
  byIndex 6 uboosted5 uboosted6
private theorem uboosted8:Covers boosted 21 3 39 6:=
  checked 68 7955756011959029 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted9:Covers boosted 21 7 39 10:=
  checked 152 8250969416375251 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted10:Covers boosted 21 3 39 10:=
  byIndex 6 uboosted8 uboosted9
private theorem uboosted11:Covers boosted 1 3 39 10:=
  byTotal 20 uboosted7 uboosted10
private theorem uboosted12:Covers boosted 1 11 39 17:=
  checked 152 23903086122143503 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted13:Covers boosted 1 3 39 17:=
  byIndex 10 uboosted11 uboosted12
private theorem uboosted14:Covers boosted 40 3 78 10:=
  checked 149 16675401018296972 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted15:Covers boosted 40 11 78 17:=
  checked 214 32231234056080881 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted16:Covers boosted 40 3 78 17:=
  byIndex 10 uboosted14 uboosted15
private theorem uboosted17:Covers boosted 1 3 78 17:=
  byTotal 39 uboosted13 uboosted16
private theorem uboosted18:Covers boosted 1 18 39 32:=
  checked 210 69429342006567474 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted19:Covers boosted 40 18 78 32:=
  checked 238 114225265762800774 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted20:Covers boosted 1 18 78 32:=
  byTotal 39 uboosted18 uboosted19
private theorem uboosted21:Covers boosted 1 3 78 32:=
  byIndex 17 uboosted17 uboosted20
private theorem uboosted22:Covers boosted 79 3 117 10:=
  checked 213 16927642616183114 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted23:Covers boosted 79 11 117 17:=
  checked 240 42251532514467860 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted24:Covers boosted 79 3 117 17:=
  byIndex 10 uboosted22 uboosted23
private theorem uboosted25:Covers boosted 118 3 137 10:=
  checked 239 17446821250222383 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted26:Covers boosted 138 3 156 10:=
  checked 248 19054985011053857 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted27:Covers boosted 118 3 156 10:=
  byTotal 137 uboosted25 uboosted26
private theorem uboosted28:Covers boosted 118 11 156 17:=
  checked 254 52666653352155462 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted29:Covers boosted 118 3 156 17:=
  byIndex 10 uboosted27 uboosted28
private theorem uboosted30:Covers boosted 79 3 156 17:=
  byTotal 117 uboosted24 uboosted29
private theorem uboosted31:Covers boosted 79 18 117 25:=
  checked 253 97781127929043654 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted32:Covers boosted 79 26 117 32:=
  checked 263 150307589388451696 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted33:Covers boosted 79 18 117 32:=
  byIndex 25 uboosted31 uboosted32
private theorem uboosted34:Covers boosted 118 18 137 25:=
  checked 262 109617780336203414 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted35:Covers boosted 138 18 156 21:=
  checked 266 90745859861029124 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted36:Covers boosted 138 22 156 25:=
  checked 269 120794200332581334 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted37:Covers boosted 138 18 156 25:=
  byIndex 21 uboosted35 uboosted36
private theorem uboosted38:Covers boosted 118 18 156 25:=
  byTotal 137 uboosted34 uboosted37
private theorem uboosted39:Covers boosted 118 26 127 32:=
  checked 269 158587389621381792 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted40:Covers boosted 128 26 137 29:=
  checked 270 137644306918820501 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted41:Covers boosted 128 30 137 32:=
  checked 273 167798312877634592 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted42:Covers boosted 128 26 137 32:=
  byIndex 29 uboosted40 uboosted41
private theorem uboosted43:Covers boosted 118 26 137 32:=
  byTotal 127 uboosted39 uboosted42
private theorem uboosted44:Covers boosted 138 26 156 29:=
  checked 272 154812544166241532 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted45:Covers boosted 138 30 156 32:=
  checked 274 189409790098939950 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted46:Covers boosted 138 26 156 32:=
  byIndex 29 uboosted44 uboosted45
private theorem uboosted47:Covers boosted 118 26 156 32:=
  byTotal 137 uboosted43 uboosted46
private theorem uboosted48:Covers boosted 118 18 156 32:=
  byIndex 25 uboosted38 uboosted47
private theorem uboosted49:Covers boosted 79 18 156 32:=
  byTotal 117 uboosted33 uboosted48
private theorem uboosted50:Covers boosted 79 3 156 32:=
  byIndex 17 uboosted30 uboosted49
private theorem uboosted51:Covers boosted 1 3 156 32:=
  byTotal 78 uboosted21 uboosted50
private theorem uboosted52:Covers boosted 1 33 39 47:=
  checked 252 160635784998658058 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted53:Covers boosted 40 33 78 40:=
  checked 262 172840678539704409 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted54:Covers boosted 40 41 78 47:=
  checked 269 229720819806578599 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted55:Covers boosted 40 33 78 47:=
  byIndex 40 uboosted53 uboosted54
private theorem uboosted56:Covers boosted 1 33 78 47:=
  byTotal 39 uboosted52 uboosted55
private theorem uboosted57:Covers boosted 1 48 20 51:=
  checked 268 208937734755436781 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted58:Covers boosted 1 52 20 55:=
  checked 271 249280923598200875 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted59:Covers boosted 1 48 20 55:=
  byIndex 51 uboosted57 uboosted58
private theorem uboosted60:Covers boosted 21 48 39 55:=
  checked 271 249280923598200875 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted61:Covers boosted 1 48 39 55:=
  byTotal 20 uboosted59 uboosted60
private theorem uboosted62:Covers boosted 1 56 10 62:=
  empty_tile (by decide)
private theorem uboosted63:Covers boosted 11 56 20 59:=
  checked 274 294095619230343614 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted64:Covers boosted 11 60 15 62:=
  empty_tile (by decide)
private theorem uboosted65:Covers boosted 16 60 20 62:=
  empty_tile (by decide)
private theorem uboosted66:Covers boosted 11 60 20 62:=
  byTotal 15 uboosted64 uboosted65
private theorem uboosted67:Covers boosted 11 56 20 62:=
  byIndex 59 uboosted63 uboosted66
private theorem uboosted68:Covers boosted 1 56 20 62:=
  byTotal 10 uboosted62 uboosted67
private theorem uboosted69:Covers boosted 21 56 39 59:=
  checked 275 292943824592886690 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted70:Covers boosted 21 60 39 62:=
  empty_tile (by decide)
private theorem uboosted71:Covers boosted 21 56 39 62:=
  byIndex 59 uboosted69 uboosted70
private theorem uboosted72:Covers boosted 1 56 39 62:=
  byTotal 20 uboosted68 uboosted71
private theorem uboosted73:Covers boosted 1 48 39 62:=
  byIndex 55 uboosted61 uboosted72
private theorem uboosted74:Covers boosted 40 48 59 55:=
  checked 273 256338717342096365 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted75:Covers boosted 60 48 78 51:=
  checked 275 283340970806535963 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted76:Covers boosted 60 52 78 55:=
  empty_tile (by decide)
private theorem uboosted77:Covers boosted 60 48 78 55:=
  byIndex 51 uboosted75 uboosted76
private theorem uboosted78:Covers boosted 40 48 78 55:=
  byTotal 59 uboosted74 uboosted77
private theorem uboosted79:Covers boosted 40 56 78 62:=
  empty_tile (by decide)
private theorem uboosted80:Covers boosted 40 48 78 62:=
  byIndex 55 uboosted78 uboosted79
private theorem uboosted81:Covers boosted 1 48 78 62:=
  byTotal 39 uboosted73 uboosted80
private theorem uboosted82:Covers boosted 1 33 78 62:=
  byIndex 47 uboosted56 uboosted81
private theorem uboosted83:Covers boosted 79 33 98 40:=
  checked 268 208200389211438916 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted84:Covers boosted 99 33 117 36:=
  checked 271 202325975935669859 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted85:Covers boosted 99 37 108 40:=
  checked 273 223400903076267067 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted86:Covers boosted 109 37 117 38:=
  checked 274 207461920080755648 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted87:Covers boosted 109 39 117 40:=
  checked 275 238917979821035135 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted88:Covers boosted 109 37 117 40:=
  byIndex 38 uboosted86 uboosted87
private theorem uboosted89:Covers boosted 99 37 117 40:=
  byTotal 108 uboosted85 uboosted88
private theorem uboosted90:Covers boosted 99 33 117 40:=
  byIndex 36 uboosted84 uboosted89
private theorem uboosted91:Covers boosted 79 33 117 40:=
  byTotal 98 uboosted83 uboosted90
private theorem uboosted92:Covers boosted 79 41 88 47:=
  checked 273 252179379707174880 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted93:Covers boosted 89 41 98 44:=
  checked 274 240569637300312505 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted94:Covers boosted 89 45 98 47:=
  empty_tile (by decide)
private theorem uboosted95:Covers boosted 89 41 98 47:=
  byIndex 44 uboosted93 uboosted94
private theorem uboosted96:Covers boosted 79 41 98 47:=
  byTotal 88 uboosted92 uboosted95
private theorem uboosted97:Covers boosted 99 41 108 42:=
  checked 275 253917004129620223 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted98:Covers boosted 99 43 108 44:=
  empty_tile (by decide)
private theorem uboosted99:Covers boosted 99 41 108 44:=
  byIndex 42 uboosted97 uboosted98
private theorem uboosted100:Covers boosted 109 41 117 44:=
  empty_tile (by decide)
private theorem uboosted101:Covers boosted 99 41 117 44:=
  byTotal 108 uboosted99 uboosted100
private theorem uboosted102:Covers boosted 99 45 117 47:=
  empty_tile (by decide)
private theorem uboosted103:Covers boosted 99 41 117 47:=
  byIndex 44 uboosted101 uboosted102
private theorem uboosted104:Covers boosted 79 41 117 47:=
  byTotal 98 uboosted96 uboosted103
private theorem uboosted105:Covers boosted 79 33 117 47:=
  byIndex 40 uboosted91 uboosted104
private theorem uboosted106:Covers boosted 118 33 127 34:=
  checked 273 185188282354912245 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted107:Covers boosted 118 35 127 36:=
  checked 274 216057915881906544 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted108:Covers boosted 118 33 127 36:=
  byIndex 34 uboosted106 uboosted107
private theorem uboosted109:Covers boosted 128 33 137 34:=
  checked 274 198307064808359823 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted110:Covers boosted 128 35 130 36:=
  checked 275 220022405537982539 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted111:Covers boosted 131 35 132 36:=
  checked 276 222349572715677960 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted112:Covers boosted 128 35 132 36:=
  byTotal 130 uboosted110 uboosted111
private theorem uboosted113:Covers boosted 133 35 135 35:=
  checked 276 197874972589742875 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted114:Covers boosted 133 36 135 36:=
  empty_tile (by decide)
private theorem uboosted115:Covers boosted 133 35 135 36:=
  byIndex 35 uboosted113 uboosted114
private theorem uboosted116:Covers boosted 136 35 137 35:=
  checked 276 200680097743667593 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted117:Covers boosted 136 36 137 36:=
  empty_tile (by decide)
private theorem uboosted118:Covers boosted 136 35 137 36:=
  byIndex 35 uboosted116 uboosted117
private theorem uboosted119:Covers boosted 133 35 137 36:=
  byTotal 135 uboosted115 uboosted118
private theorem uboosted120:Covers boosted 128 35 137 36:=
  byTotal 132 uboosted112 uboosted119
private theorem uboosted121:Covers boosted 128 33 137 36:=
  byIndex 34 uboosted109 uboosted120
private theorem uboosted122:Covers boosted 118 33 137 36:=
  byTotal 127 uboosted108 uboosted121
private theorem uboosted123:Covers boosted 118 37 127 38:=
  checked 275 223334554059773217 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted124:Covers boosted 118 39 127 40:=
  empty_tile (by decide)
private theorem uboosted125:Covers boosted 118 37 127 40:=
  byIndex 38 uboosted123 uboosted124
private theorem uboosted126:Covers boosted 128 37 137 40:=
  empty_tile (by decide)
private theorem uboosted127:Covers boosted 118 37 137 40:=
  byTotal 127 uboosted125 uboosted126
private theorem uboosted128:Covers boosted 118 33 137 40:=
  byIndex 36 uboosted122 uboosted127
private theorem uboosted129:Covers boosted 138 33 142 34:=
  checked 275 204413507926807496 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted130:Covers boosted 143 33 145 34:=
  checked 276 207718997272646645 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted131:Covers boosted 146 33 147 33:=
  checked 276 206233809753286952 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted132:Covers boosted 146 34 147 34:=
  empty_tile (by decide)
private theorem uboosted133:Covers boosted 146 33 147 34:=
  byIndex 33 uboosted131 uboosted132
private theorem uboosted134:Covers boosted 143 33 147 34:=
  byTotal 145 uboosted130 uboosted133
private theorem uboosted135:Covers boosted 138 33 147 34:=
  byTotal 142 uboosted129 uboosted134
private theorem uboosted136:Covers boosted 138 35 147 36:=
  empty_tile (by decide)
private theorem uboosted137:Covers boosted 138 33 147 36:=
  byIndex 34 uboosted135 uboosted136
private theorem uboosted138:Covers boosted 148 33 156 36:=
  empty_tile (by decide)
private theorem uboosted139:Covers boosted 138 33 156 36:=
  byTotal 147 uboosted137 uboosted138
private theorem uboosted140:Covers boosted 138 37 156 40:=
  empty_tile (by decide)
private theorem uboosted141:Covers boosted 138 33 156 40:=
  byIndex 36 uboosted139 uboosted140
private theorem uboosted142:Covers boosted 118 33 156 40:=
  byTotal 137 uboosted128 uboosted141
private theorem uboosted143:Covers boosted 118 41 156 47:=
  empty_tile (by decide)
private theorem uboosted144:Covers boosted 118 33 156 47:=
  byIndex 40 uboosted142 uboosted143
private theorem uboosted145:Covers boosted 79 33 156 47:=
  byTotal 117 uboosted105 uboosted144
private theorem uboosted146:Covers boosted 79 48 156 62:=
  empty_tile (by decide)
private theorem uboosted147:Covers boosted 79 33 156 62:=
  byIndex 47 uboosted145 uboosted146
private theorem uboosted148:Covers boosted 1 33 156 62:=
  byTotal 78 uboosted82 uboosted147
private theorem uboosted149:Covers boosted 1 3 156 62:=
  byIndex 32 uboosted51 uboosted148
private theorem uboosted150:Covers boosted 157 3 176 6:=
  checked 254 8640534309676691 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted151:Covers boosted 157 7 176 10:=
  checked 259 20473437377550251 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted152:Covers boosted 157 3 176 10:=
  byIndex 6 uboosted150 uboosted151
private theorem uboosted153:Covers boosted 177 3 195 6:=
  checked 259 9366168934262262 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted154:Covers boosted 177 7 195 10:=
  checked 263 22287836503176769 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted155:Covers boosted 177 3 195 10:=
  byIndex 6 uboosted153 uboosted154
private theorem uboosted156:Covers boosted 157 3 195 10:=
  byTotal 176 uboosted152 uboosted155
private theorem uboosted157:Covers boosted 157 11 195 17:=
  checked 263 63155343791834036 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted158:Covers boosted 157 3 195 17:=
  byIndex 10 uboosted156 uboosted157
private theorem uboosted159:Covers boosted 196 3 215 6:=
  checked 263 10150215994555743 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted160:Covers boosted 196 7 215 10:=
  checked 267 24152404446493750 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted161:Covers boosted 196 3 215 10:=
  byIndex 6 uboosted159 uboosted160
private theorem uboosted162:Covers boosted 216 3 234 6:=
  checked 267 10861291826308153 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted163:Covers boosted 216 7 234 10:=
  checked 269 26058788821956346 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted164:Covers boosted 216 3 234 10:=
  byIndex 6 uboosted162 uboosted163
private theorem uboosted165:Covers boosted 196 3 234 10:=
  byTotal 215 uboosted161 uboosted164
private theorem uboosted166:Covers boosted 196 11 215 17:=
  checked 269 67833061069804436 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted167:Covers boosted 216 11 234 14:=
  checked 272 47449588163599640 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted168:Covers boosted 216 15 234 17:=
  checked 274 72264253230944378 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted169:Covers boosted 216 11 234 17:=
  byIndex 14 uboosted167 uboosted168
private theorem uboosted170:Covers boosted 196 11 234 17:=
  byTotal 215 uboosted166 uboosted169
private theorem uboosted171:Covers boosted 196 3 234 17:=
  byIndex 10 uboosted165 uboosted170
private theorem uboosted172:Covers boosted 157 3 234 17:=
  byTotal 195 uboosted158 uboosted171
private theorem uboosted173:Covers boosted 157 18 176 21:=
  checked 269 100861660427479228 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted174:Covers boosted 157 22 176 25:=
  checked 271 134765770081778563 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted175:Covers boosted 157 18 176 25:=
  byIndex 21 uboosted173 uboosted174
private theorem uboosted176:Covers boosted 177 18 195 21:=
  checked 271 110623065572158085 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted177:Covers boosted 177 22 186 23:=
  checked 274 110976840828503835 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted178:Covers boosted 177 24 186 25:=
  checked 275 139946455888581354 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted179:Covers boosted 177 22 186 25:=
  byIndex 23 uboosted177 uboosted178
private theorem uboosted180:Covers boosted 187 22 195 23:=
  checked 275 115773908186926041 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted181:Covers boosted 187 24 195 25:=
  checked 276 145978046157363559 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted182:Covers boosted 187 22 195 25:=
  byIndex 23 uboosted180 uboosted181
private theorem uboosted183:Covers boosted 177 22 195 25:=
  byTotal 186 uboosted179 uboosted182
private theorem uboosted184:Covers boosted 177 18 195 25:=
  byIndex 21 uboosted176 uboosted183
private theorem uboosted185:Covers boosted 157 18 195 25:=
  byTotal 176 uboosted175 uboosted184
private theorem uboosted186:Covers boosted 157 26 166 29:=
  checked 274 163106025407518773 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted187:Covers boosted 157 30 161 31:=
  checked 276 189532370214479352 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted188:Covers boosted 157 32 161 32:=
  empty_tile (by decide)
private theorem uboosted189:Covers boosted 157 30 161 32:=
  byIndex 31 uboosted187 uboosted188
private theorem uboosted190:Covers boosted 162 30 164 30:=
  checked 276 188702232336158366 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted191:Covers boosted 162 31 164 31:=
  empty_tile (by decide)
private theorem uboosted192:Covers boosted 162 30 164 31:=
  byIndex 30 uboosted190 uboosted191
private theorem uboosted193:Covers boosted 165 30 166 31:=
  empty_tile (by decide)
private theorem uboosted194:Covers boosted 162 30 166 31:=
  byTotal 164 uboosted192 uboosted193
private theorem uboosted195:Covers boosted 162 32 166 32:=
  empty_tile (by decide)
private theorem uboosted196:Covers boosted 162 30 166 32:=
  byIndex 31 uboosted194 uboosted195
private theorem uboosted197:Covers boosted 157 30 166 32:=
  byTotal 161 uboosted189 uboosted196
private theorem uboosted198:Covers boosted 157 26 166 32:=
  byIndex 29 uboosted186 uboosted197
private theorem uboosted199:Covers boosted 167 26 176 27:=
  checked 275 163788584950476971 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted200:Covers boosted 167 28 176 29:=
  checked 276 171263000176388142 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted201:Covers boosted 167 26 176 29:=
  byIndex 27 uboosted199 uboosted200
private theorem uboosted202:Covers boosted 167 30 176 32:=
  empty_tile (by decide)
private theorem uboosted203:Covers boosted 167 26 176 32:=
  byIndex 29 uboosted201 uboosted202
private theorem uboosted204:Covers boosted 157 26 176 32:=
  byTotal 166 uboosted198 uboosted203
private theorem uboosted205:Covers boosted 177 26 179 26:=
  checked 276 137906640367530503 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted206:Covers boosted 177 27 179 27:=
  checked 276 165836279512894374 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted207:Covers boosted 177 26 179 27:=
  byIndex 26 uboosted205 uboosted206
private theorem uboosted208:Covers boosted 180 26 181 26:=
  checked 276 139411914928936163 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted209:Covers boosted 180 27 181 27:=
  empty_tile (by decide)
private theorem uboosted210:Covers boosted 180 26 181 27:=
  byIndex 26 uboosted208 uboosted209
private theorem uboosted211:Covers boosted 177 26 181 27:=
  byTotal 179 uboosted207 uboosted210
private theorem uboosted212:Covers boosted 182 26 184 26:=
  checked 276 141669826771044652 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted213:Covers boosted 182 27 184 27:=
  empty_tile (by decide)
private theorem uboosted214:Covers boosted 182 26 184 27:=
  byIndex 26 uboosted212 uboosted213
private theorem uboosted215:Covers boosted 185 26 186 27:=
  empty_tile (by decide)
private theorem uboosted216:Covers boosted 182 26 186 27:=
  byTotal 184 uboosted214 uboosted215
private theorem uboosted217:Covers boosted 177 26 186 27:=
  byTotal 181 uboosted211 uboosted216
private theorem uboosted218:Covers boosted 177 28 186 29:=
  empty_tile (by decide)
private theorem uboosted219:Covers boosted 177 26 186 29:=
  byIndex 27 uboosted217 uboosted218
private theorem uboosted220:Covers boosted 187 26 195 29:=
  empty_tile (by decide)
private theorem uboosted221:Covers boosted 177 26 195 29:=
  byTotal 186 uboosted219 uboosted220
private theorem uboosted222:Covers boosted 177 30 195 32:=
  empty_tile (by decide)
private theorem uboosted223:Covers boosted 177 26 195 32:=
  byIndex 29 uboosted221 uboosted222
private theorem uboosted224:Covers boosted 157 26 195 32:=
  byTotal 176 uboosted204 uboosted223
private theorem uboosted225:Covers boosted 157 18 195 32:=
  byIndex 25 uboosted185 uboosted224
private theorem uboosted226:Covers boosted 196 18 205 19:=
  checked 274 87205331950111818 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted227:Covers boosted 196 20 205 21:=
  checked 275 114315085977665860 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted228:Covers boosted 196 18 205 21:=
  byIndex 19 uboosted226 uboosted227
private theorem uboosted229:Covers boosted 206 18 215 19:=
  checked 275 91028515878635242 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted230:Covers boosted 206 20 215 21:=
  checked 276 119313582637152486 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted231:Covers boosted 206 18 215 21:=
  byIndex 19 uboosted229 uboosted230
private theorem uboosted232:Covers boosted 196 18 215 21:=
  byTotal 205 uboosted228 uboosted231
private theorem uboosted233:Covers boosted 196 22 205 23:=
  checked 276 121112263695382793 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted234:Covers boosted 196 24 205 25:=
  empty_tile (by decide)
private theorem uboosted235:Covers boosted 196 22 205 25:=
  byIndex 23 uboosted233 uboosted234
private theorem uboosted236:Covers boosted 206 22 215 25:=
  empty_tile (by decide)
private theorem uboosted237:Covers boosted 196 22 215 25:=
  byTotal 205 uboosted235 uboosted236
private theorem uboosted238:Covers boosted 196 18 215 25:=
  byIndex 21 uboosted232 uboosted237
private theorem uboosted239:Covers boosted 216 18 225 19:=
  checked 276 94820402358819292 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted240:Covers boosted 216 20 225 21:=
  empty_tile (by decide)
private theorem uboosted241:Covers boosted 216 18 225 21:=
  byIndex 19 uboosted239 uboosted240
private theorem uboosted242:Covers boosted 226 18 234 21:=
  empty_tile (by decide)
private theorem uboosted243:Covers boosted 216 18 234 21:=
  byTotal 225 uboosted241 uboosted242
private theorem uboosted244:Covers boosted 216 22 234 25:=
  empty_tile (by decide)
private theorem uboosted245:Covers boosted 216 18 234 25:=
  byIndex 21 uboosted243 uboosted244
private theorem uboosted246:Covers boosted 196 18 234 25:=
  byTotal 215 uboosted238 uboosted245
private theorem uboosted247:Covers boosted 196 26 234 32:=
  empty_tile (by decide)
private theorem uboosted248:Covers boosted 196 18 234 32:=
  byIndex 25 uboosted246 uboosted247
private theorem uboosted249:Covers boosted 157 18 234 32:=
  byTotal 195 uboosted225 uboosted248
private theorem uboosted250:Covers boosted 157 3 234 32:=
  byIndex 17 uboosted172 uboosted249
private theorem uboosted251:Covers boosted 235 3 254 6:=
  checked 269 11690183342449958 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted252:Covers boosted 235 7 254 10:=
  checked 272 27928410331886181 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted253:Covers boosted 235 3 254 10:=
  byIndex 6 uboosted251 uboosted252
private theorem uboosted254:Covers boosted 255 3 273 6:=
  checked 272 12408610503950372 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted255:Covers boosted 255 7 273 10:=
  checked 274 29764397413753274 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted256:Covers boosted 255 3 273 10:=
  byIndex 6 uboosted254 uboosted255
private theorem uboosted257:Covers boosted 235 3 273 10:=
  byTotal 254 uboosted253 uboosted256
private theorem uboosted258:Covers boosted 235 11 244 14:=
  checked 274 49059937086319834 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted259:Covers boosted 235 15 244 17:=
  checked 276 74712748847029321 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted260:Covers boosted 235 11 244 17:=
  byIndex 14 uboosted258 uboosted259
private theorem uboosted261:Covers boosted 245 11 254 14:=
  checked 275 50849261931831398 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted262:Covers boosted 245 15 254 17:=
  empty_tile (by decide)
private theorem uboosted263:Covers boosted 245 11 254 17:=
  byIndex 14 uboosted261 uboosted262
private theorem uboosted264:Covers boosted 235 11 254 17:=
  byTotal 244 uboosted260 uboosted263
private theorem uboosted265:Covers boosted 255 11 273 14:=
  checked 276 54406230915483679 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted266:Covers boosted 255 15 273 17:=
  empty_tile (by decide)
private theorem uboosted267:Covers boosted 255 11 273 17:=
  byIndex 14 uboosted265 uboosted266
private theorem uboosted268:Covers boosted 235 11 273 17:=
  byTotal 254 uboosted264 uboosted267
private theorem uboosted269:Covers boosted 235 3 273 17:=
  byIndex 10 uboosted257 uboosted268
private theorem uboosted270:Covers boosted 274 3 293 6:=
  checked 274 13207661904491469 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted271:Covers boosted 274 7 293 10:=
  checked 276 31677996040987936 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted272:Covers boosted 274 3 293 10:=
  byIndex 6 uboosted270 uboosted271
private theorem uboosted273:Covers boosted 294 3 312 6:=
  checked 276 13948968084304507 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted274:Covers boosted 294 7 312 10:=
  empty_tile (by decide)
private theorem uboosted275:Covers boosted 294 3 312 10:=
  byIndex 6 uboosted273 uboosted274
private theorem uboosted276:Covers boosted 274 3 312 10:=
  byTotal 293 uboosted272 uboosted275
private theorem uboosted277:Covers boosted 274 11 312 17:=
  empty_tile (by decide)
private theorem uboosted278:Covers boosted 274 3 312 17:=
  byIndex 10 uboosted276 uboosted277
private theorem uboosted279:Covers boosted 235 3 312 17:=
  byTotal 273 uboosted269 uboosted278
private theorem uboosted280:Covers boosted 235 18 312 32:=
  empty_tile (by decide)
private theorem uboosted281:Covers boosted 235 3 312 32:=
  byIndex 17 uboosted279 uboosted280
private theorem uboosted282:Covers boosted 157 3 312 32:=
  byTotal 234 uboosted250 uboosted281
private theorem uboosted283:Covers boosted 157 33 312 62:=
  empty_tile (by decide)
private theorem uboosted284:Covers boosted 157 3 312 62:=
  byIndex 32 uboosted282 uboosted283
private theorem uboosted285:Covers boosted 1 3 312 62:=
  byTotal 156 uboosted149 uboosted284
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
  ⟨uboosted285,lboosted17⟩

private theorem ubooster1:Covers booster 1 3 11 6:=
  checked 14 13667599915651723 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster2:Covers booster 12 3 21 4:=
  checked 14 6267397036000472 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster3:Covers booster 12 5 21 6:=
  checked 74 3935144411586197 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster4:Covers booster 12 3 21 6:=
  byIndex 4 ubooster2 ubooster3
private theorem ubooster5:Covers booster 1 3 21 6:=
  byTotal 11 ubooster1 ubooster4
private theorem ubooster6:Covers booster 1 7 21 10:=
  checked 68 10636448896380471 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster7:Covers booster 1 3 21 10:=
  byIndex 6 ubooster5 ubooster6
private theorem ubooster8:Covers booster 22 3 41 10:=
  checked 74 18660088631873247 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster9:Covers booster 1 3 41 10:=
  byTotal 21 ubooster7 ubooster8
private theorem ubooster10:Covers booster 1 11 41 18:=
  checked 152 33542599257897291 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster11:Covers booster 1 3 41 18:=
  byIndex 10 ubooster9 ubooster10
private theorem ubooster12:Covers booster 42 3 82 10:=
  checked 154 16911026133477177 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster13:Covers booster 42 11 82 18:=
  checked 216 44587338064541144 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster14:Covers booster 42 3 82 18:=
  byIndex 10 ubooster12 ubooster13
private theorem ubooster15:Covers booster 1 3 82 18:=
  byTotal 41 ubooster11 ubooster14
private theorem ubooster16:Covers booster 1 19 41 34:=
  checked 215 84614370663748982 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster17:Covers booster 42 19 82 26:=
  checked 241 75333753101041127 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster18:Covers booster 42 27 82 34:=
  checked 255 132050842985367498 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster19:Covers booster 42 19 82 34:=
  byIndex 26 ubooster17 ubooster18
private theorem ubooster20:Covers booster 1 19 82 34:=
  byTotal 41 ubooster16 ubooster19
private theorem ubooster21:Covers booster 1 3 82 34:=
  byIndex 18 ubooster15 ubooster20
private theorem ubooster22:Covers booster 83 3 123 10:=
  checked 217 17430348070667590 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster23:Covers booster 83 11 123 18:=
  checked 242 58418198392321776 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster24:Covers booster 83 3 123 18:=
  byIndex 10 ubooster22 ubooster23
private theorem ubooster25:Covers booster 124 3 143 10:=
  checked 242 17956604121996153 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster26:Covers booster 144 3 163 10:=
  checked 250 19728363763020016 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster27:Covers booster 124 3 163 10:=
  byTotal 143 ubooster25 ubooster26
private theorem ubooster28:Covers booster 124 11 163 18:=
  checked 256 72356881071162977 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster29:Covers booster 124 3 163 18:=
  byIndex 10 ubooster27 ubooster28
private theorem ubooster30:Covers booster 83 3 163 18:=
  byTotal 123 ubooster24 ubooster29
private theorem ubooster31:Covers booster 83 19 123 26:=
  checked 256 104069949043331949 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster32:Covers booster 83 27 103 34:=
  checked 264 157482942190876085 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster33:Covers booster 104 27 123 30:=
  checked 268 147750633260243139 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster34:Covers booster 104 31 123 34:=
  checked 270 181825979642906771 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster35:Covers booster 104 27 123 34:=
  byIndex 30 ubooster33 ubooster34
private theorem ubooster36:Covers booster 83 27 123 34:=
  byTotal 103 ubooster32 ubooster35
private theorem ubooster37:Covers booster 83 19 123 34:=
  byIndex 26 ubooster31 ubooster36
private theorem ubooster38:Covers booster 124 19 143 26:=
  checked 265 115925952807461892 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster39:Covers booster 144 19 163 22:=
  checked 268 96944265158335040 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster40:Covers booster 144 23 163 26:=
  checked 270 128976587355990491 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster41:Covers booster 144 19 163 26:=
  byIndex 22 ubooster39 ubooster40
private theorem ubooster42:Covers booster 124 19 163 26:=
  byTotal 143 ubooster38 ubooster41
private theorem ubooster43:Covers booster 124 27 143 30:=
  checked 270 169380682709462741 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster44:Covers booster 124 31 143 34:=
  checked 273 207465393773972737 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster45:Covers booster 124 27 143 34:=
  byIndex 30 ubooster43 ubooster44
private theorem ubooster46:Covers booster 144 27 153 30:=
  checked 273 178598886013962498 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster47:Covers booster 154 27 163 28:=
  checked 274 156433086004134687 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster48:Covers booster 154 29 163 30:=
  checked 275 188345858708928269 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster49:Covers booster 154 27 163 30:=
  byIndex 28 ubooster47 ubooster48
private theorem ubooster50:Covers booster 144 27 163 30:=
  byTotal 153 ubooster46 ubooster49
private theorem ubooster51:Covers booster 144 31 153 32:=
  checked 275 185140471961893906 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster52:Covers booster 144 33 153 34:=
  checked 276 218722074715216337 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster53:Covers booster 144 31 153 34:=
  byIndex 32 ubooster51 ubooster52
private theorem ubooster54:Covers booster 154 31 163 32:=
  checked 276 196032484468455472 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster55:Covers booster 154 33 156 34:=
  checked 277 221955679033113740 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster56:Covers booster 157 33 158 33:=
  checked 277 220178461575306946 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster57:Covers booster 157 34 158 34:=
  empty_tile (by decide)
private theorem ubooster58:Covers booster 157 33 158 34:=
  byIndex 33 ubooster56 ubooster57
private theorem ubooster59:Covers booster 154 33 158 34:=
  byTotal 156 ubooster55 ubooster58
private theorem ubooster60:Covers booster 159 33 160 33:=
  checked 277 222863969478718933 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster61:Covers booster 161 33 161 33:=
  empty_tile (by decide)
private theorem ubooster62:Covers booster 159 33 161 33:=
  byTotal 160 ubooster60 ubooster61
private theorem ubooster63:Covers booster 159 34 161 34:=
  empty_tile (by decide)
private theorem ubooster64:Covers booster 159 33 161 34:=
  byIndex 33 ubooster62 ubooster63
private theorem ubooster65:Covers booster 162 33 163 34:=
  empty_tile (by decide)
private theorem ubooster66:Covers booster 159 33 163 34:=
  byTotal 161 ubooster64 ubooster65
private theorem ubooster67:Covers booster 154 33 163 34:=
  byTotal 158 ubooster59 ubooster66
private theorem ubooster68:Covers booster 154 31 163 34:=
  byIndex 32 ubooster54 ubooster67
private theorem ubooster69:Covers booster 144 31 163 34:=
  byTotal 153 ubooster53 ubooster68
private theorem ubooster70:Covers booster 144 27 163 34:=
  byIndex 30 ubooster50 ubooster69
private theorem ubooster71:Covers booster 124 27 163 34:=
  byTotal 143 ubooster45 ubooster70
private theorem ubooster72:Covers booster 124 19 163 34:=
  byIndex 26 ubooster42 ubooster71
private theorem ubooster73:Covers booster 83 19 163 34:=
  byTotal 123 ubooster37 ubooster72
private theorem ubooster74:Covers booster 83 3 163 34:=
  byIndex 18 ubooster30 ubooster73
private theorem ubooster75:Covers booster 1 3 163 34:=
  byTotal 82 ubooster21 ubooster74
private theorem ubooster76:Covers booster 1 35 41 42:=
  checked 255 123706416716785887 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster77:Covers booster 1 43 41 50:=
  checked 264 184661721613017872 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster78:Covers booster 1 35 41 50:=
  byIndex 42 ubooster76 ubooster77
private theorem ubooster79:Covers booster 42 35 82 42:=
  checked 264 205897708248049520 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster80:Covers booster 42 43 82 50:=
  checked 270 273700693484411414 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster81:Covers booster 42 35 82 50:=
  byIndex 42 ubooster79 ubooster80
private theorem ubooster82:Covers booster 1 35 82 50:=
  byTotal 41 ubooster78 ubooster81
private theorem ubooster83:Covers booster 1 51 21 54:=
  checked 270 245730381906962835 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster84:Covers booster 1 55 21 58:=
  checked 273 290257541088569135 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster85:Covers booster 1 51 21 58:=
  byIndex 54 ubooster83 ubooster84
private theorem ubooster86:Covers booster 22 51 41 58:=
  checked 273 290257541088569135 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster87:Covers booster 1 51 41 58:=
  byTotal 21 ubooster85 ubooster86
private theorem ubooster88:Covers booster 1 59 11 65:=
  empty_tile (by decide)
private theorem ubooster89:Covers booster 12 59 21 60:=
  checked 276 328480110138773991 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster90:Covers booster 12 61 21 62:=
  checked 276 339417135637107193 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster91:Covers booster 12 59 21 62:=
  byIndex 60 ubooster89 ubooster90
private theorem ubooster92:Covers booster 12 63 21 65:=
  empty_tile (by decide)
private theorem ubooster93:Covers booster 12 59 21 65:=
  byIndex 62 ubooster91 ubooster92
private theorem ubooster94:Covers booster 1 59 21 65:=
  byTotal 11 ubooster88 ubooster93
private theorem ubooster95:Covers booster 22 59 31 62:=
  checked 276 339417135637107193 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster96:Covers booster 22 63 31 65:=
  empty_tile (by decide)
private theorem ubooster97:Covers booster 22 59 31 65:=
  byIndex 62 ubooster95 ubooster96
private theorem ubooster98:Covers booster 32 59 41 65:=
  empty_tile (by decide)
private theorem ubooster99:Covers booster 22 59 41 65:=
  byTotal 31 ubooster97 ubooster98
private theorem ubooster100:Covers booster 1 59 41 65:=
  byTotal 21 ubooster94 ubooster99
private theorem ubooster101:Covers booster 1 51 41 65:=
  byIndex 58 ubooster87 ubooster100
private theorem ubooster102:Covers booster 42 51 62 58:=
  checked 275 297951374707332016 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster103:Covers booster 63 51 82 54:=
  checked 277 331743939468532882 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster104:Covers booster 63 55 82 58:=
  empty_tile (by decide)
private theorem ubooster105:Covers booster 63 51 82 58:=
  byIndex 54 ubooster103 ubooster104
private theorem ubooster106:Covers booster 42 51 82 58:=
  byTotal 62 ubooster102 ubooster105
private theorem ubooster107:Covers booster 42 59 82 65:=
  empty_tile (by decide)
private theorem ubooster108:Covers booster 42 51 82 65:=
  byIndex 58 ubooster106 ubooster107
private theorem ubooster109:Covers booster 1 51 82 65:=
  byTotal 41 ubooster101 ubooster108
private theorem ubooster110:Covers booster 1 35 82 65:=
  byIndex 50 ubooster82 ubooster109
private theorem ubooster111:Covers booster 83 35 103 38:=
  checked 270 186982904013759611 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster112:Covers booster 83 39 103 42:=
  checked 273 244911565414482787 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster113:Covers booster 83 35 103 42:=
  byIndex 38 ubooster111 ubooster112
private theorem ubooster114:Covers booster 104 35 123 38:=
  checked 273 218406478697016042 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster115:Covers booster 104 39 113 40:=
  checked 275 231226240928298956 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster116:Covers booster 104 41 113 42:=
  checked 276 263823313095052232 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster117:Covers booster 104 39 113 42:=
  byIndex 40 ubooster115 ubooster116
private theorem ubooster118:Covers booster 114 39 123 40:=
  checked 276 249453712957285824 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster119:Covers booster 114 41 118 42:=
  checked 277 273648688320148972 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster120:Covers booster 119 41 121 41:=
  checked 277 248859781768054562 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster121:Covers booster 119 42 121 42:=
  empty_tile (by decide)
private theorem ubooster122:Covers booster 119 41 121 42:=
  byIndex 41 ubooster120 ubooster121
private theorem ubooster123:Covers booster 122 41 123 42:=
  empty_tile (by decide)
private theorem ubooster124:Covers booster 119 41 123 42:=
  byTotal 121 ubooster122 ubooster123
private theorem ubooster125:Covers booster 114 41 123 42:=
  byTotal 118 ubooster119 ubooster124
private theorem ubooster126:Covers booster 114 39 123 42:=
  byIndex 40 ubooster118 ubooster125
private theorem ubooster127:Covers booster 104 39 123 42:=
  byTotal 113 ubooster117 ubooster126
private theorem ubooster128:Covers booster 104 35 123 42:=
  byIndex 38 ubooster114 ubooster127
private theorem ubooster129:Covers booster 83 35 123 42:=
  byTotal 103 ubooster113 ubooster128
private theorem ubooster130:Covers booster 83 43 103 46:=
  checked 275 284743599262991386 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster131:Covers booster 83 47 93 50:=
  checked 277 298275239119282569 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster132:Covers booster 94 47 103 50:=
  empty_tile (by decide)
private theorem ubooster133:Covers booster 83 47 103 50:=
  byTotal 93 ubooster131 ubooster132
private theorem ubooster134:Covers booster 83 43 103 50:=
  byIndex 46 ubooster130 ubooster133
private theorem ubooster135:Covers booster 104 43 113 44:=
  checked 277 271366766859964294 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster136:Covers booster 104 45 113 46:=
  empty_tile (by decide)
private theorem ubooster137:Covers booster 104 43 113 46:=
  byIndex 44 ubooster135 ubooster136
private theorem ubooster138:Covers booster 114 43 123 46:=
  empty_tile (by decide)
private theorem ubooster139:Covers booster 104 43 123 46:=
  byTotal 113 ubooster137 ubooster138
private theorem ubooster140:Covers booster 104 47 123 50:=
  empty_tile (by decide)
private theorem ubooster141:Covers booster 104 43 123 50:=
  byIndex 46 ubooster139 ubooster140
private theorem ubooster142:Covers booster 83 43 123 50:=
  byTotal 103 ubooster134 ubooster141
private theorem ubooster143:Covers booster 83 35 123 50:=
  byIndex 42 ubooster129 ubooster142
private theorem ubooster144:Covers booster 124 35 133 38:=
  checked 275 233357847025584311 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster145:Covers booster 134 35 138 36:=
  checked 276 231976350908026477 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster146:Covers booster 139 35 141 35:=
  checked 276 206290348051517029 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster147:Covers booster 139 36 141 36:=
  checked 277 235843034890072232 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster148:Covers booster 139 35 141 36:=
  byIndex 35 ubooster146 ubooster147
private theorem ubooster149:Covers booster 142 35 143 35:=
  checked 276 209095473205441747 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster150:Covers booster 142 36 143 36:=
  checked 277 239038982331650405 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster151:Covers booster 142 35 143 36:=
  byIndex 35 ubooster149 ubooster150
private theorem ubooster152:Covers booster 139 35 143 36:=
  byTotal 141 ubooster148 ubooster151
private theorem ubooster153:Covers booster 134 35 143 36:=
  byTotal 138 ubooster145 ubooster152
private theorem ubooster154:Covers booster 134 37 143 38:=
  checked 277 248064684784699371 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster155:Covers booster 134 35 143 38:=
  byIndex 36 ubooster153 ubooster154
private theorem ubooster156:Covers booster 124 35 143 38:=
  byTotal 133 ubooster144 ubooster155
private theorem ubooster157:Covers booster 124 39 128 40:=
  checked 277 257996083203331687 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster158:Covers booster 129 39 131 39:=
  checked 277 259182838742443836 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster159:Covers booster 129 40 131 40:=
  empty_tile (by decide)
private theorem ubooster160:Covers booster 129 39 131 40:=
  byIndex 39 ubooster158 ubooster159
private theorem ubooster161:Covers booster 132 39 133 40:=
  empty_tile (by decide)
private theorem ubooster162:Covers booster 129 39 133 40:=
  byTotal 131 ubooster160 ubooster161
private theorem ubooster163:Covers booster 124 39 133 40:=
  byTotal 128 ubooster157 ubooster162
private theorem ubooster164:Covers booster 124 41 133 42:=
  empty_tile (by decide)
private theorem ubooster165:Covers booster 124 39 133 42:=
  byIndex 40 ubooster163 ubooster164
private theorem ubooster166:Covers booster 134 39 143 42:=
  empty_tile (by decide)
private theorem ubooster167:Covers booster 124 39 143 42:=
  byTotal 133 ubooster165 ubooster166
private theorem ubooster168:Covers booster 124 35 143 42:=
  byIndex 38 ubooster156 ubooster167
private theorem ubooster169:Covers booster 144 35 146 35:=
  checked 277 212449500706669414 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster170:Covers booster 144 36 145 36:=
  checked 277 242234929773228577 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster171:Covers booster 146 36 146 36:=
  empty_tile (by decide)
private theorem ubooster172:Covers booster 144 36 146 36:=
  byTotal 145 ubooster170 ubooster171
private theorem ubooster173:Covers booster 144 35 146 36:=
  byIndex 35 ubooster169 ubooster172
private theorem ubooster174:Covers booster 147 35 148 35:=
  checked 277 215243281444202035 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster175:Covers booster 147 36 148 36:=
  empty_tile (by decide)
private theorem ubooster176:Covers booster 147 35 148 36:=
  byIndex 35 ubooster174 ubooster175
private theorem ubooster177:Covers booster 144 35 148 36:=
  byTotal 146 ubooster173 ubooster176
private theorem ubooster178:Covers booster 149 35 151 35:=
  checked 277 219433952550500968 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster179:Covers booster 149 36 151 36:=
  empty_tile (by decide)
private theorem ubooster180:Covers booster 149 35 151 36:=
  byIndex 35 ubooster178 ubooster179
private theorem ubooster181:Covers booster 152 35 153 36:=
  empty_tile (by decide)
private theorem ubooster182:Covers booster 149 35 153 36:=
  byTotal 151 ubooster180 ubooster181
private theorem ubooster183:Covers booster 144 35 153 36:=
  byTotal 148 ubooster177 ubooster182
private theorem ubooster184:Covers booster 144 37 153 38:=
  empty_tile (by decide)
private theorem ubooster185:Covers booster 144 35 153 38:=
  byIndex 36 ubooster183 ubooster184
private theorem ubooster186:Covers booster 154 35 163 38:=
  empty_tile (by decide)
private theorem ubooster187:Covers booster 144 35 163 38:=
  byTotal 153 ubooster185 ubooster186
private theorem ubooster188:Covers booster 144 39 163 42:=
  empty_tile (by decide)
private theorem ubooster189:Covers booster 144 35 163 42:=
  byIndex 38 ubooster187 ubooster188
private theorem ubooster190:Covers booster 124 35 163 42:=
  byTotal 143 ubooster168 ubooster189
private theorem ubooster191:Covers booster 124 43 163 50:=
  empty_tile (by decide)
private theorem ubooster192:Covers booster 124 35 163 50:=
  byIndex 42 ubooster190 ubooster191
private theorem ubooster193:Covers booster 83 35 163 50:=
  byTotal 123 ubooster143 ubooster192
private theorem ubooster194:Covers booster 83 51 163 65:=
  empty_tile (by decide)
private theorem ubooster195:Covers booster 83 35 163 65:=
  byIndex 50 ubooster193 ubooster194
private theorem ubooster196:Covers booster 1 35 163 65:=
  byTotal 82 ubooster110 ubooster195
private theorem ubooster197:Covers booster 1 3 163 65:=
  byIndex 34 ubooster75 ubooster196
private theorem ubooster198:Covers booster 164 3 184 6:=
  checked 256 8954078054427892 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster199:Covers booster 164 7 184 10:=
  checked 261 21216537807994570 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster200:Covers booster 164 3 184 10:=
  byIndex 6 ubooster198 ubooster199
private theorem ubooster201:Covers booster 185 3 204 6:=
  checked 261 9714086064948177 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster202:Covers booster 185 7 204 10:=
  checked 265 23115389667174887 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster203:Covers booster 185 3 204 10:=
  byIndex 6 ubooster201 ubooster202
private theorem ubooster204:Covers booster 164 3 204 10:=
  byTotal 184 ubooster200 ubooster203
private theorem ubooster205:Covers booster 164 11 184 14:=
  checked 265 38485621435439088 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster206:Covers booster 164 15 184 18:=
  checked 268 77478122916557327 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster207:Covers booster 164 11 184 18:=
  byIndex 14 ubooster205 ubooster206
private theorem ubooster208:Covers booster 185 11 204 14:=
  checked 268 42099815497969985 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster209:Covers booster 185 15 204 18:=
  checked 271 84713660635387259 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster210:Covers booster 185 11 204 18:=
  byIndex 14 ubooster208 ubooster209
private theorem ubooster211:Covers booster 164 11 204 18:=
  byTotal 184 ubooster207 ubooster210
private theorem ubooster212:Covers booster 164 3 204 18:=
  byIndex 10 ubooster204 ubooster211
private theorem ubooster213:Covers booster 205 3 224 6:=
  checked 265 10485455074888079 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster214:Covers booster 205 7 224 10:=
  checked 268 25053946433773305 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster215:Covers booster 205 3 224 10:=
  byIndex 6 ubooster213 ubooster214
private theorem ubooster216:Covers booster 225 3 244 6:=
  checked 268 11277481216112246 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster217:Covers booster 225 7 244 10:=
  checked 271 26943942466317648 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster218:Covers booster 225 3 244 10:=
  byIndex 6 ubooster216 ubooster217
private theorem ubooster219:Covers booster 205 3 244 10:=
  byTotal 224 ubooster215 ubooster218
private theorem ubooster220:Covers booster 205 11 224 14:=
  checked 271 45623586387056931 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster221:Covers booster 205 15 224 18:=
  checked 273 92144732777751005 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster222:Covers booster 205 11 224 18:=
  byIndex 14 ubooster220 ubooster221
private theorem ubooster223:Covers booster 225 11 244 14:=
  checked 273 49260491009632284 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster224:Covers booster 225 15 244 18:=
  checked 275 99453772923025402 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster225:Covers booster 225 11 244 18:=
  byIndex 14 ubooster223 ubooster224
private theorem ubooster226:Covers booster 205 11 244 18:=
  byTotal 224 ubooster222 ubooster225
private theorem ubooster227:Covers booster 205 3 244 18:=
  byIndex 10 ubooster219 ubooster226
private theorem ubooster228:Covers booster 164 3 244 18:=
  byTotal 204 ubooster212 ubooster227
private theorem ubooster229:Covers booster 164 19 184 22:=
  checked 270 108270438327026429 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster230:Covers booster 164 23 184 26:=
  checked 273 143403187127512904 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster231:Covers booster 164 19 184 26:=
  byIndex 22 ubooster229 ubooster230
private theorem ubooster232:Covers booster 185 19 204 22:=
  checked 273 118352037041301259 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster233:Covers booster 185 23 194 26:=
  checked 275 149800396277316224 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster234:Covers booster 195 23 204 24:=
  checked 276 148425487722720005 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster235:Covers booster 195 25 204 26:=
  checked 277 156092351318290305 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster236:Covers booster 195 23 204 26:=
  byIndex 24 ubooster234 ubooster235
private theorem ubooster237:Covers booster 185 23 204 26:=
  byTotal 194 ubooster233 ubooster236
private theorem ubooster238:Covers booster 185 19 204 26:=
  byIndex 22 ubooster232 ubooster237
private theorem ubooster239:Covers booster 164 19 204 26:=
  byTotal 184 ubooster231 ubooster238
private theorem ubooster240:Covers booster 164 27 169 28:=
  checked 275 161372359898226655 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster241:Covers booster 164 29 169 30:=
  checked 276 194273400745988453 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster242:Covers booster 164 27 169 30:=
  byIndex 28 ubooster240 ubooster241
private theorem ubooster243:Covers booster 170 27 174 28:=
  checked 275 166015046054938699 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster244:Covers booster 170 29 172 29:=
  checked 276 167475016578553353 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster245:Covers booster 170 30 172 30:=
  checked 277 196823215230741734 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster246:Covers booster 170 29 172 30:=
  byIndex 29 ubooster244 ubooster245
private theorem ubooster247:Covers booster 173 29 174 29:=
  checked 277 168689067508197562 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster248:Covers booster 173 30 174 30:=
  checked 277 199042669632090235 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster249:Covers booster 173 29 174 30:=
  byIndex 29 ubooster247 ubooster248
private theorem ubooster250:Covers booster 170 29 174 30:=
  byTotal 172 ubooster246 ubooster249
private theorem ubooster251:Covers booster 170 27 174 30:=
  byIndex 28 ubooster243 ubooster250
private theorem ubooster252:Covers booster 164 27 174 30:=
  byTotal 169 ubooster242 ubooster251
private theorem ubooster253:Covers booster 175 27 184 28:=
  checked 276 174593982759765913 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster254:Covers booster 175 29 177 29:=
  checked 277 171518566471724952 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster255:Covers booster 175 30 177 30:=
  checked 277 202371851234112987 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster256:Covers booster 175 29 177 30:=
  byIndex 29 ubooster254 ubooster255
private theorem ubooster257:Covers booster 178 29 179 29:=
  checked 277 173404899114076546 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster258:Covers booster 178 30 179 30:=
  empty_tile (by decide)
private theorem ubooster259:Covers booster 178 29 179 30:=
  byIndex 29 ubooster257 ubooster258
private theorem ubooster260:Covers booster 175 29 179 30:=
  byTotal 177 ubooster256 ubooster259
private theorem ubooster261:Covers booster 180 29 182 29:=
  checked 277 176234398077603936 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster262:Covers booster 180 30 182 30:=
  empty_tile (by decide)
private theorem ubooster263:Covers booster 180 29 182 30:=
  byIndex 29 ubooster261 ubooster262
private theorem ubooster264:Covers booster 183 29 184 30:=
  empty_tile (by decide)
private theorem ubooster265:Covers booster 180 29 184 30:=
  byTotal 182 ubooster263 ubooster264
private theorem ubooster266:Covers booster 175 29 184 30:=
  byTotal 179 ubooster260 ubooster265
private theorem ubooster267:Covers booster 175 27 184 30:=
  byIndex 28 ubooster253 ubooster266
private theorem ubooster268:Covers booster 164 27 184 30:=
  byTotal 174 ubooster252 ubooster267
private theorem ubooster269:Covers booster 164 31 169 32:=
  checked 277 202200086367479039 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster270:Covers booster 164 33 169 34:=
  empty_tile (by decide)
private theorem ubooster271:Covers booster 164 31 169 34:=
  byIndex 32 ubooster269 ubooster270
private theorem ubooster272:Covers booster 170 31 174 32:=
  checked 277 207994745547205935 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster273:Covers booster 170 33 174 34:=
  empty_tile (by decide)
private theorem ubooster274:Covers booster 170 31 174 34:=
  byIndex 32 ubooster272 ubooster273
private theorem ubooster275:Covers booster 164 31 174 34:=
  byTotal 169 ubooster271 ubooster274
private theorem ubooster276:Covers booster 175 31 184 34:=
  empty_tile (by decide)
private theorem ubooster277:Covers booster 164 31 184 34:=
  byTotal 174 ubooster275 ubooster276
private theorem ubooster278:Covers booster 164 27 184 34:=
  byIndex 30 ubooster268 ubooster277
private theorem ubooster279:Covers booster 185 27 189 28:=
  checked 277 178497853087639502 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster280:Covers booster 190 27 192 28:=
  checked 277 181260942770943983 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster281:Covers booster 193 27 194 28:=
  empty_tile (by decide)
private theorem ubooster282:Covers booster 190 27 194 28:=
  byTotal 192 ubooster280 ubooster281
private theorem ubooster283:Covers booster 185 27 194 28:=
  byTotal 189 ubooster279 ubooster282
private theorem ubooster284:Covers booster 185 29 194 30:=
  empty_tile (by decide)
private theorem ubooster285:Covers booster 185 27 194 30:=
  byIndex 28 ubooster283 ubooster284
private theorem ubooster286:Covers booster 195 27 204 30:=
  empty_tile (by decide)
private theorem ubooster287:Covers booster 185 27 204 30:=
  byTotal 194 ubooster285 ubooster286
private theorem ubooster288:Covers booster 185 31 204 34:=
  empty_tile (by decide)
private theorem ubooster289:Covers booster 185 27 204 34:=
  byIndex 30 ubooster287 ubooster288
private theorem ubooster290:Covers booster 164 27 204 34:=
  byTotal 184 ubooster278 ubooster289
private theorem ubooster291:Covers booster 164 19 204 34:=
  byIndex 26 ubooster239 ubooster290
private theorem ubooster292:Covers booster 205 19 214 22:=
  checked 275 123049368763323797 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster293:Covers booster 215 19 224 22:=
  checked 276 128185320003706348 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster294:Covers booster 205 19 224 22:=
  byTotal 214 ubooster292 ubooster293
private theorem ubooster295:Covers booster 205 23 214 24:=
  checked 277 154930991188496949 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster296:Covers booster 205 25 214 26:=
  empty_tile (by decide)
private theorem ubooster297:Covers booster 205 23 214 26:=
  byIndex 24 ubooster295 ubooster296
private theorem ubooster298:Covers booster 215 23 224 26:=
  empty_tile (by decide)
private theorem ubooster299:Covers booster 205 23 224 26:=
  byTotal 214 ubooster297 ubooster298
private theorem ubooster300:Covers booster 205 19 224 26:=
  byIndex 22 ubooster294 ubooster299
private theorem ubooster301:Covers booster 225 19 234 20:=
  checked 277 101677147871775965 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster302:Covers booster 225 21 234 22:=
  empty_tile (by decide)
private theorem ubooster303:Covers booster 225 19 234 22:=
  byIndex 20 ubooster301 ubooster302
private theorem ubooster304:Covers booster 235 19 244 22:=
  empty_tile (by decide)
private theorem ubooster305:Covers booster 225 19 244 22:=
  byTotal 234 ubooster303 ubooster304
private theorem ubooster306:Covers booster 225 23 244 26:=
  empty_tile (by decide)
private theorem ubooster307:Covers booster 225 19 244 26:=
  byIndex 22 ubooster305 ubooster306
private theorem ubooster308:Covers booster 205 19 244 26:=
  byTotal 224 ubooster300 ubooster307
private theorem ubooster309:Covers booster 205 27 244 34:=
  empty_tile (by decide)
private theorem ubooster310:Covers booster 205 19 244 34:=
  byIndex 26 ubooster308 ubooster309
private theorem ubooster311:Covers booster 164 19 244 34:=
  byTotal 204 ubooster291 ubooster310
private theorem ubooster312:Covers booster 164 3 244 34:=
  byIndex 18 ubooster228 ubooster311
private theorem ubooster313:Covers booster 245 3 265 6:=
  checked 271 12095207201031825 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster314:Covers booster 245 7 265 10:=
  checked 273 29013777857000656 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster315:Covers booster 245 3 265 10:=
  byIndex 6 ubooster313 ubooster314
private theorem ubooster316:Covers booster 266 3 285 6:=
  checked 273 12900174445835096 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster317:Covers booster 266 7 285 10:=
  checked 275 30941456331951532 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster318:Covers booster 266 3 285 10:=
  byIndex 6 ubooster316 ubooster317
private theorem ubooster319:Covers booster 245 3 285 10:=
  byTotal 265 ubooster315 ubooster318
private theorem ubooster320:Covers booster 245 11 265 14:=
  checked 275 53036506450216903 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster321:Covers booster 245 15 250 18:=
  checked 277 101049748025872514 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster322:Covers booster 251 15 255 18:=
  empty_tile (by decide)
private theorem ubooster323:Covers booster 245 15 255 18:=
  byTotal 250 ubooster321 ubooster322
private theorem ubooster324:Covers booster 256 15 265 18:=
  empty_tile (by decide)
private theorem ubooster325:Covers booster 245 15 265 18:=
  byTotal 255 ubooster323 ubooster324
private theorem ubooster326:Covers booster 245 11 265 18:=
  byIndex 14 ubooster320 ubooster325
private theorem ubooster327:Covers booster 266 11 285 14:=
  checked 277 56553653441908523 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster328:Covers booster 266 15 285 18:=
  empty_tile (by decide)
private theorem ubooster329:Covers booster 266 11 285 18:=
  byIndex 14 ubooster327 ubooster328
private theorem ubooster330:Covers booster 245 11 285 18:=
  byTotal 265 ubooster326 ubooster329
private theorem ubooster331:Covers booster 245 3 285 18:=
  byIndex 10 ubooster319 ubooster330
private theorem ubooster332:Covers booster 286 3 305 6:=
  checked 275 13691903447296418 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster333:Covers booster 286 7 305 10:=
  checked 277 32837628707202634 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster334:Covers booster 286 3 305 10:=
  byIndex 6 ubooster332 ubooster333
private theorem ubooster335:Covers booster 306 3 325 6:=
  checked 277 14470684093956125 rfl (by decide) (by unfold Allows; decide)
private theorem ubooster336:Covers booster 306 7 325 10:=
  empty_tile (by decide)
private theorem ubooster337:Covers booster 306 3 325 10:=
  byIndex 6 ubooster335 ubooster336
private theorem ubooster338:Covers booster 286 3 325 10:=
  byTotal 305 ubooster334 ubooster337
private theorem ubooster339:Covers booster 286 11 325 18:=
  empty_tile (by decide)
private theorem ubooster340:Covers booster 286 3 325 18:=
  byIndex 10 ubooster338 ubooster339
private theorem ubooster341:Covers booster 245 3 325 18:=
  byTotal 285 ubooster331 ubooster340
private theorem ubooster342:Covers booster 245 19 325 34:=
  empty_tile (by decide)
private theorem ubooster343:Covers booster 245 3 325 34:=
  byIndex 18 ubooster341 ubooster342
private theorem ubooster344:Covers booster 164 3 325 34:=
  byTotal 244 ubooster312 ubooster343
private theorem ubooster345:Covers booster 164 35 325 65:=
  empty_tile (by decide)
private theorem ubooster346:Covers booster 164 3 325 65:=
  byIndex 34 ubooster344 ubooster345
private theorem ubooster347:Covers booster 1 3 325 65:=
  byTotal 163 ubooster197 ubooster346
private theorem lbooster1:LowCovers booster 1 2 82 33:=
  checkedLow 8022394010561757 rfl (by unfold Allows; decide)
private theorem lbooster2:LowCovers booster 83 2 163 17:=
  checkedLow 4627289953407170 rfl (by unfold Allows; decide)
private theorem lbooster3:LowCovers booster 83 18 163 33:=
  checkedLow 17861278251410178 rfl (by unfold Allows; decide)
private theorem lbooster4:LowCovers booster 83 2 163 33:=
  lowIndex 17 lbooster2 lbooster3
private theorem lbooster5:LowCovers booster 1 2 163 33:=
  lowTotal 82 lbooster1 lbooster4
private theorem lbooster6:LowCovers booster 1 34 163 65:=
  checkedLow 64205907991300610 rfl (by unfold Allows; decide)
private theorem lbooster7:LowCovers booster 1 2 163 65:=
  lowIndex 33 lbooster5 lbooster6
private theorem lbooster8:LowCovers booster 164 2 244 17:=
  checkedLow 7044588798008087 rfl (by unfold Allows; decide)
private theorem lbooster9:LowCovers booster 164 18 244 33:=
  checkedLow 27700162492258599 rfl (by unfold Allows; decide)
private theorem lbooster10:LowCovers booster 164 2 244 33:=
  lowIndex 17 lbooster8 lbooster9
private theorem lbooster11:LowCovers booster 245 2 325 17:=
  checkedLow 9461887642609004 rfl (by unfold Allows; decide)
private theorem lbooster12:LowCovers booster 245 18 325 33:=
  lowEmpty (by decide)
private theorem lbooster13:LowCovers booster 245 2 325 33:=
  lowIndex 17 lbooster11 lbooster12
private theorem lbooster14:LowCovers booster 164 2 325 33:=
  lowTotal 244 lbooster10 lbooster13
private theorem lbooster15:LowCovers booster 164 34 325 65:=
  lowEmpty (by decide)
private theorem lbooster16:LowCovers booster 164 2 325 65:=
  lowIndex 33 lbooster14 lbooster15
private theorem lbooster17:LowCovers booster 1 2 325 65:=
  lowTotal 163 lbooster7 lbooster16

theorem booster_cert:Certified booster ∧ LowCertified booster:=
  ⟨ubooster347,lbooster17⟩

private def state01:=pref 19 8 84 37 14 130403522811716254
private theorem ustate011:Covers state01 1 3 21 11:=
  checked 80 9373408952376185 rfl (by decide) (by unfold Allows; decide)
private theorem ustate012:Covers state01 22 3 42 11:=
  checked 207 6451401736563201 rfl (by decide) (by unfold Allows; decide)
private theorem ustate013:Covers state01 1 3 42 11:=
  byTotal 21 ustate011 ustate012
private theorem ustate014:Covers state01 1 12 42 20:=
  checked 245 20515515540451537 rfl (by decide) (by unfold Allows; decide)
private theorem ustate015:Covers state01 1 3 42 20:=
  byIndex 11 ustate013 ustate014
private theorem ustate016:Covers state01 43 3 63 11:=
  checked 242 8033659778542765 rfl (by decide) (by unfold Allows; decide)
private theorem ustate017:Covers state01 64 3 84 11:=
  checked 258 9909122709662835 rfl (by decide) (by unfold Allows; decide)
private theorem ustate018:Covers state01 43 3 84 11:=
  byTotal 63 ustate016 ustate017
private theorem ustate019:Covers state01 43 12 84 20:=
  checked 269 35865167548100697 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0110:Covers state01 43 3 84 20:=
  byIndex 11 ustate018 ustate019
private theorem ustate0111:Covers state01 1 3 84 20:=
  byTotal 42 ustate015 ustate0110
private theorem ustate0112:Covers state01 1 21 42 37:=
  checked 270 73710999593041451 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0113:Covers state01 43 21 63 29:=
  checked 279 58287208720801996 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0114:Covers state01 64 21 84 25:=
  checked 282 58260168161958728 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0115:Covers state01 64 26 84 29:=
  checked 285 74758153096435649 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0116:Covers state01 64 21 84 29:=
  byIndex 25 ustate0114 ustate0115
private theorem ustate0117:Covers state01 43 21 84 29:=
  byTotal 63 ustate0113 ustate0116
private theorem ustate0118:Covers state01 43 30 63 37:=
  checked 285 100034033337071734 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0119:Covers state01 64 30 74 33:=
  checked 287 94492842155522527 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0120:Covers state01 75 30 84 31:=
  checked 287 89586682626482026 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0121:Covers state01 75 32 84 33:=
  checked 288 106108062208952491 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0122:Covers state01 75 30 84 33:=
  byIndex 31 ustate0120 ustate0121
private theorem ustate0123:Covers state01 64 30 84 33:=
  byTotal 74 ustate0119 ustate0122
private theorem ustate0124:Covers state01 64 34 74 37:=
  checked 288 114791399688367413 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0125:Covers state01 75 34 84 35:=
  checked 289 110031609178633438 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0126:Covers state01 75 36 79 37:=
  checked 289 121560327093537094 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0127:Covers state01 80 36 82 37:=
  checked 289 125909883221795535 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0128:Covers state01 83 36 84 36:=
  checked 290 125881413263838219 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0129:Covers state01 83 37 84 37:=
  checked 290 128272274824557914 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0130:Covers state01 83 36 84 37:=
  byIndex 36 ustate0128 ustate0129
private theorem ustate0131:Covers state01 80 36 84 37:=
  byTotal 82 ustate0127 ustate0130
private theorem ustate0132:Covers state01 75 36 84 37:=
  byTotal 79 ustate0126 ustate0131
private theorem ustate0133:Covers state01 75 34 84 37:=
  byIndex 35 ustate0125 ustate0132
private theorem ustate0134:Covers state01 64 34 84 37:=
  byTotal 74 ustate0124 ustate0133
private theorem ustate0135:Covers state01 64 30 84 37:=
  byIndex 33 ustate0123 ustate0134
private theorem ustate0136:Covers state01 43 30 84 37:=
  byTotal 63 ustate0118 ustate0135
private theorem ustate0137:Covers state01 43 21 84 37:=
  byIndex 29 ustate0117 ustate0136
private theorem ustate0138:Covers state01 1 21 84 37:=
  byTotal 42 ustate0112 ustate0137
private theorem ustate0139:Covers state01 1 3 84 37:=
  byIndex 20 ustate0111 ustate0138
private theorem lstate011:LowCovers state01 1 2 84 19:=
  checkedLow 2845908688867768 rfl (by unfold Allows; decide)
private theorem lstate012:LowCovers state01 1 20 84 37:=
  checkedLow 10172335833497287 rfl (by unfold Allows; decide)
private theorem lstate013:LowCovers state01 1 2 84 37:=
  lowIndex 19 lstate011 lstate012

theorem state01_cert:Certified (prefixPlan 19 8 519 130403522811716254) ∧ LowCertified (prefixPlan 19 8 519 130403522811716254):=
  ⟨ustate0139,lstate013⟩

private def state02:=pref 20 8 79 35 14 123982851332083243
private theorem ustate021:Covers state02 1 3 20 11:=
  checked 98 7162131984590536 rfl (by decide) (by unfold Allows; decide)
private theorem ustate022:Covers state02 21 3 40 11:=
  checked 212 5974534549024922 rfl (by decide) (by unfold Allows; decide)
private theorem ustate023:Covers state02 1 3 40 11:=
  byTotal 20 ustate021 ustate022
private theorem ustate024:Covers state02 1 12 40 19:=
  checked 249 18488301977390880 rfl (by decide) (by unfold Allows; decide)
private theorem ustate025:Covers state02 1 3 40 19:=
  byIndex 11 ustate023 ustate024
private theorem ustate026:Covers state02 41 3 79 11:=
  checked 245 9902476191101774 rfl (by decide) (by unfold Allows; decide)
private theorem ustate027:Covers state02 41 12 79 19:=
  checked 271 32266919509796583 rfl (by decide) (by unfold Allows; decide)
private theorem ustate028:Covers state02 41 3 79 19:=
  byIndex 11 ustate026 ustate027
private theorem ustate029:Covers state02 1 3 79 19:=
  byTotal 40 ustate025 ustate028
private theorem ustate0210:Covers state02 1 20 40 35:=
  checked 271 59399519413159849 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0211:Covers state02 41 20 79 27:=
  checked 280 68386530246643717 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0212:Covers state02 41 28 60 35:=
  checked 285 81199048625208017 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0213:Covers state02 61 28 79 31:=
  checked 287 84251804553883366 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0214:Covers state02 61 32 79 35:=
  checked 288 103917962622659547 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0215:Covers state02 61 28 79 35:=
  byIndex 31 ustate0213 ustate0214
private theorem ustate0216:Covers state02 41 28 79 35:=
  byTotal 60 ustate0212 ustate0215
private theorem ustate0217:Covers state02 41 20 79 35:=
  byIndex 27 ustate0211 ustate0216
private theorem ustate0218:Covers state02 1 20 79 35:=
  byTotal 40 ustate0210 ustate0217
private theorem ustate0219:Covers state02 1 3 79 35:=
  byIndex 19 ustate029 ustate0218
private theorem lstate021:LowCovers state02 1 2 79 18:=
  checkedLow 2381898714201846 rfl (by unfold Allows; decide)
private theorem lstate022:LowCovers state02 1 19 79 35:=
  checkedLow 8516456903540489 rfl (by unfold Allows; decide)
private theorem lstate023:LowCovers state02 1 2 79 35:=
  lowIndex 18 lstate021 lstate022

theorem state02_cert:Certified (prefixPlan 20 8 531 123982851332083243) ∧ LowCertified (prefixPlan 20 8 531 123982851332083243):=
  ⟨ustate0219,lstate023⟩

private def state03:=pref 21 8 74 34 13 117562177981552373
private theorem ustate031:Covers state03 1 3 37 10:=
  checked 116 10166645371752109 rfl (by decide) (by unfold Allows; decide)
private theorem ustate032:Covers state03 1 11 37 18:=
  checked 250 16413724924316154 rfl (by decide) (by unfold Allows; decide)
private theorem ustate033:Covers state03 1 3 37 18:=
  byIndex 10 ustate031 ustate032
private theorem ustate034:Covers state03 38 3 74 10:=
  checked 247 8593688941263211 rfl (by decide) (by unfold Allows; decide)
private theorem ustate035:Covers state03 38 11 74 18:=
  checked 271 29132443373553273 rfl (by decide) (by unfold Allows; decide)
private theorem ustate036:Covers state03 38 3 74 18:=
  byIndex 10 ustate034 ustate035
private theorem ustate037:Covers state03 1 3 74 18:=
  byTotal 37 ustate033 ustate036
private theorem ustate038:Covers state03 1 19 37 34:=
  checked 272 53685499313134378 rfl (by decide) (by unfold Allows; decide)
private theorem ustate039:Covers state03 38 19 74 26:=
  checked 281 52948261041544521 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0310:Covers state03 38 27 56 34:=
  checked 286 73978920675248282 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0311:Covers state03 57 27 74 30:=
  checked 288 76841896211669391 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0312:Covers state03 57 31 74 34:=
  checked 289 95008572055611829 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0313:Covers state03 57 27 74 34:=
  byIndex 30 ustate0311 ustate0312
private theorem ustate0314:Covers state03 38 27 74 34:=
  byTotal 56 ustate0310 ustate0313
private theorem ustate0315:Covers state03 38 19 74 34:=
  byIndex 26 ustate039 ustate0314
private theorem ustate0316:Covers state03 1 19 74 34:=
  byTotal 37 ustate038 ustate0315
private theorem ustate0317:Covers state03 1 3 74 34:=
  byIndex 18 ustate037 ustate0316
private theorem lstate031:LowCovers state03 1 2 74 18:=
  checkedLow 2213095493585691 rfl (by unfold Allows; decide)
private theorem lstate032:LowCovers state03 1 19 74 34:=
  checkedLow 7437407632836075 rfl (by unfold Allows; decide)
private theorem lstate033:LowCovers state03 1 2 74 34:=
  lowIndex 18 lstate031 lstate032

theorem state03_cert:Certified (prefixPlan 21 8 545 117562177981552373) ∧ LowCertified (prefixPlan 21 8 545 117562177981552373):=
  ⟨ustate0317,lstate033⟩

private def state04:=pref 22 8 69 33 13 111141502568356612
private theorem ustate041:Covers state04 1 3 35 10:=
  checked 134 8204116336184883 rfl (by decide) (by unfold Allows; decide)
private theorem ustate042:Covers state04 1 11 35 18:=
  checked 255 15154948420725973 rfl (by decide) (by unfold Allows; decide)
private theorem ustate043:Covers state04 1 3 35 18:=
  byIndex 10 ustate041 ustate042
private theorem ustate044:Covers state04 36 3 69 10:=
  checked 250 7896615458527495 rfl (by decide) (by unfold Allows; decide)
private theorem ustate045:Covers state04 36 11 69 18:=
  checked 274 26802349628245184 rfl (by decide) (by unfold Allows; decide)
private theorem ustate046:Covers state04 36 3 69 18:=
  byIndex 10 ustate044 ustate045
private theorem ustate047:Covers state04 1 3 69 18:=
  byTotal 35 ustate043 ustate046
private theorem ustate048:Covers state04 1 19 35 33:=
  checked 275 50153210391184060 rfl (by decide) (by unfold Allows; decide)
private theorem ustate049:Covers state04 36 19 69 26:=
  checked 283 48942345271360338 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0410:Covers state04 36 27 69 33:=
  checked 287 87535625130207753 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0411:Covers state04 36 19 69 33:=
  byIndex 26 ustate049 ustate0410
private theorem ustate0412:Covers state04 1 19 69 33:=
  byTotal 35 ustate048 ustate0411
private theorem ustate0413:Covers state04 1 3 69 33:=
  byIndex 18 ustate047 ustate0412
private theorem lstate041:LowCovers state04 1 2 69 33:=
  checkedLow 6443313823758924 rfl (by unfold Allows; decide)

theorem state04_cert:Certified (prefixPlan 22 8 560 111141502568356612) ∧ LowCertified (prefixPlan 22 8 560 111141502568356612):=
  ⟨ustate0413,lstate041⟩

private def state05:=pref 23 8 64 31 12 104720824891374439
private theorem ustate051:Covers state05 1 3 32 10:=
  checked 152 6522176360322555 rfl (by decide) (by unfold Allows; decide)
private theorem ustate052:Covers state05 1 11 32 17:=
  checked 260 10133469848646021 rfl (by decide) (by unfold Allows; decide)
private theorem ustate053:Covers state05 1 3 32 17:=
  byIndex 10 ustate051 ustate052
private theorem ustate054:Covers state05 33 3 64 10:=
  checked 253 7218339568034654 rfl (by decide) (by unfold Allows; decide)
private theorem ustate055:Covers state05 33 11 64 17:=
  checked 276 18531575877085128 rfl (by decide) (by unfold Allows; decide)
private theorem ustate056:Covers state05 33 3 64 17:=
  byIndex 10 ustate054 ustate055
private theorem ustate057:Covers state05 1 3 64 17:=
  byTotal 32 ustate053 ustate056
private theorem ustate058:Covers state05 1 18 32 31:=
  checked 277 38186347840071275 rfl (by decide) (by unfold Allows; decide)
private theorem ustate059:Covers state05 33 18 64 24:=
  checked 284 42784081300083582 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0510:Covers state05 33 25 64 31:=
  checked 288 67956647582040836 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0511:Covers state05 33 18 64 31:=
  byIndex 24 ustate059 ustate0510
private theorem ustate0512:Covers state05 1 18 64 31:=
  byTotal 32 ustate058 ustate0511
private theorem ustate0513:Covers state05 1 3 64 31:=
  byIndex 17 ustate057 ustate0512
private theorem lstate051:LowCovers state05 1 2 64 31:=
  checkedLow 5230155625069472 rfl (by unfold Allows; decide)

theorem state05_cert:Certified (prefixPlan 23 8 578 104720824891374439) ∧ LowCertified (prefixPlan 23 8 578 104720824891374439):=
  ⟨ustate0513,lstate051⟩

private def state06:=pref 24 8 58 30 12 98300144740129847
private theorem ustate061:Covers state06 1 3 29 9:=
  checked 170 4857442551184495 rfl (by decide) (by unfold Allows; decide)
private theorem ustate062:Covers state06 1 10 29 16:=
  checked 262 8725362217024329 rfl (by decide) (by unfold Allows; decide)
private theorem ustate063:Covers state06 1 3 29 16:=
  byIndex 9 ustate061 ustate062
private theorem ustate064:Covers state06 30 3 58 9:=
  checked 256 6005557977729758 rfl (by decide) (by unfold Allows; decide)
private theorem ustate065:Covers state06 30 10 58 16:=
  checked 277 16033736480637634 rfl (by decide) (by unfold Allows; decide)
private theorem ustate066:Covers state06 30 3 58 16:=
  byIndex 9 ustate064 ustate065
private theorem ustate067:Covers state06 1 3 58 16:=
  byTotal 29 ustate063 ustate066
private theorem ustate068:Covers state06 1 17 29 30:=
  checked 279 36066306343585468 rfl (by decide) (by unfold Allows; decide)
private theorem ustate069:Covers state06 30 17 58 23:=
  checked 285 31285433258969885 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0610:Covers state06 30 24 58 30:=
  checked 289 60005209808438640 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0611:Covers state06 30 17 58 30:=
  byIndex 23 ustate069 ustate0610
private theorem ustate0612:Covers state06 1 17 58 30:=
  byTotal 29 ustate068 ustate0611
private theorem ustate0613:Covers state06 1 3 58 30:=
  byIndex 16 ustate067 ustate0612
private theorem lstate061:LowCovers state06 1 2 58 30:=
  checkedLow 4336539640269867 rfl (by unfold Allows; decide)

theorem state06_cert:Certified (prefixPlan 24 8 599 98300144740129847) ∧ LowCertified (prefixPlan 24 8 599 98300144740129847):=
  ⟨ustate0613,lstate061⟩

private def state07:=pref 25 8 52 28 11 91879461894792336
private theorem ustate071:Covers state07 1 3 26 9:=
  checked 188 3883891583028700 rfl (by decide) (by unfold Allows; decide)
private theorem ustate072:Covers state07 1 10 26 15:=
  checked 267 7317475759526639 rfl (by decide) (by unfold Allows; decide)
private theorem ustate073:Covers state07 1 3 26 15:=
  byIndex 9 ustate071 ustate072
private theorem ustate074:Covers state07 27 3 52 9:=
  checked 259 5307184526123221 rfl (by decide) (by unfold Allows; decide)
private theorem ustate075:Covers state07 27 10 52 15:=
  checked 279 13639314667379542 rfl (by decide) (by unfold Allows; decide)
private theorem ustate076:Covers state07 27 3 52 15:=
  byIndex 9 ustate074 ustate075
private theorem ustate077:Covers state07 1 3 52 15:=
  byTotal 26 ustate073 ustate076
private theorem ustate078:Covers state07 1 16 52 28:=
  checked 281 46011437030538462 rfl (by decide) (by unfold Allows; decide)
private theorem ustate079:Covers state07 1 3 52 28:=
  byIndex 15 ustate077 ustate078
private theorem lstate071:LowCovers state07 1 2 52 28:=
  checkedLow 3322818375104984 rfl (by unfold Allows; decide)

theorem state07_cert:Certified (prefixPlan 25 8 624 91879461894792336) ∧ LowCertified (prefixPlan 25 8 624 91879461894792336):=
  ⟨ustate079,lstate071⟩

private def state08:=pref 26 8 45 26 11 85458776126176918
private theorem ustate081:Covers state08 1 3 23 14:=
  checked 206 6195509248235693 rfl (by decide) (by unfold Allows; decide)
private theorem ustate082:Covers state08 24 3 45 14:=
  checked 264 8915951798475971 rfl (by decide) (by unfold Allows; decide)
private theorem ustate083:Covers state08 1 3 45 14:=
  byTotal 23 ustate081 ustate082
private theorem ustate084:Covers state08 1 15 45 26:=
  checked 283 31988646076905359 rfl (by decide) (by unfold Allows; decide)
private theorem ustate085:Covers state08 1 3 45 26:=
  byIndex 14 ustate083 ustate084
private theorem lstate081:LowCovers state08 1 2 45 26:=
  checkedLow 2401498830516312 rfl (by unfold Allows; decide)

theorem state08_cert:Certified (prefixPlan 26 8 655 85458776126176918) ∧ LowCertified (prefixPlan 26 8 655 85458776126176918):=
  ⟨ustate085,lstate081⟩

private def state09:=pref 14 9 93 34 14 122900005622992488
private theorem ustate091:Covers state09 1 3 24 10:=
  checked 80 9990280201557333 rfl (by decide) (by unfold Allows; decide)
private theorem ustate092:Covers state09 1 11 24 18:=
  checked 239 11759054205110422 rfl (by decide) (by unfold Allows; decide)
private theorem ustate093:Covers state09 1 3 24 18:=
  byIndex 10 ustate091 ustate092
private theorem ustate094:Covers state09 25 3 47 10:=
  checked 214 6436419105828639 rfl (by decide) (by unfold Allows; decide)
private theorem ustate095:Covers state09 25 11 47 18:=
  checked 259 19851461964909738 rfl (by decide) (by unfold Allows; decide)
private theorem ustate096:Covers state09 25 3 47 18:=
  byIndex 10 ustate094 ustate095
private theorem ustate097:Covers state09 1 3 47 18:=
  byTotal 24 ustate093 ustate096
private theorem ustate098:Covers state09 48 3 93 10:=
  checked 247 10640965928415335 rfl (by decide) (by unfold Allows; decide)
private theorem ustate099:Covers state09 48 11 93 18:=
  checked 269 36437065451781861 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0910:Covers state09 48 3 93 18:=
  byIndex 10 ustate098 ustate099
private theorem ustate0911:Covers state09 1 3 93 18:=
  byTotal 47 ustate097 ustate0910
private theorem ustate0912:Covers state09 1 19 24 34:=
  checked 266 55027247405951754 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0913:Covers state09 25 19 47 34:=
  checked 273 67997663716081670 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0914:Covers state09 1 19 47 34:=
  byTotal 24 ustate0912 ustate0913
private theorem ustate0915:Covers state09 48 19 93 26:=
  checked 278 66627629416776950 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0916:Covers state09 48 27 70 34:=
  checked 284 92889354034044488 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0917:Covers state09 71 27 82 30:=
  checked 286 85669810610523778 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0918:Covers state09 71 31 82 34:=
  checked 287 106144411915439171 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0919:Covers state09 71 27 82 34:=
  byIndex 30 ustate0917 ustate0918
private theorem ustate0920:Covers state09 83 27 93 30:=
  checked 287 96018953912645763 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0921:Covers state09 83 31 88 32:=
  checked 288 94914260284637373 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0922:Covers state09 83 33 88 34:=
  checked 289 112405788634647786 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0923:Covers state09 83 31 88 34:=
  byIndex 32 ustate0921 ustate0922
private theorem ustate0924:Covers state09 89 31 93 32:=
  checked 289 99556896872664138 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0925:Covers state09 89 33 93 34:=
  checked 289 118364180375201708 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0926:Covers state09 89 31 93 34:=
  byIndex 32 ustate0924 ustate0925
private theorem ustate0927:Covers state09 83 31 93 34:=
  byTotal 88 ustate0923 ustate0926
private theorem ustate0928:Covers state09 83 27 93 34:=
  byIndex 30 ustate0920 ustate0927
private theorem ustate0929:Covers state09 71 27 93 34:=
  byTotal 82 ustate0919 ustate0928
private theorem ustate0930:Covers state09 48 27 93 34:=
  byTotal 70 ustate0916 ustate0929
private theorem ustate0931:Covers state09 48 19 93 34:=
  byIndex 26 ustate0915 ustate0930
private theorem ustate0932:Covers state09 1 19 93 34:=
  byTotal 47 ustate0914 ustate0931
private theorem ustate0933:Covers state09 1 3 93 34:=
  byIndex 18 ustate0911 ustate0932
private theorem lstate091:LowCovers state09 1 2 93 18:=
  checkedLow 2854547731927080 rfl (by unfold Allows; decide)
private theorem lstate092:LowCovers state09 1 19 93 34:=
  checkedLow 9893053763131720 rfl (by unfold Allows; decide)
private theorem lstate093:LowCovers state09 1 2 93 34:=
  lowIndex 18 lstate091 lstate092

theorem state09_cert:Certified (prefixPlan 14 9 524 122900005622992488) ∧ LowCertified (prefixPlan 14 9 524 122900005622992488):=
  ⟨ustate0933,lstate093⟩

private def state10:=pref 15 9 88 33 13 113835634571770804
private theorem ustate101:Covers state10 1 3 22 10:=
  checked 98 7357552001430116 rfl (by decide) (by unfold Allows; decide)
private theorem ustate102:Covers state10 23 3 44 10:=
  checked 217 5930193571019425 rfl (by decide) (by unfold Allows; decide)
private theorem ustate103:Covers state10 1 3 44 10:=
  byTotal 22 ustate101 ustate102
private theorem ustate104:Covers state10 1 11 44 18:=
  checked 245 19876530382057031 rfl (by decide) (by unfold Allows; decide)
private theorem ustate105:Covers state10 1 3 44 18:=
  byIndex 10 ustate103 ustate104
private theorem ustate106:Covers state10 45 3 88 10:=
  checked 249 9971772064025150 rfl (by decide) (by unfold Allows; decide)
private theorem ustate107:Covers state10 45 11 88 18:=
  checked 270 34334513626039864 rfl (by decide) (by unfold Allows; decide)
private theorem ustate108:Covers state10 45 3 88 18:=
  byIndex 10 ustate106 ustate107
private theorem ustate109:Covers state10 1 3 88 18:=
  byTotal 44 ustate105 ustate108
private theorem ustate1010:Covers state10 1 19 44 33:=
  checked 269 63615442587049837 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1011:Covers state10 45 19 66 26:=
  checked 280 47612476390908861 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1012:Covers state10 45 27 66 33:=
  checked 285 85533466457598890 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1013:Covers state10 45 19 66 33:=
  byIndex 26 ustate1011 ustate1012
private theorem ustate1014:Covers state10 67 19 88 26:=
  checked 283 61727176718806538 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1015:Covers state10 67 27 77 30:=
  checked 287 80207703460731753 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1016:Covers state10 67 31 77 33:=
  checked 288 97361963114695995 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1017:Covers state10 67 27 77 33:=
  byIndex 30 ustate1015 ustate1016
private theorem ustate1018:Covers state10 78 27 88 30:=
  checked 288 90534281756269383 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1019:Covers state10 78 31 83 33:=
  checked 289 103961706112797301 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1020:Covers state10 84 31 88 32:=
  checked 289 94268089814181139 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1021:Covers state10 84 33 88 33:=
  checked 290 109341375936688917 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1022:Covers state10 84 31 88 33:=
  byIndex 32 ustate1020 ustate1021
private theorem ustate1023:Covers state10 78 31 88 33:=
  byTotal 83 ustate1019 ustate1022
private theorem ustate1024:Covers state10 78 27 88 33:=
  byIndex 30 ustate1018 ustate1023
private theorem ustate1025:Covers state10 67 27 88 33:=
  byTotal 77 ustate1017 ustate1024
private theorem ustate1026:Covers state10 67 19 88 33:=
  byIndex 26 ustate1014 ustate1025
private theorem ustate1027:Covers state10 45 19 88 33:=
  byTotal 66 ustate1013 ustate1026
private theorem ustate1028:Covers state10 1 19 88 33:=
  byTotal 44 ustate1010 ustate1027
private theorem ustate1029:Covers state10 1 3 88 33:=
  byIndex 18 ustate109 ustate1028
private theorem lstate101:LowCovers state10 1 2 88 17:=
  checkedLow 2389050282480395 rfl (by unfold Allows; decide)
private theorem lstate102:LowCovers state10 1 18 88 33:=
  checkedLow 8751200250624603 rfl (by unfold Allows; decide)
private theorem lstate103:LowCovers state10 1 2 88 33:=
  lowIndex 17 lstate101 lstate102

theorem state10_cert:Certified (prefixPlan 15 9 535 113835634571770804) ∧ LowCertified (prefixPlan 15 9 535 113835634571770804):=
  ⟨ustate1029,lstate103⟩

private def state11:=pref 16 9 83 32 13 104771262468169074
private theorem ustate111:Covers state11 1 3 21 10:=
  checked 116 5842772820793009 rfl (by decide) (by unfold Allows; decide)
private theorem ustate112:Covers state11 22 3 42 10:=
  checked 222 5510595690532188 rfl (by decide) (by unfold Allows; decide)
private theorem ustate113:Covers state11 1 3 42 10:=
  byTotal 21 ustate111 ustate112
private theorem ustate114:Covers state11 1 11 42 17:=
  checked 250 13851369702401418 rfl (by decide) (by unfold Allows; decide)
private theorem ustate115:Covers state11 1 3 42 17:=
  byIndex 10 ustate113 ustate114
private theorem ustate116:Covers state11 43 3 83 10:=
  checked 252 9270620566988028 rfl (by decide) (by unfold Allows; decide)
private theorem ustate117:Covers state11 43 11 83 17:=
  checked 273 24026146879164435 rfl (by decide) (by unfold Allows; decide)
private theorem ustate118:Covers state11 43 3 83 17:=
  byIndex 10 ustate116 ustate117
private theorem ustate119:Covers state11 1 3 83 17:=
  byTotal 42 ustate115 ustate118
private theorem ustate1110:Covers state11 1 18 42 32:=
  checked 270 51685638000167565 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1111:Covers state11 43 18 83 25:=
  checked 281 57181479038815610 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1112:Covers state11 43 26 63 32:=
  checked 286 69691333410749686 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1113:Covers state11 64 26 73 32:=
  checked 288 79230317871173558 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1114:Covers state11 74 26 83 29:=
  checked 289 71927048159407661 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1115:Covers state11 74 30 83 32:=
  checked 290 88604750117904699 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1116:Covers state11 74 26 83 32:=
  byIndex 29 ustate1114 ustate1115
private theorem ustate1117:Covers state11 64 26 83 32:=
  byTotal 73 ustate1113 ustate1116
private theorem ustate1118:Covers state11 43 26 83 32:=
  byTotal 63 ustate1112 ustate1117
private theorem ustate1119:Covers state11 43 18 83 32:=
  byIndex 25 ustate1111 ustate1118
private theorem ustate1120:Covers state11 1 18 83 32:=
  byTotal 42 ustate1110 ustate1119
private theorem ustate1121:Covers state11 1 3 83 32:=
  byIndex 17 ustate119 ustate1120
private theorem lstate111:LowCovers state11 1 2 83 17:=
  checkedLow 2239834304418610 rfl (by unfold Allows; decide)
private theorem lstate112:LowCovers state11 1 18 83 32:=
  checkedLow 7695628860927247 rfl (by unfold Allows; decide)
private theorem lstate113:LowCovers state11 1 2 83 32:=
  lowIndex 17 lstate111 lstate112

theorem state11_cert:Certified (prefixPlan 16 9 549 104771262468169074) ∧ LowCertified (prefixPlan 16 9 549 104771262468169074):=
  ⟨ustate1121,lstate113⟩

private def state12:=pref 17 9 79 30 13 95706889167192713
private theorem ustate121:Covers state12 1 3 40 9:=
  checked 134 8683234013939071 rfl (by decide) (by unfold Allows; decide)
private theorem ustate122:Covers state12 1 10 40 16:=
  checked 250 12644887614590121 rfl (by decide) (by unfold Allows; decide)
private theorem ustate123:Covers state12 1 3 40 16:=
  byIndex 9 ustate121 ustate122
private theorem ustate124:Covers state12 41 3 79 9:=
  checked 255 8098633999697602 rfl (by decide) (by unfold Allows; decide)
private theorem ustate125:Covers state12 41 10 79 16:=
  checked 274 21827721296439189 rfl (by decide) (by unfold Allows; decide)
private theorem ustate126:Covers state12 41 3 79 16:=
  byIndex 9 ustate124 ustate125
private theorem ustate127:Covers state12 1 3 79 16:=
  byTotal 40 ustate123 ustate126
private theorem ustate128:Covers state12 1 17 40 30:=
  checked 272 46635989197199124 rfl (by decide) (by unfold Allows; decide)
private theorem ustate129:Covers state12 41 17 79 23:=
  checked 282 42661280820574213 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1210:Covers state12 41 24 60 30:=
  checked 286 63459944358724405 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1211:Covers state12 61 24 79 27:=
  checked 288 65445269673945202 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1212:Covers state12 61 28 79 30:=
  checked 290 80658508477808434 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1213:Covers state12 61 24 79 30:=
  byIndex 27 ustate1211 ustate1212
private theorem ustate1214:Covers state12 41 24 79 30:=
  byTotal 60 ustate1210 ustate1213
private theorem ustate1215:Covers state12 41 17 79 30:=
  byIndex 23 ustate129 ustate1214
private theorem ustate1216:Covers state12 1 17 79 30:=
  byTotal 40 ustate128 ustate1215
private theorem ustate1217:Covers state12 1 3 79 30:=
  byIndex 16 ustate127 ustate1216
private theorem lstate121:LowCovers state12 1 2 79 16:=
  checkedLow 1872362410064939 rfl (by unfold Allows; decide)
private theorem lstate122:LowCovers state12 1 17 79 30:=
  checkedLow 6427814012857386 rfl (by unfold Allows; decide)
private theorem lstate123:LowCovers state12 1 2 79 30:=
  lowIndex 16 lstate121 lstate122

theorem state12_cert:Certified (prefixPlan 17 9 563 95706889167192713) ∧ LowCertified (prefixPlan 17 9 563 95706889167192713):=
  ⟨ustate1217,lstate123⟩

private def state13:=pref 18 9 73 29 12 86642514514492649
private theorem ustate131:Covers state13 1 3 37 9:=
  checked 152 6981331817621615 rfl (by decide) (by unfold Allows; decide)
private theorem ustate132:Covers state13 1 10 37 16:=
  checked 256 11383798821750550 rfl (by decide) (by unfold Allows; decide)
private theorem ustate133:Covers state13 1 3 37 16:=
  byIndex 9 ustate131 ustate132
private theorem ustate134:Covers state13 38 3 73 9:=
  checked 258 7379375035601108 rfl (by decide) (by unfold Allows; decide)
private theorem ustate135:Covers state13 38 10 73 16:=
  checked 276 20003126886321633 rfl (by decide) (by unfold Allows; decide)
private theorem ustate136:Covers state13 38 3 73 16:=
  byIndex 9 ustate134 ustate135
private theorem ustate137:Covers state13 1 3 73 16:=
  byTotal 37 ustate133 ustate136
private theorem ustate138:Covers state13 1 17 37 29:=
  checked 275 35915690180609755 rfl (by decide) (by unfold Allows; decide)
private theorem ustate139:Covers state13 38 17 73 23:=
  checked 284 39122733555746933 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1310:Covers state13 38 24 73 29:=
  checked 288 63627981790933711 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1311:Covers state13 38 17 73 29:=
  byIndex 23 ustate139 ustate1310
private theorem ustate1312:Covers state13 1 17 73 29:=
  byTotal 37 ustate138 ustate1311
private theorem ustate1313:Covers state13 1 3 73 29:=
  byIndex 16 ustate137 ustate1312
private theorem lstate131:LowCovers state13 1 2 73 29:=
  checkedLow 5477906486605508 rfl (by unfold Allows; decide)

theorem state13_cert:Certified (prefixPlan 18 9 580 86642514514492649) ∧ LowCertified (prefixPlan 18 9 580 86642514514492649):=
  ⟨ustate1313,lstate131⟩

private def state14:=pref 19 9 68 28 12 77578138346365317
private theorem ustate141:Covers state14 1 3 34 9:=
  checked 170 5657399502093983 rfl (by decide) (by unfold Allows; decide)
private theorem ustate142:Covers state14 1 10 34 15:=
  checked 262 9747154362055871 rfl (by decide) (by unfold Allows; decide)
private theorem ustate143:Covers state14 1 3 34 15:=
  byIndex 9 ustate141 ustate142
private theorem ustate144:Covers state14 35 3 68 9:=
  checked 261 6777977929814403 rfl (by decide) (by unfold Allows; decide)
private theorem ustate145:Covers state14 35 10 68 15:=
  checked 278 17681657165464362 rfl (by decide) (by unfold Allows; decide)
private theorem ustate146:Covers state14 35 3 68 15:=
  byIndex 9 ustate144 ustate145
private theorem ustate147:Covers state14 1 3 68 15:=
  byTotal 34 ustate143 ustate146
private theorem ustate148:Covers state14 1 16 34 28:=
  checked 277 32020750594844469 rfl (by decide) (by unfold Allows; decide)
private theorem ustate149:Covers state14 35 16 68 22:=
  checked 285 35207010082602552 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1410:Covers state14 35 23 68 28:=
  checked 289 57650656316801060 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1411:Covers state14 35 16 68 28:=
  byIndex 22 ustate149 ustate1410
private theorem ustate1412:Covers state14 1 16 68 28:=
  byTotal 34 ustate148 ustate1411
private theorem ustate1413:Covers state14 1 3 68 28:=
  byIndex 15 ustate147 ustate1412
private theorem lstate141:LowCovers state14 1 2 68 28:=
  checkedLow 4702046232015720 rfl (by unfold Allows; decide)

theorem state14_cert:Certified (prefixPlan 19 9 599 77578138346365317) ∧ LowCertified (prefixPlan 19 9 599 77578138346365317):=
  ⟨ustate1413,lstate141⟩

private def state15:=pref 20 9 62 26 11 68513760489752667
private theorem ustate151:Covers state15 1 3 31 8:=
  checked 188 2454920265105998 rfl (by decide) (by unfold Allows; decide)
private theorem ustate152:Covers state15 1 9 31 14:=
  checked 263 6211679695346216 rfl (by decide) (by unfold Allows; decide)
private theorem ustate153:Covers state15 1 3 31 14:=
  byIndex 8 ustate151 ustate152
private theorem ustate154:Covers state15 32 3 62 8:=
  checked 264 3283065793008864 rfl (by decide) (by unfold Allows; decide)
private theorem ustate155:Covers state15 32 9 62 14:=
  checked 279 11340022344724811 rfl (by decide) (by unfold Allows; decide)
private theorem ustate156:Covers state15 32 3 62 14:=
  byIndex 8 ustate154 ustate155
private theorem ustate157:Covers state15 1 3 62 14:=
  byTotal 31 ustate153 ustate156
private theorem ustate158:Covers state15 1 15 31 26:=
  checked 279 23336331856769436 rfl (by decide) (by unfold Allows; decide)
private theorem ustate159:Covers state15 32 15 62 20:=
  checked 286 24302721763551106 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1510:Covers state15 32 21 62 26:=
  checked 290 42386291568571969 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1511:Covers state15 32 15 62 26:=
  byIndex 20 ustate159 ustate1510
private theorem ustate1512:Covers state15 1 15 62 26:=
  byTotal 31 ustate158 ustate1511
private theorem ustate1513:Covers state15 1 3 62 26:=
  byIndex 14 ustate157 ustate1512
private theorem lstate151:LowCovers state15 1 2 62 26:=
  checkedLow 3655823986033183 rfl (by unfold Allows; decide)

theorem state15_cert:Certified (prefixPlan 20 9 621 68513760489752667) ∧ LowCertified (prefixPlan 20 9 621 68513760489752667):=
  ⟨ustate1513,lstate151⟩

private def state16:=pref 21 9 56 24 11 59449380762242156
private theorem ustate161:Covers state16 1 3 28 13:=
  checked 206 7132729750365480 rfl (by decide) (by unfold Allows; decide)
private theorem ustate162:Covers state16 29 3 56 8:=
  checked 268 2909744578192510 rfl (by decide) (by unfold Allows; decide)
private theorem ustate163:Covers state16 29 9 56 13:=
  checked 282 9605858825393413 rfl (by decide) (by unfold Allows; decide)
private theorem ustate164:Covers state16 29 3 56 13:=
  byIndex 8 ustate162 ustate163
private theorem ustate165:Covers state16 1 3 56 13:=
  byTotal 28 ustate161 ustate164
private theorem ustate166:Covers state16 1 14 28 24:=
  checked 281 19830613676127014 rfl (by decide) (by unfold Allows; decide)
private theorem ustate167:Covers state16 29 14 56 19:=
  checked 288 21028670377576495 rfl (by decide) (by unfold Allows; decide)
private theorem ustate168:Covers state16 29 20 56 24:=
  checked 291 36145016142481542 rfl (by decide) (by unfold Allows; decide)
private theorem ustate169:Covers state16 29 14 56 24:=
  byIndex 19 ustate167 ustate168
private theorem ustate1610:Covers state16 1 14 56 24:=
  byTotal 28 ustate166 ustate169
private theorem ustate1611:Covers state16 1 3 56 24:=
  byIndex 13 ustate165 ustate1610
private theorem lstate161:LowCovers state16 1 2 56 24:=
  checkedLow 2776752137800680 rfl (by unfold Allows; decide)

theorem state16_cert:Certified (prefixPlan 21 9 648 59449380762242156) ∧ LowCertified (prefixPlan 21 9 648 59449380762242156):=
  ⟨ustate1611,lstate161⟩

private def state17:=pref 22 9 49 22 10 50384998972066755
private theorem ustate171:Covers state17 1 3 25 12:=
  checked 225 5447878997584667 rfl (by decide) (by unfold Allows; decide)
private theorem ustate172:Covers state17 26 3 49 7:=
  checked 273 2264046727271412 rfl (by decide) (by unfold Allows; decide)
private theorem ustate173:Covers state17 26 8 49 12:=
  checked 284 7899666738673439 rfl (by decide) (by unfold Allows; decide)
private theorem ustate174:Covers state17 26 3 49 12:=
  byIndex 7 ustate172 ustate173
private theorem ustate175:Covers state17 1 3 49 12:=
  byTotal 25 ustate171 ustate174
private theorem ustate176:Covers state17 1 13 49 22:=
  checked 284 25633152442161488 rfl (by decide) (by unfold Allows; decide)
private theorem ustate177:Covers state17 1 3 49 22:=
  byIndex 12 ustate175 ustate176
private theorem lstate171:LowCovers state17 1 2 49 22:=
  checkedLow 1998515470465184 rfl (by unfold Allows; decide)

theorem state17_cert:Certified (prefixPlan 22 9 681 50384998972066755) ∧ LowCertified (prefixPlan 22 9 681 50384998972066755):=
  ⟨ustate177,lstate171⟩

private def state18:=pref 23 9 41 20 9 41320614918104942
private theorem ustate181:Covers state18 1 3 41 11:=
  checked 243 5117809532262845 rfl (by decide) (by unfold Allows; decide)
private theorem ustate182:Covers state18 1 12 41 20:=
  checked 287 16123408780218040 rfl (by decide) (by unfold Allows; decide)
private theorem ustate183:Covers state18 1 3 41 20:=
  byIndex 11 ustate181 ustate182
private theorem lstate181:LowCovers state18 1 2 41 20:=
  checkedLow 1335211441252429 rfl (by unfold Allows; decide)

theorem state18_cert:Certified (prefixPlan 23 9 727 41320614918104942) ∧ LowCertified (prefixPlan 23 9 727 41320614918104942):=
  ⟨ustate183,lstate181⟩

private def state19:=pref 24 9 32 16 8 32256228389880710
private theorem ustate191:Covers state19 1 3 32 9:=
  checked 261 3198622094474958 rfl (by decide) (by unfold Allows; decide)
private theorem ustate192:Covers state19 1 10 32 16:=
  checked 290 8345255798690585 rfl (by decide) (by unfold Allows; decide)
private theorem ustate193:Covers state19 1 3 32 16:=
  byIndex 9 ustate191 ustate192
private theorem lstate191:LowCovers state19 1 2 32 16:=
  checkedLow 642515373463008 rfl (by unfold Allows; decide)

theorem state19_cert:Certified (prefixPlan 24 9 798 32256228389880710) ∧ LowCertified (prefixPlan 24 9 798 32256228389880710):=
  ⟨ustate193,lstate191⟩

private def state20:=pref 25 9 14 10 6 23191839167563558
private theorem ustate201:Covers state20 1 3 14 10:=
  checked 279 1400094351423951 rfl (by decide) (by unfold Allows; decide)
private theorem lstate201:LowCovers state20 1 2 14 10:=
  checkedLow 87756271760511 rfl (by unfold Allows; decide)

theorem state20_cert:Certified (prefixPlan 25 9 987 23191839167563558) ∧ LowCertified (prefixPlan 25 9 987 23191839167563558):=
  ⟨ustate201,lstate201⟩

private def state21:=pref 13 10 80 26 12 87414768615686638
private theorem ustate211:Covers state21 1 3 20 14:=
  checked 152 7808252259080487 rfl (by decide) (by unfold Allows; decide)
private theorem ustate212:Covers state21 21 3 40 14:=
  checked 236 9041026251108848 rfl (by decide) (by unfold Allows; decide)
private theorem ustate213:Covers state21 1 3 40 14:=
  byTotal 20 ustate211 ustate212
private theorem ustate214:Covers state21 1 15 40 26:=
  checked 271 31052609569891647 rfl (by decide) (by unfold Allows; decide)
private theorem ustate215:Covers state21 1 3 40 26:=
  byIndex 14 ustate213 ustate214
private theorem ustate216:Covers state21 41 3 60 8:=
  checked 260 3191187478099826 rfl (by decide) (by unfold Allows; decide)
private theorem ustate217:Covers state21 41 9 60 14:=
  checked 275 11086121308465510 rfl (by decide) (by unfold Allows; decide)
private theorem ustate218:Covers state21 41 3 60 14:=
  byIndex 8 ustate216 ustate217
private theorem ustate219:Covers state21 61 3 80 8:=
  checked 271 4033433372827886 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2110:Covers state21 61 9 80 14:=
  checked 280 14330579143573578 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2111:Covers state21 61 3 80 14:=
  byIndex 8 ustate219 ustate2110
private theorem ustate2112:Covers state21 41 3 80 14:=
  byTotal 60 ustate218 ustate2111
private theorem ustate2113:Covers state21 41 15 60 26:=
  checked 282 42736442916725696 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2114:Covers state21 61 15 80 20:=
  checked 285 31026220812076481 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2115:Covers state21 61 21 80 26:=
  checked 289 54202483145292529 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2116:Covers state21 61 15 80 26:=
  byIndex 20 ustate2114 ustate2115
private theorem ustate2117:Covers state21 41 15 80 26:=
  byTotal 60 ustate2113 ustate2116
private theorem ustate2118:Covers state21 41 3 80 26:=
  byIndex 14 ustate2112 ustate2117
private theorem ustate2119:Covers state21 1 3 80 26:=
  byTotal 40 ustate215 ustate2118
private theorem lstate211:LowCovers state21 1 2 80 26:=
  checkedLow 4983932974227517 rfl (by unfold Allows; decide)

theorem state21_cert:Certified (prefixPlan 13 10 595 87414768615686638) ∧ LowCertified (prefixPlan 13 10 595 87414768615686638):=
  ⟨ustate2119,lstate211⟩

private def state22:=pref 14 10 75 24 11 75171717835990306
private theorem ustate221:Covers state22 1 3 19 13:=
  checked 170 6220498030822967 rfl (by decide) (by unfold Allows; decide)
private theorem ustate222:Covers state22 20 3 38 13:=
  checked 242 7917432606734811 rfl (by decide) (by unfold Allows; decide)
private theorem ustate223:Covers state22 1 3 38 13:=
  byTotal 19 ustate221 ustate222
private theorem ustate224:Covers state22 1 14 38 24:=
  checked 273 27669856390978385 rfl (by decide) (by unfold Allows; decide)
private theorem ustate225:Covers state22 1 3 38 24:=
  byIndex 13 ustate223 ustate224
private theorem ustate226:Covers state22 39 3 57 8:=
  checked 264 2974143707674689 rfl (by decide) (by unfold Allows; decide)
private theorem ustate227:Covers state22 39 9 57 13:=
  checked 278 9869178941977154 rfl (by decide) (by unfold Allows; decide)
private theorem ustate228:Covers state22 39 3 57 13:=
  byIndex 8 ustate226 ustate227
private theorem ustate229:Covers state22 58 3 75 8:=
  checked 274 3729255007398271 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2210:Covers state22 58 9 75 13:=
  checked 283 12596430576848781 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2211:Covers state22 58 3 75 13:=
  byIndex 8 ustate229 ustate2210
private theorem ustate2212:Covers state22 39 3 75 13:=
  byTotal 57 ustate228 ustate2211
private theorem ustate2213:Covers state22 39 14 57 24:=
  checked 284 38096494711793587 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2214:Covers state22 58 14 75 19:=
  checked 287 27852199478763257 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2215:Covers state22 58 20 75 24:=
  checked 290 47936957233584178 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2216:Covers state22 58 14 75 24:=
  byIndex 19 ustate2214 ustate2215
private theorem ustate2217:Covers state22 39 14 75 24:=
  byTotal 57 ustate2213 ustate2216
private theorem ustate2218:Covers state22 39 3 75 24:=
  byIndex 13 ustate2212 ustate2217
private theorem ustate2219:Covers state22 1 3 75 24:=
  byTotal 38 ustate225 ustate2218
private theorem lstate221:LowCovers state22 1 2 75 24:=
  checkedLow 3961036744893615 rfl (by unfold Allows; decide)

theorem state22_cert:Certified (prefixPlan 14 10 615 75171717835990306) ∧ LowCertified (prefixPlan 14 10 615 75171717835990306):=
  ⟨ustate2219,lstate221⟩

private def state23:=pref 15 10 69 23 11 62928666139554022
private theorem ustate231:Covers state23 1 3 18 13:=
  checked 188 5266034076407190 rfl (by decide) (by unfold Allows; decide)
private theorem ustate232:Covers state23 19 3 35 13:=
  checked 249 7059849529318445 rfl (by decide) (by unfold Allows; decide)
private theorem ustate233:Covers state23 1 3 35 13:=
  byTotal 18 ustate231 ustate232
private theorem ustate234:Covers state23 1 14 35 23:=
  checked 277 20197659353855997 rfl (by decide) (by unfold Allows; decide)
private theorem ustate235:Covers state23 1 3 35 23:=
  byIndex 13 ustate233 ustate234
private theorem ustate236:Covers state23 36 3 52 8:=
  checked 267 2675500212227127 rfl (by decide) (by unfold Allows; decide)
private theorem ustate237:Covers state23 36 9 52 13:=
  checked 281 8897797592298665 rfl (by decide) (by unfold Allows; decide)
private theorem ustate238:Covers state23 36 3 52 13:=
  byIndex 8 ustate236 ustate237
private theorem ustate239:Covers state23 53 3 69 8:=
  checked 276 3399550651955985 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2310:Covers state23 53 9 69 13:=
  checked 284 11548370582893852 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2311:Covers state23 53 3 69 13:=
  byIndex 8 ustate239 ustate2310
private theorem ustate2312:Covers state23 36 3 69 13:=
  byTotal 52 ustate238 ustate2311
private theorem ustate2313:Covers state23 36 14 69 23:=
  checked 286 36345794437432552 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2314:Covers state23 36 3 69 23:=
  byIndex 13 ustate2312 ustate2313
private theorem ustate2315:Covers state23 1 3 69 23:=
  byTotal 35 ustate235 ustate2314
private theorem lstate231:LowCovers state23 1 2 69 23:=
  checkedLow 3306831760887219 rfl (by unfold Allows; decide)

theorem state23_cert:Certified (prefixPlan 15 10 638 62928666139554022) ∧ LowCertified (prefixPlan 15 10 638 62928666139554022):=
  ⟨ustate2315,lstate231⟩

private def state24:=pref 16 10 63 21 10 50685613390737692
private theorem ustate241:Covers state24 1 3 16 12:=
  checked 206 4015867602519712 rfl (by decide) (by unfold Allows; decide)
private theorem ustate242:Covers state24 17 3 32 12:=
  checked 255 5950259368482407 rfl (by decide) (by unfold Allows; decide)
private theorem ustate243:Covers state24 1 3 32 12:=
  byTotal 16 ustate241 ustate242
private theorem ustate244:Covers state24 1 13 32 21:=
  checked 280 17174889584582395 rfl (by decide) (by unfold Allows; decide)
private theorem ustate245:Covers state24 1 3 32 21:=
  byIndex 12 ustate243 ustate244
private theorem ustate246:Covers state24 33 3 48 7:=
  checked 271 2206127356979224 rfl (by decide) (by unfold Allows; decide)
private theorem ustate247:Covers state24 33 8 48 12:=
  checked 282 7750826952582797 rfl (by decide) (by unfold Allows; decide)
private theorem ustate248:Covers state24 33 3 48 12:=
  byIndex 7 ustate246 ustate247
private theorem ustate249:Covers state24 49 3 63 7:=
  checked 279 2786077423787645 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2410:Covers state24 49 8 63 12:=
  checked 286 9908842795985181 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2411:Covers state24 49 3 63 12:=
  byIndex 7 ustate249 ustate2410
private theorem ustate2412:Covers state24 33 3 63 12:=
  byTotal 48 ustate248 ustate2411
private theorem ustate2413:Covers state24 33 13 63 21:=
  checked 287 31105555110310567 rfl (by decide) (by unfold Allows; decide)
private theorem ustate2414:Covers state24 33 3 63 21:=
  byIndex 12 ustate2412 ustate2413
private theorem ustate2415:Covers state24 1 3 63 21:=
  byTotal 32 ustate245 ustate2414
private theorem lstate241:LowCovers state24 1 2 63 21:=
  checkedLow 2491256503602714 rfl (by unfold Allows; decide)

theorem state24_cert:Certified (prefixPlan 16 10 667 50685613390737692) ∧ LowCertified (prefixPlan 16 10 667 50685613390737692):=
  ⟨ustate2415,lstate241⟩

private def state25:=pref 17 10 56 19 10 38442559444546731
private theorem ustate251:Covers state25 1 3 28 11:=
  checked 225 3847929274456512 rfl (by decide) (by unfold Allows; decide)
private theorem ustate252:Covers state25 1 12 28 19:=
  checked 283 11202953834931739 rfl (by decide) (by unfold Allows; decide)
private theorem ustate253:Covers state25 1 3 28 19:=
  byIndex 11 ustate251 ustate252
private theorem ustate254:Covers state25 29 3 56 11:=
  checked 275 5923509685296942 rfl (by decide) (by unfold Allows; decide)
private theorem ustate255:Covers state25 29 12 56 19:=
  checked 289 20769044483640835 rfl (by decide) (by unfold Allows; decide)
private theorem ustate256:Covers state25 29 3 56 19:=
  byIndex 11 ustate254 ustate255
private theorem ustate257:Covers state25 1 3 56 19:=
  byTotal 28 ustate253 ustate256
private theorem lstate251:LowCovers state25 1 2 56 19:=
  checkedLow 1784168183638308 rfl (by unfold Allows; decide)

theorem state25_cert:Certified (prefixPlan 17 10 703 38442559444546731) ∧ LowCertified (prefixPlan 17 10 703 38442559444546731):=
  ⟨ustate257,lstate251⟩

private def state26:=pref 18 10 48 16 9 26199504146632066
private theorem ustate261:Covers state26 1 3 24 9:=
  checked 243 2629384572820174 rfl (by decide) (by unfold Allows; decide)
private theorem ustate262:Covers state26 1 10 24 16:=
  checked 284 6606821821144132 rfl (by decide) (by unfold Allows; decide)
private theorem ustate263:Covers state26 1 3 24 16:=
  byIndex 9 ustate261 ustate262
private theorem ustate264:Covers state26 25 3 48 9:=
  checked 279 4351238469594029 rfl (by decide) (by unfold Allows; decide)
private theorem ustate265:Covers state26 25 10 48 16:=
  checked 290 12318927345236592 rfl (by decide) (by unfold Allows; decide)
private theorem ustate266:Covers state26 25 3 48 16:=
  byIndex 9 ustate264 ustate265
private theorem ustate267:Covers state26 1 3 48 16:=
  byTotal 24 ustate263 ustate266
private theorem lstate261:LowCovers state26 1 2 48 16:=
  checkedLow 1061186705072176 rfl (by unfold Allows; decide)

theorem state26_cert:Certified (prefixPlan 18 10 753 26199504146632066) ∧ LowCertified (prefixPlan 18 10 753 26199504146632066):=
  ⟨ustate267,lstate261⟩

private def state27:=pref 19 10 38 13 8 13956447333290135
private theorem ustate271:Covers state27 1 3 19 8:=
  checked 261 1010531147722665 rfl (by decide) (by unfold Allows; decide)
private theorem ustate272:Covers state27 1 9 19 13:=
  checked 288 3287600053807611 rfl (by decide) (by unfold Allows; decide)
private theorem ustate273:Covers state27 1 3 19 13:=
  byIndex 8 ustate271 ustate272
private theorem ustate274:Covers state27 20 3 38 8:=
  checked 284 1807115547736846 rfl (by decide) (by unfold Allows; decide)
private theorem ustate275:Covers state27 20 9 38 13:=
  checked 293 6190735767916445 rfl (by decide) (by unfold Allows; decide)
private theorem ustate276:Covers state27 20 3 38 13:=
  byIndex 8 ustate274 ustate275
private theorem ustate277:Covers state27 1 3 38 13:=
  byTotal 19 ustate273 ustate276
private theorem lstate271:LowCovers state27 1 2 38 13:=
  checkedLow 531705697983873 rfl (by unfold Allows; decide)

theorem state27_cert:Certified (prefixPlan 19 10 835 13956447333290135) ∧ LowCertified (prefixPlan 19 10 835 13956447333290135):=
  ⟨ustate277,lstate271⟩

set_option maxHeartbeats 16000000 in
private theorem short01:Part27.prefixBound 19 8 519 < Part27.mass:=
  projected_short 519 519 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short02:Part27.prefixBound 20 8 531 < Part27.mass:=
  projected_short 531 531 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short03:Part27.prefixBound 21 8 545 < Part27.mass:=
  projected_short 545 545 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short04:Part27.prefixBound 22 8 560 < Part27.mass:=
  projected_short 560 560 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short05:Part27.prefixBound 23 8 578 < Part27.mass:=
  projected_short 578 578 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short06:Part27.prefixBound 24 8 599 < Part27.mass:=
  projected_short 599 599 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short07:Part27.prefixBound 25 8 624 < Part27.mass:=
  projected_short 624 624 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short08:Part27.prefixBound 26 8 655 < Part27.mass:=
  projected_short 655 655 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short09:Part27.prefixBound 14 9 524 < Part27.mass:=
  projected_short 524 524 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short10:Part27.prefixBound 15 9 535 < Part27.mass:=
  projected_short 535 535 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short11:Part27.prefixBound 16 9 549 < Part27.mass:=
  projected_short 549 549 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short12:Part27.prefixBound 17 9 563 < Part27.mass:=
  projected_short 563 563 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short13:Part27.prefixBound 18 9 580 < Part27.mass:=
  projected_short 580 580 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short14:Part27.prefixBound 19 9 599 < Part27.mass:=
  projected_short 599 599 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short15:Part27.prefixBound 20 9 621 < Part27.mass:=
  projected_short 621 621 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short16:Part27.prefixBound 21 9 648 < Part27.mass:=
  projected_short 648 648 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short17:Part27.prefixBound 22 9 681 < Part27.mass:=
  projected_short 681 681 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short18:Part27.prefixBound 23 9 727 < Part27.mass:=
  projected_short 727 727 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short19:Part27.prefixBound 24 9 798 < Part27.mass:=
  projected_short 798 798 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short20:Part27.prefixBound 25 9 987 < Part27.mass:=
  projected_short 987 987 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short21:Part27.prefixBound 13 10 595 < Part27.mass:=
  projected_short 595 595 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short22:Part27.prefixBound 14 10 615 < Part27.mass:=
  projected_short 615 615 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short23:Part27.prefixBound 15 10 638 < Part27.mass:=
  projected_short 638 638 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short24:Part27.prefixBound 16 10 667 < Part27.mass:=
  projected_short 667 667 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short25:Part27.prefixBound 17 10 703 < Part27.mass:=
  projected_short 703 703 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short26:Part27.prefixBound 18 10 753 < Part27.mass:=
  projected_short 753 753 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short27:Part27.prefixBound 19 10 835 < Part27.mass:=
  projected_short 835 835 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
theorem end20_10:Part27.prefixBound 20 10 1158 < Part27.mass:=
  projected_short 1158 1069 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
theorem end14_11:Part27.prefixBound 14 11 1069 < Part27.mass:=
  projected_short 1069 993 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
theorem end5_12:Part27.prefixBound 5 12 993 < Part27.mass:=
  by rw [Proof07.Prefix.prefix_eq]; decide +kernel
set_option maxHeartbeats 16000000 in
theorem end6_12:Part27.prefixBound 6 12 993 < Part27.mass:=
  by rw [Proof07.Prefix.prefix_eq]; decide +kernel
set_option maxHeartbeats 16000000 in
theorem end7_12:Part27.prefixBound 7 12 993 < Part27.mass:=
  by rw [Proof07.Prefix.prefix_eq]; decide +kernel
inductive PrefixCase:ℕ → ℕ → ℕ → ℕ → Prop where
  | row01:PrefixCase 19 8 519 130403522811716254
  | row02:PrefixCase 20 8 531 123982851332083243
  | row03:PrefixCase 21 8 545 117562177981552373
  | row04:PrefixCase 22 8 560 111141502568356612
  | row05:PrefixCase 23 8 578 104720824891374439
  | row06:PrefixCase 24 8 599 98300144740129847
  | row07:PrefixCase 25 8 624 91879461894792336
  | row08:PrefixCase 26 8 655 85458776126176918
  | row09:PrefixCase 14 9 524 122900005622992488
  | row10:PrefixCase 15 9 535 113835634571770804
  | row11:PrefixCase 16 9 549 104771262468169074
  | row12:PrefixCase 17 9 563 95706889167192713
  | row13:PrefixCase 18 9 580 86642514514492649
  | row14:PrefixCase 19 9 599 77578138346365317
  | row15:PrefixCase 20 9 621 68513760489752667
  | row16:PrefixCase 21 9 648 59449380762242156
  | row17:PrefixCase 22 9 681 50384998972066755
  | row18:PrefixCase 23 9 727 41320614918104942
  | row19:PrefixCase 24 9 798 32256228389880710
  | row20:PrefixCase 25 9 987 23191839167563558
  | row21:PrefixCase 13 10 595 87414768615686638
  | row22:PrefixCase 14 10 615 75171717835990306
  | row23:PrefixCase 15 10 638 62928666139554022
  | row24:PrefixCase 16 10 667 50685613390737692
  | row25:PrefixCase 17 10 703 38442559444546731
  | row26:PrefixCase 18 10 753 26199504146632066
  | row27:PrefixCase 19 10 835 13956447333290135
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
theorem PrefixCase.small {b j n limit:ℕ} (h:PrefixCase b j n limit) :
    (prefixPlan b j n limit).«Z» < K1.p:=by
  cases h <;> decide

end
end Koala6979.Proof08
