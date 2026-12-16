import ProximityPrize.SubmissionLower.Proof07Prefix
import ProximityPrize.SubmissionLower.Proof08Boost87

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

theorem checked {p:Plan} {a i b j:ℕ} (e n:ℕ)
    (eq:fee p (cap p b j) e = n)
    (h:0 < a ∧ p.v ≤ 73 ∧ 10 < e ∧ ((e ≤ floor85 i ∧ (e ≤ 14 ∨ j < 11 ∨ 11 < i)) ∨ e ≤ corner a i ∨
      allowance < (a+5*i)*(Part28.mass-(e-1)*Part28.supportSize) +
        p.v*(Part28.mass-14*Part28.supportSize)))
    (hf:Allows p a i n):Covers p a i b j:=
  tile e h (by rw [eq]; exact hf)

theorem extraCheck {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:fee p (cap p b j) 272 = n)
    (h:300 ≤ a+5*i ∧ p.cut.b = 0 ∧ p.cut.j = 0 ∧ p.cut.t = 0)
    (hf:Allows p a i n):Covers p a i b j:=
  EscapeTile h (by rw [eq]; exact hf)

theorem checkedLow {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:lowerFee b j = n) (hf:Allows p a i n):LowCovers p a i b j:=
  lowTile (by rw [eq]; exact hf)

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
  checked 15 45015474882249220 rfl (by decide) (by unfold Allows; decide)
private theorem ufull7:Covers full 17 9 21 10:=
  checked 15 58526795842077420 rfl (by decide) (by unfold Allows; decide)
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
private theorem ufull20:Covers full 22 9 24 10:=
  checked 15 66633588417974340 rfl (by decide) (by unfold Allows; decide)
private theorem ufull21:Covers full 25 9 26 9:=
  checked 15 67152457882273220 rfl (by decide) (by unfold Allows; decide)
private theorem ufull22:Covers full 27 9 27 9:=
  checked 15 69671045378678760 rfl (by decide) (by unfold Allows; decide)
private theorem ufull23:Covers full 25 9 27 9:=
  byTotal 26 ufull21 ufull22
private theorem ufull24:Covers full 25 10 27 10:=
  checked 18 59792304795097008 rfl (by decide) (by unfold Allows; decide)
private theorem ufull25:Covers full 25 9 27 10:=
  byIndex 9 ufull23 ufull24
private theorem ufull26:Covers full 22 9 27 10:=
  byTotal 24 ufull20 ufull25
private theorem ufull27:Covers full 22 7 27 10:=
  byIndex 8 ufull19 ufull26
private theorem ufull28:Covers full 28 7 32 8:=
  checked 14 47705596894809730 rfl (by decide) (by unfold Allows; decide)
private theorem ufull29:Covers full 28 9 28 9:=
  checked 15 72189632875084300 rfl (by decide) (by unfold Allows; decide)
private theorem ufull30:Covers full 29 9 29 9:=
  checked 17 64035617461277005 rfl (by decide) (by unfold Allows; decide)
private theorem ufull31:Covers full 28 9 29 9:=
  byTotal 28 ufull29 ufull30
private theorem ufull32:Covers full 30 9 30 9:=
  checked 18 61781446294316304 rfl (by decide) (by unfold Allows; decide)
private theorem ufull33:Covers full 28 9 30 9:=
  byTotal 29 ufull31 ufull32
private theorem ufull34:Covers full 28 10 30 10:=
  checked 29 38237157032200698 rfl (by decide) (by unfold Allows; decide)
private theorem ufull35:Covers full 28 9 30 10:=
  byIndex 9 ufull33 ufull34
private theorem ufull36:Covers full 31 9 32 10:=
  checked 22 55737917023389132 rfl (by decide) (by unfold Allows; decide)
private theorem ufull37:Covers full 28 9 32 10:=
  byTotal 30 ufull35 ufull36
private theorem ufull38:Covers full 28 7 32 10:=
  byIndex 8 ufull28 ufull37
private theorem ufull39:Covers full 22 7 32 10:=
  byTotal 27 ufull27 ufull38
private theorem ufull40:Covers full 33 7 42 8:=
  checked 14 62569980299650167 rfl (by decide) (by unfold Allows; decide)
private theorem ufull41:Covers full 33 9 42 10:=
  checked 29 53203543326164243 rfl (by decide) (by unfold Allows; decide)
private theorem ufull42:Covers full 33 7 42 10:=
  byIndex 8 ufull40 ufull41
private theorem ufull43:Covers full 22 7 42 10:=
  byTotal 32 ufull39 ufull42
private theorem ufull44:Covers full 22 3 42 10:=
  byIndex 6 ufull18 ufull43
private theorem ufull45:Covers full 1 3 42 10:=
  byTotal 21 ufull11 ufull44
private theorem ufull46:Covers full 1 11 3 12:=
  empty_tile (by decide)
private theorem ufull47:Covers full 4 11 6 11:=
  checked 14 35005152941109403 rfl (by decide) (by unfold Allows; decide)
private theorem ufull48:Covers full 4 12 6 12:=
  checked 15 59728526460329840 rfl (by decide) (by unfold Allows; decide)
private theorem ufull49:Covers full 4 11 6 12:=
  byIndex 11 ufull47 ufull48
private theorem ufull50:Covers full 1 11 6 12:=
  byTotal 3 ufull46 ufull49
private theorem ufull51:Covers full 1 13 6 14:=
  checked 15 67957887274900440 rfl (by decide) (by unfold Allows; decide)
private theorem ufull52:Covers full 1 11 6 14:=
  byIndex 12 ufull50 ufull51
private theorem ufull53:Covers full 7 11 9 11:=
  checked 14 37753485580366014 rfl (by decide) (by unfold Allows; decide)
private theorem ufull54:Covers full 7 12 9 12:=
  checked 15 64206453380302280 rfl (by decide) (by unfold Allows; decide)
private theorem ufull55:Covers full 7 11 9 12:=
  byIndex 11 ufull53 ufull54
private theorem ufull56:Covers full 10 11 11 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem ufull57:Covers full 10 12 11 12:=
  checked 15 67191737993617240 rfl (by decide) (by unfold Allows; decide)
private theorem ufull58:Covers full 10 11 11 12:=
  byIndex 11 ufull56 ufull57
private theorem ufull59:Covers full 7 11 11 12:=
  byTotal 9 ufull55 ufull58
private theorem ufull60:Covers full 7 13 9 14:=
  checked 15 72435814194872880 rfl (by decide) (by unfold Allows; decide)
private theorem ufull61:Covers full 10 13 11 14:=
  checked 18 60336879046550272 rfl (by decide) (by unfold Allows; decide)
private theorem ufull62:Covers full 7 13 11 14:=
  byTotal 9 ufull60 ufull61
private theorem ufull63:Covers full 7 11 11 14:=
  byIndex 12 ufull59 ufull62
private theorem ufull64:Covers full 1 11 11 14:=
  byTotal 6 ufull52 ufull63
private theorem ufull65:Covers full 12 11 14 11:=
  checked 14 46137256441340880 rfl (by decide) (by unfold Allows; decide)
private theorem ufull66:Covers full 12 12 14 12:=
  checked 15 71669664913589680 rfl (by decide) (by unfold Allows; decide)
private theorem ufull67:Covers full 12 11 14 12:=
  byIndex 11 ufull65 ufull66
private theorem ufull68:Covers full 15 11 16 11:=
  checked 14 52433854741397040 rfl (by decide) (by unfold Allows; decide)
private theorem ufull69:Covers full 15 12 16 12:=
  checked 18 61382050020740864 rfl (by decide) (by unfold Allows; decide)
private theorem ufull70:Covers full 15 11 16 12:=
  byIndex 11 ufull68 ufull69
private theorem ufull71:Covers full 12 11 16 12:=
  byTotal 14 ufull67 ufull70
private theorem ufull72:Covers full 17 11 19 11:=
  checked 14 61878752191481280 rfl (by decide) (by unfold Allows; decide)
private theorem ufull73:Covers full 17 12 19 12:=
  checked 26 47039576708486337 rfl (by decide) (by unfold Allows; decide)
private theorem ufull74:Covers full 17 11 19 12:=
  byIndex 11 ufull72 ufull73
private theorem ufull75:Covers full 20 11 21 11:=
  checked 18 49995257027127456 rfl (by decide) (by unfold Allows; decide)
private theorem ufull76:Covers full 20 12 21 12:=
  checked 36 36041311321754574 rfl (by decide) (by unfold Allows; decide)
private theorem ufull77:Covers full 20 11 21 12:=
  byIndex 11 ufull75 ufull76
private theorem ufull78:Covers full 17 11 21 12:=
  byTotal 19 ufull74 ufull77
private theorem ufull79:Covers full 12 11 21 12:=
  byTotal 16 ufull71 ufull78
private theorem ufull80:Covers full 12 13 21 14:=
  checked 26 57465986993550490 rfl (by decide) (by unfold Allows; decide)
private theorem ufull81:Covers full 12 11 21 14:=
  byIndex 12 ufull79 ufull80
private theorem ufull82:Covers full 1 11 21 14:=
  byTotal 11 ufull64 ufull81
private theorem ufull83:Covers full 1 15 6 16:=
  checked 22 73888574201476054 rfl (by decide) (by unfold Allows; decide)
private theorem ufull84:Covers full 1 17 6 18:=
  checked 54 43370805599354456 rfl (by decide) (by unfold Allows; decide)
private theorem ufull85:Covers full 1 15 6 18:=
  byIndex 16 ufull83 ufull84
private theorem ufull86:Covers full 7 15 11 18:=
  checked 42 61881816442954473 rfl (by decide) (by unfold Allows; decide)
private theorem ufull87:Covers full 1 15 11 18:=
  byTotal 6 ufull85 ufull86
private theorem ufull88:Covers full 12 15 21 18:=
  checked 56 53138685899839978 rfl (by decide) (by unfold Allows; decide)
private theorem ufull89:Covers full 1 15 21 18:=
  byTotal 11 ufull87 ufull88
private theorem ufull90:Covers full 1 11 21 18:=
  byIndex 14 ufull82 ufull89
private theorem ufull91:Covers full 22 11 27 14:=
  checked 26 73020863605324904 rfl (by decide) (by unfold Allows; decide)
private theorem ufull92:Covers full 28 11 32 14:=
  checked 45 47086071380511485 rfl (by decide) (by unfold Allows; decide)
private theorem ufull93:Covers full 22 11 32 14:=
  byTotal 27 ufull91 ufull92
private theorem ufull94:Covers full 33 11 42 14:=
  checked 59 45962236930348242 rfl (by decide) (by unfold Allows; decide)
private theorem ufull95:Covers full 22 11 42 14:=
  byTotal 32 ufull93 ufull94
private theorem ufull96:Covers full 22 15 42 18:=
  checked 81 68326218258575464 rfl (by decide) (by unfold Allows; decide)
private theorem ufull97:Covers full 22 11 42 18:=
  byIndex 14 ufull95 ufull96
private theorem ufull98:Covers full 1 11 42 18:=
  byTotal 21 ufull90 ufull97
private theorem ufull99:Covers full 1 3 42 18:=
  byIndex 10 ufull45 ufull98
private theorem ufull100:Covers full 43 3 48 4:=
  checked 14 14424716666036181 rfl (by decide) (by unfold Allows; decide)
private theorem ufull101:Covers full 43 5 48 6:=
  checked 14 58857592663716087 rfl (by decide) (by unfold Allows; decide)
private theorem ufull102:Covers full 43 3 48 6:=
  byIndex 4 ufull100 ufull101
private theorem ufull103:Covers full 49 3 53 4:=
  checked 14 15935331412339090 rfl (by decide) (by unfold Allows; decide)
private theorem ufull104:Covers full 49 5 53 6:=
  checked 15 59550652737108080 rfl (by decide) (by unfold Allows; decide)
private theorem ufull105:Covers full 49 3 53 6:=
  byIndex 4 ufull103 ufull104
private theorem ufull106:Covers full 43 3 53 6:=
  byTotal 48 ufull102 ufull105
private theorem ufull107:Covers full 54 3 63 4:=
  checked 14 18956560904944909 rfl (by decide) (by unfold Allows; decide)
private theorem ufull108:Covers full 54 5 63 6:=
  checked 32 29274360687384033 rfl (by decide) (by unfold Allows; decide)
private theorem ufull109:Covers full 54 3 63 6:=
  byIndex 4 ufull107 ufull108
private theorem ufull110:Covers full 43 3 63 6:=
  byTotal 53 ufull106 ufull109
private theorem ufull111:Covers full 43 7 53 10:=
  checked 29 66922730762297492 rfl (by decide) (by unfold Allows; decide)
private theorem ufull112:Covers full 54 7 63 10:=
  checked 62 34987503438230705 rfl (by decide) (by unfold Allows; decide)
private theorem ufull113:Covers full 43 7 63 10:=
  byTotal 53 ufull111 ufull112
private theorem ufull114:Covers full 43 3 63 10:=
  byIndex 6 ufull110 ufull113
private theorem ufull115:Covers full 64 3 84 6:=
  checked 32 39003054373127619 rfl (by decide) (by unfold Allows; decide)
private theorem ufull116:Covers full 64 7 84 10:=
  checked 85 33478454624767718 rfl (by decide) (by unfold Allows; decide)
private theorem ufull117:Covers full 64 3 84 10:=
  byIndex 6 ufull115 ufull116
private theorem ufull118:Covers full 43 3 84 10:=
  byTotal 63 ufull114 ufull117
private theorem ufull119:Covers full 43 11 63 14:=
  checked 83 47825660441841774 rfl (by decide) (by unfold Allows; decide)
private theorem ufull120:Covers full 43 15 63 18:=
  checked 119 67826798012121268 rfl (by decide) (by unfold Allows; decide)
private theorem ufull121:Covers full 43 11 63 18:=
  byIndex 14 ufull119 ufull120
private theorem ufull122:Covers full 64 11 84 18:=
  checked 120 88943351407207249 rfl (by decide) (by unfold Allows; decide)
private theorem ufull123:Covers full 43 11 84 18:=
  byTotal 63 ufull121 ufull122
private theorem ufull124:Covers full 43 3 84 18:=
  byIndex 10 ufull118 ufull123
private theorem ufull125:Covers full 1 3 84 18:=
  byTotal 42 ufull99 ufull124
private theorem ufull126:Covers full 1 19 21 26:=
  checked 79 84855534324510303 rfl (by decide) (by unfold Allows; decide)
private theorem ufull127:Covers full 22 19 42 26:=
  checked 117 89743065111900837 rfl (by decide) (by unfold Allows; decide)
private theorem ufull128:Covers full 1 19 42 26:=
  byTotal 21 ufull126 ufull127
private theorem ufull129:Covers full 1 27 42 34:=
  checked 142 138692286143332587 rfl (by decide) (by unfold Allows; decide)
private theorem ufull130:Covers full 1 19 42 34:=
  byIndex 26 ufull128 ufull129
private theorem ufull131:Covers full 43 19 63 26:=
  checked 144 106331383051324578 rfl (by decide) (by unfold Allows; decide)
private theorem ufull132:Covers full 64 19 84 26:=
  checked 164 122700252159731898 rfl (by decide) (by unfold Allows; decide)
private theorem ufull133:Covers full 43 19 84 26:=
  byTotal 63 ufull131 ufull132
private theorem ufull134:Covers full 43 27 63 34:=
  checked 177 160814411863611038 rfl (by decide) (by unfold Allows; decide)
private theorem ufull135:Covers full 64 27 84 34:=
  checked 190 196177473554082415 rfl (by decide) (by unfold Allows; decide)
private theorem ufull136:Covers full 43 27 84 34:=
  byTotal 63 ufull134 ufull135
private theorem ufull137:Covers full 43 19 84 34:=
  byIndex 26 ufull133 ufull136
private theorem ufull138:Covers full 1 19 84 34:=
  byTotal 42 ufull130 ufull137
private theorem ufull139:Covers full 1 3 84 34:=
  byIndex 18 ufull125 ufull138
private theorem ufull140:Covers full 85 3 126 10:=
  checked 87 48894933714067088 rfl (by decide) (by unfold Allows; decide)
private theorem ufull141:Covers full 85 11 126 18:=
  checked 146 108274819616207063 rfl (by decide) (by unfold Allows; decide)
private theorem ufull142:Covers full 85 3 126 18:=
  byIndex 10 ufull140 ufull141
private theorem ufull143:Covers full 127 3 167 10:=
  checked 148 37494402858129174 rfl (by decide) (by unfold Allows; decide)
private theorem ufull144:Covers full 127 11 167 18:=
  checked 180 115476537170350882 rfl (by decide) (by unfold Allows; decide)
private theorem ufull145:Covers full 127 3 167 18:=
  byIndex 10 ufull143 ufull144
private theorem ufull146:Covers full 85 3 167 18:=
  byTotal 126 ufull142 ufull145
private theorem ufull147:Covers full 85 19 126 26:=
  checked 179 166356657799300999 rfl (by decide) (by unfold Allows; decide)
private theorem ufull148:Covers full 85 27 105 30:=
  checked 200 185771937341865965 rfl (by decide) (by unfold Allows; decide)
private theorem ufull149:Covers full 85 31 105 34:=
  checked 207 222493467867443641 rfl (by decide) (by unfold Allows; decide)
private theorem ufull150:Covers full 85 27 105 34:=
  byIndex 30 ufull148 ufull149
private theorem ufull151:Covers full 106 27 126 30:=
  checked 208 212918031684499005 rfl (by decide) (by unfold Allows; decide)
private theorem ufull152:Covers full 106 31 126 34:=
  checked 214 256360887845040729 rfl (by decide) (by unfold Allows; decide)
private theorem ufull153:Covers full 106 27 126 34:=
  byIndex 30 ufull151 ufull152
private theorem ufull154:Covers full 85 27 126 34:=
  byTotal 105 ufull150 ufull153
private theorem ufull155:Covers full 85 19 126 34:=
  byIndex 26 ufull147 ufull154
private theorem ufull156:Covers full 127 19 167 26:=
  checked 200 195817463454894698 rfl (by decide) (by unfold Allows; decide)
private theorem ufull157:Covers full 127 27 147 30:=
  checked 215 239147742142910363 rfl (by decide) (by unfold Allows; decide)
private theorem ufull158:Covers full 127 31 137 34:=
  checked 220 270281626691940195 rfl (by decide) (by unfold Allows; decide)
private theorem ufull159:Covers full 138 31 147 32:=
  checked 223 240777232031142172 rfl (by decide) (by unfold Allows; decide)
private theorem ufull160:Covers full 138 33 147 34:=
  extraCheck 233440993403898456 rfl (by decide) (by unfold Allows; decide)
private theorem ufull161:Covers full 138 31 147 34:=
  byIndex 32 ufull159 ufull160
private theorem ufull162:Covers full 127 31 147 34:=
  byTotal 137 ufull158 ufull161
private theorem ufull163:Covers full 127 27 147 34:=
  byIndex 30 ufull157 ufull162
private theorem ufull164:Covers full 148 27 167 30:=
  checked 220 264583771077404204 rfl (by decide) (by unfold Allows; decide)
private theorem ufull165:Covers full 148 31 167 34:=
  extraCheck 264255225623211931 rfl (by decide) (by unfold Allows; decide)
private theorem ufull166:Covers full 148 27 167 34:=
  byIndex 30 ufull164 ufull165
private theorem ufull167:Covers full 127 27 167 34:=
  byTotal 147 ufull163 ufull166
private theorem ufull168:Covers full 127 19 167 34:=
  byIndex 26 ufull156 ufull167
private theorem ufull169:Covers full 85 19 167 34:=
  byTotal 126 ufull155 ufull168
private theorem ufull170:Covers full 85 3 167 34:=
  byIndex 18 ufull146 ufull169
private theorem ufull171:Covers full 1 3 167 34:=
  byTotal 84 ufull139 ufull170
private theorem ufull172:Covers full 1 35 21 42:=
  checked 176 164027717243018888 rfl (by decide) (by unfold Allows; decide)
private theorem ufull173:Covers full 22 35 42 42:=
  checked 189 177330975245295904 rfl (by decide) (by unfold Allows; decide)
private theorem ufull174:Covers full 1 35 42 42:=
  byTotal 21 ufull172 ufull173
private theorem ufull175:Covers full 1 43 21 50:=
  checked 198 219429483944387933 rfl (by decide) (by unfold Allows; decide)
private theorem ufull176:Covers full 22 43 42 50:=
  checked 206 240422277036187982 rfl (by decide) (by unfold Allows; decide)
private theorem ufull177:Covers full 1 43 42 50:=
  byTotal 21 ufull175 ufull176
private theorem ufull178:Covers full 1 35 42 50:=
  byIndex 42 ufull174 ufull177
private theorem ufull179:Covers full 43 35 63 38:=
  checked 199 174025711867916593 rfl (by decide) (by unfold Allows; decide)
private theorem ufull180:Covers full 43 39 63 42:=
  checked 207 222278051772294098 rfl (by decide) (by unfold Allows; decide)
private theorem ufull181:Covers full 43 35 63 42:=
  byIndex 38 ufull179 ufull180
private theorem ufull182:Covers full 64 35 84 38:=
  checked 207 218809965682406152 rfl (by decide) (by unfold Allows; decide)
private theorem ufull183:Covers full 64 39 74 42:=
  checked 214 249212468917083792 rfl (by decide) (by unfold Allows; decide)
private theorem ufull184:Covers full 75 39 84 40:=
  checked 217 241281911274804075 rfl (by decide) (by unfold Allows; decide)
private theorem ufull185:Covers full 75 41 84 42:=
  checked 220 272649025620493641 rfl (by decide) (by unfold Allows; decide)
private theorem ufull186:Covers full 75 39 84 42:=
  byIndex 40 ufull184 ufull185
private theorem ufull187:Covers full 64 39 84 42:=
  byTotal 74 ufull183 ufull186
private theorem ufull188:Covers full 64 35 84 42:=
  byIndex 38 ufull182 ufull187
private theorem ufull189:Covers full 43 35 84 42:=
  byTotal 63 ufull181 ufull188
private theorem ufull190:Covers full 43 43 63 46:=
  checked 213 253445994047578097 rfl (by decide) (by unfold Allows; decide)
private theorem ufull191:Covers full 43 47 63 50:=
  checked 219 286064917859303162 rfl (by decide) (by unfold Allows; decide)
private theorem ufull192:Covers full 43 43 63 50:=
  byIndex 46 ufull190 ufull191
private theorem ufull193:Covers full 64 43 69 46:=
  checked 219 267701104458174896 rfl (by decide) (by unfold Allows; decide)
private theorem ufull194:Covers full 70 43 74 46:=
  checked 221 282828387188582991 rfl (by decide) (by unfold Allows; decide)
private theorem ufull195:Covers full 64 43 74 46:=
  byTotal 69 ufull193 ufull194
private theorem ufull196:Covers full 75 43 84 44:=
  checked 222 278985910334117420 rfl (by decide) (by unfold Allows; decide)
private theorem ufull197:Covers full 75 45 84 46:=
  extraCheck 257705903700378144 rfl (by decide) (by unfold Allows; decide)
private theorem ufull198:Covers full 75 43 84 46:=
  byIndex 44 ufull196 ufull197
private theorem ufull199:Covers full 64 43 84 46:=
  byTotal 74 ufull195 ufull198
private theorem ufull200:Covers full 64 47 69 50:=
  checked 224 303575667906578447 rfl (by decide) (by unfold Allows; decide)
private theorem ufull201:Covers full 70 47 74 50:=
  extraCheck 265825487851824529 rfl (by decide) (by unfold Allows; decide)
private theorem ufull202:Covers full 64 47 74 50:=
  byTotal 69 ufull200 ufull201
private theorem ufull203:Covers full 75 47 84 50:=
  extraCheck 298664399560277776 rfl (by decide) (by unfold Allows; decide)
private theorem ufull204:Covers full 64 47 84 50:=
  byTotal 74 ufull202 ufull203
private theorem ufull205:Covers full 64 43 84 50:=
  byIndex 46 ufull199 ufull204
private theorem ufull206:Covers full 43 43 84 50:=
  byTotal 63 ufull192 ufull205
private theorem ufull207:Covers full 43 35 84 50:=
  byIndex 42 ufull189 ufull206
private theorem ufull208:Covers full 1 35 84 50:=
  byTotal 42 ufull178 ufull207
private theorem ufull209:Covers full 1 51 11 54:=
  empty_tile (by decide)
private theorem ufull210:Covers full 12 51 21 54:=
  checked 216 270835687745968894 rfl (by decide) (by unfold Allows; decide)
private theorem ufull211:Covers full 1 51 21 54:=
  byTotal 11 ufull209 ufull210
private theorem ufull212:Covers full 1 55 11 58:=
  empty_tile (by decide)
private theorem ufull213:Covers full 12 55 21 56:=
  checked 221 273109336368003573 rfl (by decide) (by unfold Allows; decide)
private theorem ufull214:Covers full 12 57 21 58:=
  checked 224 309083343683725908 rfl (by decide) (by unfold Allows; decide)
private theorem ufull215:Covers full 12 55 21 58:=
  byIndex 56 ufull213 ufull214
private theorem ufull216:Covers full 1 55 21 58:=
  byTotal 11 ufull212 ufull215
private theorem ufull217:Covers full 1 51 21 58:=
  byIndex 54 ufull211 ufull216
private theorem ufull218:Covers full 22 51 32 54:=
  checked 219 285541293507077677 rfl (by decide) (by unfold Allows; decide)
private theorem ufull219:Covers full 33 51 42 54:=
  checked 222 298188166230465172 rfl (by decide) (by unfold Allows; decide)
private theorem ufull220:Covers full 22 51 42 54:=
  byTotal 32 ufull218 ufull219
private theorem ufull221:Covers full 22 55 27 56:=
  checked 224 279247098336609211 rfl (by decide) (by unfold Allows; decide)
private theorem ufull222:Covers full 22 57 27 58:=
  extraCheck 262942963977621690 rfl (by decide) (by unfold Allows; decide)
private theorem ufull223:Covers full 22 55 27 58:=
  byIndex 56 ufull221 ufull222
private theorem ufull224:Covers full 28 55 32 58:=
  extraCheck 270452996059024444 rfl (by decide) (by unfold Allows; decide)
private theorem ufull225:Covers full 22 55 32 58:=
  byTotal 27 ufull223 ufull224
private theorem ufull226:Covers full 33 55 42 58:=
  extraCheck 285473060221829951 rfl (by decide) (by unfold Allows; decide)
private theorem ufull227:Covers full 22 55 42 58:=
  byTotal 32 ufull225 ufull226
private theorem ufull228:Covers full 22 51 42 58:=
  byIndex 54 ufull220 ufull227
private theorem ufull229:Covers full 1 51 42 58:=
  byTotal 21 ufull217 ufull228
private theorem ufull230:Covers full 1 59 11 62:=
  empty_tile (by decide)
private theorem ufull231:Covers full 12 59 21 62:=
  extraCheck 297959126168611439 rfl (by decide) (by unfold Allows; decide)
private theorem ufull232:Covers full 1 59 21 62:=
  byTotal 11 ufull230 ufull231
private theorem ufull233:Covers full 1 63 11 66:=
  empty_tile (by decide)
private theorem ufull234:Covers full 12 63 21 64:=
  extraCheck 337462656225596073 rfl (by decide) (by unfold Allows; decide)
private theorem ufull235:Covers full 12 65 21 66:=
  empty_tile (by decide)
private theorem ufull236:Covers full 12 63 21 66:=
  byIndex 64 ufull234 ufull235
private theorem ufull237:Covers full 1 63 21 66:=
  byTotal 11 ufull233 ufull236
private theorem ufull238:Covers full 1 59 21 66:=
  byIndex 62 ufull232 ufull237
private theorem ufull239:Covers full 22 59 32 62:=
  extraCheck 316266110225308195 rfl (by decide) (by unfold Allows; decide)
private theorem ufull240:Covers full 33 59 42 62:=
  extraCheck 332908823004123427 rfl (by decide) (by unfold Allows; decide)
private theorem ufull241:Covers full 22 59 42 62:=
  byTotal 32 ufull239 ufull240
private theorem ufull242:Covers full 22 63 42 66:=
  empty_tile (by decide)
private theorem ufull243:Covers full 22 59 42 66:=
  byIndex 62 ufull241 ufull242
private theorem ufull244:Covers full 1 59 42 66:=
  byTotal 21 ufull238 ufull243
private theorem ufull245:Covers full 1 51 42 66:=
  byIndex 58 ufull229 ufull244
private theorem ufull246:Covers full 43 51 48 54:=
  checked 224 305334759315102848 rfl (by decide) (by unfold Allows; decide)
private theorem ufull247:Covers full 49 51 53 54:=
  extraCheck 257591547628659020 rfl (by decide) (by unfold Allows; decide)
private theorem ufull248:Covers full 43 51 53 54:=
  byTotal 48 ufull246 ufull247
private theorem ufull249:Covers full 54 51 63 54:=
  extraCheck 286366677299230322 rfl (by decide) (by unfold Allows; decide)
private theorem ufull250:Covers full 43 51 63 54:=
  byTotal 53 ufull248 ufull249
private theorem ufull251:Covers full 43 55 63 58:=
  extraCheck 325183878829896919 rfl (by decide) (by unfold Allows; decide)
private theorem ufull252:Covers full 43 51 63 58:=
  byIndex 54 ufull250 ufull251
private theorem ufull253:Covers full 64 51 69 54:=
  extraCheck 310631613064084757 rfl (by decide) (by unfold Allows; decide)
private theorem ufull254:Covers full 70 51 74 54:=
  extraCheck 330852392868130119 rfl (by decide) (by unfold Allows; decide)
private theorem ufull255:Covers full 64 51 74 54:=
  byTotal 69 ufull253 ufull254
private theorem ufull256:Covers full 75 51 84 52:=
  extraCheck 333932130248044770 rfl (by decide) (by unfold Allows; decide)
private theorem ufull257:Covers full 75 53 84 54:=
  empty_tile (by decide)
private theorem ufull258:Covers full 75 51 84 54:=
  byIndex 52 ufull256 ufull257
private theorem ufull259:Covers full 64 51 84 54:=
  byTotal 74 ufull255 ufull258
private theorem ufull260:Covers full 64 55 84 58:=
  empty_tile (by decide)
private theorem ufull261:Covers full 64 51 84 58:=
  byIndex 54 ufull259 ufull260
private theorem ufull262:Covers full 43 51 84 58:=
  byTotal 63 ufull252 ufull261
private theorem ufull263:Covers full 43 59 84 66:=
  empty_tile (by decide)
private theorem ufull264:Covers full 43 51 84 66:=
  byIndex 58 ufull262 ufull263
private theorem ufull265:Covers full 1 51 84 66:=
  byTotal 42 ufull245 ufull264
private theorem ufull266:Covers full 1 35 84 66:=
  byIndex 50 ufull208 ufull265
private theorem ufull267:Covers full 85 35 95 38:=
  checked 214 237687208573125522 rfl (by decide) (by unfold Allows; decide)
private theorem ufull268:Covers full 96 35 105 38:=
  checked 217 257782366693037654 rfl (by decide) (by unfold Allows; decide)
private theorem ufull269:Covers full 85 35 105 38:=
  byTotal 95 ufull267 ufull268
private theorem ufull270:Covers full 85 39 90 40:=
  checked 220 253903179630720994 rfl (by decide) (by unfold Allows; decide)
private theorem ufull271:Covers full 85 41 90 42:=
  checked 222 288189238038961571 rfl (by decide) (by unfold Allows; decide)
private theorem ufull272:Covers full 85 39 90 42:=
  byIndex 40 ufull270 ufull271
private theorem ufull273:Covers full 91 39 95 40:=
  checked 221 265974957732791019 rfl (by decide) (by unfold Allows; decide)
private theorem ufull274:Covers full 91 41 93 42:=
  checked 224 294514685140159801 rfl (by decide) (by unfold Allows; decide)
private theorem ufull275:Covers full 94 41 95 41:=
  checked 224 266873960133047651 rfl (by decide) (by unfold Allows; decide)
private theorem ufull276:Covers full 94 42 95 42:=
  extraCheck 246854821336817115 rfl (by decide) (by unfold Allows; decide)
private theorem ufull277:Covers full 94 41 95 42:=
  byIndex 41 ufull275 ufull276
private theorem ufull278:Covers full 91 41 95 42:=
  byTotal 93 ufull274 ufull277
private theorem ufull279:Covers full 91 39 95 42:=
  byIndex 40 ufull273 ufull278
private theorem ufull280:Covers full 85 39 95 42:=
  byTotal 90 ufull272 ufull279
private theorem ufull281:Covers full 96 39 100 40:=
  checked 222 277936491285983692 rfl (by decide) (by unfold Allows; decide)
private theorem ufull282:Covers full 101 39 105 40:=
  checked 224 288478019898246221 rfl (by decide) (by unfold Allows; decide)
private theorem ufull283:Covers full 96 39 105 40:=
  byTotal 100 ufull281 ufull282
private theorem ufull284:Covers full 96 41 105 42:=
  extraCheck 271319533671919123 rfl (by decide) (by unfold Allows; decide)
private theorem ufull285:Covers full 96 39 105 42:=
  byIndex 40 ufull283 ufull284
private theorem ufull286:Covers full 85 39 105 42:=
  byTotal 95 ufull280 ufull285
private theorem ufull287:Covers full 85 35 105 42:=
  byIndex 38 ufull269 ufull286
private theorem ufull288:Covers full 106 35 111 38:=
  checked 220 268080561061467289 rfl (by decide) (by unfold Allows; decide)
private theorem ufull289:Covers full 112 35 116 38:=
  checked 221 278349515972608661 rfl (by decide) (by unfold Allows; decide)
private theorem ufull290:Covers full 106 35 116 38:=
  byTotal 111 ufull288 ufull289
private theorem ufull291:Covers full 117 35 126 36:=
  checked 223 287791805964223597 rfl (by decide) (by unfold Allows; decide)
private theorem ufull292:Covers full 117 37 126 38:=
  extraCheck 244214200540554873 rfl (by decide) (by unfold Allows; decide)
private theorem ufull293:Covers full 117 35 126 38:=
  byIndex 36 ufull291 ufull292
private theorem ufull294:Covers full 106 35 126 38:=
  byTotal 116 ufull290 ufull293
private theorem ufull295:Covers full 106 39 116 42:=
  extraCheck 298230717240531331 rfl (by decide) (by unfold Allows; decide)
private theorem ufull296:Covers full 117 39 126 40:=
  extraCheck 282055597703408021 rfl (by decide) (by unfold Allows; decide)
private theorem ufull297:Covers full 117 41 121 42:=
  extraCheck 310463073408082335 rfl (by decide) (by unfold Allows; decide)
private theorem ufull298:Covers full 122 41 126 42:=
  extraCheck 322695429575633338 rfl (by decide) (by unfold Allows; decide)
private theorem ufull299:Covers full 117 41 126 42:=
  byTotal 121 ufull297 ufull298
private theorem ufull300:Covers full 117 39 126 42:=
  byIndex 40 ufull296 ufull299
private theorem ufull301:Covers full 106 39 126 42:=
  byTotal 116 ufull295 ufull300
private theorem ufull302:Covers full 106 35 126 42:=
  byIndex 38 ufull294 ufull301
private theorem ufull303:Covers full 85 35 126 42:=
  byTotal 105 ufull287 ufull302
private theorem ufull304:Covers full 85 43 95 46:=
  extraCheck 289055084581863987 rfl (by decide) (by unfold Allows; decide)
private theorem ufull305:Covers full 96 43 105 44:=
  extraCheck 280131302894425921 rfl (by decide) (by unfold Allows; decide)
private theorem ufull306:Covers full 96 45 105 46:=
  extraCheck 317554339928669298 rfl (by decide) (by unfold Allows; decide)
private theorem ufull307:Covers full 96 43 105 46:=
  byIndex 44 ufull305 ufull306
private theorem ufull308:Covers full 85 43 105 46:=
  byTotal 95 ufull304 ufull307
private theorem ufull309:Covers full 85 47 90 50:=
  extraCheck 318367746585349723 rfl (by decide) (by unfold Allows; decide)
private theorem ufull310:Covers full 91 47 95 48:=
  extraCheck 325469780507025419 rfl (by decide) (by unfold Allows; decide)
private theorem ufull311:Covers full 91 49 95 50:=
  empty_tile (by decide)
private theorem ufull312:Covers full 91 47 95 50:=
  byIndex 48 ufull310 ufull311
private theorem ufull313:Covers full 85 47 95 50:=
  byTotal 90 ufull309 ufull312
private theorem ufull314:Covers full 96 47 98 47:=
  extraCheck 302066085394512948 rfl (by decide) (by unfold Allows; decide)
private theorem ufull315:Covers full 96 48 98 48:=
  empty_tile (by decide)
private theorem ufull316:Covers full 96 47 98 48:=
  byIndex 47 ufull314 ufull315
private theorem ufull317:Covers full 99 47 100 47:=
  extraCheck 307848894161188008 rfl (by decide) (by unfold Allows; decide)
private theorem ufull318:Covers full 99 48 100 48:=
  empty_tile (by decide)
private theorem ufull319:Covers full 99 47 100 48:=
  byIndex 47 ufull317 ufull318
private theorem ufull320:Covers full 96 47 100 48:=
  byTotal 98 ufull316 ufull319
private theorem ufull321:Covers full 101 47 105 48:=
  empty_tile (by decide)
private theorem ufull322:Covers full 96 47 105 48:=
  byTotal 100 ufull320 ufull321
private theorem ufull323:Covers full 96 49 105 50:=
  empty_tile (by decide)
private theorem ufull324:Covers full 96 47 105 50:=
  byIndex 48 ufull322 ufull323
private theorem ufull325:Covers full 85 47 105 50:=
  byTotal 95 ufull313 ufull324
private theorem ufull326:Covers full 85 43 105 50:=
  byIndex 46 ufull308 ufull325
private theorem ufull327:Covers full 106 43 111 44:=
  extraCheck 295274591386649881 rfl (by decide) (by unfold Allows; decide)
private theorem ufull328:Covers full 106 45 108 46:=
  extraCheck 326104116532710892 rfl (by decide) (by unfold Allows; decide)
private theorem ufull329:Covers full 109 45 111 45:=
  extraCheck 329653443895604131 rfl (by decide) (by unfold Allows; decide)
private theorem ufull330:Covers full 109 46 111 46:=
  empty_tile (by decide)
private theorem ufull331:Covers full 109 45 111 46:=
  byIndex 45 ufull329 ufull330
private theorem ufull332:Covers full 106 45 111 46:=
  byTotal 108 ufull328 ufull331
private theorem ufull333:Covers full 106 43 111 46:=
  byIndex 44 ufull327 ufull332
private theorem ufull334:Covers full 112 43 116 44:=
  extraCheck 307893998463503180 rfl (by decide) (by unfold Allows; decide)
private theorem ufull335:Covers full 112 45 116 46:=
  empty_tile (by decide)
private theorem ufull336:Covers full 112 43 116 46:=
  byIndex 44 ufull334 ufull335
private theorem ufull337:Covers full 106 43 116 46:=
  byTotal 111 ufull333 ufull336
private theorem ufull338:Covers full 117 43 121 44:=
  extraCheck 320513405540356480 rfl (by decide) (by unfold Allows; decide)
private theorem ufull339:Covers full 122 43 126 44:=
  empty_tile (by decide)
private theorem ufull340:Covers full 117 43 126 44:=
  byTotal 121 ufull338 ufull339
private theorem ufull341:Covers full 117 45 126 46:=
  empty_tile (by decide)
private theorem ufull342:Covers full 117 43 126 46:=
  byIndex 44 ufull340 ufull341
private theorem ufull343:Covers full 106 43 126 46:=
  byTotal 116 ufull337 ufull342
private theorem ufull344:Covers full 106 47 126 50:=
  empty_tile (by decide)
private theorem ufull345:Covers full 106 43 126 50:=
  byIndex 46 ufull343 ufull344
private theorem ufull346:Covers full 85 43 126 50:=
  byTotal 105 ufull326 ufull345
private theorem ufull347:Covers full 85 35 126 50:=
  byIndex 42 ufull303 ufull346
private theorem ufull348:Covers full 127 35 147 38:=
  extraCheck 283352466239808415 rfl (by decide) (by unfold Allows; decide)
private theorem ufull349:Covers full 127 39 132 40:=
  extraCheck 294927943305855544 rfl (by decide) (by unfold Allows; decide)
private theorem ufull350:Covers full 127 41 129 41:=
  extraCheck 293418284917769091 rfl (by decide) (by unfold Allows; decide)
private theorem ufull351:Covers full 127 42 129 42:=
  empty_tile (by decide)
private theorem ufull352:Covers full 127 41 129 42:=
  byIndex 41 ufull350 ufull351
private theorem ufull353:Covers full 130 41 132 42:=
  empty_tile (by decide)
private theorem ufull354:Covers full 127 41 132 42:=
  byTotal 129 ufull352 ufull353
private theorem ufull355:Covers full 127 39 132 42:=
  byIndex 40 ufull349 ufull354
private theorem ufull356:Covers full 133 39 137 40:=
  extraCheck 305654897974561813 rfl (by decide) (by unfold Allows; decide)
private theorem ufull357:Covers full 133 41 137 42:=
  empty_tile (by decide)
private theorem ufull358:Covers full 133 39 137 42:=
  byIndex 40 ufull356 ufull357
private theorem ufull359:Covers full 127 39 137 42:=
  byTotal 132 ufull355 ufull358
private theorem ufull360:Covers full 138 39 147 40:=
  extraCheck 327108807311974352 rfl (by decide) (by unfold Allows; decide)
private theorem ufull361:Covers full 138 41 147 42:=
  empty_tile (by decide)
private theorem ufull362:Covers full 138 39 147 42:=
  byIndex 40 ufull360 ufull361
private theorem ufull363:Covers full 127 39 147 42:=
  byTotal 137 ufull359 ufull362
private theorem ufull364:Covers full 127 35 147 42:=
  byIndex 38 ufull348 ufull363
private theorem ufull365:Covers full 148 35 157 38:=
  extraCheck 301989735620405340 rfl (by decide) (by unfold Allows; decide)
private theorem ufull366:Covers full 158 35 167 38:=
  extraCheck 320627005001002265 rfl (by decide) (by unfold Allows; decide)
private theorem ufull367:Covers full 148 35 167 38:=
  byTotal 157 ufull365 ufull366
private theorem ufull368:Covers full 148 39 167 42:=
  empty_tile (by decide)
private theorem ufull369:Covers full 148 35 167 42:=
  byIndex 38 ufull367 ufull368
private theorem ufull370:Covers full 127 35 167 42:=
  byTotal 147 ufull364 ufull369
private theorem ufull371:Covers full 127 43 167 50:=
  empty_tile (by decide)
private theorem ufull372:Covers full 127 35 167 50:=
  byIndex 42 ufull370 ufull371
private theorem ufull373:Covers full 85 35 167 50:=
  byTotal 126 ufull347 ufull372
private theorem ufull374:Covers full 85 51 167 66:=
  empty_tile (by decide)
private theorem ufull375:Covers full 85 35 167 66:=
  byIndex 50 ufull373 ufull374
private theorem ufull376:Covers full 1 35 167 66:=
  byTotal 84 ufull266 ufull375
private theorem ufull377:Covers full 1 3 167 66:=
  byIndex 34 ufull171 ufull376
private theorem ufull378:Covers full 168 3 209 18:=
  checked 181 143349854885541955 rfl (by decide) (by unfold Allows; decide)
private theorem ufull379:Covers full 210 3 251 18:=
  checked 202 153734679698999146 rfl (by decide) (by unfold Allows; decide)
private theorem ufull380:Covers full 168 3 251 18:=
  byTotal 209 ufull378 ufull379
private theorem ufull381:Covers full 168 19 209 26:=
  checked 215 226887129601766017 rfl (by decide) (by unfold Allows; decide)
private theorem ufull382:Covers full 168 27 188 30:=
  extraCheck 239649825883908599 rfl (by decide) (by unfold Allows; decide)
private theorem ufull383:Covers full 168 31 188 34:=
  extraCheck 296610169453491080 rfl (by decide) (by unfold Allows; decide)
private theorem ufull384:Covers full 168 27 188 34:=
  byIndex 30 ufull382 ufull383
private theorem ufull385:Covers full 189 27 209 30:=
  extraCheck 265862185880097078 rfl (by decide) (by unfold Allows; decide)
private theorem ufull386:Covers full 189 31 209 34:=
  empty_tile (by decide)
private theorem ufull387:Covers full 189 27 209 34:=
  byIndex 30 ufull385 ufull386
private theorem ufull388:Covers full 168 27 209 34:=
  byTotal 188 ufull384 ufull387
private theorem ufull389:Covers full 168 19 209 34:=
  byIndex 26 ufull381 ufull388
private theorem ufull390:Covers full 210 19 251 26:=
  extraCheck 214215994983399761 rfl (by decide) (by unfold Allows; decide)
private theorem ufull391:Covers full 210 27 251 34:=
  empty_tile (by decide)
private theorem ufull392:Covers full 210 19 251 34:=
  byIndex 26 ufull390 ufull391
private theorem ufull393:Covers full 168 19 251 34:=
  byTotal 209 ufull389 ufull392
private theorem ufull394:Covers full 168 3 251 34:=
  byIndex 18 ufull380 ufull393
private theorem ufull395:Covers full 252 3 334 18:=
  checked 216 190733221711782573 rfl (by decide) (by unfold Allows; decide)
private theorem ufull396:Covers full 252 19 334 34:=
  empty_tile (by decide)
private theorem ufull397:Covers full 252 3 334 34:=
  byIndex 18 ufull395 ufull396
private theorem ufull398:Covers full 168 3 334 34:=
  byTotal 251 ufull394 ufull397
private theorem ufull399:Covers full 168 35 334 66:=
  empty_tile (by decide)
private theorem ufull400:Covers full 168 3 334 66:=
  byIndex 34 ufull398 ufull399
private theorem ufull401:Covers full 1 3 334 66:=
  byTotal 167 ufull377 ufull400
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
  ⟨ufull401,lfull7⟩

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
  checked 15 58526795842077420 rfl (by decide) (by unfold Allows; decide)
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
private theorem udivided16:Covers divided 28 5 32 6:=
  checked 14 39315974178066632 rfl (by decide) (by unfold Allows; decide)
private theorem udivided17:Covers divided 28 3 32 6:=
  byIndex 4 udivided15 udivided16
private theorem udivided18:Covers divided 22 3 32 6:=
  byTotal 27 udivided14 udivided17
private theorem udivided19:Covers divided 33 3 42 4:=
  checked 14 12611978970472690 rfl (by decide) (by unfold Allows; decide)
private theorem udivided20:Covers divided 33 5 35 6:=
  checked 14 42980027644125905 rfl (by decide) (by unfold Allows; decide)
private theorem udivided21:Covers divided 36 5 37 5:=
  checked 14 12944214938874829 rfl (by decide) (by unfold Allows; decide)
private theorem udivided22:Covers divided 36 6 37 6:=
  checked 14 45422729954832087 rfl (by decide) (by unfold Allows; decide)
private theorem udivided23:Covers divided 36 5 37 6:=
  byIndex 5 udivided21 udivided22
private theorem udivided24:Covers divided 33 5 37 6:=
  byTotal 35 udivided20 udivided23
private theorem udivided25:Covers divided 38 5 40 5:=
  checked 14 14003789127825469 rfl (by decide) (by unfold Allows; decide)
private theorem udivided26:Covers divided 38 6 40 6:=
  checked 15 44996218135817080 rfl (by decide) (by unfold Allows; decide)
private theorem udivided27:Covers divided 38 5 40 6:=
  byIndex 5 udivided25 udivided26
private theorem udivided28:Covers divided 41 5 42 5:=
  checked 14 14710171920459229 rfl (by decide) (by unfold Allows; decide)
private theorem udivided29:Covers divided 41 6 42 6:=
  checked 15 47235361920631080 rfl (by decide) (by unfold Allows; decide)
private theorem udivided30:Covers divided 41 5 42 6:=
  byIndex 5 udivided28 udivided29
private theorem udivided31:Covers divided 38 5 42 6:=
  byTotal 40 udivided27 udivided30
private theorem udivided32:Covers divided 33 5 42 6:=
  byTotal 37 udivided24 udivided31
private theorem udivided33:Covers divided 33 3 42 6:=
  byIndex 4 udivided19 udivided32
private theorem udivided34:Covers divided 22 3 42 6:=
  byTotal 32 udivided18 udivided33
private theorem udivided35:Covers divided 22 7 27 8:=
  checked 14 40273405192389512 rfl (by decide) (by unfold Allows; decide)
private theorem udivided36:Covers divided 22 9 24 10:=
  checked 15 66633588417974340 rfl (by decide) (by unfold Allows; decide)
private theorem udivided37:Covers divided 25 9 27 9:=
  checked 15 69671045378678760 rfl (by decide) (by unfold Allows; decide)
private theorem udivided38:Covers divided 25 10 27 10:=
  checked 18 59792304795097008 rfl (by decide) (by unfold Allows; decide)
private theorem udivided39:Covers divided 25 9 27 10:=
  byIndex 9 udivided37 udivided38
private theorem udivided40:Covers divided 22 9 27 10:=
  byTotal 24 udivided36 udivided39
private theorem udivided41:Covers divided 22 7 27 10:=
  byIndex 8 udivided35 udivided40
private theorem udivided42:Covers divided 28 7 32 8:=
  checked 14 47705596894809730 rfl (by decide) (by unfold Allows; decide)
private theorem udivided43:Covers divided 28 9 28 9:=
  checked 15 72189632875084300 rfl (by decide) (by unfold Allows; decide)
private theorem udivided44:Covers divided 29 9 29 9:=
  checked 17 64035617461277005 rfl (by decide) (by unfold Allows; decide)
private theorem udivided45:Covers divided 28 9 29 9:=
  byTotal 28 udivided43 udivided44
private theorem udivided46:Covers divided 30 9 30 9:=
  checked 18 61781446294316304 rfl (by decide) (by unfold Allows; decide)
private theorem udivided47:Covers divided 28 9 30 9:=
  byTotal 29 udivided45 udivided46
private theorem udivided48:Covers divided 28 10 30 10:=
  checked 29 38237157032200698 rfl (by decide) (by unfold Allows; decide)
private theorem udivided49:Covers divided 28 9 30 10:=
  byIndex 9 udivided47 udivided48
private theorem udivided50:Covers divided 31 9 32 10:=
  checked 22 55737917023389132 rfl (by decide) (by unfold Allows; decide)
private theorem udivided51:Covers divided 28 9 32 10:=
  byTotal 30 udivided49 udivided50
private theorem udivided52:Covers divided 28 7 32 10:=
  byIndex 8 udivided42 udivided51
private theorem udivided53:Covers divided 22 7 32 10:=
  byTotal 27 udivided41 udivided52
private theorem udivided54:Covers divided 33 7 37 8:=
  checked 14 55137788597229949 rfl (by decide) (by unfold Allows; decide)
private theorem udivided55:Covers divided 38 7 42 8:=
  checked 15 57355815274679320 rfl (by decide) (by unfold Allows; decide)
private theorem udivided56:Covers divided 33 7 42 8:=
  byTotal 37 udivided54 udivided55
private theorem udivided57:Covers divided 33 9 42 10:=
  checked 29 53203543326164243 rfl (by decide) (by unfold Allows; decide)
private theorem udivided58:Covers divided 33 7 42 10:=
  byIndex 8 udivided56 udivided57
private theorem udivided59:Covers divided 22 7 42 10:=
  byTotal 32 udivided53 udivided58
private theorem udivided60:Covers divided 22 3 42 10:=
  byIndex 6 udivided34 udivided59
private theorem udivided61:Covers divided 1 3 42 10:=
  byTotal 21 udivided11 udivided60
private theorem udivided62:Covers divided 1 11 6 14:=
  checked 14 74135877027164116 rfl (by decide) (by unfold Allows; decide)
private theorem udivided63:Covers divided 7 11 11 14:=
  checked 14 82277562336204916 rfl (by decide) (by unfold Allows; decide)
private theorem udivided64:Covers divided 1 11 11 14:=
  byTotal 6 udivided62 udivided63
private theorem udivided65:Covers divided 12 11 14 12:=
  checked 14 78185088996643287 rfl (by decide) (by unfold Allows; decide)
private theorem udivided66:Covers divided 15 11 16 12:=
  checked 14 83702795482828450 rfl (by decide) (by unfold Allows; decide)
private theorem udivided67:Covers divided 12 11 16 12:=
  byTotal 14 udivided65 udivided66
private theorem udivided68:Covers divided 17 11 19 11:=
  checked 14 61878752191481280 rfl (by decide) (by unfold Allows; decide)
private theorem udivided69:Covers divided 17 12 19 12:=
  checked 26 47039576708486337 rfl (by decide) (by unfold Allows; decide)
private theorem udivided70:Covers divided 17 11 19 12:=
  byIndex 11 udivided68 udivided69
private theorem udivided71:Covers divided 20 11 21 12:=
  checked 18 79290884907860064 rfl (by decide) (by unfold Allows; decide)
private theorem udivided72:Covers divided 17 11 21 12:=
  byTotal 19 udivided70 udivided71
private theorem udivided73:Covers divided 12 11 21 12:=
  byTotal 16 udivided67 udivided72
private theorem udivided74:Covers divided 12 13 21 14:=
  checked 26 57465986993550490 rfl (by decide) (by unfold Allows; decide)
private theorem udivided75:Covers divided 12 11 21 14:=
  byIndex 12 udivided73 udivided74
private theorem udivided76:Covers divided 1 11 21 14:=
  byTotal 11 udivided64 udivided75
private theorem udivided77:Covers divided 1 15 6 16:=
  checked 22 73888574201476054 rfl (by decide) (by unfold Allows; decide)
private theorem udivided78:Covers divided 1 17 6 18:=
  checked 54 43370805599354456 rfl (by decide) (by unfold Allows; decide)
private theorem udivided79:Covers divided 1 15 6 18:=
  byIndex 16 udivided77 udivided78
private theorem udivided80:Covers divided 7 15 11 18:=
  checked 42 61881816442954473 rfl (by decide) (by unfold Allows; decide)
private theorem udivided81:Covers divided 1 15 11 18:=
  byTotal 6 udivided79 udivided80
private theorem udivided82:Covers divided 12 15 21 18:=
  checked 56 53138685899839978 rfl (by decide) (by unfold Allows; decide)
private theorem udivided83:Covers divided 1 15 21 18:=
  byTotal 11 udivided81 udivided82
private theorem udivided84:Covers divided 1 11 21 18:=
  byIndex 14 udivided76 udivided83
private theorem udivided85:Covers divided 22 11 27 14:=
  checked 26 73020863605324904 rfl (by decide) (by unfold Allows; decide)
private theorem udivided86:Covers divided 28 11 32 14:=
  checked 45 47086071380511485 rfl (by decide) (by unfold Allows; decide)
private theorem udivided87:Covers divided 22 11 32 14:=
  byTotal 27 udivided85 udivided86
private theorem udivided88:Covers divided 33 11 42 14:=
  checked 59 45962236930348242 rfl (by decide) (by unfold Allows; decide)
private theorem udivided89:Covers divided 22 11 42 14:=
  byTotal 32 udivided87 udivided88
private theorem udivided90:Covers divided 22 15 42 18:=
  checked 81 68326218258575464 rfl (by decide) (by unfold Allows; decide)
private theorem udivided91:Covers divided 22 11 42 18:=
  byIndex 14 udivided89 udivided90
private theorem udivided92:Covers divided 1 11 42 18:=
  byTotal 21 udivided84 udivided91
private theorem udivided93:Covers divided 1 3 42 18:=
  byIndex 10 udivided61 udivided92
private theorem udivided94:Covers divided 43 3 48 4:=
  checked 14 14424716666036181 rfl (by decide) (by unfold Allows; decide)
private theorem udivided95:Covers divided 43 5 45 5:=
  checked 14 15769746109409869 rfl (by decide) (by unfold Allows; decide)
private theorem udivided96:Covers divided 43 6 45 6:=
  checked 15 50594077597852080 rfl (by decide) (by unfold Allows; decide)
private theorem udivided97:Covers divided 43 5 45 6:=
  byIndex 5 udivided95 udivided96
private theorem udivided98:Covers divided 46 5 48 5:=
  checked 14 16829320298360509 rfl (by decide) (by unfold Allows; decide)
private theorem udivided99:Covers divided 46 6 48 6:=
  checked 22 34075448384256682 rfl (by decide) (by unfold Allows; decide)
private theorem udivided100:Covers divided 46 5 48 6:=
  byIndex 5 udivided98 udivided99
private theorem udivided101:Covers divided 43 5 48 6:=
  byTotal 45 udivided97 udivided100
private theorem udivided102:Covers divided 43 3 48 6:=
  byIndex 4 udivided94 udivided101
private theorem udivided103:Covers divided 49 3 53 4:=
  checked 14 15935331412339090 rfl (by decide) (by unfold Allows; decide)
private theorem udivided104:Covers divided 49 5 51 5:=
  checked 15 16398153280035220 rfl (by decide) (by unfold Allows; decide)
private theorem udivided105:Covers divided 49 6 51 6:=
  checked 32 23715107152673412 rfl (by decide) (by unfold Allows; decide)
private theorem udivided106:Covers divided 49 5 51 6:=
  byIndex 5 udivided104 udivided105
private theorem udivided107:Covers divided 52 5 53 6:=
  checked 26 31069905775882476 rfl (by decide) (by unfold Allows; decide)
private theorem udivided108:Covers divided 49 5 53 6:=
  byTotal 51 udivided106 udivided107
private theorem udivided109:Covers divided 49 3 53 6:=
  byIndex 4 udivided103 udivided108
private theorem udivided110:Covers divided 43 3 53 6:=
  byTotal 48 udivided102 udivided109
private theorem udivided111:Covers divided 54 3 63 4:=
  checked 14 18956560904944909 rfl (by decide) (by unfold Allows; decide)
private theorem udivided112:Covers divided 54 5 63 6:=
  checked 32 29274360687384033 rfl (by decide) (by unfold Allows; decide)
private theorem udivided113:Covers divided 54 3 63 6:=
  byIndex 4 udivided111 udivided112
private theorem udivided114:Covers divided 43 3 63 6:=
  byTotal 53 udivided110 udivided113
private theorem udivided115:Covers divided 43 7 48 10:=
  checked 29 60686736473146015 rfl (by decide) (by unfold Allows; decide)
private theorem udivided116:Covers divided 49 7 53 10:=
  checked 48 38666466662660773 rfl (by decide) (by unfold Allows; decide)
private theorem udivided117:Covers divided 43 7 53 10:=
  byTotal 48 udivided115 udivided116
private theorem udivided118:Covers divided 54 7 63 10:=
  checked 62 34987503438230705 rfl (by decide) (by unfold Allows; decide)
private theorem udivided119:Covers divided 43 7 63 10:=
  byTotal 53 udivided117 udivided118
private theorem udivided120:Covers divided 43 3 63 10:=
  byIndex 6 udivided114 udivided119
private theorem udivided121:Covers divided 64 3 74 6:=
  checked 32 34370343094202102 rfl (by decide) (by unfold Allows; decide)
private theorem udivided122:Covers divided 75 3 84 6:=
  checked 64 18542435685585261 rfl (by decide) (by unfold Allows; decide)
private theorem udivided123:Covers divided 64 3 84 6:=
  byTotal 74 udivided121 udivided122
private theorem udivided124:Covers divided 64 7 84 10:=
  checked 85 33478454624767718 rfl (by decide) (by unfold Allows; decide)
private theorem udivided125:Covers divided 64 3 84 10:=
  byIndex 6 udivided123 udivided124
private theorem udivided126:Covers divided 43 3 84 10:=
  byTotal 63 udivided120 udivided125
private theorem udivided127:Covers divided 43 11 63 14:=
  checked 83 47825660441841774 rfl (by decide) (by unfold Allows; decide)
private theorem udivided128:Covers divided 43 15 63 18:=
  checked 119 67826798012121268 rfl (by decide) (by unfold Allows; decide)
private theorem udivided129:Covers divided 43 11 63 18:=
  byIndex 14 udivided127 udivided128
private theorem udivided130:Covers divided 64 11 84 18:=
  checked 120 88943351407207249 rfl (by decide) (by unfold Allows; decide)
private theorem udivided131:Covers divided 43 11 84 18:=
  byTotal 63 udivided129 udivided130
private theorem udivided132:Covers divided 43 3 84 18:=
  byIndex 10 udivided126 udivided131
private theorem udivided133:Covers divided 1 3 84 18:=
  byTotal 42 udivided93 udivided132
private theorem udivided134:Covers divided 1 19 42 26:=
  checked 79 134614597667851256 rfl (by decide) (by unfold Allows; decide)
private theorem udivided135:Covers divided 1 27 42 34:=
  checked 142 138692286143332587 rfl (by decide) (by unfold Allows; decide)
private theorem udivided136:Covers divided 1 19 42 34:=
  byIndex 26 udivided134 udivided135
private theorem udivided137:Covers divided 43 19 84 26:=
  checked 144 140104543246218692 rfl (by decide) (by unfold Allows; decide)
private theorem udivided138:Covers divided 43 27 63 34:=
  checked 177 160814411863611038 rfl (by decide) (by unfold Allows; decide)
private theorem udivided139:Covers divided 64 27 84 34:=
  checked 190 196177473554082415 rfl (by decide) (by unfold Allows; decide)
private theorem udivided140:Covers divided 43 27 84 34:=
  byTotal 63 udivided138 udivided139
private theorem udivided141:Covers divided 43 19 84 34:=
  byIndex 26 udivided137 udivided140
private theorem udivided142:Covers divided 1 19 84 34:=
  byTotal 42 udivided136 udivided141
private theorem udivided143:Covers divided 1 3 84 34:=
  byIndex 18 udivided133 udivided142
private theorem udivided144:Covers divided 85 3 105 6:=
  checked 87 16824055877467440 rfl (by decide) (by unfold Allows; decide)
private theorem udivided145:Covers divided 85 7 105 10:=
  checked 121 29035625894968594 rfl (by decide) (by unfold Allows; decide)
private theorem udivided146:Covers divided 85 3 105 10:=
  byIndex 6 udivided144 udivided145
private theorem udivided147:Covers divided 106 3 126 10:=
  checked 123 34226453599846962 rfl (by decide) (by unfold Allows; decide)
private theorem udivided148:Covers divided 85 3 126 10:=
  byTotal 105 udivided146 udivided147
private theorem udivided149:Covers divided 85 11 105 18:=
  checked 146 90523326292870133 rfl (by decide) (by unfold Allows; decide)
private theorem udivided150:Covers divided 106 11 126 18:=
  checked 165 95575921019244506 rfl (by decide) (by unfold Allows; decide)
private theorem udivided151:Covers divided 85 11 126 18:=
  byTotal 105 udivided149 udivided150
private theorem udivided152:Covers divided 85 3 126 18:=
  byIndex 10 udivided148 udivided151
private theorem udivided153:Covers divided 127 3 167 10:=
  checked 148 37494402858129174 rfl (by decide) (by unfold Allows; decide)
private theorem udivided154:Covers divided 127 11 147 18:=
  checked 180 101817868646072265 rfl (by decide) (by unfold Allows; decide)
private theorem udivided155:Covers divided 148 11 167 18:=
  checked 192 108144693540487334 rfl (by decide) (by unfold Allows; decide)
private theorem udivided156:Covers divided 127 11 167 18:=
  byTotal 147 udivided154 udivided155
private theorem udivided157:Covers divided 127 3 167 18:=
  byIndex 10 udivided153 udivided156
private theorem udivided158:Covers divided 85 3 167 18:=
  byTotal 126 udivided152 udivided157
private theorem udivided159:Covers divided 85 19 105 26:=
  checked 179 139299751052255146 rfl (by decide) (by unfold Allows; decide)
private theorem udivided160:Covers divided 106 19 126 26:=
  checked 191 155738147727005190 rfl (by decide) (by unfold Allows; decide)
private theorem udivided161:Covers divided 85 19 126 26:=
  byTotal 105 udivided159 udivided160
private theorem udivided162:Covers divided 85 27 105 30:=
  checked 200 185771937341865965 rfl (by decide) (by unfold Allows; decide)
private theorem udivided163:Covers divided 85 31 105 34:=
  checked 207 222493467867443641 rfl (by decide) (by unfold Allows; decide)
private theorem udivided164:Covers divided 85 27 105 34:=
  byIndex 30 udivided162 udivided163
private theorem udivided165:Covers divided 106 27 126 30:=
  checked 208 212918031684499005 rfl (by decide) (by unfold Allows; decide)
private theorem udivided166:Covers divided 106 31 116 34:=
  checked 214 236718640292919106 rfl (by decide) (by unfold Allows; decide)
private theorem udivided167:Covers divided 117 31 126 34:=
  checked 217 252767043622913989 rfl (by decide) (by unfold Allows; decide)
private theorem udivided168:Covers divided 106 31 126 34:=
  byTotal 116 udivided166 udivided167
private theorem udivided169:Covers divided 106 27 126 34:=
  byIndex 30 udivided165 udivided168
private theorem udivided170:Covers divided 85 27 126 34:=
  byTotal 105 udivided164 udivided169
private theorem udivided171:Covers divided 85 19 126 34:=
  byIndex 26 udivided161 udivided170
private theorem udivided172:Covers divided 127 19 147 22:=
  checked 200 128882362822855888 rfl (by decide) (by unfold Allows; decide)
private theorem udivided173:Covers divided 127 23 147 26:=
  checked 208 166052621269058760 rfl (by decide) (by unfold Allows; decide)
private theorem udivided174:Covers divided 127 19 147 26:=
  byIndex 22 udivided172 udivided173
private theorem udivided175:Covers divided 148 19 167 22:=
  checked 208 140410578632169594 rfl (by decide) (by unfold Allows; decide)
private theorem udivided176:Covers divided 148 23 167 26:=
  checked 215 181962454248180450 rfl (by decide) (by unfold Allows; decide)
private theorem udivided177:Covers divided 148 19 167 26:=
  byIndex 22 udivided175 udivided176
private theorem udivided178:Covers divided 127 19 167 26:=
  byTotal 147 udivided174 udivided177
private theorem udivided179:Covers divided 127 27 137 30:=
  checked 215 223309636035599714 rfl (by decide) (by unfold Allows; decide)
private theorem udivided180:Covers divided 138 27 147 28:=
  checked 218 195133823597608138 rfl (by decide) (by unfold Allows; decide)
private theorem udivided181:Covers divided 138 29 147 30:=
  checked 220 233637425503672797 rfl (by decide) (by unfold Allows; decide)
private theorem udivided182:Covers divided 138 27 147 30:=
  byIndex 28 udivided180 udivided181
private theorem udivided183:Covers divided 127 27 147 30:=
  byTotal 137 udivided179 udivided182
private theorem udivided184:Covers divided 127 31 132 32:=
  checked 220 219869401476219603 rfl (by decide) (by unfold Allows; decide)
private theorem udivided185:Covers divided 127 33 132 34:=
  checked 223 257176617615464505 rfl (by decide) (by unfold Allows; decide)
private theorem udivided186:Covers divided 127 31 132 34:=
  byIndex 32 udivided184 udivided185
private theorem udivided187:Covers divided 133 31 137 32:=
  checked 222 225866531640076995 rfl (by decide) (by unfold Allows; decide)
private theorem udivided188:Covers divided 133 33 137 34:=
  checked 224 265389651548194671 rfl (by decide) (by unfold Allows; decide)
private theorem udivided189:Covers divided 133 31 137 34:=
  byIndex 32 udivided187 udivided188
private theorem udivided190:Covers divided 127 31 137 34:=
  byTotal 132 udivided186 udivided189
private theorem udivided191:Covers divided 138 31 147 32:=
  checked 223 240777232031142172 rfl (by decide) (by unfold Allows; decide)
private theorem udivided192:Covers divided 138 33 147 34:=
  extraCheck 233440993403898456 rfl (by decide) (by unfold Allows; decide)
private theorem udivided193:Covers divided 138 31 147 34:=
  byIndex 32 udivided191 udivided192
private theorem udivided194:Covers divided 127 31 147 34:=
  byTotal 137 udivided190 udivided193
private theorem udivided195:Covers divided 127 27 147 34:=
  byIndex 30 udivided183 udivided194
private theorem udivided196:Covers divided 148 27 157 28:=
  checked 220 206176542059803904 rfl (by decide) (by unfold Allows; decide)
private theorem udivided197:Covers divided 148 29 152 30:=
  checked 223 238082548098508754 rfl (by decide) (by unfold Allows; decide)
private theorem udivided198:Covers divided 153 29 157 30:=
  checked 224 244601809181207487 rfl (by decide) (by unfold Allows; decide)
private theorem udivided199:Covers divided 148 29 157 30:=
  byTotal 152 udivided197 udivided198
private theorem udivided200:Covers divided 148 27 157 30:=
  byIndex 28 udivided196 udivided199
private theorem udivided201:Covers divided 158 27 167 28:=
  checked 223 216031123547587022 rfl (by decide) (by unfold Allows; decide)
private theorem udivided202:Covers divided 158 29 167 30:=
  extraCheck 213437465887720120 rfl (by decide) (by unfold Allows; decide)
private theorem udivided203:Covers divided 158 27 167 30:=
  byIndex 28 udivided201 udivided202
private theorem udivided204:Covers divided 148 27 167 30:=
  byTotal 157 udivided200 udivided203
private theorem udivided205:Covers divided 148 31 157 34:=
  extraCheck 248848109513555194 rfl (by decide) (by unfold Allows; decide)
private theorem udivided206:Covers divided 158 31 167 32:=
  extraCheck 222986737108550594 rfl (by decide) (by unfold Allows; decide)
private theorem udivided207:Covers divided 158 33 167 34:=
  extraCheck 264255225623211931 rfl (by decide) (by unfold Allows; decide)
private theorem udivided208:Covers divided 158 31 167 34:=
  byIndex 32 udivided206 udivided207
private theorem udivided209:Covers divided 148 31 167 34:=
  byTotal 157 udivided205 udivided208
private theorem udivided210:Covers divided 148 27 167 34:=
  byIndex 30 udivided204 udivided209
private theorem udivided211:Covers divided 127 27 167 34:=
  byTotal 147 udivided195 udivided210
private theorem udivided212:Covers divided 127 19 167 34:=
  byIndex 26 udivided178 udivided211
private theorem udivided213:Covers divided 85 19 167 34:=
  byTotal 126 udivided171 udivided212
private theorem udivided214:Covers divided 85 3 167 34:=
  byIndex 18 udivided158 udivided213
private theorem udivided215:Covers divided 1 3 167 34:=
  byTotal 84 udivided143 udivided214
private theorem udivided216:Covers divided 1 35 42 42:=
  checked 176 190656424252167851 rfl (by decide) (by unfold Allows; decide)
private theorem udivided217:Covers divided 1 43 42 50:=
  checked 198 250285755068441848 rfl (by decide) (by unfold Allows; decide)
private theorem udivided218:Covers divided 1 35 42 50:=
  byIndex 42 udivided216 udivided217
private theorem udivided219:Covers divided 43 35 63 42:=
  checked 199 231350625314020388 rfl (by decide) (by unfold Allows; decide)
private theorem udivided220:Covers divided 64 35 84 38:=
  checked 207 218809965682406152 rfl (by decide) (by unfold Allows; decide)
private theorem udivided221:Covers divided 64 39 84 42:=
  checked 214 280402078481739905 rfl (by decide) (by unfold Allows; decide)
private theorem udivided222:Covers divided 64 35 84 42:=
  byIndex 38 udivided220 udivided221
private theorem udivided223:Covers divided 43 35 84 42:=
  byTotal 63 udivided219 udivided222
private theorem udivided224:Covers divided 43 43 63 50:=
  checked 213 294238201226711824 rfl (by decide) (by unfold Allows; decide)
private theorem udivided225:Covers divided 64 43 84 46:=
  checked 219 320939296737970930 rfl (by decide) (by unfold Allows; decide)
private theorem udivided226:Covers divided 64 47 74 50:=
  checked 224 323561340416926690 rfl (by decide) (by unfold Allows; decide)
private theorem udivided227:Covers divided 75 47 84 50:=
  extraCheck 298664399560277776 rfl (by decide) (by unfold Allows; decide)
private theorem udivided228:Covers divided 64 47 84 50:=
  byTotal 74 udivided226 udivided227
private theorem udivided229:Covers divided 64 43 84 50:=
  byIndex 46 udivided225 udivided228
private theorem udivided230:Covers divided 43 43 84 50:=
  byTotal 63 udivided224 udivided229
private theorem udivided231:Covers divided 43 35 84 50:=
  byIndex 42 udivided223 udivided230
private theorem udivided232:Covers divided 1 35 84 50:=
  byTotal 42 udivided218 udivided231
private theorem udivided233:Covers divided 1 51 42 58:=
  checked 213 365677396188915509 rfl (by decide) (by unfold Allows; decide)
private theorem udivided234:Covers divided 1 59 21 62:=
  checked 224 362674230494825688 rfl (by decide) (by unfold Allows; decide)
private theorem udivided235:Covers divided 1 63 21 66:=
  extraCheck 380216042237070761 rfl (by decide) (by unfold Allows; decide)
private theorem udivided236:Covers divided 1 59 21 66:=
  byIndex 62 udivided234 udivided235
private theorem udivided237:Covers divided 22 59 42 66:=
  extraCheck 422505103470183004 rfl (by decide) (by unfold Allows; decide)
private theorem udivided238:Covers divided 1 59 42 66:=
  byTotal 21 udivided236 udivided237
private theorem udivided239:Covers divided 1 51 42 66:=
  byIndex 58 udivided233 udivided238
private theorem udivided240:Covers divided 43 51 63 54:=
  checked 224 348563964676438718 rfl (by decide) (by unfold Allows; decide)
private theorem udivided241:Covers divided 43 55 63 58:=
  extraCheck 325183878829896919 rfl (by decide) (by unfold Allows; decide)
private theorem udivided242:Covers divided 43 51 63 58:=
  byIndex 54 udivided240 udivided241
private theorem udivided243:Covers divided 64 51 84 54:=
  extraCheck 371293952476220843 rfl (by decide) (by unfold Allows; decide)
private theorem udivided244:Covers divided 64 55 84 58:=
  empty_tile (by decide)
private theorem udivided245:Covers divided 64 51 84 58:=
  byIndex 54 udivided243 udivided244
private theorem udivided246:Covers divided 43 51 84 58:=
  byTotal 63 udivided242 udivided245
private theorem udivided247:Covers divided 43 59 84 66:=
  empty_tile (by decide)
private theorem udivided248:Covers divided 43 51 84 66:=
  byIndex 58 udivided246 udivided247
private theorem udivided249:Covers divided 1 51 84 66:=
  byTotal 42 udivided239 udivided248
private theorem udivided250:Covers divided 1 35 84 66:=
  byIndex 50 udivided232 udivided249
private theorem udivided251:Covers divided 85 35 105 38:=
  checked 214 261447518826114019 rfl (by decide) (by unfold Allows; decide)
private theorem udivided252:Covers divided 85 39 90 42:=
  checked 220 290845360048537254 rfl (by decide) (by unfold Allows; decide)
private theorem udivided253:Covers divided 91 39 95 42:=
  checked 221 304605261190843138 rfl (by decide) (by unfold Allows; decide)
private theorem udivided254:Covers divided 85 39 95 42:=
  byTotal 90 udivided252 udivided253
private theorem udivided255:Covers divided 96 39 105 40:=
  checked 222 291112522363070387 rfl (by decide) (by unfold Allows; decide)
private theorem udivided256:Covers divided 96 41 105 42:=
  extraCheck 271319533671919123 rfl (by decide) (by unfold Allows; decide)
private theorem udivided257:Covers divided 96 39 105 42:=
  byIndex 40 udivided255 udivided256
private theorem udivided258:Covers divided 85 39 105 42:=
  byTotal 95 udivided254 udivided257
private theorem udivided259:Covers divided 85 35 105 42:=
  byIndex 38 udivided251 udivided258
private theorem udivided260:Covers divided 106 35 116 38:=
  checked 220 279632232636076903 rfl (by decide) (by unfold Allows; decide)
private theorem udivided261:Covers divided 117 35 121 36:=
  checked 223 276803083902141833 rfl (by decide) (by unfold Allows; decide)
private theorem udivided262:Covers divided 122 35 124 36:=
  checked 224 282113980862742064 rfl (by decide) (by unfold Allows; decide)
private theorem udivided263:Covers divided 125 35 126 36:=
  extraCheck 235368763242115953 rfl (by decide) (by unfold Allows; decide)
private theorem udivided264:Covers divided 122 35 126 36:=
  byTotal 124 udivided262 udivided263
private theorem udivided265:Covers divided 117 35 126 36:=
  byTotal 121 udivided261 udivided264
private theorem udivided266:Covers divided 117 37 126 38:=
  extraCheck 244214200540554873 rfl (by decide) (by unfold Allows; decide)
private theorem udivided267:Covers divided 117 35 126 38:=
  byIndex 36 udivided265 udivided266
private theorem udivided268:Covers divided 106 35 126 38:=
  byTotal 116 udivided260 udivided267
private theorem udivided269:Covers divided 106 39 116 42:=
  extraCheck 298230717240531331 rfl (by decide) (by unfold Allows; decide)
private theorem udivided270:Covers divided 117 39 126 40:=
  extraCheck 282055597703408021 rfl (by decide) (by unfold Allows; decide)
private theorem udivided271:Covers divided 117 41 126 42:=
  extraCheck 322695429575633338 rfl (by decide) (by unfold Allows; decide)
private theorem udivided272:Covers divided 117 39 126 42:=
  byIndex 40 udivided270 udivided271
private theorem udivided273:Covers divided 106 39 126 42:=
  byTotal 116 udivided269 udivided272
private theorem udivided274:Covers divided 106 35 126 42:=
  byIndex 38 udivided268 udivided273
private theorem udivided275:Covers divided 85 35 126 42:=
  byTotal 105 udivided259 udivided274
private theorem udivided276:Covers divided 85 43 105 46:=
  extraCheck 317554339928669298 rfl (by decide) (by unfold Allows; decide)
private theorem udivided277:Covers divided 85 47 95 50:=
  extraCheck 334787202439576346 rfl (by decide) (by unfold Allows; decide)
private theorem udivided278:Covers divided 96 47 105 48:=
  extraCheck 357423640087803299 rfl (by decide) (by unfold Allows; decide)
private theorem udivided279:Covers divided 96 49 105 50:=
  empty_tile (by decide)
private theorem udivided280:Covers divided 96 47 105 50:=
  byIndex 48 udivided278 udivided279
private theorem udivided281:Covers divided 85 47 105 50:=
  byTotal 95 udivided277 udivided280
private theorem udivided282:Covers divided 85 43 105 50:=
  byIndex 46 udivided276 udivided281
private theorem udivided283:Covers divided 106 43 111 46:=
  extraCheck 334653893136752485 rfl (by decide) (by unfold Allows; decide)
private theorem udivided284:Covers divided 112 43 116 44:=
  extraCheck 307893998463503180 rfl (by decide) (by unfold Allows; decide)
private theorem udivided285:Covers divided 112 45 116 46:=
  empty_tile (by decide)
private theorem udivided286:Covers divided 112 43 116 46:=
  byIndex 44 udivided284 udivided285
private theorem udivided287:Covers divided 106 43 116 46:=
  byTotal 111 udivided283 udivided286
private theorem udivided288:Covers divided 117 43 126 44:=
  extraCheck 333132812617209780 rfl (by decide) (by unfold Allows; decide)
private theorem udivided289:Covers divided 117 45 126 46:=
  empty_tile (by decide)
private theorem udivided290:Covers divided 117 43 126 46:=
  byIndex 44 udivided288 udivided289
private theorem udivided291:Covers divided 106 43 126 46:=
  byTotal 116 udivided287 udivided290
private theorem udivided292:Covers divided 106 47 126 50:=
  empty_tile (by decide)
private theorem udivided293:Covers divided 106 43 126 50:=
  byIndex 46 udivided291 udivided292
private theorem udivided294:Covers divided 85 43 126 50:=
  byTotal 105 udivided282 udivided293
private theorem udivided295:Covers divided 85 35 126 50:=
  byIndex 42 udivided275 udivided294
private theorem udivided296:Covers divided 127 35 147 38:=
  extraCheck 283352466239808415 rfl (by decide) (by unfold Allows; decide)
private theorem udivided297:Covers divided 127 39 132 40:=
  extraCheck 294927943305855544 rfl (by decide) (by unfold Allows; decide)
private theorem udivided298:Covers divided 127 41 129 41:=
  extraCheck 293418284917769091 rfl (by decide) (by unfold Allows; decide)
private theorem udivided299:Covers divided 127 42 129 42:=
  empty_tile (by decide)
private theorem udivided300:Covers divided 127 41 129 42:=
  byIndex 41 udivided298 udivided299
private theorem udivided301:Covers divided 130 41 132 42:=
  empty_tile (by decide)
private theorem udivided302:Covers divided 127 41 132 42:=
  byTotal 129 udivided300 udivided301
private theorem udivided303:Covers divided 127 39 132 42:=
  byIndex 40 udivided297 udivided302
private theorem udivided304:Covers divided 133 39 137 40:=
  extraCheck 305654897974561813 rfl (by decide) (by unfold Allows; decide)
private theorem udivided305:Covers divided 133 41 137 42:=
  empty_tile (by decide)
private theorem udivided306:Covers divided 133 39 137 42:=
  byIndex 40 udivided304 udivided305
private theorem udivided307:Covers divided 127 39 137 42:=
  byTotal 132 udivided303 udivided306
private theorem udivided308:Covers divided 138 39 142 40:=
  extraCheck 316381852643268082 rfl (by decide) (by unfold Allows; decide)
private theorem udivided309:Covers divided 143 39 147 40:=
  empty_tile (by decide)
private theorem udivided310:Covers divided 138 39 147 40:=
  byTotal 142 udivided308 udivided309
private theorem udivided311:Covers divided 138 41 147 42:=
  empty_tile (by decide)
private theorem udivided312:Covers divided 138 39 147 42:=
  byIndex 40 udivided310 udivided311
private theorem udivided313:Covers divided 127 39 147 42:=
  byTotal 137 udivided307 udivided312
private theorem udivided314:Covers divided 127 35 147 42:=
  byIndex 38 udivided296 udivided313
private theorem udivided315:Covers divided 148 35 152 36:=
  extraCheck 282101469706880033 rfl (by decide) (by unfold Allows; decide)
private theorem udivided316:Covers divided 153 35 155 36:=
  extraCheck 287493705068198965 rfl (by decide) (by unfold Allows; decide)
private theorem udivided317:Covers divided 156 35 157 36:=
  extraCheck 291088528642411587 rfl (by decide) (by unfold Allows; decide)
private theorem udivided318:Covers divided 153 35 157 36:=
  byTotal 155 udivided316 udivided317
private theorem udivided319:Covers divided 148 35 157 36:=
  byTotal 152 udivided315 udivided318
private theorem udivided320:Covers divided 148 37 157 38:=
  extraCheck 301989735620405340 rfl (by decide) (by unfold Allows; decide)
private theorem udivided321:Covers divided 148 35 157 38:=
  byIndex 36 udivided319 udivided320
private theorem udivided322:Covers divided 158 35 160 35:=
  extraCheck 258533980377815363 rfl (by decide) (by unfold Allows; decide)
private theorem udivided323:Covers divided 158 36 160 36:=
  empty_tile (by decide)
private theorem udivided324:Covers divided 158 35 160 36:=
  byIndex 35 udivided322 udivided323
private theorem udivided325:Covers divided 161 35 162 36:=
  empty_tile (by decide)
private theorem udivided326:Covers divided 158 35 162 36:=
  byTotal 160 udivided324 udivided325
private theorem udivided327:Covers divided 163 35 167 36:=
  empty_tile (by decide)
private theorem udivided328:Covers divided 158 35 167 36:=
  byTotal 162 udivided326 udivided327
private theorem udivided329:Covers divided 158 37 167 38:=
  empty_tile (by decide)
private theorem udivided330:Covers divided 158 35 167 38:=
  byIndex 36 udivided328 udivided329
private theorem udivided331:Covers divided 148 35 167 38:=
  byTotal 157 udivided321 udivided330
private theorem udivided332:Covers divided 148 39 167 42:=
  empty_tile (by decide)
private theorem udivided333:Covers divided 148 35 167 42:=
  byIndex 38 udivided331 udivided332
private theorem udivided334:Covers divided 127 35 167 42:=
  byTotal 147 udivided314 udivided333
private theorem udivided335:Covers divided 127 43 167 50:=
  empty_tile (by decide)
private theorem udivided336:Covers divided 127 35 167 50:=
  byIndex 42 udivided334 udivided335
private theorem udivided337:Covers divided 85 35 167 50:=
  byTotal 126 udivided295 udivided336
private theorem udivided338:Covers divided 85 51 167 66:=
  empty_tile (by decide)
private theorem udivided339:Covers divided 85 35 167 66:=
  byIndex 50 udivided337 udivided338
private theorem udivided340:Covers divided 1 35 167 66:=
  byTotal 84 udivided250 udivided339
private theorem udivided341:Covers divided 1 3 167 66:=
  byIndex 34 udivided215 udivided340
private theorem udivided342:Covers divided 168 3 209 10:=
  checked 181 38194548130221420 rfl (by decide) (by unfold Allows; decide)
private theorem udivided343:Covers divided 168 11 188 18:=
  checked 201 116049548608026703 rfl (by decide) (by unfold Allows; decide)
private theorem udivided344:Covers divided 189 11 209 14:=
  checked 209 60833003781895253 rfl (by decide) (by unfold Allows; decide)
private theorem udivided345:Covers divided 189 15 209 18:=
  checked 215 120359783818992774 rfl (by decide) (by unfold Allows; decide)
private theorem udivided346:Covers divided 189 11 209 18:=
  byIndex 14 udivided344 udivided345
private theorem udivided347:Covers divided 168 11 209 18:=
  byTotal 188 udivided343 udivided346
private theorem udivided348:Covers divided 168 3 209 18:=
  byIndex 10 udivided342 udivided347
private theorem udivided349:Covers divided 210 3 251 10:=
  checked 202 41007893064975353 rfl (by decide) (by unfold Allows; decide)
private theorem udivided350:Covers divided 210 11 230 14:=
  checked 215 65017765784520106 rfl (by decide) (by unfold Allows; decide)
private theorem udivided351:Covers divided 210 15 230 18:=
  checked 221 128691457407631417 rfl (by decide) (by unfold Allows; decide)
private theorem udivided352:Covers divided 210 11 230 18:=
  byIndex 14 udivided350 udivided351
private theorem udivided353:Covers divided 231 11 251 14:=
  checked 221 68972173915440838 rfl (by decide) (by unfold Allows; decide)
private theorem udivided354:Covers divided 231 15 251 18:=
  extraCheck 113729372714129479 rfl (by decide) (by unfold Allows; decide)
private theorem udivided355:Covers divided 231 11 251 18:=
  byIndex 14 udivided353 udivided354
private theorem udivided356:Covers divided 210 11 251 18:=
  byTotal 230 udivided352 udivided355
private theorem udivided357:Covers divided 210 3 251 18:=
  byIndex 10 udivided349 udivided356
private theorem udivided358:Covers divided 168 3 251 18:=
  byTotal 209 udivided348 udivided357
private theorem udivided359:Covers divided 168 19 188 22:=
  checked 215 152585985472931752 rfl (by decide) (by unfold Allows; decide)
private theorem udivided360:Covers divided 168 23 188 26:=
  checked 220 199714543263107491 rfl (by decide) (by unfold Allows; decide)
private theorem udivided361:Covers divided 168 19 188 26:=
  byIndex 22 udivided359 udivided360
private theorem udivided362:Covers divided 189 19 209 22:=
  checked 221 164735271655634385 rfl (by decide) (by unfold Allows; decide)
private theorem udivided363:Covers divided 189 23 209 26:=
  extraCheck 178810674630388088 rfl (by decide) (by unfold Allows; decide)
private theorem udivided364:Covers divided 189 19 209 26:=
  byIndex 22 udivided362 udivided363
private theorem udivided365:Covers divided 168 19 209 26:=
  byTotal 188 udivided361 udivided364
private theorem udivided366:Covers divided 168 27 178 30:=
  extraCheck 227167749695247418 rfl (by decide) (by unfold Allows; decide)
private theorem udivided367:Covers divided 179 27 188 28:=
  extraCheck 198433368188853939 rfl (by decide) (by unfold Allows; decide)
private theorem udivided368:Covers divided 179 29 188 30:=
  extraCheck 239649825883908599 rfl (by decide) (by unfold Allows; decide)
private theorem udivided369:Covers divided 179 27 188 30:=
  byIndex 28 udivided367 udivided368
private theorem udivided370:Covers divided 168 27 188 30:=
  byTotal 178 udivided366 udivided369
private theorem udivided371:Covers divided 168 31 173 32:=
  extraCheck 230807303542025128 rfl (by decide) (by unfold Allows; decide)
private theorem udivided372:Covers divided 168 33 173 34:=
  extraCheck 273499495289005974 rfl (by decide) (by unfold Allows; decide)
private theorem udivided373:Covers divided 168 31 173 34:=
  byIndex 32 udivided371 udivided372
private theorem udivided374:Covers divided 174 31 178 32:=
  extraCheck 237324442236587239 rfl (by decide) (by unfold Allows; decide)
private theorem udivided375:Covers divided 174 33 178 34:=
  empty_tile (by decide)
private theorem udivided376:Covers divided 174 31 178 34:=
  byIndex 32 udivided374 udivided375
private theorem udivided377:Covers divided 168 31 178 34:=
  byTotal 173 udivided373 udivided376
private theorem udivided378:Covers divided 179 31 188 32:=
  extraCheck 250358719625711462 rfl (by decide) (by unfold Allows; decide)
private theorem udivided379:Covers divided 179 33 188 34:=
  empty_tile (by decide)
private theorem udivided380:Covers divided 179 31 188 34:=
  byIndex 32 udivided378 udivided379
private theorem udivided381:Covers divided 168 31 188 34:=
  byTotal 178 udivided377 udivided380
private theorem udivided382:Covers divided 168 27 188 34:=
  byIndex 30 udivided370 udivided381
private theorem udivided383:Covers divided 189 27 194 28:=
  extraCheck 204648693586976685 rfl (by decide) (by unfold Allows; decide)
private theorem udivided384:Covers divided 189 29 194 30:=
  extraCheck 247139071597105307 rfl (by decide) (by unfold Allows; decide)
private theorem udivided385:Covers divided 189 27 194 30:=
  byIndex 28 udivided383 udivided384
private theorem udivided386:Covers divided 195 27 199 28:=
  extraCheck 209828131418745640 rfl (by decide) (by unfold Allows; decide)
private theorem udivided387:Covers divided 195 29 199 30:=
  empty_tile (by decide)
private theorem udivided388:Covers divided 195 27 199 30:=
  byIndex 28 udivided386 udivided387
private theorem udivided389:Covers divided 189 27 199 30:=
  byTotal 194 udivided385 udivided388
private theorem udivided390:Covers divided 200 27 209 30:=
  empty_tile (by decide)
private theorem udivided391:Covers divided 189 27 209 30:=
  byTotal 199 udivided389 udivided390
private theorem udivided392:Covers divided 189 31 209 34:=
  empty_tile (by decide)
private theorem udivided393:Covers divided 189 27 209 34:=
  byIndex 30 udivided391 udivided392
private theorem udivided394:Covers divided 168 27 209 34:=
  byTotal 188 udivided382 udivided393
private theorem udivided395:Covers divided 168 19 209 34:=
  byIndex 26 udivided365 udivided394
private theorem udivided396:Covers divided 210 19 230 22:=
  extraCheck 146752228704814352 rfl (by decide) (by unfold Allows; decide)
private theorem udivided397:Covers divided 210 23 230 26:=
  extraCheck 196513334806893924 rfl (by decide) (by unfold Allows; decide)
private theorem udivided398:Covers divided 210 19 230 26:=
  byIndex 22 udivided396 udivided397
private theorem udivided399:Covers divided 231 19 251 22:=
  extraCheck 160001523502832064 rfl (by decide) (by unfold Allows; decide)
private theorem udivided400:Covers divided 231 23 251 26:=
  empty_tile (by decide)
private theorem udivided401:Covers divided 231 19 251 26:=
  byIndex 22 udivided399 udivided400
private theorem udivided402:Covers divided 210 19 251 26:=
  byTotal 230 udivided398 udivided401
private theorem udivided403:Covers divided 210 27 251 34:=
  empty_tile (by decide)
private theorem udivided404:Covers divided 210 19 251 34:=
  byIndex 26 udivided402 udivided403
private theorem udivided405:Covers divided 168 19 251 34:=
  byTotal 209 udivided395 udivided404
private theorem udivided406:Covers divided 168 3 251 34:=
  byIndex 18 udivided358 udivided405
private theorem udivided407:Covers divided 252 3 293 10:=
  checked 216 44706628510238394 rfl (by decide) (by unfold Allows; decide)
private theorem udivided408:Covers divided 252 11 293 18:=
  extraCheck 132602707622956104 rfl (by decide) (by unfold Allows; decide)
private theorem udivided409:Covers divided 252 3 293 18:=
  byIndex 10 udivided407 udivided408
private theorem udivided410:Covers divided 294 3 334 10:=
  extraCheck 40342103550661237 rfl (by decide) (by unfold Allows; decide)
private theorem udivided411:Covers divided 294 11 334 18:=
  empty_tile (by decide)
private theorem udivided412:Covers divided 294 3 334 18:=
  byIndex 10 udivided410 udivided411
private theorem udivided413:Covers divided 252 3 334 18:=
  byTotal 293 udivided409 udivided412
private theorem udivided414:Covers divided 252 19 334 34:=
  empty_tile (by decide)
private theorem udivided415:Covers divided 252 3 334 34:=
  byIndex 18 udivided413 udivided414
private theorem udivided416:Covers divided 168 3 334 34:=
  byTotal 251 udivided406 udivided415
private theorem udivided417:Covers divided 168 35 334 66:=
  empty_tile (by decide)
private theorem udivided418:Covers divided 168 3 334 66:=
  byIndex 34 udivided416 udivided417
private theorem udivided419:Covers divided 1 3 334 66:=
  byTotal 167 udivided341 udivided418
private theorem ldivided1:LowCovers divided 1 2 84 34:=
  checkedLow 8729852964570625 rfl (by unfold Allows; decide)
private theorem ldivided2:LowCovers divided 85 2 167 34:=
  checkedLow 19457149217967390 rfl (by unfold Allows; decide)
private theorem ldivided3:LowCovers divided 1 2 167 34:=
  lowTotal 84 ldivided1 ldivided2
private theorem ldivided4:LowCovers divided 1 35 167 66:=
  checkedLow 68005555361947038 rfl (by unfold Allows; decide)
private theorem ldivided5:LowCovers divided 1 2 167 66:=
  lowIndex 34 ldivided3 ldivided4
private theorem ldivided6:LowCovers divided 168 2 334 34:=
  checkedLow 41040986257934375 rfl (by unfold Allows; decide)
private theorem ldivided7:LowCovers divided 168 35 334 66:=
  lowEmpty (by decide)
private theorem ldivided8:LowCovers divided 168 2 334 66:=
  lowIndex 34 ldivided6 ldivided7
private theorem ldivided9:LowCovers divided 1 2 334 66:=
  lowTotal 167 ldivided5 ldivided8
theorem divided_cert:Certified divided ∧ LowCertified divided:=
  ⟨udivided419,ldivided9⟩

private theorem utilted1:Covers tilted 1 3 11 6:=
  checked 14 13667599915651723 rfl (by decide) (by unfold Allows; decide)
private theorem utilted2:Covers tilted 12 3 21 6:=
  checked 14 25881111469182632 rfl (by decide) (by unfold Allows; decide)
private theorem utilted3:Covers tilted 1 3 21 6:=
  byTotal 11 utilted1 utilted2
private theorem utilted4:Covers tilted 1 7 11 10:=
  checked 14 37001886769538945 rfl (by decide) (by unfold Allows; decide)
private theorem utilted5:Covers tilted 12 7 21 8:=
  checked 14 31354775149485250 rfl (by decide) (by unfold Allows; decide)
private theorem utilted6:Covers tilted 12 9 21 10:=
  checked 15 58526795842077420 rfl (by decide) (by unfold Allows; decide)
private theorem utilted7:Covers tilted 12 7 21 10:=
  byIndex 8 utilted5 utilted6
private theorem utilted8:Covers tilted 1 7 21 10:=
  byTotal 11 utilted4 utilted7
private theorem utilted9:Covers tilted 1 3 21 10:=
  byIndex 6 utilted3 utilted8
private theorem utilted10:Covers tilted 22 3 27 6:=
  checked 14 33209218401301178 rfl (by decide) (by unfold Allows; decide)
private theorem utilted11:Covers tilted 28 3 32 4:=
  checked 14 9590749477866872 rfl (by decide) (by unfold Allows; decide)
private theorem utilted12:Covers tilted 28 5 32 6:=
  checked 14 39315974178066632 rfl (by decide) (by unfold Allows; decide)
private theorem utilted13:Covers tilted 28 3 32 6:=
  byIndex 4 utilted11 utilted12
private theorem utilted14:Covers tilted 22 3 32 6:=
  byTotal 27 utilted10 utilted13
private theorem utilted15:Covers tilted 33 3 42 4:=
  checked 14 12611978970472690 rfl (by decide) (by unfold Allows; decide)
private theorem utilted16:Covers tilted 33 5 42 6:=
  checked 14 51529485731597541 rfl (by decide) (by unfold Allows; decide)
private theorem utilted17:Covers tilted 33 3 42 6:=
  byIndex 4 utilted15 utilted16
private theorem utilted18:Covers tilted 22 3 42 6:=
  byTotal 32 utilted14 utilted17
private theorem utilted19:Covers tilted 22 7 27 8:=
  checked 14 40273405192389512 rfl (by decide) (by unfold Allows; decide)
private theorem utilted20:Covers tilted 22 9 24 10:=
  checked 15 66633588417974340 rfl (by decide) (by unfold Allows; decide)
private theorem utilted21:Covers tilted 25 9 27 9:=
  checked 15 69671045378678760 rfl (by decide) (by unfold Allows; decide)
private theorem utilted22:Covers tilted 25 10 27 10:=
  checked 18 59792304795097008 rfl (by decide) (by unfold Allows; decide)
private theorem utilted23:Covers tilted 25 9 27 10:=
  byIndex 9 utilted21 utilted22
private theorem utilted24:Covers tilted 22 9 27 10:=
  byTotal 24 utilted20 utilted23
private theorem utilted25:Covers tilted 22 7 27 10:=
  byIndex 8 utilted19 utilted24
private theorem utilted26:Covers tilted 28 7 32 8:=
  checked 14 47705596894809730 rfl (by decide) (by unfold Allows; decide)
private theorem utilted27:Covers tilted 28 9 28 9:=
  checked 15 72189632875084300 rfl (by decide) (by unfold Allows; decide)
private theorem utilted28:Covers tilted 29 9 29 9:=
  checked 17 64035617461277005 rfl (by decide) (by unfold Allows; decide)
private theorem utilted29:Covers tilted 28 9 29 9:=
  byTotal 28 utilted27 utilted28
private theorem utilted30:Covers tilted 30 9 30 9:=
  checked 18 61781446294316304 rfl (by decide) (by unfold Allows; decide)
private theorem utilted31:Covers tilted 28 9 30 9:=
  byTotal 29 utilted29 utilted30
private theorem utilted32:Covers tilted 28 10 30 10:=
  checked 29 38237157032200698 rfl (by decide) (by unfold Allows; decide)
private theorem utilted33:Covers tilted 28 9 30 10:=
  byIndex 9 utilted31 utilted32
private theorem utilted34:Covers tilted 31 9 32 10:=
  checked 22 55737917023389132 rfl (by decide) (by unfold Allows; decide)
private theorem utilted35:Covers tilted 28 9 32 10:=
  byTotal 30 utilted33 utilted34
private theorem utilted36:Covers tilted 28 7 32 10:=
  byIndex 8 utilted26 utilted35
private theorem utilted37:Covers tilted 22 7 32 10:=
  byTotal 27 utilted25 utilted36
private theorem utilted38:Covers tilted 33 7 42 8:=
  checked 14 62569980299650167 rfl (by decide) (by unfold Allows; decide)
private theorem utilted39:Covers tilted 33 9 42 10:=
  checked 29 53203543326164243 rfl (by decide) (by unfold Allows; decide)
private theorem utilted40:Covers tilted 33 7 42 10:=
  byIndex 8 utilted38 utilted39
private theorem utilted41:Covers tilted 22 7 42 10:=
  byTotal 32 utilted37 utilted40
private theorem utilted42:Covers tilted 22 3 42 10:=
  byIndex 6 utilted18 utilted41
private theorem utilted43:Covers tilted 1 3 42 10:=
  byTotal 21 utilted9 utilted42
private theorem utilted44:Covers tilted 1 11 3 12:=
  empty_tile (by decide)
private theorem utilted45:Covers tilted 4 11 6 12:=
  checked 14 65158392502178007 rfl (by decide) (by unfold Allows; decide)
private theorem utilted46:Covers tilted 1 11 6 12:=
  byTotal 3 utilted44 utilted45
private theorem utilted47:Covers tilted 1 13 6 14:=
  checked 15 67957887274900440 rfl (by decide) (by unfold Allows; decide)
private theorem utilted48:Covers tilted 1 11 6 14:=
  byIndex 12 utilted46 utilted47
private theorem utilted49:Covers tilted 7 11 9 11:=
  checked 14 37753485580366014 rfl (by decide) (by unfold Allows; decide)
private theorem utilted50:Covers tilted 7 12 9 12:=
  checked 15 64206453380302280 rfl (by decide) (by unfold Allows; decide)
private theorem utilted51:Covers tilted 7 11 9 12:=
  byIndex 11 utilted49 utilted50
private theorem utilted52:Covers tilted 10 11 11 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem utilted53:Covers tilted 10 12 11 12:=
  checked 15 67191737993617240 rfl (by decide) (by unfold Allows; decide)
private theorem utilted54:Covers tilted 10 11 11 12:=
  byIndex 11 utilted52 utilted53
private theorem utilted55:Covers tilted 7 11 11 12:=
  byTotal 9 utilted51 utilted54
private theorem utilted56:Covers tilted 7 13 11 14:=
  checked 15 75421098808187840 rfl (by decide) (by unfold Allows; decide)
private theorem utilted57:Covers tilted 7 11 11 14:=
  byIndex 12 utilted55 utilted56
private theorem utilted58:Covers tilted 1 11 11 14:=
  byTotal 6 utilted48 utilted57
private theorem utilted59:Covers tilted 12 11 14 11:=
  checked 14 46137256441340880 rfl (by decide) (by unfold Allows; decide)
private theorem utilted60:Covers tilted 12 12 14 12:=
  checked 15 71669664913589680 rfl (by decide) (by unfold Allows; decide)
private theorem utilted61:Covers tilted 12 11 14 12:=
  byIndex 11 utilted59 utilted60
private theorem utilted62:Covers tilted 15 11 16 11:=
  checked 14 52433854741397040 rfl (by decide) (by unfold Allows; decide)
private theorem utilted63:Covers tilted 15 12 16 12:=
  checked 18 61382050020740864 rfl (by decide) (by unfold Allows; decide)
private theorem utilted64:Covers tilted 15 11 16 12:=
  byIndex 11 utilted62 utilted63
private theorem utilted65:Covers tilted 12 11 16 12:=
  byTotal 14 utilted61 utilted64
private theorem utilted66:Covers tilted 17 11 19 11:=
  checked 14 61878752191481280 rfl (by decide) (by unfold Allows; decide)
private theorem utilted67:Covers tilted 17 12 19 12:=
  checked 26 47039576708486337 rfl (by decide) (by unfold Allows; decide)
private theorem utilted68:Covers tilted 17 11 19 12:=
  byIndex 11 utilted66 utilted67
private theorem utilted69:Covers tilted 20 11 21 11:=
  checked 18 49995257027127456 rfl (by decide) (by unfold Allows; decide)
private theorem utilted70:Covers tilted 20 12 21 12:=
  checked 36 36041311321754574 rfl (by decide) (by unfold Allows; decide)
private theorem utilted71:Covers tilted 20 11 21 12:=
  byIndex 11 utilted69 utilted70
private theorem utilted72:Covers tilted 17 11 21 12:=
  byTotal 19 utilted68 utilted71
private theorem utilted73:Covers tilted 12 11 21 12:=
  byTotal 16 utilted65 utilted72
private theorem utilted74:Covers tilted 12 13 21 14:=
  checked 26 57465986993550490 rfl (by decide) (by unfold Allows; decide)
private theorem utilted75:Covers tilted 12 11 21 14:=
  byIndex 12 utilted73 utilted74
private theorem utilted76:Covers tilted 1 11 21 14:=
  byTotal 11 utilted58 utilted75
private theorem utilted77:Covers tilted 1 15 6 16:=
  checked 22 73888574201476054 rfl (by decide) (by unfold Allows; decide)
private theorem utilted78:Covers tilted 1 17 6 18:=
  checked 54 43370805599354456 rfl (by decide) (by unfold Allows; decide)
private theorem utilted79:Covers tilted 1 15 6 18:=
  byIndex 16 utilted77 utilted78
private theorem utilted80:Covers tilted 7 15 11 18:=
  checked 42 61881816442954473 rfl (by decide) (by unfold Allows; decide)
private theorem utilted81:Covers tilted 1 15 11 18:=
  byTotal 6 utilted79 utilted80
private theorem utilted82:Covers tilted 12 15 21 18:=
  checked 56 53138685899839978 rfl (by decide) (by unfold Allows; decide)
private theorem utilted83:Covers tilted 1 15 21 18:=
  byTotal 11 utilted81 utilted82
private theorem utilted84:Covers tilted 1 11 21 18:=
  byIndex 14 utilted76 utilted83
private theorem utilted85:Covers tilted 22 11 27 14:=
  checked 26 73020863605324904 rfl (by decide) (by unfold Allows; decide)
private theorem utilted86:Covers tilted 28 11 32 14:=
  checked 45 47086071380511485 rfl (by decide) (by unfold Allows; decide)
private theorem utilted87:Covers tilted 22 11 32 14:=
  byTotal 27 utilted85 utilted86
private theorem utilted88:Covers tilted 33 11 42 14:=
  checked 59 45962236930348242 rfl (by decide) (by unfold Allows; decide)
private theorem utilted89:Covers tilted 22 11 42 14:=
  byTotal 32 utilted87 utilted88
private theorem utilted90:Covers tilted 22 15 42 18:=
  checked 81 68326218258575464 rfl (by decide) (by unfold Allows; decide)
private theorem utilted91:Covers tilted 22 11 42 18:=
  byIndex 14 utilted89 utilted90
private theorem utilted92:Covers tilted 1 11 42 18:=
  byTotal 21 utilted84 utilted91
private theorem utilted93:Covers tilted 1 3 42 18:=
  byIndex 10 utilted43 utilted92
private theorem utilted94:Covers tilted 43 3 48 4:=
  checked 14 14424716666036181 rfl (by decide) (by unfold Allows; decide)
private theorem utilted95:Covers tilted 43 5 48 6:=
  checked 14 58857592663716087 rfl (by decide) (by unfold Allows; decide)
private theorem utilted96:Covers tilted 43 3 48 6:=
  byIndex 4 utilted94 utilted95
private theorem utilted97:Covers tilted 49 3 53 4:=
  checked 14 15935331412339090 rfl (by decide) (by unfold Allows; decide)
private theorem utilted98:Covers tilted 49 5 53 6:=
  checked 15 59550652737108080 rfl (by decide) (by unfold Allows; decide)
private theorem utilted99:Covers tilted 49 3 53 6:=
  byIndex 4 utilted97 utilted98
private theorem utilted100:Covers tilted 43 3 53 6:=
  byTotal 48 utilted96 utilted99
private theorem utilted101:Covers tilted 54 3 63 4:=
  checked 14 18956560904944909 rfl (by decide) (by unfold Allows; decide)
private theorem utilted102:Covers tilted 54 5 63 6:=
  checked 32 29274360687384033 rfl (by decide) (by unfold Allows; decide)
private theorem utilted103:Covers tilted 54 3 63 6:=
  byIndex 4 utilted101 utilted102
private theorem utilted104:Covers tilted 43 3 63 6:=
  byTotal 53 utilted100 utilted103
private theorem utilted105:Covers tilted 43 7 53 10:=
  checked 29 66922730762297492 rfl (by decide) (by unfold Allows; decide)
private theorem utilted106:Covers tilted 54 7 63 10:=
  checked 62 34987503438230705 rfl (by decide) (by unfold Allows; decide)
private theorem utilted107:Covers tilted 43 7 63 10:=
  byTotal 53 utilted105 utilted106
private theorem utilted108:Covers tilted 43 3 63 10:=
  byIndex 6 utilted104 utilted107
private theorem utilted109:Covers tilted 64 3 84 6:=
  checked 32 39003054373127619 rfl (by decide) (by unfold Allows; decide)
private theorem utilted110:Covers tilted 64 7 84 10:=
  checked 85 33478454624767718 rfl (by decide) (by unfold Allows; decide)
private theorem utilted111:Covers tilted 64 3 84 10:=
  byIndex 6 utilted109 utilted110
private theorem utilted112:Covers tilted 43 3 84 10:=
  byTotal 63 utilted108 utilted111
private theorem utilted113:Covers tilted 43 11 63 14:=
  checked 83 47825660441841774 rfl (by decide) (by unfold Allows; decide)
private theorem utilted114:Covers tilted 43 15 63 18:=
  checked 119 67826798012121268 rfl (by decide) (by unfold Allows; decide)
private theorem utilted115:Covers tilted 43 11 63 18:=
  byIndex 14 utilted113 utilted114
private theorem utilted116:Covers tilted 64 11 84 18:=
  checked 120 88943351407207249 rfl (by decide) (by unfold Allows; decide)
private theorem utilted117:Covers tilted 43 11 84 18:=
  byTotal 63 utilted115 utilted116
private theorem utilted118:Covers tilted 43 3 84 18:=
  byIndex 10 utilted112 utilted117
private theorem utilted119:Covers tilted 1 3 84 18:=
  byTotal 42 utilted93 utilted118
private theorem utilted120:Covers tilted 1 19 21 26:=
  checked 79 84855534324510303 rfl (by decide) (by unfold Allows; decide)
private theorem utilted121:Covers tilted 22 19 42 26:=
  checked 117 89743065111900837 rfl (by decide) (by unfold Allows; decide)
private theorem utilted122:Covers tilted 1 19 42 26:=
  byTotal 21 utilted120 utilted121
private theorem utilted123:Covers tilted 1 27 42 34:=
  checked 142 138692286143332587 rfl (by decide) (by unfold Allows; decide)
private theorem utilted124:Covers tilted 1 19 42 34:=
  byIndex 26 utilted122 utilted123
private theorem utilted125:Covers tilted 43 19 84 26:=
  checked 144 140104543246218692 rfl (by decide) (by unfold Allows; decide)
private theorem utilted126:Covers tilted 43 27 63 34:=
  checked 177 160814411863611038 rfl (by decide) (by unfold Allows; decide)
private theorem utilted127:Covers tilted 64 27 84 34:=
  checked 190 196177473554082415 rfl (by decide) (by unfold Allows; decide)
private theorem utilted128:Covers tilted 43 27 84 34:=
  byTotal 63 utilted126 utilted127
private theorem utilted129:Covers tilted 43 19 84 34:=
  byIndex 26 utilted125 utilted128
private theorem utilted130:Covers tilted 1 19 84 34:=
  byTotal 42 utilted124 utilted129
private theorem utilted131:Covers tilted 1 3 84 34:=
  byIndex 18 utilted119 utilted130
private theorem utilted132:Covers tilted 85 3 126 10:=
  checked 87 48894933714067088 rfl (by decide) (by unfold Allows; decide)
private theorem utilted133:Covers tilted 85 11 126 18:=
  checked 146 108274819616207063 rfl (by decide) (by unfold Allows; decide)
private theorem utilted134:Covers tilted 85 3 126 18:=
  byIndex 10 utilted132 utilted133
private theorem utilted135:Covers tilted 127 3 167 10:=
  checked 148 37494402858129174 rfl (by decide) (by unfold Allows; decide)
private theorem utilted136:Covers tilted 127 11 167 18:=
  checked 180 115476537170350882 rfl (by decide) (by unfold Allows; decide)
private theorem utilted137:Covers tilted 127 3 167 18:=
  byIndex 10 utilted135 utilted136
private theorem utilted138:Covers tilted 85 3 167 18:=
  byTotal 126 utilted134 utilted137
private theorem utilted139:Covers tilted 85 19 126 26:=
  checked 179 166356657799300999 rfl (by decide) (by unfold Allows; decide)
private theorem utilted140:Covers tilted 85 27 105 30:=
  checked 200 185771937341865965 rfl (by decide) (by unfold Allows; decide)
private theorem utilted141:Covers tilted 85 31 105 34:=
  checked 207 222493467867443641 rfl (by decide) (by unfold Allows; decide)
private theorem utilted142:Covers tilted 85 27 105 34:=
  byIndex 30 utilted140 utilted141
private theorem utilted143:Covers tilted 106 27 126 30:=
  checked 208 212918031684499005 rfl (by decide) (by unfold Allows; decide)
private theorem utilted144:Covers tilted 106 31 116 34:=
  checked 214 236718640292919106 rfl (by decide) (by unfold Allows; decide)
private theorem utilted145:Covers tilted 117 31 126 34:=
  checked 217 252767043622913989 rfl (by decide) (by unfold Allows; decide)
private theorem utilted146:Covers tilted 106 31 126 34:=
  byTotal 116 utilted144 utilted145
private theorem utilted147:Covers tilted 106 27 126 34:=
  byIndex 30 utilted143 utilted146
private theorem utilted148:Covers tilted 85 27 126 34:=
  byTotal 105 utilted142 utilted147
private theorem utilted149:Covers tilted 85 19 126 34:=
  byIndex 26 utilted139 utilted148
private theorem utilted150:Covers tilted 127 19 167 26:=
  checked 200 195817463454894698 rfl (by decide) (by unfold Allows; decide)
private theorem utilted151:Covers tilted 127 27 147 30:=
  checked 215 239147742142910363 rfl (by decide) (by unfold Allows; decide)
private theorem utilted152:Covers tilted 127 31 137 34:=
  checked 220 270281626691940195 rfl (by decide) (by unfold Allows; decide)
private theorem utilted153:Covers tilted 138 31 147 32:=
  checked 223 240777232031142172 rfl (by decide) (by unfold Allows; decide)
private theorem utilted154:Covers tilted 138 33 147 34:=
  extraCheck 233440993403898456 rfl (by decide) (by unfold Allows; decide)
private theorem utilted155:Covers tilted 138 31 147 34:=
  byIndex 32 utilted153 utilted154
private theorem utilted156:Covers tilted 127 31 147 34:=
  byTotal 137 utilted152 utilted155
private theorem utilted157:Covers tilted 127 27 147 34:=
  byIndex 30 utilted151 utilted156
private theorem utilted158:Covers tilted 148 27 157 30:=
  checked 220 249110598290538501 rfl (by decide) (by unfold Allows; decide)
private theorem utilted159:Covers tilted 158 27 167 30:=
  checked 223 260975810562712328 rfl (by decide) (by unfold Allows; decide)
private theorem utilted160:Covers tilted 148 27 167 30:=
  byTotal 157 utilted158 utilted159
private theorem utilted161:Covers tilted 148 31 167 34:=
  extraCheck 264255225623211931 rfl (by decide) (by unfold Allows; decide)
private theorem utilted162:Covers tilted 148 27 167 34:=
  byIndex 30 utilted160 utilted161
private theorem utilted163:Covers tilted 127 27 167 34:=
  byTotal 147 utilted157 utilted162
private theorem utilted164:Covers tilted 127 19 167 34:=
  byIndex 26 utilted150 utilted163
private theorem utilted165:Covers tilted 85 19 167 34:=
  byTotal 126 utilted149 utilted164
private theorem utilted166:Covers tilted 85 3 167 34:=
  byIndex 18 utilted138 utilted165
private theorem utilted167:Covers tilted 1 3 167 34:=
  byTotal 84 utilted131 utilted166
private theorem utilted168:Covers tilted 1 35 42 42:=
  checked 176 190656424252167851 rfl (by decide) (by unfold Allows; decide)
private theorem utilted169:Covers tilted 1 43 21 50:=
  checked 198 219429483944387933 rfl (by decide) (by unfold Allows; decide)
private theorem utilted170:Covers tilted 22 43 42 50:=
  checked 206 240422277036187982 rfl (by decide) (by unfold Allows; decide)
private theorem utilted171:Covers tilted 1 43 42 50:=
  byTotal 21 utilted169 utilted170
private theorem utilted172:Covers tilted 1 35 42 50:=
  byIndex 42 utilted168 utilted171
private theorem utilted173:Covers tilted 43 35 63 42:=
  checked 199 231350625314020388 rfl (by decide) (by unfold Allows; decide)
private theorem utilted174:Covers tilted 64 35 84 38:=
  checked 207 218809965682406152 rfl (by decide) (by unfold Allows; decide)
private theorem utilted175:Covers tilted 64 39 74 42:=
  checked 214 249212468917083792 rfl (by decide) (by unfold Allows; decide)
private theorem utilted176:Covers tilted 75 39 84 42:=
  checked 217 276471208222650094 rfl (by decide) (by unfold Allows; decide)
private theorem utilted177:Covers tilted 64 39 84 42:=
  byTotal 74 utilted175 utilted176
private theorem utilted178:Covers tilted 64 35 84 42:=
  byIndex 38 utilted174 utilted177
private theorem utilted179:Covers tilted 43 35 84 42:=
  byTotal 63 utilted173 utilted178
private theorem utilted180:Covers tilted 43 43 63 46:=
  checked 213 253445994047578097 rfl (by decide) (by unfold Allows; decide)
private theorem utilted181:Covers tilted 43 47 63 50:=
  checked 219 286064917859303162 rfl (by decide) (by unfold Allows; decide)
private theorem utilted182:Covers tilted 43 43 63 50:=
  byIndex 46 utilted180 utilted181
private theorem utilted183:Covers tilted 64 43 74 46:=
  checked 219 285447168551440241 rfl (by decide) (by unfold Allows; decide)
private theorem utilted184:Covers tilted 75 43 84 44:=
  checked 222 278985910334117420 rfl (by decide) (by unfold Allows; decide)
private theorem utilted185:Covers tilted 75 45 84 46:=
  extraCheck 257705903700378144 rfl (by decide) (by unfold Allows; decide)
private theorem utilted186:Covers tilted 75 43 84 46:=
  byIndex 44 utilted184 utilted185
private theorem utilted187:Covers tilted 64 43 84 46:=
  byTotal 74 utilted183 utilted186
private theorem utilted188:Covers tilted 64 47 69 50:=
  checked 224 303575667906578447 rfl (by decide) (by unfold Allows; decide)
private theorem utilted189:Covers tilted 70 47 74 50:=
  extraCheck 265825487851824529 rfl (by decide) (by unfold Allows; decide)
private theorem utilted190:Covers tilted 64 47 74 50:=
  byTotal 69 utilted188 utilted189
private theorem utilted191:Covers tilted 75 47 84 50:=
  extraCheck 298664399560277776 rfl (by decide) (by unfold Allows; decide)
private theorem utilted192:Covers tilted 64 47 84 50:=
  byTotal 74 utilted190 utilted191
private theorem utilted193:Covers tilted 64 43 84 50:=
  byIndex 46 utilted187 utilted192
private theorem utilted194:Covers tilted 43 43 84 50:=
  byTotal 63 utilted182 utilted193
private theorem utilted195:Covers tilted 43 35 84 50:=
  byIndex 42 utilted179 utilted194
private theorem utilted196:Covers tilted 1 35 84 50:=
  byTotal 42 utilted172 utilted195
private theorem utilted197:Covers tilted 1 51 21 54:=
  checked 213 274704768999482736 rfl (by decide) (by unfold Allows; decide)
private theorem utilted198:Covers tilted 1 55 21 58:=
  checked 219 316238050713441785 rfl (by decide) (by unfold Allows; decide)
private theorem utilted199:Covers tilted 1 51 21 58:=
  byIndex 54 utilted197 utilted198
private theorem utilted200:Covers tilted 22 51 42 54:=
  checked 219 302329668539221633 rfl (by decide) (by unfold Allows; decide)
private theorem utilted201:Covers tilted 22 55 32 58:=
  checked 224 329193918279989029 rfl (by decide) (by unfold Allows; decide)
private theorem utilted202:Covers tilted 33 55 42 58:=
  extraCheck 285473060221829951 rfl (by decide) (by unfold Allows; decide)
private theorem utilted203:Covers tilted 22 55 42 58:=
  byTotal 32 utilted201 utilted202
private theorem utilted204:Covers tilted 22 51 42 58:=
  byIndex 54 utilted200 utilted203
private theorem utilted205:Covers tilted 1 51 42 58:=
  byTotal 21 utilted199 utilted204
private theorem utilted206:Covers tilted 1 59 11 62:=
  empty_tile (by decide)
private theorem utilted207:Covers tilted 12 59 21 62:=
  extraCheck 297959126168611439 rfl (by decide) (by unfold Allows; decide)
private theorem utilted208:Covers tilted 1 59 21 62:=
  byTotal 11 utilted206 utilted207
private theorem utilted209:Covers tilted 1 63 11 66:=
  empty_tile (by decide)
private theorem utilted210:Covers tilted 12 63 21 64:=
  extraCheck 337462656225596073 rfl (by decide) (by unfold Allows; decide)
private theorem utilted211:Covers tilted 12 65 21 66:=
  empty_tile (by decide)
private theorem utilted212:Covers tilted 12 63 21 66:=
  byIndex 64 utilted210 utilted211
private theorem utilted213:Covers tilted 1 63 21 66:=
  byTotal 11 utilted209 utilted212
private theorem utilted214:Covers tilted 1 59 21 66:=
  byIndex 62 utilted208 utilted213
private theorem utilted215:Covers tilted 22 59 42 62:=
  extraCheck 332908823004123427 rfl (by decide) (by unfold Allows; decide)
private theorem utilted216:Covers tilted 22 63 42 66:=
  empty_tile (by decide)
private theorem utilted217:Covers tilted 22 59 42 66:=
  byIndex 62 utilted215 utilted216
private theorem utilted218:Covers tilted 1 59 42 66:=
  byTotal 21 utilted214 utilted217
private theorem utilted219:Covers tilted 1 51 42 66:=
  byIndex 58 utilted205 utilted218
private theorem utilted220:Covers tilted 43 51 53 54:=
  checked 224 313539033086467315 rfl (by decide) (by unfold Allows; decide)
private theorem utilted221:Covers tilted 54 51 63 54:=
  extraCheck 286366677299230322 rfl (by decide) (by unfold Allows; decide)
private theorem utilted222:Covers tilted 43 51 63 54:=
  byTotal 53 utilted220 utilted221
private theorem utilted223:Covers tilted 43 55 63 58:=
  extraCheck 325183878829896919 rfl (by decide) (by unfold Allows; decide)
private theorem utilted224:Covers tilted 43 51 63 58:=
  byIndex 54 utilted222 utilted223
private theorem utilted225:Covers tilted 64 51 74 54:=
  extraCheck 330852392868130119 rfl (by decide) (by unfold Allows; decide)
private theorem utilted226:Covers tilted 75 51 84 52:=
  extraCheck 333932130248044770 rfl (by decide) (by unfold Allows; decide)
private theorem utilted227:Covers tilted 75 53 84 54:=
  empty_tile (by decide)
private theorem utilted228:Covers tilted 75 51 84 54:=
  byIndex 52 utilted226 utilted227
private theorem utilted229:Covers tilted 64 51 84 54:=
  byTotal 74 utilted225 utilted228
private theorem utilted230:Covers tilted 64 55 84 58:=
  empty_tile (by decide)
private theorem utilted231:Covers tilted 64 51 84 58:=
  byIndex 54 utilted229 utilted230
private theorem utilted232:Covers tilted 43 51 84 58:=
  byTotal 63 utilted224 utilted231
private theorem utilted233:Covers tilted 43 59 84 66:=
  empty_tile (by decide)
private theorem utilted234:Covers tilted 43 51 84 66:=
  byIndex 58 utilted232 utilted233
private theorem utilted235:Covers tilted 1 51 84 66:=
  byTotal 42 utilted219 utilted234
private theorem utilted236:Covers tilted 1 35 84 66:=
  byIndex 50 utilted196 utilted235
private theorem utilted237:Covers tilted 85 35 105 38:=
  checked 214 261447518826114019 rfl (by decide) (by unfold Allows; decide)
private theorem utilted238:Covers tilted 85 39 90 40:=
  checked 220 253903179630720994 rfl (by decide) (by unfold Allows; decide)
private theorem utilted239:Covers tilted 85 41 90 42:=
  checked 222 288189238038961571 rfl (by decide) (by unfold Allows; decide)
private theorem utilted240:Covers tilted 85 39 90 42:=
  byIndex 40 utilted238 utilted239
private theorem utilted241:Covers tilted 91 39 95 40:=
  checked 221 265974957732791019 rfl (by decide) (by unfold Allows; decide)
private theorem utilted242:Covers tilted 91 41 95 42:=
  checked 224 300470348143003638 rfl (by decide) (by unfold Allows; decide)
private theorem utilted243:Covers tilted 91 39 95 42:=
  byIndex 40 utilted241 utilted242
private theorem utilted244:Covers tilted 85 39 95 42:=
  byTotal 90 utilted240 utilted243
private theorem utilted245:Covers tilted 96 39 105 40:=
  checked 222 291112522363070387 rfl (by decide) (by unfold Allows; decide)
private theorem utilted246:Covers tilted 96 41 105 42:=
  extraCheck 271319533671919123 rfl (by decide) (by unfold Allows; decide)
private theorem utilted247:Covers tilted 96 39 105 42:=
  byIndex 40 utilted245 utilted246
private theorem utilted248:Covers tilted 85 39 105 42:=
  byTotal 95 utilted244 utilted247
private theorem utilted249:Covers tilted 85 35 105 42:=
  byIndex 38 utilted237 utilted248
private theorem utilted250:Covers tilted 106 35 111 38:=
  checked 220 268080561061467289 rfl (by decide) (by unfold Allows; decide)
private theorem utilted251:Covers tilted 112 35 116 38:=
  checked 221 278349515972608661 rfl (by decide) (by unfold Allows; decide)
private theorem utilted252:Covers tilted 106 35 116 38:=
  byTotal 111 utilted250 utilted251
private theorem utilted253:Covers tilted 117 35 121 36:=
  checked 223 276803083902141833 rfl (by decide) (by unfold Allows; decide)
private theorem utilted254:Covers tilted 122 35 126 36:=
  checked 224 286489580597869644 rfl (by decide) (by unfold Allows; decide)
private theorem utilted255:Covers tilted 117 35 126 36:=
  byTotal 121 utilted253 utilted254
private theorem utilted256:Covers tilted 117 37 126 38:=
  extraCheck 244214200540554873 rfl (by decide) (by unfold Allows; decide)
private theorem utilted257:Covers tilted 117 35 126 38:=
  byIndex 36 utilted255 utilted256
private theorem utilted258:Covers tilted 106 35 126 38:=
  byTotal 116 utilted252 utilted257
private theorem utilted259:Covers tilted 106 39 116 42:=
  extraCheck 298230717240531331 rfl (by decide) (by unfold Allows; decide)
private theorem utilted260:Covers tilted 117 39 126 40:=
  extraCheck 282055597703408021 rfl (by decide) (by unfold Allows; decide)
private theorem utilted261:Covers tilted 117 41 121 42:=
  extraCheck 310463073408082335 rfl (by decide) (by unfold Allows; decide)
private theorem utilted262:Covers tilted 122 41 126 42:=
  extraCheck 322695429575633338 rfl (by decide) (by unfold Allows; decide)
private theorem utilted263:Covers tilted 117 41 126 42:=
  byTotal 121 utilted261 utilted262
private theorem utilted264:Covers tilted 117 39 126 42:=
  byIndex 40 utilted260 utilted263
private theorem utilted265:Covers tilted 106 39 126 42:=
  byTotal 116 utilted259 utilted264
private theorem utilted266:Covers tilted 106 35 126 42:=
  byIndex 38 utilted258 utilted265
private theorem utilted267:Covers tilted 85 35 126 42:=
  byTotal 105 utilted249 utilted266
private theorem utilted268:Covers tilted 85 43 95 46:=
  extraCheck 289055084581863987 rfl (by decide) (by unfold Allows; decide)
private theorem utilted269:Covers tilted 96 43 105 44:=
  extraCheck 280131302894425921 rfl (by decide) (by unfold Allows; decide)
private theorem utilted270:Covers tilted 96 45 105 46:=
  extraCheck 317554339928669298 rfl (by decide) (by unfold Allows; decide)
private theorem utilted271:Covers tilted 96 43 105 46:=
  byIndex 44 utilted269 utilted270
private theorem utilted272:Covers tilted 85 43 105 46:=
  byTotal 95 utilted268 utilted271
private theorem utilted273:Covers tilted 85 47 90 50:=
  extraCheck 318367746585349723 rfl (by decide) (by unfold Allows; decide)
private theorem utilted274:Covers tilted 91 47 95 50:=
  extraCheck 334787202439576346 rfl (by decide) (by unfold Allows; decide)
private theorem utilted275:Covers tilted 85 47 95 50:=
  byTotal 90 utilted273 utilted274
private theorem utilted276:Covers tilted 96 47 98 48:=
  extraCheck 335055938381258783 rfl (by decide) (by unfold Allows; decide)
private theorem utilted277:Covers tilted 99 47 100 48:=
  extraCheck 341446710297414359 rfl (by decide) (by unfold Allows; decide)
private theorem utilted278:Covers tilted 96 47 100 48:=
  byTotal 98 utilted276 utilted277
private theorem utilted279:Covers tilted 101 47 105 48:=
  empty_tile (by decide)
private theorem utilted280:Covers tilted 96 47 105 48:=
  byTotal 100 utilted278 utilted279
private theorem utilted281:Covers tilted 96 49 105 50:=
  empty_tile (by decide)
private theorem utilted282:Covers tilted 96 47 105 50:=
  byIndex 48 utilted280 utilted281
private theorem utilted283:Covers tilted 85 47 105 50:=
  byTotal 95 utilted275 utilted282
private theorem utilted284:Covers tilted 85 43 105 50:=
  byIndex 46 utilted272 utilted283
private theorem utilted285:Covers tilted 106 43 111 44:=
  extraCheck 295274591386649881 rfl (by decide) (by unfold Allows; decide)
private theorem utilted286:Covers tilted 106 45 111 46:=
  extraCheck 334653893136752485 rfl (by decide) (by unfold Allows; decide)
private theorem utilted287:Covers tilted 106 43 111 46:=
  byIndex 44 utilted285 utilted286
private theorem utilted288:Covers tilted 112 43 116 44:=
  extraCheck 307893998463503180 rfl (by decide) (by unfold Allows; decide)
private theorem utilted289:Covers tilted 112 45 116 46:=
  empty_tile (by decide)
private theorem utilted290:Covers tilted 112 43 116 46:=
  byIndex 44 utilted288 utilted289
private theorem utilted291:Covers tilted 106 43 116 46:=
  byTotal 111 utilted287 utilted290
private theorem utilted292:Covers tilted 117 43 121 44:=
  extraCheck 320513405540356480 rfl (by decide) (by unfold Allows; decide)
private theorem utilted293:Covers tilted 122 43 126 44:=
  empty_tile (by decide)
private theorem utilted294:Covers tilted 117 43 126 44:=
  byTotal 121 utilted292 utilted293
private theorem utilted295:Covers tilted 117 45 126 46:=
  empty_tile (by decide)
private theorem utilted296:Covers tilted 117 43 126 46:=
  byIndex 44 utilted294 utilted295
private theorem utilted297:Covers tilted 106 43 126 46:=
  byTotal 116 utilted291 utilted296
private theorem utilted298:Covers tilted 106 47 126 50:=
  empty_tile (by decide)
private theorem utilted299:Covers tilted 106 43 126 50:=
  byIndex 46 utilted297 utilted298
private theorem utilted300:Covers tilted 85 43 126 50:=
  byTotal 105 utilted284 utilted299
private theorem utilted301:Covers tilted 85 35 126 50:=
  byIndex 42 utilted267 utilted300
private theorem utilted302:Covers tilted 127 35 147 38:=
  extraCheck 283352466239808415 rfl (by decide) (by unfold Allows; decide)
private theorem utilted303:Covers tilted 127 39 132 40:=
  extraCheck 294927943305855544 rfl (by decide) (by unfold Allows; decide)
private theorem utilted304:Covers tilted 127 41 129 41:=
  extraCheck 293418284917769091 rfl (by decide) (by unfold Allows; decide)
private theorem utilted305:Covers tilted 127 42 129 42:=
  empty_tile (by decide)
private theorem utilted306:Covers tilted 127 41 129 42:=
  byIndex 41 utilted304 utilted305
private theorem utilted307:Covers tilted 130 41 132 42:=
  empty_tile (by decide)
private theorem utilted308:Covers tilted 127 41 132 42:=
  byTotal 129 utilted306 utilted307
private theorem utilted309:Covers tilted 127 39 132 42:=
  byIndex 40 utilted303 utilted308
private theorem utilted310:Covers tilted 133 39 137 40:=
  extraCheck 305654897974561813 rfl (by decide) (by unfold Allows; decide)
private theorem utilted311:Covers tilted 133 41 137 42:=
  empty_tile (by decide)
private theorem utilted312:Covers tilted 133 39 137 42:=
  byIndex 40 utilted310 utilted311
private theorem utilted313:Covers tilted 127 39 137 42:=
  byTotal 132 utilted309 utilted312
private theorem utilted314:Covers tilted 138 39 142 40:=
  extraCheck 316381852643268082 rfl (by decide) (by unfold Allows; decide)
private theorem utilted315:Covers tilted 143 39 147 40:=
  empty_tile (by decide)
private theorem utilted316:Covers tilted 138 39 147 40:=
  byTotal 142 utilted314 utilted315
private theorem utilted317:Covers tilted 138 41 147 42:=
  empty_tile (by decide)
private theorem utilted318:Covers tilted 138 39 147 42:=
  byIndex 40 utilted316 utilted317
private theorem utilted319:Covers tilted 127 39 147 42:=
  byTotal 137 utilted313 utilted318
private theorem utilted320:Covers tilted 127 35 147 42:=
  byIndex 38 utilted302 utilted319
private theorem utilted321:Covers tilted 148 35 157 38:=
  extraCheck 301989735620405340 rfl (by decide) (by unfold Allows; decide)
private theorem utilted322:Covers tilted 158 35 167 36:=
  extraCheck 309062646513474695 rfl (by decide) (by unfold Allows; decide)
private theorem utilted323:Covers tilted 158 37 167 38:=
  empty_tile (by decide)
private theorem utilted324:Covers tilted 158 35 167 38:=
  byIndex 36 utilted322 utilted323
private theorem utilted325:Covers tilted 148 35 167 38:=
  byTotal 157 utilted321 utilted324
private theorem utilted326:Covers tilted 148 39 167 42:=
  empty_tile (by decide)
private theorem utilted327:Covers tilted 148 35 167 42:=
  byIndex 38 utilted325 utilted326
private theorem utilted328:Covers tilted 127 35 167 42:=
  byTotal 147 utilted320 utilted327
private theorem utilted329:Covers tilted 127 43 167 50:=
  empty_tile (by decide)
private theorem utilted330:Covers tilted 127 35 167 50:=
  byIndex 42 utilted328 utilted329
private theorem utilted331:Covers tilted 85 35 167 50:=
  byTotal 126 utilted301 utilted330
private theorem utilted332:Covers tilted 85 51 167 66:=
  empty_tile (by decide)
private theorem utilted333:Covers tilted 85 35 167 66:=
  byIndex 50 utilted331 utilted332
private theorem utilted334:Covers tilted 1 35 167 66:=
  byTotal 84 utilted236 utilted333
private theorem utilted335:Covers tilted 1 3 167 66:=
  byIndex 34 utilted167 utilted334
private theorem utilted336:Covers tilted 168 3 209 10:=
  checked 181 38194548130221420 rfl (by decide) (by unfold Allows; decide)
private theorem utilted337:Covers tilted 168 11 209 18:=
  checked 201 128870071563770041 rfl (by decide) (by unfold Allows; decide)
private theorem utilted338:Covers tilted 168 3 209 18:=
  byIndex 10 utilted336 utilted337
private theorem utilted339:Covers tilted 210 3 251 18:=
  checked 202 153734679698999146 rfl (by decide) (by unfold Allows; decide)
private theorem utilted340:Covers tilted 168 3 251 18:=
  byTotal 209 utilted338 utilted339
private theorem utilted341:Covers tilted 168 19 209 26:=
  checked 215 226887129601766017 rfl (by decide) (by unfold Allows; decide)
private theorem utilted342:Covers tilted 168 27 188 30:=
  extraCheck 239649825883908599 rfl (by decide) (by unfold Allows; decide)
private theorem utilted343:Covers tilted 168 31 188 34:=
  extraCheck 296610169453491080 rfl (by decide) (by unfold Allows; decide)
private theorem utilted344:Covers tilted 168 27 188 34:=
  byIndex 30 utilted342 utilted343
private theorem utilted345:Covers tilted 189 27 209 30:=
  extraCheck 265862185880097078 rfl (by decide) (by unfold Allows; decide)
private theorem utilted346:Covers tilted 189 31 209 34:=
  empty_tile (by decide)
private theorem utilted347:Covers tilted 189 27 209 34:=
  byIndex 30 utilted345 utilted346
private theorem utilted348:Covers tilted 168 27 209 34:=
  byTotal 188 utilted344 utilted347
private theorem utilted349:Covers tilted 168 19 209 34:=
  byIndex 26 utilted341 utilted348
private theorem utilted350:Covers tilted 210 19 251 26:=
  extraCheck 214215994983399761 rfl (by decide) (by unfold Allows; decide)
private theorem utilted351:Covers tilted 210 27 251 34:=
  empty_tile (by decide)
private theorem utilted352:Covers tilted 210 19 251 34:=
  byIndex 26 utilted350 utilted351
private theorem utilted353:Covers tilted 168 19 251 34:=
  byTotal 209 utilted349 utilted352
private theorem utilted354:Covers tilted 168 3 251 34:=
  byIndex 18 utilted340 utilted353
private theorem utilted355:Covers tilted 252 3 334 18:=
  checked 216 190733221711782573 rfl (by decide) (by unfold Allows; decide)
private theorem utilted356:Covers tilted 252 19 334 34:=
  empty_tile (by decide)
private theorem utilted357:Covers tilted 252 3 334 34:=
  byIndex 18 utilted355 utilted356
private theorem utilted358:Covers tilted 168 3 334 34:=
  byTotal 251 utilted354 utilted357
private theorem utilted359:Covers tilted 168 35 334 66:=
  empty_tile (by decide)
private theorem utilted360:Covers tilted 168 3 334 66:=
  byIndex 34 utilted358 utilted359
private theorem utilted361:Covers tilted 1 3 334 66:=
  byTotal 167 utilted335 utilted360
private theorem ltilted1:LowCovers tilted 1 2 84 34:=
  checkedLow 8729852964570625 rfl (by unfold Allows; decide)
private theorem ltilted2:LowCovers tilted 85 2 167 34:=
  checkedLow 19457149217967390 rfl (by unfold Allows; decide)
private theorem ltilted3:LowCovers tilted 1 2 167 34:=
  lowTotal 84 ltilted1 ltilted2
private theorem ltilted4:LowCovers tilted 1 35 167 66:=
  checkedLow 68005555361947038 rfl (by unfold Allows; decide)
private theorem ltilted5:LowCovers tilted 1 2 167 66:=
  lowIndex 34 ltilted3 ltilted4
private theorem ltilted6:LowCovers tilted 168 2 334 34:=
  checkedLow 41040986257934375 rfl (by unfold Allows; decide)
private theorem ltilted7:LowCovers tilted 168 35 334 66:=
  lowEmpty (by decide)
private theorem ltilted8:LowCovers tilted 168 2 334 66:=
  lowIndex 34 ltilted6 ltilted7
private theorem ltilted9:LowCovers tilted 1 2 334 66:=
  lowTotal 167 ltilted5 ltilted8
theorem tilted_cert:Certified tilted ∧ LowCertified tilted:=
  ⟨utilted361,ltilted9⟩

private theorem uboosted1:Covers boosted 1 3 10 6:=
  checked 14 12446248760298632 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted2:Covers boosted 11 3 19 4:=
  checked 14 5663151137479309 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted3:Covers boosted 11 5 19 6:=
  checked 38 7303155533588512 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted4:Covers boosted 11 3 19 6:=
  byIndex 4 uboosted2 uboosted3
private theorem uboosted5:Covers boosted 1 3 19 6:=
  byTotal 10 uboosted1 uboosted4
private theorem uboosted6:Covers boosted 1 7 19 10:=
  checked 38 18070837505525250 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted7:Covers boosted 1 3 19 10:=
  byIndex 6 uboosted5 uboosted6
private theorem uboosted8:Covers boosted 20 3 29 6:=
  checked 31 13915600823628578 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted9:Covers boosted 30 3 38 6:=
  checked 89 5791428670559371 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted10:Covers boosted 20 3 38 6:=
  byTotal 29 uboosted8 uboosted9
private theorem uboosted11:Covers boosted 20 7 38 10:=
  checked 126 9764006233882741 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted12:Covers boosted 20 3 38 10:=
  byIndex 6 uboosted10 uboosted11
private theorem uboosted13:Covers boosted 1 3 38 10:=
  byTotal 19 uboosted7 uboosted12
private theorem uboosted14:Covers boosted 1 11 38 17:=
  checked 129 27610250858487250 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted15:Covers boosted 1 3 38 17:=
  byIndex 10 uboosted13 uboosted14
private theorem uboosted16:Covers boosted 39 3 57 10:=
  checked 123 14916250982465409 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted17:Covers boosted 58 3 75 10:=
  checked 167 14045632040141904 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted18:Covers boosted 39 3 75 10:=
  byTotal 57 uboosted16 uboosted17
private theorem uboosted19:Covers boosted 39 11 75 17:=
  checked 196 33738137691541892 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted20:Covers boosted 39 3 75 17:=
  byIndex 10 uboosted18 uboosted19
private theorem uboosted21:Covers boosted 1 3 75 17:=
  byTotal 38 uboosted15 uboosted20
private theorem uboosted22:Covers boosted 1 18 38 31:=
  checked 192 72561922752158514 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted23:Covers boosted 39 18 75 24:=
  checked 222 70759115343738578 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted24:Covers boosted 39 25 75 31:=
  checked 237 106894302192698618 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted25:Covers boosted 39 18 75 31:=
  byIndex 24 uboosted23 uboosted24
private theorem uboosted26:Covers boosted 1 18 75 31:=
  byTotal 38 uboosted22 uboosted25
private theorem uboosted27:Covers boosted 1 3 75 31:=
  byIndex 17 uboosted21 uboosted26
private theorem uboosted28:Covers boosted 76 3 94 10:=
  checked 192 15071353240721065 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted29:Covers boosted 95 3 113 10:=
  checked 210 16381244170446014 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted30:Covers boosted 76 3 113 10:=
  byTotal 94 uboosted28 uboosted29
private theorem uboosted31:Covers boosted 76 11 113 17:=
  checked 223 43632279882089497 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted32:Covers boosted 76 3 113 17:=
  byIndex 10 uboosted30 uboosted31
private theorem uboosted33:Covers boosted 114 3 132 6:=
  checked 222 7411118501006484 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted34:Covers boosted 114 7 132 10:=
  checked 232 17104186011635915 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted35:Covers boosted 114 3 132 10:=
  byIndex 6 uboosted33 uboosted34
private theorem uboosted36:Covers boosted 133 3 150 6:=
  checked 231 8052707434481993 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted37:Covers boosted 133 7 150 10:=
  checked 239 18781191355886428 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted38:Covers boosted 133 3 150 10:=
  byIndex 6 uboosted36 uboosted37
private theorem uboosted39:Covers boosted 114 3 150 10:=
  byTotal 132 uboosted35 uboosted38
private theorem uboosted40:Covers boosted 114 11 150 17:=
  checked 239 53331895824411784 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted41:Covers boosted 114 3 150 17:=
  byIndex 10 uboosted39 uboosted40
private theorem uboosted42:Covers boosted 76 3 150 17:=
  byTotal 113 uboosted32 uboosted41
private theorem uboosted43:Covers boosted 76 18 113 24:=
  checked 238 96921559874060294 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted44:Covers boosted 76 25 94 31:=
  checked 248 125603930880380325 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted45:Covers boosted 95 25 113 31:=
  checked 251 147546689548988735 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted46:Covers boosted 76 25 113 31:=
  byTotal 94 uboosted44 uboosted45
private theorem uboosted47:Covers boosted 76 18 113 31:=
  byIndex 24 uboosted43 uboosted46
private theorem uboosted48:Covers boosted 114 18 132 24:=
  checked 248 107558093687328681 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted49:Covers boosted 133 18 150 21:=
  checked 252 91182061023133080 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted50:Covers boosted 133 22 150 24:=
  checked 255 118010404552749182 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted51:Covers boosted 133 18 150 24:=
  byIndex 21 uboosted49 uboosted50
private theorem uboosted52:Covers boosted 114 18 150 24:=
  byTotal 132 uboosted48 uboosted51
private theorem uboosted53:Covers boosted 114 25 132 28:=
  checked 255 135893867119543671 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted54:Covers boosted 114 29 132 31:=
  checked 258 165967797498643482 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted55:Covers boosted 114 25 132 31:=
  byIndex 28 uboosted53 uboosted54
private theorem uboosted56:Covers boosted 133 25 141 28:=
  checked 258 142925000242633071 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted57:Covers boosted 142 25 150 26:=
  checked 259 122479370401377862 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted58:Covers boosted 142 27 150 28:=
  checked 260 150415644196975032 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted59:Covers boosted 142 25 150 28:=
  byIndex 26 uboosted57 uboosted58
private theorem uboosted60:Covers boosted 133 25 150 28:=
  byTotal 141 uboosted56 uboosted59
private theorem uboosted61:Covers boosted 133 29 137 31:=
  checked 260 170506868238340665 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted62:Covers boosted 138 29 141 30:=
  checked 261 170670143617856326 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted63:Covers boosted 138 31 141 31:=
  checked 262 173780814049210443 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted64:Covers boosted 138 29 141 31:=
  byIndex 30 uboosted62 uboosted63
private theorem uboosted65:Covers boosted 133 29 141 31:=
  byTotal 137 uboosted61 uboosted64
private theorem uboosted66:Covers boosted 142 29 144 29:=
  checked 261 147494975504256712 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted67:Covers boosted 142 30 144 30:=
  checked 262 173412218324801755 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted68:Covers boosted 142 29 144 30:=
  byIndex 29 uboosted66 uboosted67
private theorem uboosted69:Covers boosted 145 29 146 29:=
  checked 262 148830389713250612 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted70:Covers boosted 145 30 146 30:=
  checked 262 175728050398594037 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted71:Covers boosted 145 29 146 30:=
  byIndex 29 uboosted69 uboosted70
private theorem uboosted72:Covers boosted 142 29 146 30:=
  byTotal 144 uboosted68 uboosted71
private theorem uboosted73:Covers boosted 142 31 146 31:=
  checked 262 179698890248343239 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted74:Covers boosted 142 29 146 31:=
  byIndex 30 uboosted72 uboosted73
private theorem uboosted75:Covers boosted 147 29 150 29:=
  checked 262 152767132434615832 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted76:Covers boosted 147 30 148 30:=
  checked 262 178043882472386320 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted77:Covers boosted 149 30 149 30:=
  checked 262 179201798509282461 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted78:Covers boosted 150 30 150 30:=
  empty_tile (by decide)
private theorem uboosted79:Covers boosted 149 30 150 30:=
  byTotal 149 uboosted77 uboosted78
private theorem uboosted80:Covers boosted 147 30 150 30:=
  byTotal 148 uboosted76 uboosted79
private theorem uboosted81:Covers boosted 147 29 150 30:=
  byIndex 29 uboosted75 uboosted80
private theorem uboosted82:Covers boosted 147 31 150 31:=
  empty_tile (by decide)
private theorem uboosted83:Covers boosted 147 29 150 31:=
  byIndex 30 uboosted81 uboosted82
private theorem uboosted84:Covers boosted 142 29 150 31:=
  byTotal 146 uboosted74 uboosted83
private theorem uboosted85:Covers boosted 133 29 150 31:=
  byTotal 141 uboosted65 uboosted84
private theorem uboosted86:Covers boosted 133 25 150 31:=
  byIndex 28 uboosted60 uboosted85
private theorem uboosted87:Covers boosted 114 25 150 31:=
  byTotal 132 uboosted55 uboosted86
private theorem uboosted88:Covers boosted 114 18 150 31:=
  byIndex 24 uboosted52 uboosted87
private theorem uboosted89:Covers boosted 76 18 150 31:=
  byTotal 113 uboosted47 uboosted88
private theorem uboosted90:Covers boosted 76 3 150 31:=
  byIndex 17 uboosted42 uboosted89
private theorem uboosted91:Covers boosted 1 3 150 31:=
  byTotal 75 uboosted27 uboosted90
private theorem uboosted92:Covers boosted 1 32 38 38:=
  checked 236 89208174468222173 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted93:Covers boosted 1 39 38 45:=
  checked 246 150327914405127368 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted94:Covers boosted 1 32 38 45:=
  byIndex 38 uboosted92 uboosted93
private theorem uboosted95:Covers boosted 39 32 75 38:=
  checked 247 151672040015497544 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted96:Covers boosted 39 39 75 45:=
  checked 254 226505961456004441 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted97:Covers boosted 39 32 75 45:=
  byIndex 38 uboosted95 uboosted96
private theorem uboosted98:Covers boosted 1 32 75 45:=
  byTotal 38 uboosted94 uboosted97
private theorem uboosted99:Covers boosted 1 46 38 52:=
  checked 253 208934189090363794 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted100:Covers boosted 1 53 19 59:=
  checked 259 253952128875132361 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted101:Covers boosted 20 53 38 56:=
  checked 261 239934706377181399 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted102:Covers boosted 20 57 38 59:=
  empty_tile (by decide)
private theorem uboosted103:Covers boosted 20 53 38 59:=
  byIndex 56 uboosted101 uboosted102
private theorem uboosted104:Covers boosted 1 53 38 59:=
  byTotal 19 uboosted100 uboosted103
private theorem uboosted105:Covers boosted 1 46 38 59:=
  byIndex 52 uboosted99 uboosted104
private theorem uboosted106:Covers boosted 39 46 57 52:=
  checked 259 231362271873349336 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted107:Covers boosted 58 46 75 49:=
  checked 261 255763562639271093 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted108:Covers boosted 58 50 75 52:=
  empty_tile (by decide)
private theorem uboosted109:Covers boosted 58 46 75 52:=
  byIndex 49 uboosted107 uboosted108
private theorem uboosted110:Covers boosted 39 46 75 52:=
  byTotal 57 uboosted106 uboosted109
private theorem uboosted111:Covers boosted 39 53 75 59:=
  empty_tile (by decide)
private theorem uboosted112:Covers boosted 39 46 75 59:=
  byIndex 52 uboosted110 uboosted111
private theorem uboosted113:Covers boosted 1 46 75 59:=
  byTotal 38 uboosted105 uboosted112
private theorem uboosted114:Covers boosted 1 32 75 59:=
  byIndex 45 uboosted98 uboosted113
private theorem uboosted115:Covers boosted 76 32 94 38:=
  checked 254 181098562374703762 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted116:Covers boosted 95 32 113 35:=
  checked 257 178026756943280832 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted117:Covers boosted 95 36 113 38:=
  checked 260 209601844624778544 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted118:Covers boosted 95 32 113 38:=
  byIndex 35 uboosted116 uboosted117
private theorem uboosted119:Covers boosted 76 32 113 38:=
  byTotal 94 uboosted115 uboosted118
private theorem uboosted120:Covers boosted 76 39 85 42:=
  checked 259 214627029356464879 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted121:Covers boosted 86 39 94 40:=
  checked 261 203439739253246840 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted122:Covers boosted 86 41 94 42:=
  checked 262 232335041560068692 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted123:Covers boosted 86 39 94 42:=
  byIndex 40 uboosted121 uboosted122
private theorem uboosted124:Covers boosted 76 39 94 42:=
  byTotal 85 uboosted120 uboosted123
private theorem uboosted125:Covers boosted 76 43 85 45:=
  checked 262 244965893585622172 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted126:Covers boosted 86 43 94 45:=
  empty_tile (by decide)
private theorem uboosted127:Covers boosted 76 43 94 45:=
  byTotal 85 uboosted125 uboosted126
private theorem uboosted128:Covers boosted 76 39 94 45:=
  byIndex 42 uboosted124 uboosted127
private theorem uboosted129:Covers boosted 95 39 104 40:=
  checked 262 222479575767004558 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted130:Covers boosted 95 41 104 42:=
  empty_tile (by decide)
private theorem uboosted131:Covers boosted 95 39 104 42:=
  byIndex 40 uboosted129 uboosted130
private theorem uboosted132:Covers boosted 105 39 113 42:=
  empty_tile (by decide)
private theorem uboosted133:Covers boosted 95 39 113 42:=
  byTotal 104 uboosted131 uboosted132
private theorem uboosted134:Covers boosted 95 43 113 45:=
  empty_tile (by decide)
private theorem uboosted135:Covers boosted 95 39 113 45:=
  byIndex 42 uboosted133 uboosted134
private theorem uboosted136:Covers boosted 76 39 113 45:=
  byTotal 94 uboosted128 uboosted135
private theorem uboosted137:Covers boosted 76 32 113 45:=
  byIndex 38 uboosted119 uboosted136
private theorem uboosted138:Covers boosted 114 32 123 35:=
  checked 260 190437787217010057 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted139:Covers boosted 124 32 128 33:=
  checked 261 189132913011634812 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted140:Covers boosted 129 32 132 32:=
  checked 261 167456343520797670 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted141:Covers boosted 129 33 132 33:=
  checked 262 193928354891242928 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted142:Covers boosted 129 32 132 33:=
  byIndex 32 uboosted140 uboosted141
private theorem uboosted143:Covers boosted 124 32 132 33:=
  byTotal 128 uboosted139 uboosted142
private theorem uboosted144:Covers boosted 124 34 132 35:=
  checked 262 201929734223876057 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted145:Covers boosted 124 32 132 35:=
  byIndex 33 uboosted143 uboosted144
private theorem uboosted146:Covers boosted 114 32 132 35:=
  byTotal 123 uboosted138 uboosted145
private theorem uboosted147:Covers boosted 114 36 118 37:=
  checked 262 212498319012051332 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted148:Covers boosted 114 38 118 38:=
  empty_tile (by decide)
private theorem uboosted149:Covers boosted 114 36 118 38:=
  byIndex 37 uboosted147 uboosted148
private theorem uboosted150:Covers boosted 119 36 121 36:=
  checked 262 213536824997914648 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted151:Covers boosted 119 37 121 37:=
  empty_tile (by decide)
private theorem uboosted152:Covers boosted 119 36 121 37:=
  byIndex 36 uboosted150 uboosted151
private theorem uboosted153:Covers boosted 122 36 123 37:=
  empty_tile (by decide)
private theorem uboosted154:Covers boosted 119 36 123 37:=
  byTotal 121 uboosted152 uboosted153
private theorem uboosted155:Covers boosted 119 38 123 38:=
  empty_tile (by decide)
private theorem uboosted156:Covers boosted 119 36 123 38:=
  byIndex 37 uboosted154 uboosted155
private theorem uboosted157:Covers boosted 114 36 123 38:=
  byTotal 118 uboosted149 uboosted156
private theorem uboosted158:Covers boosted 124 36 132 38:=
  empty_tile (by decide)
private theorem uboosted159:Covers boosted 114 36 132 38:=
  byTotal 123 uboosted157 uboosted158
private theorem uboosted160:Covers boosted 114 32 132 38:=
  byIndex 35 uboosted146 uboosted159
private theorem uboosted161:Covers boosted 133 32 135 32:=
  checked 262 170367271227765694 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted162:Covers boosted 133 33 134 33:=
  checked 262 196730465081587291 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted163:Covers boosted 135 33 135 33:=
  empty_tile (by decide)
private theorem uboosted164:Covers boosted 133 33 135 33:=
  byTotal 134 uboosted162 uboosted163
private theorem uboosted165:Covers boosted 133 32 135 33:=
  byIndex 32 uboosted161 uboosted164
private theorem uboosted166:Covers boosted 136 32 137 32:=
  checked 262 172785900113279648 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted167:Covers boosted 136 33 137 33:=
  empty_tile (by decide)
private theorem uboosted168:Covers boosted 136 32 137 33:=
  byIndex 32 uboosted166 uboosted167
private theorem uboosted169:Covers boosted 133 32 137 33:=
  byTotal 135 uboosted165 uboosted168
private theorem uboosted170:Covers boosted 138 32 141 32:=
  checked 262 177623157884307556 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted171:Covers boosted 138 33 141 33:=
  empty_tile (by decide)
private theorem uboosted172:Covers boosted 138 32 141 33:=
  byIndex 32 uboosted170 uboosted171
private theorem uboosted173:Covers boosted 133 32 141 33:=
  byTotal 137 uboosted169 uboosted172
private theorem uboosted174:Covers boosted 133 34 141 35:=
  empty_tile (by decide)
private theorem uboosted175:Covers boosted 133 32 141 35:=
  byIndex 33 uboosted173 uboosted174
private theorem uboosted176:Covers boosted 142 32 150 35:=
  empty_tile (by decide)
private theorem uboosted177:Covers boosted 133 32 150 35:=
  byTotal 141 uboosted175 uboosted176
private theorem uboosted178:Covers boosted 133 36 150 38:=
  empty_tile (by decide)
private theorem uboosted179:Covers boosted 133 32 150 38:=
  byIndex 35 uboosted177 uboosted178
private theorem uboosted180:Covers boosted 114 32 150 38:=
  byTotal 132 uboosted160 uboosted179
private theorem uboosted181:Covers boosted 114 39 150 45:=
  empty_tile (by decide)
private theorem uboosted182:Covers boosted 114 32 150 45:=
  byIndex 38 uboosted180 uboosted181
private theorem uboosted183:Covers boosted 76 32 150 45:=
  byTotal 113 uboosted137 uboosted182
private theorem uboosted184:Covers boosted 76 46 150 59:=
  empty_tile (by decide)
private theorem uboosted185:Covers boosted 76 32 150 59:=
  byIndex 45 uboosted183 uboosted184
private theorem uboosted186:Covers boosted 1 32 150 59:=
  byTotal 75 uboosted114 uboosted185
private theorem uboosted187:Covers boosted 1 3 150 59:=
  byIndex 31 uboosted91 uboosted186
private theorem uboosted188:Covers boosted 151 3 169 6:=
  checked 238 8771047432056309 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted189:Covers boosted 151 7 169 10:=
  checked 244 20656307751738076 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted190:Covers boosted 151 3 169 10:=
  byIndex 6 uboosted188 uboosted189
private theorem uboosted191:Covers boosted 170 3 188 6:=
  checked 244 9485125154746371 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted192:Covers boosted 170 7 188 10:=
  checked 248 22546520517668041 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted193:Covers boosted 170 3 188 10:=
  byIndex 6 uboosted191 uboosted192
private theorem uboosted194:Covers boosted 151 3 188 10:=
  byTotal 169 uboosted190 uboosted193
private theorem uboosted195:Covers boosted 151 11 188 17:=
  checked 249 63625491350403607 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted196:Covers boosted 151 3 188 17:=
  byIndex 10 uboosted194 uboosted195
private theorem uboosted197:Covers boosted 189 3 207 6:=
  checked 248 10251676531440567 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted198:Covers boosted 189 7 207 10:=
  checked 252 24367588803813505 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted199:Covers boosted 189 3 207 10:=
  byIndex 6 uboosted197 uboosted198
private theorem uboosted200:Covers boosted 208 3 225 6:=
  checked 252 10941609966589989 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted201:Covers boosted 208 7 225 10:=
  checked 255 26123105656087431 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted202:Covers boosted 208 3 225 10:=
  byIndex 6 uboosted200 uboosted201
private theorem uboosted203:Covers boosted 189 3 225 10:=
  byTotal 207 uboosted199 uboosted202
private theorem uboosted204:Covers boosted 189 11 207 14:=
  checked 256 44150453481058245 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted205:Covers boosted 189 15 207 17:=
  checked 258 67223853287873845 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted206:Covers boosted 189 11 207 17:=
  byIndex 14 uboosted204 uboosted205
private theorem uboosted207:Covers boosted 208 11 225 14:=
  checked 258 47535120870158330 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted208:Covers boosted 208 15 225 17:=
  checked 261 72049729131318548 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted209:Covers boosted 208 11 225 17:=
  byIndex 14 uboosted207 uboosted208
private theorem uboosted210:Covers boosted 189 11 225 17:=
  byTotal 207 uboosted206 uboosted209
private theorem uboosted211:Covers boosted 189 3 225 17:=
  byIndex 10 uboosted203 uboosted210
private theorem uboosted212:Covers boosted 151 3 225 17:=
  byTotal 188 uboosted196 uboosted211
private theorem uboosted213:Covers boosted 151 18 169 21:=
  checked 255 101094790626543619 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted214:Covers boosted 151 22 169 24:=
  checked 258 130797797645691049 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted215:Covers boosted 151 18 169 24:=
  byIndex 21 uboosted213 uboosted214
private theorem uboosted216:Covers boosted 170 18 179 21:=
  checked 258 105545594879678971 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted217:Covers boosted 180 18 188 19:=
  checked 259 83742530969393615 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted218:Covers boosted 180 20 188 21:=
  checked 260 109781490454628455 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted219:Covers boosted 180 18 188 21:=
  byIndex 19 uboosted217 uboosted218
private theorem uboosted220:Covers boosted 170 18 188 21:=
  byTotal 179 uboosted216 uboosted219
private theorem uboosted221:Covers boosted 170 22 174 23:=
  checked 260 108278692838888390 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted222:Covers boosted 170 24 174 24:=
  checked 262 132254337401489010 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted223:Covers boosted 170 22 174 24:=
  byIndex 23 uboosted221 uboosted222
private theorem uboosted224:Covers boosted 175 22 179 23:=
  checked 261 110840820184139426 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted225:Covers boosted 175 24 179 24:=
  checked 262 135959868423373556 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted226:Covers boosted 175 22 179 24:=
  byIndex 23 uboosted224 uboosted225
private theorem uboosted227:Covers boosted 170 22 179 24:=
  byTotal 174 uboosted223 uboosted226
private theorem uboosted228:Covers boosted 180 22 184 23:=
  checked 262 113380262936147500 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted229:Covers boosted 180 24 184 24:=
  empty_tile (by decide)
private theorem uboosted230:Covers boosted 180 22 184 24:=
  byIndex 23 uboosted228 uboosted229
private theorem uboosted231:Covers boosted 185 22 188 23:=
  checked 262 115793848694318736 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted232:Covers boosted 185 24 188 24:=
  empty_tile (by decide)
private theorem uboosted233:Covers boosted 185 22 188 24:=
  byIndex 23 uboosted231 uboosted232
private theorem uboosted234:Covers boosted 180 22 188 24:=
  byTotal 184 uboosted230 uboosted233
private theorem uboosted235:Covers boosted 170 22 188 24:=
  byTotal 179 uboosted227 uboosted234
private theorem uboosted236:Covers boosted 170 18 188 24:=
  byIndex 21 uboosted220 uboosted235
private theorem uboosted237:Covers boosted 151 18 188 24:=
  byTotal 169 uboosted215 uboosted236
private theorem uboosted238:Covers boosted 151 25 160 26:=
  checked 260 129839920024211168 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted239:Covers boosted 151 27 160 28:=
  checked 261 159420011839316229 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted240:Covers boosted 151 25 160 28:=
  byIndex 26 uboosted238 uboosted239
private theorem uboosted241:Covers boosted 161 25 169 26:=
  checked 261 136350233684141432 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted242:Covers boosted 161 27 163 27:=
  checked 262 157674797840297816 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted243:Covers boosted 161 28 163 28:=
  empty_tile (by decide)
private theorem uboosted244:Covers boosted 161 27 163 28:=
  byIndex 27 uboosted242 uboosted243
private theorem uboosted245:Covers boosted 164 27 165 27:=
  checked 262 159550663986893251 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted246:Covers boosted 164 28 165 28:=
  empty_tile (by decide)
private theorem uboosted247:Covers boosted 164 27 165 28:=
  byIndex 27 uboosted245 uboosted246
private theorem uboosted248:Covers boosted 161 27 165 28:=
  byTotal 163 uboosted244 uboosted247
private theorem uboosted249:Covers boosted 166 27 169 28:=
  empty_tile (by decide)
private theorem uboosted250:Covers boosted 161 27 169 28:=
  byTotal 165 uboosted248 uboosted249
private theorem uboosted251:Covers boosted 161 25 169 28:=
  byIndex 26 uboosted241 uboosted250
private theorem uboosted252:Covers boosted 151 25 169 28:=
  byTotal 160 uboosted240 uboosted251
private theorem uboosted253:Covers boosted 151 29 153 29:=
  checked 262 155719689475639747 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted254:Covers boosted 151 30 153 30:=
  empty_tile (by decide)
private theorem uboosted255:Covers boosted 151 29 153 30:=
  byIndex 29 uboosted253 uboosted254
private theorem uboosted256:Covers boosted 154 29 155 29:=
  checked 262 157688060836322357 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted257:Covers boosted 154 30 155 30:=
  empty_tile (by decide)
private theorem uboosted258:Covers boosted 154 29 155 30:=
  byIndex 29 uboosted256 uboosted257
private theorem uboosted259:Covers boosted 151 29 155 30:=
  byTotal 153 uboosted255 uboosted258
private theorem uboosted260:Covers boosted 151 31 155 31:=
  empty_tile (by decide)
private theorem uboosted261:Covers boosted 151 29 155 31:=
  byIndex 30 uboosted259 uboosted260
private theorem uboosted262:Covers boosted 156 29 160 31:=
  empty_tile (by decide)
private theorem uboosted263:Covers boosted 151 29 160 31:=
  byTotal 155 uboosted261 uboosted262
private theorem uboosted264:Covers boosted 161 29 169 31:=
  empty_tile (by decide)
private theorem uboosted265:Covers boosted 151 29 169 31:=
  byTotal 160 uboosted263 uboosted264
private theorem uboosted266:Covers boosted 151 25 169 31:=
  byIndex 28 uboosted252 uboosted265
private theorem uboosted267:Covers boosted 170 25 179 26:=
  checked 262 143585714551515826 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted268:Covers boosted 170 27 179 28:=
  empty_tile (by decide)
private theorem uboosted269:Covers boosted 170 25 179 28:=
  byIndex 26 uboosted267 uboosted268
private theorem uboosted270:Covers boosted 180 25 188 28:=
  empty_tile (by decide)
private theorem uboosted271:Covers boosted 170 25 188 28:=
  byTotal 179 uboosted269 uboosted270
private theorem uboosted272:Covers boosted 170 29 188 31:=
  empty_tile (by decide)
private theorem uboosted273:Covers boosted 170 25 188 31:=
  byIndex 28 uboosted271 uboosted272
private theorem uboosted274:Covers boosted 151 25 188 31:=
  byTotal 169 uboosted266 uboosted273
private theorem uboosted275:Covers boosted 151 18 188 31:=
  byIndex 24 uboosted237 uboosted274
private theorem uboosted276:Covers boosted 189 18 198 19:=
  checked 260 87739872909535628 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted277:Covers boosted 189 20 198 21:=
  checked 261 115005606413601758 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted278:Covers boosted 189 18 198 21:=
  byIndex 19 uboosted276 uboosted277
private theorem uboosted279:Covers boosted 199 18 207 19:=
  checked 261 91267842513260097 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted280:Covers boosted 199 20 207 21:=
  checked 262 119616477759201903 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted281:Covers boosted 199 18 207 21:=
  byIndex 19 uboosted279 uboosted280
private theorem uboosted282:Covers boosted 189 18 207 21:=
  byTotal 198 uboosted278 uboosted281
private theorem uboosted283:Covers boosted 189 22 193 23:=
  checked 262 118810830892032781 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted284:Covers boosted 189 24 193 24:=
  empty_tile (by decide)
private theorem uboosted285:Covers boosted 189 22 193 24:=
  byIndex 23 uboosted283 uboosted284
private theorem uboosted286:Covers boosted 194 22 198 24:=
  empty_tile (by decide)
private theorem uboosted287:Covers boosted 189 22 198 24:=
  byTotal 193 uboosted285 uboosted286
private theorem uboosted288:Covers boosted 199 22 207 24:=
  empty_tile (by decide)
private theorem uboosted289:Covers boosted 189 22 207 24:=
  byTotal 198 uboosted287 uboosted288
private theorem uboosted290:Covers boosted 189 18 207 24:=
  byIndex 21 uboosted282 uboosted289
private theorem uboosted291:Covers boosted 208 18 216 19:=
  checked 262 94764828342614988 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted292:Covers boosted 208 20 216 21:=
  empty_tile (by decide)
private theorem uboosted293:Covers boosted 208 18 216 21:=
  byIndex 19 uboosted291 uboosted292
private theorem uboosted294:Covers boosted 217 18 225 21:=
  empty_tile (by decide)
private theorem uboosted295:Covers boosted 208 18 225 21:=
  byTotal 216 uboosted293 uboosted294
private theorem uboosted296:Covers boosted 208 22 225 24:=
  empty_tile (by decide)
private theorem uboosted297:Covers boosted 208 18 225 24:=
  byIndex 21 uboosted295 uboosted296
private theorem uboosted298:Covers boosted 189 18 225 24:=
  byTotal 207 uboosted290 uboosted297
private theorem uboosted299:Covers boosted 189 25 225 31:=
  empty_tile (by decide)
private theorem uboosted300:Covers boosted 189 18 225 31:=
  byIndex 24 uboosted298 uboosted299
private theorem uboosted301:Covers boosted 151 18 225 31:=
  byTotal 188 uboosted275 uboosted300
private theorem uboosted302:Covers boosted 151 3 225 31:=
  byIndex 17 uboosted212 uboosted301
private theorem uboosted303:Covers boosted 226 3 244 6:=
  checked 255 11705840598547852 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted304:Covers boosted 226 7 244 10:=
  checked 258 27945453321095576 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted305:Covers boosted 226 3 244 10:=
  byIndex 6 uboosted303 uboosted304
private theorem uboosted306:Covers boosted 245 3 262 6:=
  checked 258 12402304774375221 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted307:Covers boosted 245 7 262 10:=
  checked 260 29735884325796947 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted308:Covers boosted 245 3 262 10:=
  byIndex 6 uboosted306 uboosted307
private theorem uboosted309:Covers boosted 226 3 262 10:=
  byTotal 244 uboosted305 uboosted308
private theorem uboosted310:Covers boosted 226 11 244 14:=
  checked 261 50846192816665174 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted311:Covers boosted 226 15 244 17:=
  empty_tile (by decide)
private theorem uboosted312:Covers boosted 226 11 244 17:=
  byIndex 14 uboosted310 uboosted311
private theorem uboosted313:Covers boosted 245 11 262 17:=
  empty_tile (by decide)
private theorem uboosted314:Covers boosted 226 11 262 17:=
  byTotal 244 uboosted312 uboosted313
private theorem uboosted315:Covers boosted 226 3 262 17:=
  byIndex 10 uboosted309 uboosted314
private theorem uboosted316:Covers boosted 263 3 281 6:=
  checked 260 13184052117424827 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted317:Covers boosted 263 7 281 10:=
  checked 262 31606834035203625 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted318:Covers boosted 263 3 281 10:=
  byIndex 6 uboosted316 uboosted317
private theorem uboosted319:Covers boosted 282 3 299 6:=
  checked 262 13905633284700284 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted320:Covers boosted 282 7 299 10:=
  empty_tile (by decide)
private theorem uboosted321:Covers boosted 282 3 299 10:=
  byIndex 6 uboosted319 uboosted320
private theorem uboosted322:Covers boosted 263 3 299 10:=
  byTotal 281 uboosted318 uboosted321
private theorem uboosted323:Covers boosted 263 11 299 17:=
  empty_tile (by decide)
private theorem uboosted324:Covers boosted 263 3 299 17:=
  byIndex 10 uboosted322 uboosted323
private theorem uboosted325:Covers boosted 226 3 299 17:=
  byTotal 262 uboosted315 uboosted324
private theorem uboosted326:Covers boosted 226 18 299 31:=
  empty_tile (by decide)
private theorem uboosted327:Covers boosted 226 3 299 31:=
  byIndex 17 uboosted325 uboosted326
private theorem uboosted328:Covers boosted 151 3 299 31:=
  byTotal 225 uboosted302 uboosted327
private theorem uboosted329:Covers boosted 151 32 299 59:=
  empty_tile (by decide)
private theorem uboosted330:Covers boosted 151 3 299 59:=
  byIndex 31 uboosted328 uboosted329
private theorem uboosted331:Covers boosted 1 3 299 59:=
  byTotal 150 uboosted187 uboosted330
private theorem lboosted1:LowCovers boosted 1 2 75 30:=
  checkedLow 6029476037126430 rfl (by unfold Allows; decide)
private theorem lboosted2:LowCovers boosted 76 2 150 16:=
  checkedLow 3730216444080622 rfl (by unfold Allows; decide)
private theorem lboosted3:LowCovers boosted 76 17 150 30:=
  checkedLow 13498313082081855 rfl (by unfold Allows; decide)
private theorem lboosted4:LowCovers boosted 76 2 150 30:=
  lowIndex 16 lboosted2 lboosted3
private theorem lboosted5:LowCovers boosted 1 2 150 30:=
  lowTotal 75 lboosted1 lboosted4
private theorem lboosted6:LowCovers boosted 1 31 150 59:=
  checkedLow 48665906609567598 rfl (by unfold Allows; decide)
private theorem lboosted7:LowCovers boosted 1 2 150 59:=
  lowIndex 30 lboosted5 lboosted6
private theorem lboosted8:LowCovers boosted 151 2 225 16:=
  checkedLow 5692738310998597 rfl (by unfold Allows; decide)
private theorem lboosted9:LowCovers boosted 151 17 225 30:=
  checkedLow 20967150127037280 rfl (by unfold Allows; decide)
private theorem lboosted10:LowCovers boosted 151 2 225 30:=
  lowIndex 16 lboosted8 lboosted9
private theorem lboosted11:LowCovers boosted 226 2 299 16:=
  checkedLow 7629093219690999 rfl (by unfold Allows; decide)
private theorem lboosted12:LowCovers boosted 226 17 299 30:=
  lowEmpty (by decide)
private theorem lboosted13:LowCovers boosted 226 2 299 30:=
  lowIndex 16 lboosted11 lboosted12
private theorem lboosted14:LowCovers boosted 151 2 299 30:=
  lowTotal 225 lboosted10 lboosted13
private theorem lboosted15:LowCovers boosted 151 31 299 59:=
  lowEmpty (by decide)
private theorem lboosted16:LowCovers boosted 151 2 299 59:=
  lowIndex 30 lboosted14 lboosted15
private theorem lboosted17:LowCovers boosted 1 2 299 59:=
  lowTotal 150 lboosted7 lboosted16
theorem boosted_cert:Certified boosted ∧ LowCertified boosted:=
  ⟨uboosted331,lboosted17⟩


end
end Koala6979.Proof08
