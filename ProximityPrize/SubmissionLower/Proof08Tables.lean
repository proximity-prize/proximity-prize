import ProximityPrize.SubmissionLower.Proof07Prefix
import ProximityPrize.SubmissionLower.Proof08Boost87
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
    (h:0 < a ∧ p.v ≤ 72 ∧ 10 < e ∧ (e ≤ floor85 i ∨ e ≤ corner a i ∨
      allowance < (a+5*i)*(Part28.mass-(e-1)*Part28.supportSize) +
        p.v*(Part28.mass-14*Part28.supportSize)))
    (hf:Allows p a i n):Covers p a i b j:=
  tile e h (by rw [eq]; exact hf)

private theorem extraCheck {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:fee p (cap p b j) 281 = n)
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
  checked 14 72691187365062916 rfl (by decide) (by unfold Allows; decide)
private theorem ufull22:Covers full 22 9 24 10:=
  byIndex 9 ufull20 ufull21
private theorem ufull23:Covers full 25 9 25 9:=
  checked 14 70509676784582923 rfl (by decide) (by unfold Allows; decide)
private theorem ufull24:Covers full 26 9 26 9:=
  checked 14 73257226780661694 rfl (by decide) (by unfold Allows; decide)
private theorem ufull25:Covers full 25 9 26 9:=
  byTotal 25 ufull23 ufull24
private theorem ufull26:Covers full 27 9 27 9:=
  checked 15 69671045378678760 rfl (by decide) (by unfold Allows; decide)
private theorem ufull27:Covers full 25 9 27 9:=
  byTotal 26 ufull25 ufull26
private theorem ufull28:Covers full 25 10 27 10:=
  checked 25 40767480542111596 rfl (by decide) (by unfold Allows; decide)
private theorem ufull29:Covers full 25 9 27 10:=
  byIndex 9 ufull27 ufull28
private theorem ufull30:Covers full 22 9 27 10:=
  byTotal 24 ufull22 ufull29
private theorem ufull31:Covers full 22 7 27 10:=
  byIndex 8 ufull19 ufull30
private theorem ufull32:Covers full 28 7 32 8:=
  checked 14 47705596894809730 rfl (by decide) (by unfold Allows; decide)
private theorem ufull33:Covers full 28 9 30 10:=
  checked 17 71011863059801297 rfl (by decide) (by unfold Allows; decide)
private theorem ufull34:Covers full 31 9 32 10:=
  checked 28 42360816937775740 rfl (by decide) (by unfold Allows; decide)
private theorem ufull35:Covers full 28 9 32 10:=
  byTotal 30 ufull33 ufull34
private theorem ufull36:Covers full 28 7 32 10:=
  byIndex 8 ufull32 ufull35
private theorem ufull37:Covers full 22 7 32 10:=
  byTotal 27 ufull31 ufull36
private theorem ufull38:Covers full 33 7 42 8:=
  checked 14 62569980299650167 rfl (by decide) (by unfold Allows; decide)
private theorem ufull39:Covers full 33 9 42 10:=
  checked 35 43227878952508447 rfl (by decide) (by unfold Allows; decide)
private theorem ufull40:Covers full 33 7 42 10:=
  byIndex 8 ufull38 ufull39
private theorem ufull41:Covers full 22 7 42 10:=
  byTotal 32 ufull37 ufull40
private theorem ufull42:Covers full 22 3 42 10:=
  byIndex 6 ufull18 ufull41
private theorem ufull43:Covers full 1 3 42 10:=
  byTotal 21 ufull11 ufull42
private theorem ufull44:Covers full 1 11 3 12:=
  empty_tile (by decide)
private theorem ufull45:Covers full 4 11 6 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem ufull46:Covers full 4 12 6 12:=
  checked 15 68684380300274720 rfl (by decide) (by unfold Allows; decide)
private theorem ufull47:Covers full 4 11 6 12:=
  byIndex 11 ufull45 ufull46
private theorem ufull48:Covers full 1 11 6 12:=
  byTotal 3 ufull44 ufull47
private theorem ufull49:Covers full 1 13 3 14:=
  empty_tile (by decide)
private theorem ufull50:Covers full 4 13 4 13:=
  empty_tile (by decide)
private theorem ufull51:Covers full 5 13 5 13:=
  checked 15 74291703014217500 rfl (by decide) (by unfold Allows; decide)
private theorem ufull52:Covers full 4 13 5 13:=
  byTotal 4 ufull50 ufull51
private theorem ufull53:Covers full 6 13 6 13:=
  checked 15 74291703014217500 rfl (by decide) (by unfold Allows; decide)
private theorem ufull54:Covers full 4 13 6 13:=
  byTotal 5 ufull52 ufull53
private theorem ufull55:Covers full 4 14 6 14:=
  checked 21 53266017152106853 rfl (by decide) (by unfold Allows; decide)
private theorem ufull56:Covers full 4 13 6 14:=
  byIndex 13 ufull54 ufull55
private theorem ufull57:Covers full 1 13 6 14:=
  byTotal 3 ufull49 ufull56
private theorem ufull58:Covers full 1 11 6 14:=
  byIndex 12 ufull48 ufull57
private theorem ufull59:Covers full 7 11 9 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem ufull60:Covers full 7 12 9 12:=
  checked 15 68684380300274720 rfl (by decide) (by unfold Allows; decide)
private theorem ufull61:Covers full 7 11 9 12:=
  byIndex 11 ufull59 ufull60
private theorem ufull62:Covers full 10 11 11 11:=
  checked 14 39585707339870421 rfl (by decide) (by unfold Allows; decide)
private theorem ufull63:Covers full 10 12 11 12:=
  checked 15 68684380300274720 rfl (by decide) (by unfold Allows; decide)
private theorem ufull64:Covers full 10 11 11 12:=
  byIndex 11 ufull62 ufull63
private theorem ufull65:Covers full 7 11 11 12:=
  byTotal 9 ufull61 ufull64
private theorem ufull66:Covers full 7 13 9 13:=
  checked 15 74291703014217500 rfl (by decide) (by unfold Allows; decide)
private theorem ufull67:Covers full 7 14 9 14:=
  checked 32 33061665818549081 rfl (by decide) (by unfold Allows; decide)
private theorem ufull68:Covers full 7 13 9 14:=
  byIndex 13 ufull66 ufull67
private theorem ufull69:Covers full 10 13 11 14:=
  checked 25 43581286760814698 rfl (by decide) (by unfold Allows; decide)
private theorem ufull70:Covers full 7 13 11 14:=
  byTotal 9 ufull68 ufull69
private theorem ufull71:Covers full 7 11 11 14:=
  byIndex 12 ufull65 ufull70
private theorem ufull72:Covers full 1 11 11 14:=
  byTotal 6 ufull58 ufull71
private theorem ufull73:Covers full 12 11 14 11:=
  checked 14 46137256441340880 rfl (by decide) (by unfold Allows; decide)
private theorem ufull74:Covers full 12 12 14 12:=
  checked 15 71669664913589680 rfl (by decide) (by unfold Allows; decide)
private theorem ufull75:Covers full 12 11 14 12:=
  byIndex 11 ufull73 ufull74
private theorem ufull76:Covers full 15 11 16 11:=
  checked 14 52433854741397040 rfl (by decide) (by unfold Allows; decide)
private theorem ufull77:Covers full 15 12 16 12:=
  checked 25 41851397741414225 rfl (by decide) (by unfold Allows; decide)
private theorem ufull78:Covers full 15 11 16 12:=
  byIndex 11 ufull76 ufull77
private theorem ufull79:Covers full 12 11 16 12:=
  byTotal 14 ufull75 ufull78
private theorem ufull80:Covers full 17 11 19 11:=
  checked 14 61878752191481280 rfl (by decide) (by unfold Allows; decide)
private theorem ufull81:Covers full 17 12 19 12:=
  checked 32 37307250492937440 rfl (by decide) (by unfold Allows; decide)
private theorem ufull82:Covers full 17 11 19 12:=
  byIndex 11 ufull80 ufull81
private theorem ufull83:Covers full 20 11 21 12:=
  checked 25 54061966982631861 rfl (by decide) (by unfold Allows; decide)
private theorem ufull84:Covers full 17 11 21 12:=
  byTotal 19 ufull82 ufull83
private theorem ufull85:Covers full 12 11 21 12:=
  byTotal 16 ufull79 ufull84
private theorem ufull86:Covers full 12 13 21 14:=
  checked 32 45576472443160733 rfl (by decide) (by unfold Allows; decide)
private theorem ufull87:Covers full 12 11 21 14:=
  byIndex 12 ufull85 ufull86
private theorem ufull88:Covers full 1 11 21 14:=
  byTotal 11 ufull72 ufull87
private theorem ufull89:Covers full 1 15 6 16:=
  checked 28 67349163660325065 rfl (by decide) (by unfold Allows; decide)
private theorem ufull90:Covers full 1 17 6 18:=
  checked 60 47288815776607553 rfl (by decide) (by unfold Allows; decide)
private theorem ufull91:Covers full 1 15 6 18:=
  byIndex 16 ufull89 ufull90
private theorem ufull92:Covers full 7 15 11 18:=
  checked 48 59899166650369568 rfl (by decide) (by unfold Allows; decide)
private theorem ufull93:Covers full 1 15 11 18:=
  byTotal 6 ufull91 ufull92
private theorem ufull94:Covers full 12 15 21 18:=
  checked 63 46939172544858648 rfl (by decide) (by unfold Allows; decide)
private theorem ufull95:Covers full 1 15 21 18:=
  byTotal 11 ufull93 ufull94
private theorem ufull96:Covers full 1 11 21 18:=
  byIndex 14 ufull88 ufull95
private theorem ufull97:Covers full 22 11 32 14:=
  checked 32 68193620620051117 rfl (by decide) (by unfold Allows; decide)
private theorem ufull98:Covers full 33 11 42 14:=
  checked 65 41514278517733896 rfl (by decide) (by unfold Allows; decide)
private theorem ufull99:Covers full 22 11 42 14:=
  byTotal 32 ufull97 ufull98
private theorem ufull100:Covers full 22 15 42 18:=
  checked 87 63445774097248645 rfl (by decide) (by unfold Allows; decide)
private theorem ufull101:Covers full 22 11 42 18:=
  byIndex 14 ufull99 ufull100
private theorem ufull102:Covers full 1 11 42 18:=
  byTotal 21 ufull96 ufull101
private theorem ufull103:Covers full 1 3 42 18:=
  byIndex 10 ufull43 ufull102
private theorem ufull104:Covers full 43 3 48 4:=
  checked 14 14424716666036181 rfl (by decide) (by unfold Allows; decide)
private theorem ufull105:Covers full 43 5 48 6:=
  checked 14 58857592663716087 rfl (by decide) (by unfold Allows; decide)
private theorem ufull106:Covers full 43 3 48 6:=
  byIndex 4 ufull104 ufull105
private theorem ufull107:Covers full 49 3 53 4:=
  checked 14 15935331412339090 rfl (by decide) (by unfold Allows; decide)
private theorem ufull108:Covers full 49 5 53 6:=
  checked 21 39700435158072053 rfl (by decide) (by unfold Allows; decide)
private theorem ufull109:Covers full 49 3 53 6:=
  byIndex 4 ufull107 ufull108
private theorem ufull110:Covers full 43 3 53 6:=
  byTotal 48 ufull106 ufull109
private theorem ufull111:Covers full 54 3 63 4:=
  checked 14 18956560904944909 rfl (by decide) (by unfold Allows; decide)
private theorem ufull112:Covers full 54 5 63 6:=
  checked 39 23582123887059360 rfl (by decide) (by unfold Allows; decide)
private theorem ufull113:Covers full 54 3 63 6:=
  byIndex 4 ufull111 ufull112
private theorem ufull114:Covers full 43 3 63 6:=
  byTotal 53 ufull110 ufull113
private theorem ufull115:Covers full 43 7 63 10:=
  checked 35 64508209464237862 rfl (by decide) (by unfold Allows; decide)
private theorem ufull116:Covers full 43 3 63 10:=
  byIndex 6 ufull114 ufull115
private theorem ufull117:Covers full 64 3 84 10:=
  checked 39 76256479978637580 rfl (by decide) (by unfold Allows; decide)
private theorem ufull118:Covers full 43 3 84 10:=
  byTotal 63 ufull116 ufull117
private theorem ufull119:Covers full 43 11 63 18:=
  checked 89 91487308946582176 rfl (by decide) (by unfold Allows; decide)
private theorem ufull120:Covers full 64 11 84 18:=
  checked 126 84604651338562993 rfl (by decide) (by unfold Allows; decide)
private theorem ufull121:Covers full 43 11 84 18:=
  byTotal 63 ufull119 ufull120
private theorem ufull122:Covers full 43 3 84 18:=
  byIndex 10 ufull118 ufull121
private theorem ufull123:Covers full 1 3 84 18:=
  byTotal 42 ufull103 ufull122
private theorem ufull124:Covers full 1 19 21 26:=
  checked 85 83014512577923002 rfl (by decide) (by unfold Allows; decide)
private theorem ufull125:Covers full 22 19 42 26:=
  checked 123 85255911856305796 rfl (by decide) (by unfold Allows; decide)
private theorem ufull126:Covers full 1 19 42 26:=
  byTotal 21 ufull124 ufull125
private theorem ufull127:Covers full 1 27 42 34:=
  checked 148 132953294992573997 rfl (by decide) (by unfold Allows; decide)
private theorem ufull128:Covers full 1 19 42 34:=
  byIndex 26 ufull126 ufull127
private theorem ufull129:Covers full 43 19 84 26:=
  checked 150 134385990460658746 rfl (by decide) (by unfold Allows; decide)
private theorem ufull130:Covers full 43 27 63 34:=
  checked 184 154595069968333263 rfl (by decide) (by unfold Allows; decide)
private theorem ufull131:Covers full 64 27 84 34:=
  checked 196 190078691992815604 rfl (by decide) (by unfold Allows; decide)
private theorem ufull132:Covers full 43 27 84 34:=
  byTotal 63 ufull130 ufull131
private theorem ufull133:Covers full 43 19 84 34:=
  byIndex 26 ufull129 ufull132
private theorem ufull134:Covers full 1 19 84 34:=
  byTotal 42 ufull128 ufull133
private theorem ufull135:Covers full 1 3 84 34:=
  byIndex 18 ufull123 ufull134
private theorem ufull136:Covers full 85 3 126 10:=
  checked 93 45635271466462616 rfl (by decide) (by unfold Allows; decide)
private theorem ufull137:Covers full 85 11 126 18:=
  checked 152 103914759765890000 rfl (by decide) (by unfold Allows; decide)
private theorem ufull138:Covers full 85 3 126 18:=
  byIndex 10 ufull136 ufull137
private theorem ufull139:Covers full 127 3 167 18:=
  checked 154 135359914431470902 rfl (by decide) (by unfold Allows; decide)
private theorem ufull140:Covers full 85 3 167 18:=
  byTotal 126 ufull138 ufull139
private theorem ufull141:Covers full 85 19 126 26:=
  checked 185 160872372377346021 rfl (by decide) (by unfold Allows; decide)
private theorem ufull142:Covers full 85 27 105 34:=
  checked 206 223589494802751245 rfl (by decide) (by unfold Allows; decide)
private theorem ufull143:Covers full 106 27 126 30:=
  checked 214 206863490499157801 rfl (by decide) (by unfold Allows; decide)
private theorem ufull144:Covers full 106 31 126 34:=
  checked 220 249272568365454349 rfl (by decide) (by unfold Allows; decide)
private theorem ufull145:Covers full 106 27 126 34:=
  byIndex 30 ufull143 ufull144
private theorem ufull146:Covers full 85 27 126 34:=
  byTotal 105 ufull142 ufull145
private theorem ufull147:Covers full 85 19 126 34:=
  byIndex 26 ufull141 ufull146
private theorem ufull148:Covers full 127 19 167 26:=
  checked 207 189098236767716938 rfl (by decide) (by unfold Allows; decide)
private theorem ufull149:Covers full 127 27 147 30:=
  checked 221 232565694194022922 rfl (by decide) (by unfold Allows; decide)
private theorem ufull150:Covers full 127 31 147 34:=
  checked 226 281594740922191412 rfl (by decide) (by unfold Allows; decide)
private theorem ufull151:Covers full 127 27 147 34:=
  byIndex 30 ufull149 ufull150
private theorem ufull152:Covers full 148 27 167 30:=
  checked 227 256315528231235322 rfl (by decide) (by unfold Allows; decide)
private theorem ufull153:Covers full 148 31 167 34:=
  extraCheck 255700200333251833 rfl (by decide) (by unfold Allows; decide)
private theorem ufull154:Covers full 148 27 167 34:=
  byIndex 30 ufull152 ufull153
private theorem ufull155:Covers full 127 27 167 34:=
  byTotal 147 ufull151 ufull154
private theorem ufull156:Covers full 127 19 167 34:=
  byIndex 26 ufull148 ufull155
private theorem ufull157:Covers full 85 19 167 34:=
  byTotal 126 ufull147 ufull156
private theorem ufull158:Covers full 85 3 167 34:=
  byIndex 18 ufull140 ufull157
private theorem ufull159:Covers full 1 3 167 34:=
  byTotal 84 ufull135 ufull158
private theorem ufull160:Covers full 1 35 42 42:=
  checked 182 184265706120810269 rfl (by decide) (by unfold Allows; decide)
private theorem ufull161:Covers full 1 43 21 46:=
  checked 204 205912154827550174 rfl (by decide) (by unfold Allows; decide)
private theorem ufull162:Covers full 1 47 21 50:=
  checked 212 244487571191340505 rfl (by decide) (by unfold Allows; decide)
private theorem ufull163:Covers full 1 43 21 50:=
  byIndex 46 ufull161 ufull162
private theorem ufull164:Covers full 22 43 42 50:=
  checked 212 244487571191340505 rfl (by decide) (by unfold Allows; decide)
private theorem ufull165:Covers full 1 43 42 50:=
  byTotal 21 ufull163 ufull164
private theorem ufull166:Covers full 1 35 42 50:=
  byIndex 42 ufull160 ufull165
private theorem ufull167:Covers full 43 35 63 42:=
  checked 205 224478824562118792 rfl (by decide) (by unfold Allows; decide)
private theorem ufull168:Covers full 64 35 84 38:=
  checked 213 212558252377194548 rfl (by decide) (by unfold Allows; decide)
private theorem ufull169:Covers full 64 39 74 42:=
  checked 220 242321801573754286 rfl (by decide) (by unfold Allows; decide)
private theorem ufull170:Covers full 75 39 84 42:=
  checked 223 268931084362032364 rfl (by decide) (by unfold Allows; decide)
private theorem ufull171:Covers full 64 39 84 42:=
  byTotal 74 ufull169 ufull170
private theorem ufull172:Covers full 64 35 84 42:=
  byIndex 38 ufull168 ufull171
private theorem ufull173:Covers full 43 35 84 42:=
  byTotal 63 ufull167 ufull172
private theorem ufull174:Covers full 43 43 63 46:=
  checked 220 245270316820236868 rfl (by decide) (by unfold Allows; decide)
private theorem ufull175:Covers full 43 47 63 50:=
  checked 225 278333433592835509 rfl (by decide) (by unfold Allows; decide)
private theorem ufull176:Covers full 43 43 63 50:=
  byIndex 46 ufull174 ufull175
private theorem ufull177:Covers full 64 43 74 46:=
  checked 226 276486943529646152 rfl (by decide) (by unfold Allows; decide)
private theorem ufull178:Covers full 75 43 84 44:=
  checked 228 271546286058540955 rfl (by decide) (by unfold Allows; decide)
private theorem ufull179:Covers full 75 45 84 46:=
  extraCheck 249362906817991801 rfl (by decide) (by unfold Allows; decide)
private theorem ufull180:Covers full 75 43 84 46:=
  byIndex 44 ufull178 ufull179
private theorem ufull181:Covers full 64 43 84 46:=
  byTotal 74 ufull177 ufull180
private theorem ufull182:Covers full 64 47 74 50:=
  checked 231 313627439614652625 rfl (by decide) (by unfold Allows; decide)
private theorem ufull183:Covers full 75 47 84 50:=
  extraCheck 288995408207606912 rfl (by decide) (by unfold Allows; decide)
private theorem ufull184:Covers full 64 47 84 50:=
  byTotal 74 ufull182 ufull183
private theorem ufull185:Covers full 64 43 84 50:=
  byIndex 46 ufull181 ufull184
private theorem ufull186:Covers full 43 43 84 50:=
  byTotal 63 ufull176 ufull185
private theorem ufull187:Covers full 43 35 84 50:=
  byIndex 42 ufull173 ufull186
private theorem ufull188:Covers full 1 35 84 50:=
  byTotal 42 ufull166 ufull187
private theorem ufull189:Covers full 1 51 11 54:=
  empty_tile (by decide)
private theorem ufull190:Covers full 12 51 21 52:=
  checked 222 273543587276424869 rfl (by decide) (by unfold Allows; decide)
private theorem ufull191:Covers full 12 53 16 54:=
  empty_tile (by decide)
private theorem ufull192:Covers full 17 53 19 53:=
  checked 226 273793006801912281 rfl (by decide) (by unfold Allows; decide)
private theorem ufull193:Covers full 17 54 17 54:=
  empty_tile (by decide)
private theorem ufull194:Covers full 18 54 18 54:=
  checked 228 309576689834682604 rfl (by decide) (by unfold Allows; decide)
private theorem ufull195:Covers full 17 54 18 54:=
  byTotal 17 ufull193 ufull194
private theorem ufull196:Covers full 19 54 19 54:=
  checked 228 309576689834682604 rfl (by decide) (by unfold Allows; decide)
private theorem ufull197:Covers full 17 54 19 54:=
  byTotal 18 ufull195 ufull196
private theorem ufull198:Covers full 17 53 19 54:=
  byIndex 53 ufull192 ufull197
private theorem ufull199:Covers full 20 53 21 53:=
  checked 227 272570716592975172 rfl (by decide) (by unfold Allows; decide)
private theorem ufull200:Covers full 20 54 21 54:=
  checked 228 309576689834682604 rfl (by decide) (by unfold Allows; decide)
private theorem ufull201:Covers full 20 53 21 54:=
  byIndex 53 ufull199 ufull200
private theorem ufull202:Covers full 17 53 21 54:=
  byTotal 19 ufull198 ufull201
private theorem ufull203:Covers full 12 53 21 54:=
  byTotal 16 ufull191 ufull202
private theorem ufull204:Covers full 12 51 21 54:=
  byIndex 52 ufull190 ufull203
private theorem ufull205:Covers full 1 51 21 54:=
  byTotal 11 ufull189 ufull204
private theorem ufull206:Covers full 1 55 11 58:=
  empty_tile (by decide)
private theorem ufull207:Covers full 12 55 16 56:=
  empty_tile (by decide)
private theorem ufull208:Covers full 17 55 19 55:=
  checked 229 313903986870197335 rfl (by decide) (by unfold Allows; decide)
private theorem ufull209:Covers full 17 56 19 56:=
  checked 230 318193157940641451 rfl (by decide) (by unfold Allows; decide)
private theorem ufull210:Covers full 17 55 19 56:=
  byIndex 55 ufull208 ufull209
private theorem ufull211:Covers full 20 55 21 55:=
  checked 230 312521149923632589 rfl (by decide) (by unfold Allows; decide)
private theorem ufull212:Covers full 20 56 21 56:=
  extraCheck 259819592994696436 rfl (by decide) (by unfold Allows; decide)
private theorem ufull213:Covers full 20 55 21 56:=
  byIndex 55 ufull211 ufull212
private theorem ufull214:Covers full 17 55 21 56:=
  byTotal 19 ufull210 ufull213
private theorem ufull215:Covers full 12 55 21 56:=
  byTotal 16 ufull207 ufull214
private theorem ufull216:Covers full 12 57 16 58:=
  empty_tile (by decide)
private theorem ufull217:Covers full 17 57 21 58:=
  extraCheck 299485211565984703 rfl (by decide) (by unfold Allows; decide)
private theorem ufull218:Covers full 12 57 21 58:=
  byTotal 16 ufull216 ufull217
private theorem ufull219:Covers full 12 55 21 58:=
  byIndex 56 ufull215 ufull218
private theorem ufull220:Covers full 1 55 21 58:=
  byTotal 11 ufull206 ufull219
private theorem ufull221:Covers full 1 51 21 58:=
  byIndex 54 ufull205 ufull220
private theorem ufull222:Covers full 22 51 27 52:=
  checked 225 269847052313229938 rfl (by decide) (by unfold Allows; decide)
private theorem ufull223:Covers full 22 53 24 53:=
  checked 228 271359291185895283 rfl (by decide) (by unfold Allows; decide)
private theorem ufull224:Covers full 22 54 24 54:=
  checked 229 308206881472582239 rfl (by decide) (by unfold Allows; decide)
private theorem ufull225:Covers full 22 53 24 54:=
  byIndex 53 ufull223 ufull224
private theorem ufull226:Covers full 25 53 27 54:=
  checked 228 309576689834682604 rfl (by decide) (by unfold Allows; decide)
private theorem ufull227:Covers full 22 53 27 54:=
  byTotal 24 ufull225 ufull226
private theorem ufull228:Covers full 22 51 27 54:=
  byIndex 52 ufull222 ufull227
private theorem ufull229:Covers full 28 51 32 52:=
  checked 227 267437703631861813 rfl (by decide) (by unfold Allows; decide)
private theorem ufull230:Covers full 28 53 32 54:=
  checked 229 308206881472582239 rfl (by decide) (by unfold Allows; decide)
private theorem ufull231:Covers full 28 51 32 54:=
  byIndex 52 ufull229 ufull230
private theorem ufull232:Covers full 22 51 32 54:=
  byTotal 27 ufull228 ufull231
private theorem ufull233:Covers full 33 51 42 52:=
  checked 228 266249091615720205 rfl (by decide) (by unfold Allows; decide)
private theorem ufull234:Covers full 33 53 42 54:=
  checked 230 306849141906623727 rfl (by decide) (by unfold Allows; decide)
private theorem ufull235:Covers full 33 51 42 54:=
  byIndex 52 ufull233 ufull234
private theorem ufull236:Covers full 22 51 42 54:=
  byTotal 32 ufull232 ufull235
private theorem ufull237:Covers full 22 55 27 56:=
  checked 230 318193157940641451 rfl (by decide) (by unfold Allows; decide)
private theorem ufull238:Covers full 22 57 27 58:=
  extraCheck 299485211565984703 rfl (by decide) (by unfold Allows; decide)
private theorem ufull239:Covers full 22 55 27 58:=
  byIndex 56 ufull237 ufull238
private theorem ufull240:Covers full 28 55 32 58:=
  extraCheck 299485211565984703 rfl (by decide) (by unfold Allows; decide)
private theorem ufull241:Covers full 22 55 32 58:=
  byTotal 27 ufull239 ufull240
private theorem ufull242:Covers full 33 55 42 58:=
  extraCheck 299485211565984703 rfl (by decide) (by unfold Allows; decide)
private theorem ufull243:Covers full 22 55 42 58:=
  byTotal 32 ufull241 ufull242
private theorem ufull244:Covers full 22 51 42 58:=
  byIndex 54 ufull236 ufull243
private theorem ufull245:Covers full 1 51 42 58:=
  byTotal 21 ufull221 ufull244
private theorem ufull246:Covers full 1 59 11 62:=
  empty_tile (by decide)
private theorem ufull247:Covers full 12 59 16 60:=
  empty_tile (by decide)
private theorem ufull248:Covers full 17 59 19 60:=
  empty_tile (by decide)
private theorem ufull249:Covers full 20 59 21 59:=
  extraCheck 304640174721177935 rfl (by decide) (by unfold Allows; decide)
private theorem ufull250:Covers full 20 60 21 60:=
  extraCheck 342926113067758169 rfl (by decide) (by unfold Allows; decide)
private theorem ufull251:Covers full 20 59 21 60:=
  byIndex 59 ufull249 ufull250
private theorem ufull252:Covers full 17 59 21 60:=
  byTotal 19 ufull248 ufull251
private theorem ufull253:Covers full 12 59 21 60:=
  byTotal 16 ufull247 ufull252
private theorem ufull254:Covers full 12 61 16 62:=
  empty_tile (by decide)
private theorem ufull255:Covers full 17 61 19 62:=
  empty_tile (by decide)
private theorem ufull256:Covers full 20 61 21 61:=
  extraCheck 348632576071849943 rfl (by decide) (by unfold Allows; decide)
private theorem ufull257:Covers full 20 62 21 62:=
  extraCheck 354339039075941716 rfl (by decide) (by unfold Allows; decide)
private theorem ufull258:Covers full 20 61 21 62:=
  byIndex 61 ufull256 ufull257
private theorem ufull259:Covers full 17 61 21 62:=
  byTotal 19 ufull255 ufull258
private theorem ufull260:Covers full 12 61 21 62:=
  byTotal 16 ufull254 ufull259
private theorem ufull261:Covers full 12 59 21 62:=
  byIndex 60 ufull253 ufull260
private theorem ufull262:Covers full 1 59 21 62:=
  byTotal 11 ufull246 ufull261
private theorem ufull263:Covers full 1 63 11 66:=
  empty_tile (by decide)
private theorem ufull264:Covers full 12 63 16 64:=
  empty_tile (by decide)
private theorem ufull265:Covers full 17 63 19 64:=
  empty_tile (by decide)
private theorem ufull266:Covers full 20 63 21 64:=
  empty_tile (by decide)
private theorem ufull267:Covers full 17 63 21 64:=
  byTotal 19 ufull265 ufull266
private theorem ufull268:Covers full 12 63 21 64:=
  byTotal 16 ufull264 ufull267
private theorem ufull269:Covers full 12 65 21 66:=
  empty_tile (by decide)
private theorem ufull270:Covers full 12 63 21 66:=
  byIndex 64 ufull268 ufull269
private theorem ufull271:Covers full 1 63 21 66:=
  byTotal 11 ufull263 ufull270
private theorem ufull272:Covers full 1 59 21 66:=
  byIndex 62 ufull262 ufull271
private theorem ufull273:Covers full 22 59 24 59:=
  extraCheck 304640174721177935 rfl (by decide) (by unfold Allows; decide)
private theorem ufull274:Covers full 22 60 24 60:=
  extraCheck 342926113067758169 rfl (by decide) (by unfold Allows; decide)
private theorem ufull275:Covers full 22 59 24 60:=
  byIndex 59 ufull273 ufull274
private theorem ufull276:Covers full 25 59 27 60:=
  extraCheck 342926113067758169 rfl (by decide) (by unfold Allows; decide)
private theorem ufull277:Covers full 22 59 27 60:=
  byTotal 24 ufull275 ufull276
private theorem ufull278:Covers full 22 61 24 61:=
  extraCheck 348632576071849943 rfl (by decide) (by unfold Allows; decide)
private theorem ufull279:Covers full 22 62 24 62:=
  extraCheck 354339039075941716 rfl (by decide) (by unfold Allows; decide)
private theorem ufull280:Covers full 22 61 24 62:=
  byIndex 61 ufull278 ufull279
private theorem ufull281:Covers full 25 61 27 62:=
  extraCheck 354339039075941716 rfl (by decide) (by unfold Allows; decide)
private theorem ufull282:Covers full 22 61 27 62:=
  byTotal 24 ufull280 ufull281
private theorem ufull283:Covers full 22 59 27 62:=
  byIndex 60 ufull277 ufull282
private theorem ufull284:Covers full 28 59 32 60:=
  extraCheck 342926113067758169 rfl (by decide) (by unfold Allows; decide)
private theorem ufull285:Covers full 28 61 32 62:=
  extraCheck 354339039075941716 rfl (by decide) (by unfold Allows; decide)
private theorem ufull286:Covers full 28 59 32 62:=
  byIndex 60 ufull284 ufull285
private theorem ufull287:Covers full 22 59 32 62:=
  byTotal 27 ufull283 ufull286
private theorem ufull288:Covers full 33 59 42 60:=
  extraCheck 342926113067758169 rfl (by decide) (by unfold Allows; decide)
private theorem ufull289:Covers full 33 61 42 62:=
  empty_tile (by decide)
private theorem ufull290:Covers full 33 59 42 62:=
  byIndex 60 ufull288 ufull289
private theorem ufull291:Covers full 22 59 42 62:=
  byTotal 32 ufull287 ufull290
private theorem ufull292:Covers full 22 63 42 66:=
  empty_tile (by decide)
private theorem ufull293:Covers full 22 59 42 66:=
  byIndex 62 ufull291 ufull292
private theorem ufull294:Covers full 1 59 42 66:=
  byTotal 21 ufull272 ufull293
private theorem ufull295:Covers full 1 51 42 66:=
  byIndex 58 ufull245 ufull294
private theorem ufull296:Covers full 43 51 53 54:=
  checked 230 306849141906623727 rfl (by decide) (by unfold Allows; decide)
private theorem ufull297:Covers full 54 51 63 54:=
  extraCheck 277095813645658117 rfl (by decide) (by unfold Allows; decide)
private theorem ufull298:Covers full 43 51 63 54:=
  byTotal 53 ufull296 ufull297
private theorem ufull299:Covers full 43 55 63 58:=
  extraCheck 314656343184324717 rfl (by decide) (by unfold Allows; decide)
private theorem ufull300:Covers full 43 51 63 58:=
  byIndex 54 ufull298 ufull299
private theorem ufull301:Covers full 64 51 74 54:=
  extraCheck 320141344178154683 rfl (by decide) (by unfold Allows; decide)
private theorem ufull302:Covers full 75 51 84 52:=
  extraCheck 323121377829942601 rfl (by decide) (by unfold Allows; decide)
private theorem ufull303:Covers full 75 53 84 54:=
  empty_tile (by decide)
private theorem ufull304:Covers full 75 51 84 54:=
  byIndex 52 ufull302 ufull303
private theorem ufull305:Covers full 64 51 84 54:=
  byTotal 74 ufull301 ufull304
private theorem ufull306:Covers full 64 55 84 58:=
  empty_tile (by decide)
private theorem ufull307:Covers full 64 51 84 58:=
  byIndex 54 ufull305 ufull306
private theorem ufull308:Covers full 43 51 84 58:=
  byTotal 63 ufull300 ufull307
private theorem ufull309:Covers full 43 59 84 66:=
  empty_tile (by decide)
private theorem ufull310:Covers full 43 51 84 66:=
  byIndex 58 ufull308 ufull309
private theorem ufull311:Covers full 1 51 84 66:=
  byTotal 42 ufull295 ufull310
private theorem ufull312:Covers full 1 35 84 66:=
  byIndex 50 ufull188 ufull311
private theorem ufull313:Covers full 85 35 105 38:=
  checked 220 254218555171935751 rfl (by decide) (by unfold Allows; decide)
private theorem ufull314:Covers full 85 39 90 42:=
  checked 226 283019924352164054 rfl (by decide) (by unfold Allows; decide)
private theorem ufull315:Covers full 91 39 95 42:=
  checked 227 296446191694659840 rfl (by decide) (by unfold Allows; decide)
private theorem ufull316:Covers full 85 39 95 42:=
  byTotal 90 ufull314 ufull315
private theorem ufull317:Covers full 96 39 105 40:=
  checked 229 282095762820851393 rfl (by decide) (by unfold Allows; decide)
private theorem ufull318:Covers full 96 41 105 42:=
  extraCheck 262535807761677137 rfl (by decide) (by unfold Allows; decide)
private theorem ufull319:Covers full 96 39 105 42:=
  byIndex 40 ufull317 ufull318
private theorem ufull320:Covers full 85 39 105 42:=
  byTotal 95 ufull316 ufull319
private theorem ufull321:Covers full 85 35 105 42:=
  byIndex 38 ufull313 ufull320
private theorem ufull322:Covers full 106 35 116 38:=
  checked 226 272108495435106224 rfl (by decide) (by unfold Allows; decide)
private theorem ufull323:Covers full 117 35 126 38:=
  checked 229 290679734271722393 rfl (by decide) (by unfold Allows; decide)
private theorem ufull324:Covers full 106 35 126 38:=
  byTotal 116 ufull322 ufull323
private theorem ufull325:Covers full 106 39 116 42:=
  extraCheck 288575765962960173 rfl (by decide) (by unfold Allows; decide)
private theorem ufull326:Covers full 117 39 126 42:=
  extraCheck 312248455236853842 rfl (by decide) (by unfold Allows; decide)
private theorem ufull327:Covers full 106 39 126 42:=
  byTotal 116 ufull325 ufull326
private theorem ufull328:Covers full 106 35 126 42:=
  byIndex 38 ufull324 ufull327
private theorem ufull329:Covers full 85 35 126 42:=
  byTotal 105 ufull321 ufull328
private theorem ufull330:Covers full 85 43 105 46:=
  extraCheck 307273803743928206 rfl (by decide) (by unfold Allows; decide)
private theorem ufull331:Covers full 85 47 95 50:=
  extraCheck 323948767828223155 rfl (by decide) (by unfold Allows; decide)
private theorem ufull332:Covers full 96 47 100 48:=
  extraCheck 330392680107929722 rfl (by decide) (by unfold Allows; decide)
private theorem ufull333:Covers full 101 47 105 48:=
  empty_tile (by decide)
private theorem ufull334:Covers full 96 47 105 48:=
  byTotal 100 ufull332 ufull333
private theorem ufull335:Covers full 96 49 105 50:=
  empty_tile (by decide)
private theorem ufull336:Covers full 96 47 105 50:=
  byIndex 48 ufull334 ufull335
private theorem ufull337:Covers full 85 47 105 50:=
  byTotal 95 ufull331 ufull336
private theorem ufull338:Covers full 85 43 105 50:=
  byIndex 46 ufull330 ufull337
private theorem ufull339:Covers full 106 43 111 46:=
  extraCheck 323819774294195750 rfl (by decide) (by unfold Allows; decide)
private theorem ufull340:Covers full 112 43 116 46:=
  extraCheck 337608083086085370 rfl (by decide) (by unfold Allows; decide)
private theorem ufull341:Covers full 106 43 116 46:=
  byTotal 111 ufull339 ufull340
private theorem ufull342:Covers full 117 43 126 44:=
  extraCheck 322347937388595075 rfl (by decide) (by unfold Allows; decide)
private theorem ufull343:Covers full 117 45 126 46:=
  empty_tile (by decide)
private theorem ufull344:Covers full 117 43 126 46:=
  byIndex 44 ufull342 ufull343
private theorem ufull345:Covers full 106 43 126 46:=
  byTotal 116 ufull341 ufull344
private theorem ufull346:Covers full 106 47 126 50:=
  empty_tile (by decide)
private theorem ufull347:Covers full 106 43 126 50:=
  byIndex 46 ufull345 ufull346
private theorem ufull348:Covers full 85 43 126 50:=
  byTotal 105 ufull338 ufull347
private theorem ufull349:Covers full 85 35 126 50:=
  byIndex 42 ufull329 ufull348
private theorem ufull350:Covers full 127 35 147 38:=
  extraCheck 274179184958663538 rfl (by decide) (by unfold Allows; decide)
private theorem ufull351:Covers full 127 39 132 42:=
  extraCheck 326452068801190043 rfl (by decide) (by unfold Allows; decide)
private theorem ufull352:Covers full 133 39 137 40:=
  extraCheck 295759595522147942 rfl (by decide) (by unfold Allows; decide)
private theorem ufull353:Covers full 133 41 137 42:=
  empty_tile (by decide)
private theorem ufull354:Covers full 133 39 137 42:=
  byIndex 40 ufull352 ufull353
private theorem ufull355:Covers full 127 39 137 42:=
  byTotal 132 ufull351 ufull354
private theorem ufull356:Covers full 138 39 147 40:=
  extraCheck 316518953837845686 rfl (by decide) (by unfold Allows; decide)
private theorem ufull357:Covers full 138 41 147 42:=
  empty_tile (by decide)
private theorem ufull358:Covers full 138 39 147 42:=
  byIndex 40 ufull356 ufull357
private theorem ufull359:Covers full 127 39 147 42:=
  byTotal 137 ufull355 ufull358
private theorem ufull360:Covers full 127 35 147 42:=
  byIndex 38 ufull350 ufull359
private theorem ufull361:Covers full 148 35 167 38:=
  extraCheck 310246994047732408 rfl (by decide) (by unfold Allows; decide)
private theorem ufull362:Covers full 148 39 167 42:=
  empty_tile (by decide)
private theorem ufull363:Covers full 148 35 167 42:=
  byIndex 38 ufull361 ufull362
private theorem ufull364:Covers full 127 35 167 42:=
  byTotal 147 ufull360 ufull363
private theorem ufull365:Covers full 127 43 167 50:=
  empty_tile (by decide)
private theorem ufull366:Covers full 127 35 167 50:=
  byIndex 42 ufull364 ufull365
private theorem ufull367:Covers full 85 35 167 50:=
  byTotal 126 ufull349 ufull366
private theorem ufull368:Covers full 85 51 167 66:=
  empty_tile (by decide)
private theorem ufull369:Covers full 85 35 167 66:=
  byIndex 50 ufull367 ufull368
private theorem ufull370:Covers full 1 35 167 66:=
  byTotal 84 ufull312 ufull369
private theorem ufull371:Covers full 1 3 167 66:=
  byIndex 34 ufull159 ufull370
private theorem ufull372:Covers full 168 3 251 18:=
  checked 187 166267398152721902 rfl (by decide) (by unfold Allows; decide)
private theorem ufull373:Covers full 168 19 209 26:=
  checked 221 220642529704469704 rfl (by decide) (by unfold Allows; decide)
private theorem ufull374:Covers full 168 27 188 34:=
  extraCheck 287007681953198204 rfl (by decide) (by unfold Allows; decide)
private theorem ufull375:Covers full 189 27 209 34:=
  extraCheck 318315163573144574 rfl (by decide) (by unfold Allows; decide)
private theorem ufull376:Covers full 168 27 209 34:=
  byTotal 188 ufull374 ufull375
private theorem ufull377:Covers full 168 19 209 34:=
  byIndex 26 ufull373 ufull376
private theorem ufull378:Covers full 210 19 251 26:=
  extraCheck 207280944786095452 rfl (by decide) (by unfold Allows; decide)
private theorem ufull379:Covers full 210 27 251 34:=
  empty_tile (by decide)
private theorem ufull380:Covers full 210 19 251 34:=
  byIndex 26 ufull378 ufull379
private theorem ufull381:Covers full 168 19 251 34:=
  byTotal 209 ufull377 ufull380
private theorem ufull382:Covers full 168 3 251 34:=
  byIndex 18 ufull372 ufull381
private theorem ufull383:Covers full 252 3 334 18:=
  checked 222 185507653993651544 rfl (by decide) (by unfold Allows; decide)
private theorem ufull384:Covers full 252 19 334 34:=
  empty_tile (by decide)
private theorem ufull385:Covers full 252 3 334 34:=
  byIndex 18 ufull383 ufull384
private theorem ufull386:Covers full 168 3 334 34:=
  byTotal 251 ufull382 ufull385
private theorem ufull387:Covers full 168 35 334 66:=
  empty_tile (by decide)
private theorem ufull388:Covers full 168 3 334 66:=
  byIndex 34 ufull386 ufull387
private theorem ufull389:Covers full 1 3 334 66:=
  byTotal 167 ufull371 ufull388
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
  ⟨ufull389,lfull7⟩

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
private theorem udivided21:Covers divided 36 5 37 6:=
  checked 14 45422729954832087 rfl (by decide) (by unfold Allows; decide)
private theorem udivided22:Covers divided 33 5 37 6:=
  byTotal 35 udivided20 udivided21
private theorem udivided23:Covers divided 38 5 40 5:=
  checked 14 14003789127825469 rfl (by decide) (by unfold Allows; decide)
private theorem udivided24:Covers divided 38 6 40 6:=
  checked 15 44996218135817080 rfl (by decide) (by unfold Allows; decide)
private theorem udivided25:Covers divided 38 5 40 6:=
  byIndex 5 udivided23 udivided24
private theorem udivided26:Covers divided 41 5 42 5:=
  checked 14 14710171920459229 rfl (by decide) (by unfold Allows; decide)
private theorem udivided27:Covers divided 41 6 42 6:=
  checked 15 47235361920631080 rfl (by decide) (by unfold Allows; decide)
private theorem udivided28:Covers divided 41 5 42 6:=
  byIndex 5 udivided26 udivided27
private theorem udivided29:Covers divided 38 5 42 6:=
  byTotal 40 udivided25 udivided28
private theorem udivided30:Covers divided 33 5 42 6:=
  byTotal 37 udivided22 udivided29
private theorem udivided31:Covers divided 33 3 42 6:=
  byIndex 4 udivided19 udivided30
private theorem udivided32:Covers divided 22 3 42 6:=
  byTotal 32 udivided18 udivided31
private theorem udivided33:Covers divided 22 7 27 8:=
  checked 14 40273405192389512 rfl (by decide) (by unfold Allows; decide)
private theorem udivided34:Covers divided 22 9 24 9:=
  checked 14 67762126788504152 rfl (by decide) (by unfold Allows; decide)
private theorem udivided35:Covers divided 22 10 24 10:=
  checked 14 72691187365062916 rfl (by decide) (by unfold Allows; decide)
private theorem udivided36:Covers divided 22 9 24 10:=
  byIndex 9 udivided34 udivided35
private theorem udivided37:Covers divided 25 9 25 9:=
  checked 14 70509676784582923 rfl (by decide) (by unfold Allows; decide)
private theorem udivided38:Covers divided 26 9 26 9:=
  checked 14 73257226780661694 rfl (by decide) (by unfold Allows; decide)
private theorem udivided39:Covers divided 25 9 26 9:=
  byTotal 25 udivided37 udivided38
private theorem udivided40:Covers divided 27 9 27 9:=
  checked 15 69671045378678760 rfl (by decide) (by unfold Allows; decide)
private theorem udivided41:Covers divided 25 9 27 9:=
  byTotal 26 udivided39 udivided40
private theorem udivided42:Covers divided 25 10 27 10:=
  checked 25 40767480542111596 rfl (by decide) (by unfold Allows; decide)
private theorem udivided43:Covers divided 25 9 27 10:=
  byIndex 9 udivided41 udivided42
private theorem udivided44:Covers divided 22 9 27 10:=
  byTotal 24 udivided36 udivided43
private theorem udivided45:Covers divided 22 7 27 10:=
  byIndex 8 udivided33 udivided44
private theorem udivided46:Covers divided 28 7 32 8:=
  checked 14 47705596894809730 rfl (by decide) (by unfold Allows; decide)
private theorem udivided47:Covers divided 28 9 30 10:=
  checked 17 71011863059801297 rfl (by decide) (by unfold Allows; decide)
private theorem udivided48:Covers divided 31 9 32 10:=
  checked 28 42360816937775740 rfl (by decide) (by unfold Allows; decide)
private theorem udivided49:Covers divided 28 9 32 10:=
  byTotal 30 udivided47 udivided48
private theorem udivided50:Covers divided 28 7 32 10:=
  byIndex 8 udivided46 udivided49
private theorem udivided51:Covers divided 22 7 32 10:=
  byTotal 27 udivided45 udivided50
private theorem udivided52:Covers divided 33 7 37 8:=
  checked 14 55137788597229949 rfl (by decide) (by unfold Allows; decide)
private theorem udivided53:Covers divided 38 7 42 8:=
  checked 17 49162127378296560 rfl (by decide) (by unfold Allows; decide)
private theorem udivided54:Covers divided 33 7 42 8:=
  byTotal 37 udivided52 udivided53
private theorem udivided55:Covers divided 33 9 42 10:=
  checked 35 43227878952508447 rfl (by decide) (by unfold Allows; decide)
private theorem udivided56:Covers divided 33 7 42 10:=
  byIndex 8 udivided54 udivided55
private theorem udivided57:Covers divided 22 7 42 10:=
  byTotal 32 udivided51 udivided56
private theorem udivided58:Covers divided 22 3 42 10:=
  byIndex 6 udivided32 udivided57
private theorem udivided59:Covers divided 1 3 42 10:=
  byTotal 21 udivided11 udivided58
private theorem udivided60:Covers divided 1 11 6 12:=
  checked 14 74928414873026967 rfl (by decide) (by unfold Allows; decide)
private theorem udivided61:Covers divided 1 13 6 14:=
  checked 15 79899025728160280 rfl (by decide) (by unfold Allows; decide)
private theorem udivided62:Covers divided 1 11 6 14:=
  byIndex 12 udivided60 udivided61
private theorem udivided63:Covers divided 7 11 11 12:=
  checked 14 74928414873026967 rfl (by decide) (by unfold Allows; decide)
private theorem udivided64:Covers divided 7 13 11 14:=
  checked 15 79899025728160280 rfl (by decide) (by unfold Allows; decide)
private theorem udivided65:Covers divided 7 11 11 14:=
  byIndex 12 udivided63 udivided64
private theorem udivided66:Covers divided 1 11 11 14:=
  byTotal 6 udivided62 udivided65
private theorem udivided67:Covers divided 12 11 16 12:=
  checked 14 83702795482828450 rfl (by decide) (by unfold Allows; decide)
private theorem udivided68:Covers divided 17 11 19 11:=
  checked 14 61878752191481280 rfl (by decide) (by unfold Allows; decide)
private theorem udivided69:Covers divided 17 12 19 12:=
  checked 32 37307250492937440 rfl (by decide) (by unfold Allows; decide)
private theorem udivided70:Covers divided 17 11 19 12:=
  byIndex 11 udivided68 udivided69
private theorem udivided71:Covers divided 20 11 21 12:=
  checked 25 54061966982631861 rfl (by decide) (by unfold Allows; decide)
private theorem udivided72:Covers divided 17 11 21 12:=
  byTotal 19 udivided70 udivided71
private theorem udivided73:Covers divided 12 11 21 12:=
  byTotal 16 udivided67 udivided72
private theorem udivided74:Covers divided 12 13 21 14:=
  checked 32 45576472443160733 rfl (by decide) (by unfold Allows; decide)
private theorem udivided75:Covers divided 12 11 21 14:=
  byIndex 12 udivided73 udivided74
private theorem udivided76:Covers divided 1 11 21 14:=
  byTotal 11 udivided66 udivided75
private theorem udivided77:Covers divided 1 15 11 18:=
  checked 28 107818499970665222 rfl (by decide) (by unfold Allows; decide)
private theorem udivided78:Covers divided 12 15 21 18:=
  checked 63 46939172544858648 rfl (by decide) (by unfold Allows; decide)
private theorem udivided79:Covers divided 1 15 21 18:=
  byTotal 11 udivided77 udivided78
private theorem udivided80:Covers divided 1 11 21 18:=
  byIndex 14 udivided76 udivided79
private theorem udivided81:Covers divided 22 11 32 14:=
  checked 32 68193620620051117 rfl (by decide) (by unfold Allows; decide)
private theorem udivided82:Covers divided 33 11 42 14:=
  checked 65 41514278517733896 rfl (by decide) (by unfold Allows; decide)
private theorem udivided83:Covers divided 22 11 42 14:=
  byTotal 32 udivided81 udivided82
private theorem udivided84:Covers divided 22 15 42 18:=
  checked 87 63445774097248645 rfl (by decide) (by unfold Allows; decide)
private theorem udivided85:Covers divided 22 11 42 18:=
  byIndex 14 udivided83 udivided84
private theorem udivided86:Covers divided 1 11 42 18:=
  byTotal 21 udivided80 udivided85
private theorem udivided87:Covers divided 1 3 42 18:=
  byIndex 10 udivided59 udivided86
private theorem udivided88:Covers divided 43 3 48 4:=
  checked 14 14424716666036181 rfl (by decide) (by unfold Allows; decide)
private theorem udivided89:Covers divided 43 5 45 5:=
  checked 14 15769746109409869 rfl (by decide) (by unfold Allows; decide)
private theorem udivided90:Covers divided 43 6 45 6:=
  checked 17 43366352226730354 rfl (by decide) (by unfold Allows; decide)
private theorem udivided91:Covers divided 43 5 45 6:=
  byIndex 5 udivided89 udivided90
private theorem udivided92:Covers divided 46 5 48 5:=
  checked 14 16829320298360509 rfl (by decide) (by unfold Allows; decide)
private theorem udivided93:Covers divided 46 6 48 6:=
  checked 28 25897340772035078 rfl (by decide) (by unfold Allows; decide)
private theorem udivided94:Covers divided 46 5 48 6:=
  byIndex 5 udivided92 udivided93
private theorem udivided95:Covers divided 43 5 48 6:=
  byTotal 45 udivided91 udivided94
private theorem udivided96:Covers divided 43 3 48 6:=
  byIndex 4 udivided88 udivided95
private theorem udivided97:Covers divided 49 3 53 4:=
  checked 14 15935331412339090 rfl (by decide) (by unfold Allows; decide)
private theorem udivided98:Covers divided 49 5 53 6:=
  checked 21 39700435158072053 rfl (by decide) (by unfold Allows; decide)
private theorem udivided99:Covers divided 49 3 53 6:=
  byIndex 4 udivided97 udivided98
private theorem udivided100:Covers divided 43 3 53 6:=
  byTotal 48 udivided96 udivided99
private theorem udivided101:Covers divided 54 3 63 4:=
  checked 14 18956560904944909 rfl (by decide) (by unfold Allows; decide)
private theorem udivided102:Covers divided 54 5 63 6:=
  checked 39 23582123887059360 rfl (by decide) (by unfold Allows; decide)
private theorem udivided103:Covers divided 54 3 63 6:=
  byIndex 4 udivided101 udivided102
private theorem udivided104:Covers divided 43 3 63 6:=
  byTotal 53 udivided100 udivided103
private theorem udivided105:Covers divided 43 7 53 10:=
  checked 35 54374718744366712 rfl (by decide) (by unfold Allows; decide)
private theorem udivided106:Covers divided 54 7 63 10:=
  checked 68 31757887736240178 rfl (by decide) (by unfold Allows; decide)
private theorem udivided107:Covers divided 43 7 63 10:=
  byTotal 53 udivided105 udivided106
private theorem udivided108:Covers divided 43 3 63 10:=
  byIndex 6 udivided104 udivided107
private theorem udivided109:Covers divided 64 3 84 6:=
  checked 39 31419127133908360 rfl (by decide) (by unfold Allows; decide)
private theorem udivided110:Covers divided 64 7 84 10:=
  checked 91 31195832718533555 rfl (by decide) (by unfold Allows; decide)
private theorem udivided111:Covers divided 64 3 84 10:=
  byIndex 6 udivided109 udivided110
private theorem udivided112:Covers divided 43 3 84 10:=
  byTotal 63 udivided108 udivided111
private theorem udivided113:Covers divided 43 11 63 18:=
  checked 89 91487308946582176 rfl (by decide) (by unfold Allows; decide)
private theorem udivided114:Covers divided 64 11 84 18:=
  checked 126 84604651338562993 rfl (by decide) (by unfold Allows; decide)
private theorem udivided115:Covers divided 43 11 84 18:=
  byTotal 63 udivided113 udivided114
private theorem udivided116:Covers divided 43 3 84 18:=
  byIndex 10 udivided112 udivided115
private theorem udivided117:Covers divided 1 3 84 18:=
  byTotal 42 udivided87 udivided116
private theorem udivided118:Covers divided 1 19 42 26:=
  checked 85 124764749058008481 rfl (by decide) (by unfold Allows; decide)
private theorem udivided119:Covers divided 1 27 42 34:=
  checked 148 132953294992573997 rfl (by decide) (by unfold Allows; decide)
private theorem udivided120:Covers divided 1 19 42 34:=
  byIndex 26 udivided118 udivided119
private theorem udivided121:Covers divided 43 19 84 26:=
  checked 150 134385990460658746 rfl (by decide) (by unfold Allows; decide)
private theorem udivided122:Covers divided 43 27 84 34:=
  checked 184 202680594224383490 rfl (by decide) (by unfold Allows; decide)
private theorem udivided123:Covers divided 43 19 84 34:=
  byIndex 26 udivided121 udivided122
private theorem udivided124:Covers divided 1 19 84 34:=
  byTotal 42 udivided120 udivided123
private theorem udivided125:Covers divided 1 3 84 34:=
  byIndex 18 udivided117 udivided124
private theorem udivided126:Covers divided 85 3 105 10:=
  checked 93 38068931728958824 rfl (by decide) (by unfold Allows; decide)
private theorem udivided127:Covers divided 106 3 126 10:=
  checked 129 32596622476044725 rfl (by decide) (by unfold Allows; decide)
private theorem udivided128:Covers divided 85 3 126 10:=
  byTotal 105 udivided126 udivided127
private theorem udivided129:Covers divided 85 11 105 18:=
  checked 152 86878091677049859 rfl (by decide) (by unfold Allows; decide)
private theorem udivided130:Covers divided 106 11 126 18:=
  checked 171 92162495268557202 rfl (by decide) (by unfold Allows; decide)
private theorem udivided131:Covers divided 85 11 126 18:=
  byTotal 105 udivided129 udivided130
private theorem udivided132:Covers divided 85 3 126 18:=
  byIndex 10 udivided128 udivided131
private theorem udivided133:Covers divided 127 3 167 10:=
  checked 154 36004559035951856 rfl (by decide) (by unfold Allows; decide)
private theorem udivided134:Covers divided 127 11 167 18:=
  checked 186 111690421197552493 rfl (by decide) (by unfold Allows; decide)
private theorem udivided135:Covers divided 127 3 167 18:=
  byIndex 10 udivided133 udivided134
private theorem udivided136:Covers divided 85 3 167 18:=
  byTotal 126 udivided132 udivided135
private theorem udivided137:Covers divided 85 19 126 26:=
  checked 185 160872372377346021 rfl (by decide) (by unfold Allows; decide)
private theorem udivided138:Covers divided 85 27 105 30:=
  checked 206 180281141164273867 rfl (by decide) (by unfold Allows; decide)
private theorem udivided139:Covers divided 85 31 105 34:=
  checked 214 215112167985585321 rfl (by decide) (by unfold Allows; decide)
private theorem udivided140:Covers divided 85 27 105 34:=
  byIndex 30 udivided138 udivided139
private theorem udivided141:Covers divided 106 27 126 30:=
  checked 214 206863490499157801 rfl (by decide) (by unfold Allows; decide)
private theorem udivided142:Covers divided 106 31 126 34:=
  checked 220 249272568365454349 rfl (by decide) (by unfold Allows; decide)
private theorem udivided143:Covers divided 106 27 126 34:=
  byIndex 30 udivided141 udivided142
private theorem udivided144:Covers divided 85 27 126 34:=
  byTotal 105 udivided140 udivided143
private theorem udivided145:Covers divided 85 19 126 34:=
  byIndex 26 udivided137 udivided144
private theorem udivided146:Covers divided 127 19 147 26:=
  checked 207 166866604706652185 rfl (by decide) (by unfold Allows; decide)
private theorem udivided147:Covers divided 148 19 167 22:=
  checked 215 135774380281107390 rfl (by decide) (by unfold Allows; decide)
private theorem udivided148:Covers divided 148 23 167 26:=
  checked 221 176954313305569979 rfl (by decide) (by unfold Allows; decide)
private theorem udivided149:Covers divided 148 19 167 26:=
  byIndex 22 udivided147 udivided148
private theorem udivided150:Covers divided 127 19 167 26:=
  byTotal 147 udivided146 udivided149
private theorem udivided151:Covers divided 127 27 137 30:=
  checked 221 217163499263977704 rfl (by decide) (by unfold Allows; decide)
private theorem udivided152:Covers divided 138 27 147 30:=
  checked 224 229408693820348403 rfl (by decide) (by unfold Allows; decide)
private theorem udivided153:Covers divided 127 27 147 30:=
  byTotal 137 udivided151 udivided152
private theorem udivided154:Covers divided 127 31 132 34:=
  checked 226 253716842490592786 rfl (by decide) (by unfold Allows; decide)
private theorem udivided155:Covers divided 133 31 137 34:=
  checked 228 260671613298448988 rfl (by decide) (by unfold Allows; decide)
private theorem udivided156:Covers divided 127 31 137 34:=
  byTotal 132 udivided154 udivided155
private theorem udivided157:Covers divided 138 31 147 32:=
  checked 229 234384916136510079 rfl (by decide) (by unfold Allows; decide)
private theorem udivided158:Covers divided 138 33 147 34:=
  extraCheck 225883551171398147 rfl (by decide) (by unfold Allows; decide)
private theorem udivided159:Covers divided 138 31 147 34:=
  byIndex 32 udivided157 udivided158
private theorem udivided160:Covers divided 127 31 147 34:=
  byTotal 137 udivided156 udivided159
private theorem udivided161:Covers divided 127 27 147 34:=
  byIndex 30 udivided153 udivided160
private theorem udivided162:Covers divided 148 27 157 28:=
  checked 227 199733525120435032 rfl (by decide) (by unfold Allows; decide)
private theorem udivided163:Covers divided 148 29 157 30:=
  checked 229 239190264730295817 rfl (by decide) (by unfold Allows; decide)
private theorem udivided164:Covers divided 148 27 157 30:=
  byIndex 28 udivided162 udivided163
private theorem udivided165:Covers divided 158 27 167 28:=
  checked 229 210295783984376747 rfl (by decide) (by unfold Allows; decide)
private theorem udivided166:Covers divided 158 29 167 30:=
  extraCheck 206527619869772346 rfl (by decide) (by unfold Allows; decide)
private theorem udivided167:Covers divided 158 27 167 30:=
  byIndex 28 udivided165 udivided166
private theorem udivided168:Covers divided 148 27 167 30:=
  byTotal 157 udivided164 udivided167
private theorem udivided169:Covers divided 148 31 167 34:=
  extraCheck 255700200333251833 rfl (by decide) (by unfold Allows; decide)
private theorem udivided170:Covers divided 148 27 167 34:=
  byIndex 30 udivided168 udivided169
private theorem udivided171:Covers divided 127 27 167 34:=
  byTotal 147 udivided161 udivided170
private theorem udivided172:Covers divided 127 19 167 34:=
  byIndex 26 udivided150 udivided171
private theorem udivided173:Covers divided 85 19 167 34:=
  byTotal 126 udivided145 udivided172
private theorem udivided174:Covers divided 85 3 167 34:=
  byIndex 18 udivided136 udivided173
private theorem udivided175:Covers divided 1 3 167 34:=
  byTotal 84 udivided125 udivided174
private theorem udivided176:Covers divided 1 35 42 42:=
  checked 182 184265706120810269 rfl (by decide) (by unfold Allows; decide)
private theorem udivided177:Covers divided 1 43 42 50:=
  checked 204 254218419795970973 rfl (by decide) (by unfold Allows; decide)
private theorem udivided178:Covers divided 1 35 42 50:=
  byIndex 42 udivided176 udivided177
private theorem udivided179:Covers divided 43 35 63 42:=
  checked 205 224478824562118792 rfl (by decide) (by unfold Allows; decide)
private theorem udivided180:Covers divided 64 35 84 38:=
  checked 213 212558252377194548 rfl (by decide) (by unfold Allows; decide)
private theorem udivided181:Covers divided 64 39 84 42:=
  checked 220 272649025620493641 rfl (by decide) (by unfold Allows; decide)
private theorem udivided182:Covers divided 64 35 84 42:=
  byIndex 38 udivided180 udivided181
private theorem udivided183:Covers divided 43 35 84 42:=
  byTotal 63 udivided179 udivided182
private theorem udivided184:Covers divided 43 43 63 50:=
  checked 220 284746646348430797 rfl (by decide) (by unfold Allows; decide)
private theorem udivided185:Covers divided 64 43 84 46:=
  checked 226 310864969037675878 rfl (by decide) (by unfold Allows; decide)
private theorem udivided186:Covers divided 64 47 84 50:=
  checked 231 352371594218047025 rfl (by decide) (by unfold Allows; decide)
private theorem udivided187:Covers divided 64 43 84 50:=
  byIndex 46 udivided185 udivided186
private theorem udivided188:Covers divided 43 43 84 50:=
  byTotal 63 udivided184 udivided187
private theorem udivided189:Covers divided 43 35 84 50:=
  byIndex 42 udivided183 udivided188
private theorem udivided190:Covers divided 1 35 84 50:=
  byTotal 42 udivided178 udivided189
private theorem udivided191:Covers divided 1 51 21 54:=
  checked 219 322475718577794380 rfl (by decide) (by unfold Allows; decide)
private theorem udivided192:Covers divided 1 55 21 58:=
  checked 225 375031030699746610 rfl (by decide) (by unfold Allows; decide)
private theorem udivided193:Covers divided 1 51 21 58:=
  byIndex 54 udivided191 udivided192
private theorem udivided194:Covers divided 22 51 42 58:=
  checked 225 375031030699746610 rfl (by decide) (by unfold Allows; decide)
private theorem udivided195:Covers divided 1 51 42 58:=
  byTotal 21 udivided193 udivided194
private theorem udivided196:Covers divided 1 59 21 62:=
  checked 230 433948250498289855 rfl (by decide) (by unfold Allows; decide)
private theorem udivided197:Covers divided 1 63 21 66:=
  extraCheck 455592584587878801 rfl (by decide) (by unfold Allows; decide)
private theorem udivided198:Covers divided 1 59 21 66:=
  byIndex 62 udivided196 udivided197
private theorem udivided199:Covers divided 22 59 42 62:=
  extraCheck 354339039075941716 rfl (by decide) (by unfold Allows; decide)
private theorem udivided200:Covers divided 22 63 42 66:=
  empty_tile (by decide)
private theorem udivided201:Covers divided 22 59 42 66:=
  byIndex 62 udivided199 udivided200
private theorem udivided202:Covers divided 1 59 42 66:=
  byTotal 21 udivided198 udivided201
private theorem udivided203:Covers divided 1 51 42 66:=
  byIndex 58 udivided195 udivided202
private theorem udivided204:Covers divided 43 51 63 58:=
  checked 230 385350059053930711 rfl (by decide) (by unfold Allows; decide)
private theorem udivided205:Covers divided 64 51 84 54:=
  extraCheck 359273644662242470 rfl (by decide) (by unfold Allows; decide)
private theorem udivided206:Covers divided 64 55 84 58:=
  empty_tile (by decide)
private theorem udivided207:Covers divided 64 51 84 58:=
  byIndex 54 udivided205 udivided206
private theorem udivided208:Covers divided 43 51 84 58:=
  byTotal 63 udivided204 udivided207
private theorem udivided209:Covers divided 43 59 84 66:=
  empty_tile (by decide)
private theorem udivided210:Covers divided 43 51 84 66:=
  byIndex 58 udivided208 udivided209
private theorem udivided211:Covers divided 1 51 84 66:=
  byTotal 42 udivided203 udivided210
private theorem udivided212:Covers divided 1 35 84 66:=
  byIndex 50 udivided190 udivided211
private theorem udivided213:Covers divided 85 35 105 38:=
  checked 220 254218555171935751 rfl (by decide) (by unfold Allows; decide)
private theorem udivided214:Covers divided 85 39 95 42:=
  checked 226 297775546814366834 rfl (by decide) (by unfold Allows; decide)
private theorem udivided215:Covers divided 96 39 105 40:=
  checked 229 282095762820851393 rfl (by decide) (by unfold Allows; decide)
private theorem udivided216:Covers divided 96 41 105 42:=
  extraCheck 262535807761677137 rfl (by decide) (by unfold Allows; decide)
private theorem udivided217:Covers divided 96 39 105 42:=
  byIndex 40 udivided215 udivided216
private theorem udivided218:Covers divided 85 39 105 42:=
  byTotal 95 udivided214 udivided217
private theorem udivided219:Covers divided 85 35 105 42:=
  byIndex 38 udivided213 udivided218
private theorem udivided220:Covers divided 106 35 116 38:=
  checked 226 272108495435106224 rfl (by decide) (by unfold Allows; decide)
private theorem udivided221:Covers divided 117 35 126 36:=
  checked 229 280151315540394652 rfl (by decide) (by unfold Allows; decide)
private theorem udivided222:Covers divided 117 37 126 38:=
  extraCheck 236307985415141226 rfl (by decide) (by unfold Allows; decide)
private theorem udivided223:Covers divided 117 35 126 38:=
  byIndex 36 udivided221 udivided222
private theorem udivided224:Covers divided 106 35 126 38:=
  byTotal 116 udivided220 udivided223
private theorem udivided225:Covers divided 106 39 126 42:=
  extraCheck 312248455236853842 rfl (by decide) (by unfold Allows; decide)
private theorem udivided226:Covers divided 106 35 126 42:=
  byIndex 38 udivided224 udivided225
private theorem udivided227:Covers divided 85 35 126 42:=
  byTotal 105 udivided219 udivided226
private theorem udivided228:Covers divided 85 43 105 46:=
  extraCheck 307273803743928206 rfl (by decide) (by unfold Allows; decide)
private theorem udivided229:Covers divided 85 47 105 50:=
  extraCheck 355724549301510649 rfl (by decide) (by unfold Allows; decide)
private theorem udivided230:Covers divided 85 43 105 50:=
  byIndex 46 udivided228 udivided229
private theorem udivided231:Covers divided 106 43 116 46:=
  extraCheck 337608083086085370 rfl (by decide) (by unfold Allows; decide)
private theorem udivided232:Covers divided 117 43 126 44:=
  extraCheck 322347937388595075 rfl (by decide) (by unfold Allows; decide)
private theorem udivided233:Covers divided 117 45 126 46:=
  empty_tile (by decide)
private theorem udivided234:Covers divided 117 43 126 46:=
  byIndex 44 udivided232 udivided233
private theorem udivided235:Covers divided 106 43 126 46:=
  byTotal 116 udivided231 udivided234
private theorem udivided236:Covers divided 106 47 126 50:=
  empty_tile (by decide)
private theorem udivided237:Covers divided 106 43 126 50:=
  byIndex 46 udivided235 udivided236
private theorem udivided238:Covers divided 85 43 126 50:=
  byTotal 105 udivided230 udivided237
private theorem udivided239:Covers divided 85 35 126 50:=
  byIndex 42 udivided227 udivided238
private theorem udivided240:Covers divided 127 35 147 38:=
  extraCheck 274179184958663538 rfl (by decide) (by unfold Allows; decide)
private theorem udivided241:Covers divided 127 39 132 40:=
  extraCheck 285379916364299070 rfl (by decide) (by unfold Allows; decide)
private theorem udivided242:Covers divided 127 41 132 42:=
  extraCheck 326452068801190043 rfl (by decide) (by unfold Allows; decide)
private theorem udivided243:Covers divided 127 39 132 42:=
  byIndex 40 udivided241 udivided242
private theorem udivided244:Covers divided 133 39 137 40:=
  extraCheck 295759595522147942 rfl (by decide) (by unfold Allows; decide)
private theorem udivided245:Covers divided 133 41 137 42:=
  empty_tile (by decide)
private theorem udivided246:Covers divided 133 39 137 42:=
  byIndex 40 udivided244 udivided245
private theorem udivided247:Covers divided 127 39 137 42:=
  byTotal 132 udivided243 udivided246
private theorem udivided248:Covers divided 138 39 147 40:=
  extraCheck 316518953837845686 rfl (by decide) (by unfold Allows; decide)
private theorem udivided249:Covers divided 138 41 147 42:=
  empty_tile (by decide)
private theorem udivided250:Covers divided 138 39 147 42:=
  byIndex 40 udivided248 udivided249
private theorem udivided251:Covers divided 127 39 147 42:=
  byTotal 137 udivided247 udivided250
private theorem udivided252:Covers divided 127 35 147 42:=
  byIndex 38 udivided240 udivided251
private theorem udivided253:Covers divided 148 35 157 38:=
  extraCheck 292213089503197973 rfl (by decide) (by unfold Allows; decide)
private theorem udivided254:Covers divided 158 35 162 36:=
  extraCheck 290360910282254334 rfl (by decide) (by unfold Allows; decide)
private theorem udivided255:Covers divided 163 35 167 36:=
  empty_tile (by decide)
private theorem udivided256:Covers divided 158 35 167 36:=
  byTotal 162 udivided254 udivided255
private theorem udivided257:Covers divided 158 37 167 38:=
  empty_tile (by decide)
private theorem udivided258:Covers divided 158 35 167 38:=
  byIndex 36 udivided256 udivided257
private theorem udivided259:Covers divided 148 35 167 38:=
  byTotal 157 udivided253 udivided258
private theorem udivided260:Covers divided 148 39 167 42:=
  empty_tile (by decide)
private theorem udivided261:Covers divided 148 35 167 42:=
  byIndex 38 udivided259 udivided260
private theorem udivided262:Covers divided 127 35 167 42:=
  byTotal 147 udivided252 udivided261
private theorem udivided263:Covers divided 127 43 167 50:=
  empty_tile (by decide)
private theorem udivided264:Covers divided 127 35 167 50:=
  byIndex 42 udivided262 udivided263
private theorem udivided265:Covers divided 85 35 167 50:=
  byTotal 126 udivided239 udivided264
private theorem udivided266:Covers divided 85 51 167 66:=
  empty_tile (by decide)
private theorem udivided267:Covers divided 85 35 167 66:=
  byIndex 50 udivided265 udivided266
private theorem udivided268:Covers divided 1 35 167 66:=
  byTotal 84 udivided212 udivided267
private theorem udivided269:Covers divided 1 3 167 66:=
  byIndex 34 udivided175 udivided268
private theorem udivided270:Covers divided 168 3 209 10:=
  checked 187 36949073734670722 rfl (by decide) (by unfold Allows; decide)
private theorem udivided271:Covers divided 168 11 188 18:=
  checked 207 112636326590143564 rfl (by decide) (by unfold Allows; decide)
private theorem udivided272:Covers divided 189 11 209 18:=
  checked 215 120359783818992774 rfl (by decide) (by unfold Allows; decide)
private theorem udivided273:Covers divided 168 11 209 18:=
  byTotal 188 udivided271 udivided272
private theorem udivided274:Covers divided 168 3 209 18:=
  byIndex 10 udivided270 udivided273
private theorem udivided275:Covers divided 210 3 251 10:=
  checked 208 39807662048439489 rfl (by decide) (by unfold Allows; decide)
private theorem udivided276:Covers divided 210 11 230 18:=
  checked 222 128103825182025795 rfl (by decide) (by unfold Allows; decide)
private theorem udivided277:Covers divided 231 11 251 14:=
  checked 227 67124704971277245 rfl (by decide) (by unfold Allows; decide)
private theorem udivided278:Covers divided 231 15 251 18:=
  extraCheck 110047486547125288 rfl (by decide) (by unfold Allows; decide)
private theorem udivided279:Covers divided 231 11 251 18:=
  byIndex 14 udivided277 udivided278
private theorem udivided280:Covers divided 210 11 251 18:=
  byTotal 230 udivided276 udivided279
private theorem udivided281:Covers divided 210 3 251 18:=
  byIndex 10 udivided275 udivided280
private theorem udivided282:Covers divided 168 3 251 18:=
  byTotal 209 udivided274 udivided281
private theorem udivided283:Covers divided 168 19 188 22:=
  checked 221 148386371193860235 rfl (by decide) (by unfold Allows; decide)
private theorem udivided284:Covers divided 168 23 188 26:=
  checked 227 193473463786135382 rfl (by decide) (by unfold Allows; decide)
private theorem udivided285:Covers divided 168 19 188 26:=
  byIndex 22 udivided283 udivided284
private theorem udivided286:Covers divided 189 19 209 22:=
  checked 227 160322719736287036 rfl (by decide) (by unfold Allows; decide)
private theorem udivided287:Covers divided 189 23 209 26:=
  extraCheck 173021839840195667 rfl (by decide) (by unfold Allows; decide)
private theorem udivided288:Covers divided 189 19 209 26:=
  byIndex 22 udivided286 udivided287
private theorem udivided289:Covers divided 168 19 209 26:=
  byTotal 188 udivided285 udivided288
private theorem udivided290:Covers divided 168 27 188 30:=
  extraCheck 231891378283350407 rfl (by decide) (by unfold Allows; decide)
private theorem udivided291:Covers divided 168 31 173 34:=
  extraCheck 264645195081807939 rfl (by decide) (by unfold Allows; decide)
private theorem udivided292:Covers divided 174 31 178 34:=
  extraCheck 272099357372271360 rfl (by decide) (by unfold Allows; decide)
private theorem udivided293:Covers divided 168 31 178 34:=
  byTotal 173 udivided291 udivided292
private theorem udivided294:Covers divided 179 31 188 32:=
  extraCheck 242253581220562530 rfl (by decide) (by unfold Allows; decide)
private theorem udivided295:Covers divided 179 33 188 34:=
  empty_tile (by decide)
private theorem udivided296:Covers divided 179 31 188 34:=
  byIndex 32 udivided294 udivided295
private theorem udivided297:Covers divided 168 31 188 34:=
  byTotal 178 udivided293 udivided296
private theorem udivided298:Covers divided 168 27 188 34:=
  byIndex 30 udivided290 udivided297
private theorem udivided299:Covers divided 189 27 199 30:=
  extraCheck 245177156499986534 rfl (by decide) (by unfold Allows; decide)
private theorem udivided300:Covers divided 200 27 209 30:=
  empty_tile (by decide)
private theorem udivided301:Covers divided 189 27 209 30:=
  byTotal 199 udivided299 udivided300
private theorem udivided302:Covers divided 189 31 209 34:=
  empty_tile (by decide)
private theorem udivided303:Covers divided 189 27 209 34:=
  byIndex 30 udivided301 udivided302
private theorem udivided304:Covers divided 168 27 209 34:=
  byTotal 188 udivided298 udivided303
private theorem udivided305:Covers divided 168 19 209 34:=
  byIndex 26 udivided289 udivided304
private theorem udivided306:Covers divided 210 19 230 26:=
  extraCheck 190151392313145560 rfl (by decide) (by unfold Allows; decide)
private theorem udivided307:Covers divided 231 19 251 22:=
  extraCheck 154821618065690019 rfl (by decide) (by unfold Allows; decide)
private theorem udivided308:Covers divided 231 23 251 26:=
  empty_tile (by decide)
private theorem udivided309:Covers divided 231 19 251 26:=
  byIndex 22 udivided307 udivided308
private theorem udivided310:Covers divided 210 19 251 26:=
  byTotal 230 udivided306 udivided309
private theorem udivided311:Covers divided 210 27 251 34:=
  empty_tile (by decide)
private theorem udivided312:Covers divided 210 19 251 34:=
  byIndex 26 udivided310 udivided311
private theorem udivided313:Covers divided 168 19 251 34:=
  byTotal 209 udivided305 udivided312
private theorem udivided314:Covers divided 168 3 251 34:=
  byIndex 18 udivided282 udivided313
private theorem udivided315:Covers divided 252 3 293 10:=
  checked 222 43481789372971589 rfl (by decide) (by unfold Allows; decide)
private theorem udivided316:Covers divided 252 11 293 18:=
  extraCheck 128309814210702129 rfl (by decide) (by unfold Allows; decide)
private theorem udivided317:Covers divided 252 3 293 18:=
  byIndex 10 udivided315 udivided316
private theorem udivided318:Covers divided 294 3 334 10:=
  extraCheck 39036064227078679 rfl (by decide) (by unfold Allows; decide)
private theorem udivided319:Covers divided 294 11 334 18:=
  empty_tile (by decide)
private theorem udivided320:Covers divided 294 3 334 18:=
  byIndex 10 udivided318 udivided319
private theorem udivided321:Covers divided 252 3 334 18:=
  byTotal 293 udivided317 udivided320
private theorem udivided322:Covers divided 252 19 334 34:=
  empty_tile (by decide)
private theorem udivided323:Covers divided 252 3 334 34:=
  byIndex 18 udivided321 udivided322
private theorem udivided324:Covers divided 168 3 334 34:=
  byTotal 251 udivided314 udivided323
private theorem udivided325:Covers divided 168 35 334 66:=
  empty_tile (by decide)
private theorem udivided326:Covers divided 168 3 334 66:=
  byIndex 34 udivided324 udivided325
private theorem udivided327:Covers divided 1 3 334 66:=
  byTotal 167 udivided269 udivided326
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
  ⟨udivided327,ldivided9⟩

private theorem uboosted1:Covers boosted 1 3 10 6:=
  checked 14 12446248760298632 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted2:Covers boosted 11 3 20 4:=
  checked 14 5965274086739890 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted3:Covers boosted 11 5 20 6:=
  checked 75 3696702350054163 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted4:Covers boosted 11 3 20 6:=
  byIndex 4 uboosted2 uboosted3
private theorem uboosted5:Covers boosted 1 3 20 6:=
  byTotal 10 uboosted1 uboosted4
private theorem uboosted6:Covers boosted 1 7 20 10:=
  checked 75 9142017341487598 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted7:Covers boosted 1 3 20 10:=
  byIndex 6 uboosted5 uboosted6
private theorem uboosted8:Covers boosted 21 3 39 10:=
  checked 75 17513675364763156 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted9:Covers boosted 1 3 39 10:=
  byTotal 20 uboosted7 uboosted8
private theorem uboosted10:Covers boosted 1 11 39 17:=
  checked 155 23409517836980076 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted11:Covers boosted 1 3 39 17:=
  byIndex 10 uboosted9 uboosted10
private theorem uboosted12:Covers boosted 40 3 77 10:=
  checked 153 16002296092915604 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted13:Covers boosted 40 11 77 17:=
  checked 214 31829277351679273 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted14:Covers boosted 40 3 77 17:=
  byIndex 10 uboosted12 uboosted13
private theorem uboosted15:Covers boosted 1 3 77 17:=
  byTotal 39 uboosted11 uboosted14
private theorem uboosted16:Covers boosted 1 18 39 32:=
  checked 211 69077593438722710 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted17:Covers boosted 40 18 77 25:=
  checked 237 70330349614663915 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted18:Covers boosted 40 26 77 32:=
  checked 252 106029319021983858 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted19:Covers boosted 40 18 77 32:=
  byIndex 25 uboosted17 uboosted18
private theorem uboosted20:Covers boosted 1 18 77 32:=
  byTotal 39 uboosted16 uboosted19
private theorem uboosted21:Covers boosted 1 3 77 32:=
  byIndex 17 uboosted15 uboosted20
private theorem uboosted22:Covers boosted 78 3 115 10:=
  checked 213 16640654033073822 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted23:Covers boosted 78 11 115 17:=
  checked 239 41734186257201506 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted24:Covers boosted 78 3 115 17:=
  byIndex 10 uboosted22 uboosted23
private theorem uboosted25:Covers boosted 116 3 134 10:=
  checked 238 17146605984719653 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted26:Covers boosted 135 3 153 6:=
  checked 246 7785149145383893 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted27:Covers boosted 135 7 153 10:=
  checked 252 18362987097905469 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted28:Covers boosted 135 3 153 10:=
  byIndex 6 uboosted26 uboosted27
private theorem uboosted29:Covers boosted 116 3 153 10:=
  byTotal 134 uboosted25 uboosted28
private theorem uboosted30:Covers boosted 116 11 153 17:=
  checked 252 52122304955877892 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted31:Covers boosted 116 3 153 17:=
  byIndex 10 uboosted29 uboosted30
private theorem uboosted32:Covers boosted 78 3 153 17:=
  byTotal 115 uboosted24 uboosted31
private theorem uboosted33:Covers boosted 78 18 115 25:=
  checked 251 97010091036626303 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted34:Covers boosted 78 26 115 32:=
  checked 261 149100548405030259 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted35:Covers boosted 78 18 115 32:=
  byIndex 25 uboosted33 uboosted34
private theorem uboosted36:Covers boosted 116 18 134 25:=
  checked 260 108200287169522319 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted37:Covers boosted 135 18 153 21:=
  checked 264 89787313378050996 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted38:Covers boosted 135 22 153 25:=
  checked 266 120014897769806429 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted39:Covers boosted 135 18 153 25:=
  byIndex 21 uboosted37 uboosted38
private theorem uboosted40:Covers boosted 116 18 153 25:=
  byTotal 134 uboosted36 uboosted39
private theorem uboosted41:Covers boosted 116 26 134 29:=
  checked 267 136409568542313708 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted42:Covers boosted 116 30 134 32:=
  checked 269 166970373799052712 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted43:Covers boosted 116 26 134 32:=
  byIndex 29 uboosted41 uboosted42
private theorem uboosted44:Covers boosted 135 26 153 29:=
  checked 269 153804947245181373 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted45:Covers boosted 135 30 144 32:=
  checked 271 177484235860683136 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted46:Covers boosted 145 30 149 32:=
  checked 272 182675526798433069 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted47:Covers boosted 150 30 153 31:=
  checked 273 182622313842843416 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted48:Covers boosted 150 32 153 32:=
  empty_tile (by decide)
private theorem uboosted49:Covers boosted 150 30 153 32:=
  byIndex 31 uboosted47 uboosted48
private theorem uboosted50:Covers boosted 145 30 153 32:=
  byTotal 149 uboosted46 uboosted49
private theorem uboosted51:Covers boosted 135 30 153 32:=
  byTotal 144 uboosted45 uboosted50
private theorem uboosted52:Covers boosted 135 26 153 32:=
  byIndex 29 uboosted44 uboosted51
private theorem uboosted53:Covers boosted 116 26 153 32:=
  byTotal 134 uboosted43 uboosted52
private theorem uboosted54:Covers boosted 116 18 153 32:=
  byIndex 25 uboosted40 uboosted53
private theorem uboosted55:Covers boosted 78 18 153 32:=
  byTotal 115 uboosted35 uboosted54
private theorem uboosted56:Covers boosted 78 3 153 32:=
  byIndex 17 uboosted32 uboosted55
private theorem uboosted57:Covers boosted 1 3 153 32:=
  byTotal 77 uboosted21 uboosted56
private theorem uboosted58:Covers boosted 1 33 39 47:=
  checked 251 161322268320995273 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted59:Covers boosted 40 33 77 40:=
  checked 260 172245358411170305 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted60:Covers boosted 40 41 77 47:=
  checked 266 229856874252504069 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted61:Covers boosted 40 33 77 47:=
  byIndex 40 uboosted59 uboosted60
private theorem uboosted62:Covers boosted 1 33 77 47:=
  byTotal 39 uboosted58 uboosted61
private theorem uboosted63:Covers boosted 1 48 10 54:=
  empty_tile (by decide)
private theorem uboosted64:Covers boosted 11 48 20 54:=
  checked 267 248702315545627031 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted65:Covers boosted 1 48 20 54:=
  byTotal 10 uboosted63 uboosted64
private theorem uboosted66:Covers boosted 21 48 39 54:=
  checked 268 247704194436792641 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted67:Covers boosted 1 48 39 54:=
  byTotal 20 uboosted65 uboosted66
private theorem uboosted68:Covers boosted 1 55 10 61:=
  empty_tile (by decide)
private theorem uboosted69:Covers boosted 11 55 20 56:=
  checked 271 253807324096164472 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted70:Covers boosted 11 57 20 58:=
  checked 272 291406714429892921 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted71:Covers boosted 11 55 20 58:=
  byIndex 56 uboosted69 uboosted70
private theorem uboosted72:Covers boosted 11 59 20 61:=
  empty_tile (by decide)
private theorem uboosted73:Covers boosted 11 55 20 61:=
  byIndex 58 uboosted71 uboosted72
private theorem uboosted74:Covers boosted 1 55 20 61:=
  byTotal 10 uboosted68 uboosted73
private theorem uboosted75:Covers boosted 21 55 39 58:=
  checked 272 291406714429892921 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted76:Covers boosted 21 59 39 61:=
  empty_tile (by decide)
private theorem uboosted77:Covers boosted 21 55 39 61:=
  byIndex 58 uboosted75 uboosted76
private theorem uboosted78:Covers boosted 1 55 39 61:=
  byTotal 20 uboosted74 uboosted77
private theorem uboosted79:Covers boosted 1 48 39 61:=
  byIndex 54 uboosted67 uboosted78
private theorem uboosted80:Covers boosted 40 48 58 54:=
  checked 271 251320227281524970 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted81:Covers boosted 59 48 77 51:=
  checked 272 283472912445578705 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted82:Covers boosted 59 52 77 54:=
  empty_tile (by decide)
private theorem uboosted83:Covers boosted 59 48 77 54:=
  byIndex 51 uboosted81 uboosted82
private theorem uboosted84:Covers boosted 40 48 77 54:=
  byTotal 58 uboosted80 uboosted83
private theorem uboosted85:Covers boosted 40 55 77 61:=
  empty_tile (by decide)
private theorem uboosted86:Covers boosted 40 48 77 61:=
  byIndex 54 uboosted84 uboosted85
private theorem uboosted87:Covers boosted 1 48 77 61:=
  byTotal 39 uboosted79 uboosted86
private theorem uboosted88:Covers boosted 1 33 77 61:=
  byIndex 47 uboosted62 uboosted87
private theorem uboosted89:Covers boosted 78 33 96 36:=
  checked 266 171409587718409753 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted90:Covers boosted 78 37 96 40:=
  checked 269 203408509573756143 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted91:Covers boosted 78 33 96 40:=
  byIndex 36 uboosted89 uboosted90
private theorem uboosted92:Covers boosted 97 33 115 36:=
  checked 269 200683368217818262 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted93:Covers boosted 97 37 106 40:=
  checked 271 221307490619608328 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted94:Covers boosted 107 37 115 38:=
  checked 272 205763833798632633 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted95:Covers boosted 107 39 115 40:=
  checked 273 236971896121655979 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted96:Covers boosted 107 37 115 40:=
  byIndex 38 uboosted94 uboosted95
private theorem uboosted97:Covers boosted 97 37 115 40:=
  byTotal 106 uboosted93 uboosted96
private theorem uboosted98:Covers boosted 97 33 115 40:=
  byIndex 36 uboosted92 uboosted97
private theorem uboosted99:Covers boosted 78 33 115 40:=
  byTotal 96 uboosted91 uboosted98
private theorem uboosted100:Covers boosted 78 41 96 44:=
  checked 271 238896203901691944 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted101:Covers boosted 78 45 96 47:=
  checked 273 273082377164135075 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted102:Covers boosted 78 41 96 47:=
  byIndex 44 uboosted100 uboosted101
private theorem uboosted103:Covers boosted 97 41 101 42:=
  checked 273 240490134417739427 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted104:Covers boosted 102 41 106 42:=
  empty_tile (by decide)
private theorem uboosted105:Covers boosted 97 41 106 42:=
  byTotal 101 uboosted103 uboosted104
private theorem uboosted106:Covers boosted 97 43 106 44:=
  empty_tile (by decide)
private theorem uboosted107:Covers boosted 97 41 106 44:=
  byIndex 42 uboosted105 uboosted106
private theorem uboosted108:Covers boosted 107 41 115 44:=
  empty_tile (by decide)
private theorem uboosted109:Covers boosted 97 41 115 44:=
  byTotal 106 uboosted107 uboosted108
private theorem uboosted110:Covers boosted 97 45 115 47:=
  empty_tile (by decide)
private theorem uboosted111:Covers boosted 97 41 115 47:=
  byIndex 44 uboosted109 uboosted110
private theorem uboosted112:Covers boosted 78 41 115 47:=
  byTotal 96 uboosted102 uboosted111
private theorem uboosted113:Covers boosted 78 33 115 47:=
  byIndex 40 uboosted99 uboosted112
private theorem uboosted114:Covers boosted 116 33 125 34:=
  checked 271 183892471175880141 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted115:Covers boosted 116 35 120 36:=
  checked 272 206397989628072151 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted116:Covers boosted 121 35 123 36:=
  checked 272 211290697889497233 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted117:Covers boosted 124 35 125 35:=
  checked 272 186842135176500208 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted118:Covers boosted 124 36 125 36:=
  checked 273 213684421054248186 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted119:Covers boosted 124 35 125 36:=
  byIndex 35 uboosted117 uboosted118
private theorem uboosted120:Covers boosted 121 35 125 36:=
  byTotal 123 uboosted116 uboosted119
private theorem uboosted121:Covers boosted 116 35 125 36:=
  byTotal 120 uboosted115 uboosted120
private theorem uboosted122:Covers boosted 116 33 125 36:=
  byIndex 34 uboosted114 uboosted121
private theorem uboosted123:Covers boosted 126 33 134 34:=
  checked 272 195727724942234660 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted124:Covers boosted 126 35 128 35:=
  checked 273 190345118685492681 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted125:Covers boosted 126 36 128 36:=
  empty_tile (by decide)
private theorem uboosted126:Covers boosted 126 35 128 36:=
  byIndex 35 uboosted124 uboosted125
private theorem uboosted127:Covers boosted 129 35 130 35:=
  checked 273 193184781284877781 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted128:Covers boosted 129 36 130 36:=
  empty_tile (by decide)
private theorem uboosted129:Covers boosted 129 35 130 36:=
  byIndex 35 uboosted127 uboosted128
private theorem uboosted130:Covers boosted 126 35 130 36:=
  byTotal 128 uboosted126 uboosted129
private theorem uboosted131:Covers boosted 131 35 134 36:=
  empty_tile (by decide)
private theorem uboosted132:Covers boosted 126 35 134 36:=
  byTotal 130 uboosted130 uboosted131
private theorem uboosted133:Covers boosted 126 33 134 36:=
  byIndex 34 uboosted123 uboosted132
private theorem uboosted134:Covers boosted 116 33 134 36:=
  byTotal 125 uboosted122 uboosted133
private theorem uboosted135:Covers boosted 116 37 125 38:=
  checked 273 221774990372960967 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted136:Covers boosted 116 39 125 40:=
  empty_tile (by decide)
private theorem uboosted137:Covers boosted 116 37 125 40:=
  byIndex 38 uboosted135 uboosted136
private theorem uboosted138:Covers boosted 126 37 134 40:=
  empty_tile (by decide)
private theorem uboosted139:Covers boosted 116 37 134 40:=
  byTotal 125 uboosted137 uboosted138
private theorem uboosted140:Covers boosted 116 33 134 40:=
  byIndex 36 uboosted134 uboosted139
private theorem uboosted141:Covers boosted 135 33 137 34:=
  checked 273 199111476991825052 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted142:Covers boosted 138 33 139 33:=
  checked 273 197828968856304493 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted143:Covers boosted 138 34 139 34:=
  empty_tile (by decide)
private theorem uboosted144:Covers boosted 138 33 139 34:=
  byIndex 33 uboosted142 uboosted143
private theorem uboosted145:Covers boosted 135 33 139 34:=
  byTotal 137 uboosted141 uboosted144
private theorem uboosted146:Covers boosted 140 33 141 33:=
  checked 273 200558584111684515 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted147:Covers boosted 142 33 142 33:=
  empty_tile (by decide)
private theorem uboosted148:Covers boosted 140 33 142 33:=
  byTotal 141 uboosted146 uboosted147
private theorem uboosted149:Covers boosted 140 34 142 34:=
  empty_tile (by decide)
private theorem uboosted150:Covers boosted 140 33 142 34:=
  byIndex 33 uboosted148 uboosted149
private theorem uboosted151:Covers boosted 143 33 144 34:=
  empty_tile (by decide)
private theorem uboosted152:Covers boosted 140 33 144 34:=
  byTotal 142 uboosted150 uboosted151
private theorem uboosted153:Covers boosted 135 33 144 34:=
  byTotal 139 uboosted145 uboosted152
private theorem uboosted154:Covers boosted 135 35 144 36:=
  empty_tile (by decide)
private theorem uboosted155:Covers boosted 135 33 144 36:=
  byIndex 34 uboosted153 uboosted154
private theorem uboosted156:Covers boosted 145 33 153 36:=
  empty_tile (by decide)
private theorem uboosted157:Covers boosted 135 33 153 36:=
  byTotal 144 uboosted155 uboosted156
private theorem uboosted158:Covers boosted 135 37 153 40:=
  empty_tile (by decide)
private theorem uboosted159:Covers boosted 135 33 153 40:=
  byIndex 36 uboosted157 uboosted158
private theorem uboosted160:Covers boosted 116 33 153 40:=
  byTotal 134 uboosted140 uboosted159
private theorem uboosted161:Covers boosted 116 41 153 47:=
  empty_tile (by decide)
private theorem uboosted162:Covers boosted 116 33 153 47:=
  byIndex 40 uboosted160 uboosted161
private theorem uboosted163:Covers boosted 78 33 153 47:=
  byTotal 115 uboosted113 uboosted162
private theorem uboosted164:Covers boosted 78 48 153 61:=
  empty_tile (by decide)
private theorem uboosted165:Covers boosted 78 33 153 61:=
  byIndex 47 uboosted163 uboosted164
private theorem uboosted166:Covers boosted 1 33 153 61:=
  byTotal 77 uboosted88 uboosted165
private theorem uboosted167:Covers boosted 1 3 153 61:=
  byIndex 32 uboosted57 uboosted166
private theorem uboosted168:Covers boosted 154 3 172 6:=
  checked 252 8518957622660541 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted169:Covers boosted 154 7 172 10:=
  checked 257 20183745269537017 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted170:Covers boosted 154 3 172 10:=
  byIndex 6 uboosted168 uboosted169
private theorem uboosted171:Covers boosted 173 3 191 6:=
  checked 256 9293911170019733 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted172:Covers boosted 173 7 191 10:=
  checked 261 22019112953072108 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted173:Covers boosted 173 3 191 10:=
  byIndex 6 uboosted171 uboosted172
private theorem uboosted174:Covers boosted 154 3 191 10:=
  byTotal 172 uboosted170 uboosted173
private theorem uboosted175:Covers boosted 154 11 191 17:=
  checked 261 62401781357300361 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted176:Covers boosted 154 3 191 17:=
  byIndex 10 uboosted174 uboosted175
private theorem uboosted177:Covers boosted 192 3 210 6:=
  checked 260 10041925412019049 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted178:Covers boosted 192 7 210 10:=
  checked 264 23892031464863389 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted179:Covers boosted 192 3 210 10:=
  byIndex 6 uboosted177 uboosted178
private theorem uboosted180:Covers boosted 211 3 229 6:=
  checked 264 10764238937410668 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted181:Covers boosted 211 7 229 10:=
  checked 267 25717407172142154 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted182:Covers boosted 211 3 229 10:=
  byIndex 6 uboosted180 uboosted181
private theorem uboosted183:Covers boosted 192 3 229 10:=
  byTotal 210 uboosted179 uboosted182
private theorem uboosted184:Covers boosted 192 11 210 17:=
  checked 267 66825260630581466 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted185:Covers boosted 211 11 229 14:=
  checked 269 47020718048653300 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted186:Covers boosted 211 15 229 17:=
  checked 271 71609126479086829 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted187:Covers boosted 211 11 229 17:=
  byIndex 14 uboosted185 uboosted186
private theorem uboosted188:Covers boosted 192 11 229 17:=
  byTotal 210 uboosted184 uboosted187
private theorem uboosted189:Covers boosted 192 3 229 17:=
  byIndex 10 uboosted183 uboosted188
private theorem uboosted190:Covers boosted 154 3 229 17:=
  byTotal 191 uboosted176 uboosted189
private theorem uboosted191:Covers boosted 154 18 172 21:=
  checked 266 99850161431396545 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted192:Covers boosted 154 22 172 25:=
  checked 269 132862324122405591 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted193:Covers boosted 154 18 172 25:=
  byIndex 21 uboosted191 uboosted192
private theorem uboosted194:Covers boosted 173 18 191 21:=
  checked 269 109290693642324722 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted195:Covers boosted 173 22 182 23:=
  checked 271 109974524159938672 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted196:Covers boosted 173 24 182 25:=
  checked 272 138684963377449949 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted197:Covers boosted 173 22 182 25:=
  byIndex 23 uboosted195 uboosted196
private theorem uboosted198:Covers boosted 183 22 191 23:=
  checked 272 114836035577365176 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted199:Covers boosted 183 24 191 25:=
  checked 273 144797336512554869 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted200:Covers boosted 183 22 191 25:=
  byIndex 23 uboosted198 uboosted199
private theorem uboosted201:Covers boosted 173 22 191 25:=
  byTotal 182 uboosted197 uboosted200
private theorem uboosted202:Covers boosted 173 18 191 25:=
  byIndex 21 uboosted194 uboosted201
private theorem uboosted203:Covers boosted 154 18 191 25:=
  byTotal 172 uboosted193 uboosted202
private theorem uboosted204:Covers boosted 154 26 163 27:=
  checked 271 154501933181433181 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted205:Covers boosted 154 28 163 29:=
  checked 272 161550736743442790 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted206:Covers boosted 154 26 163 29:=
  byIndex 27 uboosted204 uboosted205
private theorem uboosted207:Covers boosted 164 26 166 27:=
  checked 272 156623672771795298 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted208:Covers boosted 167 26 168 26:=
  checked 272 131748967378727229 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted209:Covers boosted 167 27 168 27:=
  checked 273 157813869538719612 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted210:Covers boosted 167 26 168 27:=
  byIndex 26 uboosted208 uboosted209
private theorem uboosted211:Covers boosted 164 26 168 27:=
  byTotal 166 uboosted207 uboosted210
private theorem uboosted212:Covers boosted 169 26 172 26:=
  checked 272 134809116918561762 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted213:Covers boosted 169 27 172 27:=
  checked 273 161468496492021290 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted214:Covers boosted 169 26 172 27:=
  byIndex 26 uboosted212 uboosted213
private theorem uboosted215:Covers boosted 164 26 172 27:=
  byTotal 168 uboosted211 uboosted214
private theorem uboosted216:Covers boosted 164 28 172 29:=
  checked 273 169521740903906946 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted217:Covers boosted 164 26 172 29:=
  byIndex 27 uboosted215 uboosted216
private theorem uboosted218:Covers boosted 154 26 172 29:=
  byTotal 163 uboosted206 uboosted217
private theorem uboosted219:Covers boosted 154 30 156 30:=
  checked 273 181982746255658688 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted220:Covers boosted 154 31 156 31:=
  empty_tile (by decide)
private theorem uboosted221:Covers boosted 154 30 156 31:=
  byIndex 30 uboosted219 uboosted220
private theorem uboosted222:Covers boosted 157 30 158 31:=
  empty_tile (by decide)
private theorem uboosted223:Covers boosted 154 30 158 31:=
  byTotal 156 uboosted221 uboosted222
private theorem uboosted224:Covers boosted 154 32 158 32:=
  empty_tile (by decide)
private theorem uboosted225:Covers boosted 154 30 158 32:=
  byIndex 31 uboosted223 uboosted224
private theorem uboosted226:Covers boosted 159 30 163 32:=
  empty_tile (by decide)
private theorem uboosted227:Covers boosted 154 30 163 32:=
  byTotal 158 uboosted225 uboosted226
private theorem uboosted228:Covers boosted 164 30 172 32:=
  empty_tile (by decide)
private theorem uboosted229:Covers boosted 154 30 172 32:=
  byTotal 163 uboosted227 uboosted228
private theorem uboosted230:Covers boosted 154 26 172 32:=
  byIndex 29 uboosted218 uboosted229
private theorem uboosted231:Covers boosted 173 26 175 26:=
  checked 273 136546060900067158 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted232:Covers boosted 173 27 175 27:=
  empty_tile (by decide)
private theorem uboosted233:Covers boosted 173 26 175 27:=
  byIndex 26 uboosted231 uboosted232
private theorem uboosted234:Covers boosted 176 26 177 27:=
  empty_tile (by decide)
private theorem uboosted235:Covers boosted 173 26 177 27:=
  byTotal 175 uboosted233 uboosted234
private theorem uboosted236:Covers boosted 178 26 182 27:=
  empty_tile (by decide)
private theorem uboosted237:Covers boosted 173 26 182 27:=
  byTotal 177 uboosted235 uboosted236
private theorem uboosted238:Covers boosted 173 28 182 29:=
  empty_tile (by decide)
private theorem uboosted239:Covers boosted 173 26 182 29:=
  byIndex 27 uboosted237 uboosted238
private theorem uboosted240:Covers boosted 183 26 191 29:=
  empty_tile (by decide)
private theorem uboosted241:Covers boosted 173 26 191 29:=
  byTotal 182 uboosted239 uboosted240
private theorem uboosted242:Covers boosted 173 30 191 32:=
  empty_tile (by decide)
private theorem uboosted243:Covers boosted 173 26 191 32:=
  byIndex 29 uboosted241 uboosted242
private theorem uboosted244:Covers boosted 154 26 191 32:=
  byTotal 172 uboosted230 uboosted243
private theorem uboosted245:Covers boosted 154 18 191 32:=
  byIndex 25 uboosted203 uboosted244
private theorem uboosted246:Covers boosted 192 18 201 19:=
  checked 271 86583293847054071 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted247:Covers boosted 192 20 201 21:=
  checked 272 113500546170880332 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted248:Covers boosted 192 18 201 21:=
  byIndex 19 uboosted246 uboosted247
private theorem uboosted249:Covers boosted 202 18 210 19:=
  checked 272 90034277885223331 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted250:Covers boosted 202 20 210 21:=
  checked 273 118012296379757274 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted251:Covers boosted 202 18 210 21:=
  byIndex 19 uboosted249 uboosted250
private theorem uboosted252:Covers boosted 192 18 210 21:=
  byTotal 201 uboosted248 uboosted251
private theorem uboosted253:Covers boosted 192 22 201 23:=
  checked 273 120245068127583683 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted254:Covers boosted 192 24 201 25:=
  empty_tile (by decide)
private theorem uboosted255:Covers boosted 192 22 201 25:=
  byIndex 23 uboosted253 uboosted254
private theorem uboosted256:Covers boosted 202 22 210 25:=
  empty_tile (by decide)
private theorem uboosted257:Covers boosted 192 22 210 25:=
  byTotal 201 uboosted255 uboosted256
private theorem uboosted258:Covers boosted 192 18 210 25:=
  byIndex 21 uboosted252 uboosted257
private theorem uboosted259:Covers boosted 211 18 220 19:=
  checked 273 93877798104771336 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted260:Covers boosted 211 20 220 21:=
  empty_tile (by decide)
private theorem uboosted261:Covers boosted 211 18 220 21:=
  byIndex 19 uboosted259 uboosted260
private theorem uboosted262:Covers boosted 221 18 229 21:=
  empty_tile (by decide)
private theorem uboosted263:Covers boosted 211 18 229 21:=
  byTotal 220 uboosted261 uboosted262
private theorem uboosted264:Covers boosted 211 22 229 25:=
  empty_tile (by decide)
private theorem uboosted265:Covers boosted 211 18 229 25:=
  byIndex 21 uboosted263 uboosted264
private theorem uboosted266:Covers boosted 192 18 229 25:=
  byTotal 210 uboosted258 uboosted265
private theorem uboosted267:Covers boosted 192 26 229 32:=
  empty_tile (by decide)
private theorem uboosted268:Covers boosted 192 18 229 32:=
  byIndex 25 uboosted266 uboosted267
private theorem uboosted269:Covers boosted 154 18 229 32:=
  byTotal 191 uboosted245 uboosted268
private theorem uboosted270:Covers boosted 154 3 229 32:=
  byIndex 17 uboosted190 uboosted269
private theorem uboosted271:Covers boosted 230 3 248 6:=
  checked 266 11558070277836768 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted272:Covers boosted 230 7 248 10:=
  checked 269 27610811507952216 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted273:Covers boosted 230 3 248 10:=
  byIndex 6 uboosted271 uboosted272
private theorem uboosted274:Covers boosted 249 3 267 6:=
  checked 269 12287432573030887 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted275:Covers boosted 249 7 267 10:=
  checked 271 29472687944917957 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted276:Covers boosted 249 3 267 10:=
  byIndex 6 uboosted274 uboosted275
private theorem uboosted277:Covers boosted 230 3 267 10:=
  byTotal 248 uboosted273 uboosted276
private theorem uboosted278:Covers boosted 230 11 248 14:=
  checked 271 50474589365947419 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted279:Covers boosted 230 15 248 17:=
  checked 273 76857445202531070 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted280:Covers boosted 230 11 248 17:=
  byIndex 14 uboosted278 uboosted279
private theorem uboosted281:Covers boosted 249 11 267 14:=
  checked 273 53871314851868283 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted282:Covers boosted 249 15 267 17:=
  empty_tile (by decide)
private theorem uboosted283:Covers boosted 249 11 267 17:=
  byIndex 14 uboosted281 uboosted282
private theorem uboosted284:Covers boosted 230 11 267 17:=
  byTotal 248 uboosted280 uboosted283
private theorem uboosted285:Covers boosted 230 3 267 17:=
  byIndex 10 uboosted277 uboosted284
private theorem uboosted286:Covers boosted 268 3 286 6:=
  checked 271 13052048283944628 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted287:Covers boosted 268 7 286 10:=
  checked 273 31303737103013696 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted288:Covers boosted 268 3 286 10:=
  byIndex 6 uboosted286 uboosted287
private theorem uboosted289:Covers boosted 287 3 305 6:=
  checked 273 13803996034143695 rfl (by decide) (by unfold Allows; decide)
private theorem uboosted290:Covers boosted 287 7 305 10:=
  empty_tile (by decide)
private theorem uboosted291:Covers boosted 287 3 305 10:=
  byIndex 6 uboosted289 uboosted290
private theorem uboosted292:Covers boosted 268 3 305 10:=
  byTotal 286 uboosted288 uboosted291
private theorem uboosted293:Covers boosted 268 11 305 17:=
  empty_tile (by decide)
private theorem uboosted294:Covers boosted 268 3 305 17:=
  byIndex 10 uboosted292 uboosted293
private theorem uboosted295:Covers boosted 230 3 305 17:=
  byTotal 267 uboosted285 uboosted294
private theorem uboosted296:Covers boosted 230 18 305 32:=
  empty_tile (by decide)
private theorem uboosted297:Covers boosted 230 3 305 32:=
  byIndex 17 uboosted295 uboosted296
private theorem uboosted298:Covers boosted 154 3 305 32:=
  byTotal 229 uboosted270 uboosted297
private theorem uboosted299:Covers boosted 154 33 305 61:=
  empty_tile (by decide)
private theorem uboosted300:Covers boosted 154 3 305 61:=
  byIndex 32 uboosted298 uboosted299
private theorem uboosted301:Covers boosted 1 3 305 61:=
  byTotal 153 uboosted167 uboosted300
private theorem lboosted1:LowCovers boosted 1 2 77 31:=
  checkedLow 6616445556807651 rfl (by unfold Allows; decide)
private theorem lboosted2:LowCovers boosted 78 2 153 16:=
  checkedLow 3808717318757341 rfl (by unfold Allows; decide)
private theorem lboosted3:LowCovers boosted 78 17 153 31:=
  checkedLow 14720909773123159 rfl (by unfold Allows; decide)
private theorem lboosted4:LowCovers boosted 78 2 153 31:=
  lowIndex 16 lboosted2 lboosted3
private theorem lboosted5:LowCovers boosted 1 2 153 31:=
  lowTotal 77 lboosted1 lboosted4
private theorem lboosted6:LowCovers boosted 1 32 153 61:=
  checkedLow 52956695552152084 rfl (by unfold Allows; decide)
private theorem lboosted7:LowCovers boosted 1 2 153 61:=
  lowIndex 31 lboosted5 lboosted6
private theorem lboosted8:LowCovers boosted 154 2 229 16:=
  checkedLow 5797406143900889 rfl (by unfold Allows; decide)
private theorem lboosted9:LowCovers boosted 154 17 229 31:=
  checkedLow 22825373989438667 rfl (by unfold Allows; decide)
private theorem lboosted10:LowCovers boosted 154 2 229 31:=
  lowIndex 16 lboosted8 lboosted9
private theorem lboosted11:LowCovers boosted 230 2 305 16:=
  checkedLow 7786094969044437 rfl (by unfold Allows; decide)
private theorem lboosted12:LowCovers boosted 230 17 305 31:=
  lowEmpty (by decide)
private theorem lboosted13:LowCovers boosted 230 2 305 31:=
  lowIndex 16 lboosted11 lboosted12
private theorem lboosted14:LowCovers boosted 154 2 305 31:=
  lowTotal 229 lboosted10 lboosted13
private theorem lboosted15:LowCovers boosted 154 32 305 61:=
  lowEmpty (by decide)
private theorem lboosted16:LowCovers boosted 154 2 305 61:=
  lowIndex 31 lboosted14 lboosted15
private theorem lboosted17:LowCovers boosted 1 2 305 61:=
  lowTotal 153 lboosted7 lboosted16

theorem boosted_cert:Certified boosted ∧ LowCertified boosted:=
  ⟨uboosted301,lboosted17⟩

private def state01:=pref 16 9 87 33 14 112059607522790750
private theorem ustate011:Covers state01 1 3 22 10:=
  checked 98 7351161486796091 rfl (by decide) (by unfold Allows; decide)
private theorem ustate012:Covers state01 23 3 44 10:=
  checked 215 5987741920875204 rfl (by decide) (by unfold Allows; decide)
private theorem ustate013:Covers state01 1 3 44 10:=
  byTotal 22 ustate011 ustate012
private theorem ustate014:Covers state01 1 11 44 18:=
  checked 242 20117705331829634 rfl (by decide) (by unfold Allows; decide)
private theorem ustate015:Covers state01 1 3 44 18:=
  byIndex 10 ustate013 ustate014
private theorem ustate016:Covers state01 45 3 87 10:=
  checked 246 9996780952907455 rfl (by decide) (by unfold Allows; decide)
private theorem ustate017:Covers state01 45 11 87 18:=
  checked 267 34368200396299571 rfl (by decide) (by unfold Allows; decide)
private theorem ustate018:Covers state01 45 3 87 18:=
  byIndex 10 ustate016 ustate017
private theorem ustate019:Covers state01 1 3 87 18:=
  byTotal 44 ustate015 ustate018
private theorem ustate0110:Covers state01 1 19 44 33:=
  checked 266 64157403939283317 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0111:Covers state01 45 19 87 26:=
  checked 276 62814077646209342 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0112:Covers state01 45 27 66 33:=
  checked 281 86695326308615792 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0113:Covers state01 67 27 77 30:=
  checked 283 81352952596825414 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0114:Covers state01 67 31 77 33:=
  checked 285 98297003069969421 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0115:Covers state01 67 27 77 33:=
  byIndex 30 ustate0113 ustate0114
private theorem ustate0116:Covers state01 78 27 87 30:=
  checked 284 90869171316627259 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0117:Covers state01 78 31 82 33:=
  checked 286 103795727788544315 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0118:Covers state01 83 31 87 32:=
  checked 286 94204247611854552 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0119:Covers state01 83 33 87 33:=
  checked 286 109711980154821352 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0120:Covers state01 83 31 87 33:=
  byIndex 32 ustate0118 ustate0119
private theorem ustate0121:Covers state01 78 31 87 33:=
  byTotal 82 ustate0117 ustate0120
private theorem ustate0122:Covers state01 78 27 87 33:=
  byIndex 30 ustate0116 ustate0121
private theorem ustate0123:Covers state01 67 27 87 33:=
  byTotal 77 ustate0115 ustate0122
private theorem ustate0124:Covers state01 45 27 87 33:=
  byTotal 66 ustate0112 ustate0123
private theorem ustate0125:Covers state01 45 19 87 33:=
  byIndex 26 ustate0111 ustate0124
private theorem ustate0126:Covers state01 1 19 87 33:=
  byTotal 44 ustate0110 ustate0125
private theorem ustate0127:Covers state01 1 3 87 33:=
  byIndex 18 ustate019 ustate0126
private theorem lstate011:LowCovers state01 1 2 87 17:=
  checkedLow 2359207086868038 rfl (by unfold Allows; decide)
private theorem lstate012:LowCovers state01 1 18 87 33:=
  checkedLow 8629732543947462 rfl (by unfold Allows; decide)
private theorem lstate013:LowCovers state01 1 2 87 33:=
  lowIndex 17 lstate011 lstate012

theorem state01_cert:Certified (prefixPlan 16 9 530 112059607522790750) ∧ LowCertified (prefixPlan 16 9 530 112059607522790750):=
  ⟨ustate0127,lstate013⟩

private def state02:=pref 17 9 83 32 13 103607838130818774
private theorem ustate021:Covers state02 1 3 21 10:=
  checked 116 5836249002124267 rfl (by decide) (by unfold Allows; decide)
private theorem ustate022:Covers state02 22 3 42 10:=
  checked 220 5562463543525809 rfl (by decide) (by unfold Allows; decide)
private theorem ustate023:Covers state02 1 3 42 10:=
  byTotal 21 ustate021 ustate022
private theorem ustate024:Covers state02 1 11 42 17:=
  checked 247 14018788010891460 rfl (by decide) (by unfold Allows; decide)
private theorem ustate025:Covers state02 1 3 42 17:=
  byIndex 10 ustate023 ustate024
private theorem ustate026:Covers state02 43 3 83 10:=
  checked 249 9397784665826229 rfl (by decide) (by unfold Allows; decide)
private theorem ustate027:Covers state02 43 11 83 17:=
  checked 269 24427510700843673 rfl (by decide) (by unfold Allows; decide)
private theorem ustate028:Covers state02 43 3 83 17:=
  byIndex 10 ustate026 ustate027
private theorem ustate029:Covers state02 1 3 83 17:=
  byTotal 42 ustate025 ustate028
private theorem ustate0210:Covers state02 1 18 42 32:=
  checked 267 52131095584868624 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0211:Covers state02 43 18 83 25:=
  checked 277 58063195540839368 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0212:Covers state02 43 26 63 32:=
  checked 282 70643706258169403 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0213:Covers state02 64 26 73 32:=
  checked 284 80342146674393078 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0214:Covers state02 74 26 83 29:=
  checked 285 72979617503873646 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0215:Covers state02 74 30 83 32:=
  checked 286 89871455256153810 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0216:Covers state02 74 26 83 32:=
  byIndex 29 ustate0214 ustate0215
private theorem ustate0217:Covers state02 64 26 83 32:=
  byTotal 73 ustate0213 ustate0216
private theorem ustate0218:Covers state02 43 26 83 32:=
  byTotal 63 ustate0212 ustate0217
private theorem ustate0219:Covers state02 43 18 83 32:=
  byIndex 25 ustate0211 ustate0218
private theorem ustate0220:Covers state02 1 18 83 32:=
  byTotal 42 ustate0210 ustate0219
private theorem ustate0221:Covers state02 1 3 83 32:=
  byIndex 17 ustate029 ustate0220
private theorem lstate021:LowCovers state02 1 2 83 17:=
  checkedLow 2239834304418610 rfl (by unfold Allows; decide)
private theorem lstate022:LowCovers state02 1 18 83 32:=
  checkedLow 7695628860927247 rfl (by unfold Allows; decide)
private theorem lstate023:LowCovers state02 1 2 83 32:=
  lowIndex 17 lstate021 lstate022

theorem state02_cert:Certified (prefixPlan 17 9 543 103607838130818774) ∧ LowCertified (prefixPlan 17 9 543 103607838130818774):=
  ⟨ustate0221,lstate023⟩

private def state03:=pref 18 9 78 31 13 95156067387055344
private theorem ustate031:Covers state03 1 3 39 10:=
  checked 134 9086559511021501 rfl (by decide) (by unfold Allows; decide)
private theorem ustate032:Covers state03 1 11 39 17:=
  checked 252 12723227229029117 rfl (by decide) (by unfold Allows; decide)
private theorem ustate033:Covers state03 1 3 39 17:=
  byIndex 10 ustate031 ustate032
private theorem ustate034:Covers state03 40 3 78 10:=
  checked 251 8746321821009129 rfl (by decide) (by unfold Allows; decide)
private theorem ustate035:Covers state03 40 11 78 17:=
  checked 271 22753530199324621 rfl (by decide) (by unfold Allows; decide)
private theorem ustate036:Covers state03 40 3 78 17:=
  byIndex 10 ustate034 ustate035
private theorem ustate037:Covers state03 1 3 78 17:=
  byTotal 39 ustate033 ustate036
private theorem ustate038:Covers state03 1 18 39 31:=
  checked 270 46836428018799143 rfl (by decide) (by unfold Allows; decide)
private theorem ustate039:Covers state03 40 18 78 24:=
  checked 279 52627063404926974 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0310:Covers state03 40 25 59 31:=
  checked 283 64505394609458426 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0311:Covers state03 60 25 78 28:=
  checked 285 66974014301449657 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0312:Covers state03 60 29 78 31:=
  checked 286 82673883626719482 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0313:Covers state03 60 25 78 31:=
  byIndex 28 ustate0311 ustate0312
private theorem ustate0314:Covers state03 40 25 78 31:=
  byTotal 59 ustate0310 ustate0313
private theorem ustate0315:Covers state03 40 18 78 31:=
  byIndex 24 ustate039 ustate0314
private theorem ustate0316:Covers state03 1 18 78 31:=
  byTotal 39 ustate038 ustate0315
private theorem ustate0317:Covers state03 1 3 78 31:=
  byIndex 17 ustate037 ustate0316
private theorem lstate031:LowCovers state03 1 2 78 16:=
  checkedLow 1846195451839366 rfl (by unfold Allows; decide)
private theorem lstate032:LowCovers state03 1 17 78 31:=
  checkedLow 6723083243864434 rfl (by unfold Allows; decide)
private theorem lstate033:LowCovers state03 1 2 78 31:=
  lowIndex 16 lstate031 lstate032

theorem state03_cert:Certified (prefixPlan 18 9 557 95156067387055344) ∧ LowCertified (prefixPlan 18 9 557 95156067387055344):=
  ⟨ustate0317,lstate033⟩

private def state04:=pref 19 9 72 30 12 86704295127788692
private theorem ustate041:Covers state04 1 3 36 9:=
  checked 151 6840936833200082 rfl (by decide) (by unfold Allows; decide)
private theorem ustate042:Covers state04 1 10 36 16:=
  checked 253 11218225235006580 rfl (by decide) (by unfold Allows; decide)
private theorem ustate043:Covers state04 1 3 36 16:=
  byIndex 9 ustate041 ustate042
private theorem ustate044:Covers state04 37 3 72 9:=
  checked 254 7411545295498751 rfl (by decide) (by unfold Allows; decide)
private theorem ustate045:Covers state04 37 10 72 16:=
  checked 272 20059637659635608 rfl (by decide) (by unfold Allows; decide)
private theorem ustate046:Covers state04 37 3 72 16:=
  byIndex 9 ustate044 ustate045
private theorem ustate047:Covers state04 1 3 72 16:=
  byTotal 36 ustate043 ustate046
private theorem ustate048:Covers state04 1 17 36 30:=
  checked 272 42012690810365472 rfl (by decide) (by unfold Allows; decide)
private theorem ustate049:Covers state04 37 17 72 23:=
  checked 280 39197445553976231 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0410:Covers state04 37 24 54 30:=
  checked 284 57621768805551800 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0411:Covers state04 55 24 72 27:=
  checked 286 60122522156309098 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0412:Covers state04 55 28 72 30:=
  checked 287 74411361821670348 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0413:Covers state04 55 24 72 30:=
  byIndex 27 ustate0411 ustate0412
private theorem ustate0414:Covers state04 37 24 72 30:=
  byTotal 54 ustate0410 ustate0413
private theorem ustate0415:Covers state04 37 17 72 30:=
  byIndex 23 ustate049 ustate0414
private theorem ustate0416:Covers state04 1 17 72 30:=
  byTotal 36 ustate048 ustate0415
private theorem ustate0417:Covers state04 1 3 72 30:=
  byIndex 16 ustate047 ustate0416
private theorem lstate041:LowCovers state04 1 2 72 30:=
  checkedLow 5730722555328213 rfl (by unfold Allows; decide)

theorem state04_cert:Certified (prefixPlan 19 9 574 86704295127788692) ∧ LowCertified (prefixPlan 19 9 574 86704295127788692):=
  ⟨ustate0417,lstate041⟩

private def state05:=pref 20 9 67 28 12 78252521179952094
private theorem ustate051:Covers state05 1 3 34 9:=
  checked 169 5689344901477075 rfl (by decide) (by unfold Allows; decide)
private theorem ustate052:Covers state05 1 10 34 15:=
  checked 259 9854505141167081 rfl (by decide) (by unfold Allows; decide)
private theorem ustate053:Covers state05 1 3 34 15:=
  byIndex 9 ustate051 ustate052
private theorem ustate054:Covers state05 35 3 67 9:=
  checked 258 6767180179644905 rfl (by decide) (by unfold Allows; decide)
private theorem ustate055:Covers state05 35 10 67 15:=
  checked 275 17632136228792007 rfl (by decide) (by unfold Allows; decide)
private theorem ustate056:Covers state05 35 3 67 15:=
  byIndex 9 ustate054 ustate055
private theorem ustate057:Covers state05 1 3 67 15:=
  byTotal 34 ustate053 ustate056
private theorem ustate058:Covers state05 1 16 34 28:=
  checked 274 32271528713912731 rfl (by decide) (by unfold Allows; decide)
private theorem ustate059:Covers state05 35 16 67 22:=
  checked 281 35234269882612182 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0510:Covers state05 35 23 67 28:=
  checked 286 57408024572981870 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0511:Covers state05 35 16 67 28:=
  byIndex 22 ustate059 ustate0510
private theorem ustate0512:Covers state05 1 16 67 28:=
  byTotal 34 ustate058 ustate0511
private theorem ustate0513:Covers state05 1 3 67 28:=
  byIndex 15 ustate057 ustate0512
private theorem lstate051:LowCovers state05 1 2 67 28:=
  checkedLow 4615844490958799 rfl (by unfold Allows; decide)

theorem state05_cert:Certified (prefixPlan 20 9 592 78252521179952094) ∧ LowCertified (prefixPlan 20 9 592 78252521179952094):=
  ⟨ustate0513,lstate051⟩

private def state06:=pref 21 9 61 26 11 69800745361123863
private theorem ustate061:Covers state06 1 3 31 8:=
  checked 187 2467679439944136 rfl (by decide) (by unfold Allows; decide)
private theorem ustate062:Covers state06 1 9 31 14:=
  checked 260 6281314026510837 rfl (by decide) (by unfold Allows; decide)
private theorem ustate063:Covers state06 1 3 31 14:=
  byIndex 8 ustate061 ustate062
private theorem ustate064:Covers state06 32 3 61 8:=
  checked 261 3272886610631218 rfl (by decide) (by unfold Allows; decide)
private theorem ustate065:Covers state06 32 9 61 14:=
  checked 276 11292296625802818 rfl (by decide) (by unfold Allows; decide)
private theorem ustate066:Covers state06 32 3 61 14:=
  byIndex 8 ustate064 ustate065
private theorem ustate067:Covers state06 1 3 61 14:=
  byTotal 31 ustate063 ustate066
private theorem ustate068:Covers state06 1 15 31 26:=
  checked 276 23518191516541730 rfl (by decide) (by unfold Allows; decide)
private theorem ustate069:Covers state06 32 15 61 20:=
  checked 283 24181570413655389 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0610:Covers state06 32 21 61 26:=
  checked 286 42329616549993705 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0611:Covers state06 32 15 61 26:=
  byIndex 20 ustate069 ustate0610
private theorem ustate0612:Covers state06 1 15 61 26:=
  byTotal 31 ustate068 ustate0611
private theorem ustate0613:Covers state06 1 3 61 26:=
  byIndex 14 ustate067 ustate0612
private theorem lstate061:LowCovers state06 1 2 61 26:=
  checkedLow 3582040153355720 rfl (by unfold Allows; decide)

theorem state06_cert:Certified (prefixPlan 21 9 615 69800745361123863) ∧ LowCertified (prefixPlan 21 9 615 69800745361123863):=
  ⟨ustate0613,lstate061⟩

private def state07:=pref 22 9 55 25 11 61348967479527359
private theorem ustate071:Covers state07 1 3 28 8:=
  checked 205 2001675660740964 rfl (by decide) (by unfold Allows; decide)
private theorem ustate072:Covers state07 1 9 28 14:=
  checked 266 5522027995979834 rfl (by decide) (by unfold Allows; decide)
private theorem ustate073:Covers state07 1 3 28 14:=
  byIndex 8 ustate071 ustate072
private theorem ustate074:Covers state07 29 3 55 8:=
  checked 265 2894867965305359 rfl (by decide) (by unfold Allows; decide)
private theorem ustate075:Covers state07 29 9 55 14:=
  checked 279 10050111448425148 rfl (by decide) (by unfold Allows; decide)
private theorem ustate076:Covers state07 29 3 55 14:=
  byIndex 8 ustate074 ustate075
private theorem ustate077:Covers state07 1 3 55 14:=
  byTotal 28 ustate073 ustate076
private theorem ustate078:Covers state07 1 15 28 25:=
  checked 279 20461535840250433 rfl (by decide) (by unfold Allows; decide)
private theorem ustate079:Covers state07 29 15 55 20:=
  checked 285 21637729045403738 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0710:Covers state07 29 21 55 25:=
  checked 288 36890239613998465 rfl (by decide) (by unfold Allows; decide)
private theorem ustate0711:Covers state07 29 15 55 25:=
  byIndex 20 ustate079 ustate0710
private theorem ustate0712:Covers state07 1 15 55 25:=
  byTotal 28 ustate078 ustate0711
private theorem ustate0713:Covers state07 1 3 55 25:=
  byIndex 14 ustate077 ustate0712
private theorem lstate071:LowCovers state07 1 2 55 25:=
  checkedLow 2924552023218038 rfl (by unfold Allows; decide)

theorem state07_cert:Certified (prefixPlan 22 9 642 61348967479527359) ∧ LowCertified (prefixPlan 22 9 642 61348967479527359):=
  ⟨ustate0713,lstate071⟩

private def state08:=pref 23 9 48 22 10 52897187334030981
private theorem ustate081:Covers state08 1 3 24 12:=
  checked 223 5279776583881726 rfl (by decide) (by unfold Allows; decide)
private theorem ustate082:Covers state08 25 3 48 7:=
  checked 269 2256157229500883 rfl (by decide) (by unfold Allows; decide)
private theorem ustate083:Covers state08 25 8 48 12:=
  checked 280 7863605594557287 rfl (by decide) (by unfold Allows; decide)
private theorem ustate084:Covers state08 25 3 48 12:=
  byIndex 7 ustate082 ustate083
private theorem ustate085:Covers state08 1 3 48 12:=
  byTotal 24 ustate081 ustate084
private theorem ustate086:Covers state08 1 13 48 22:=
  checked 281 25383433941015116 rfl (by decide) (by unfold Allows; decide)
private theorem ustate087:Covers state08 1 3 48 22:=
  byIndex 12 ustate085 ustate086
private theorem lstate081:LowCovers state08 1 2 48 22:=
  checkedLow 1946672921057557 rfl (by unfold Allows; decide)

theorem state08_cert:Certified (prefixPlan 23 9 675 52897187334030981) ∧ LowCertified (prefixPlan 23 9 675 52897187334030981):=
  ⟨ustate087,lstate081⟩

private def state09:=pref 24 9 40 20 9 44445404714148170
private theorem ustate091:Covers state09 1 3 40 11:=
  checked 240 5061950062360965 rfl (by decide) (by unfold Allows; decide)
private theorem ustate092:Covers state09 1 12 40 20:=
  checked 284 15898485876111298 rfl (by decide) (by unfold Allows; decide)
private theorem ustate093:Covers state09 1 3 40 20:=
  byIndex 11 ustate091 ustate092
private theorem lstate091:LowCovers state09 1 2 40 20:=
  checkedLow 1292892266735180 rfl (by unfold Allows; decide)

theorem state09_cert:Certified (prefixPlan 24 9 722 44445404714148170) ∧ LowCertified (prefixPlan 24 9 722 44445404714148170):=
  ⟨ustate093,lstate091⟩

private def state10:=pref 25 9 30 16 8 35993619400037410
private theorem ustate101:Covers state10 1 3 30 9:=
  checked 258 3037866001455239 rfl (by decide) (by unfold Allows; decide)
private theorem ustate102:Covers state10 1 10 30 16:=
  checked 286 7949839779788204 rfl (by decide) (by unfold Allows; decide)
private theorem ustate103:Covers state10 1 3 30 16:=
  byIndex 9 ustate101 ustate102
private theorem lstate101:LowCovers state10 1 2 30 16:=
  checkedLow 590181457011862 rfl (by unfold Allows; decide)

theorem state10_cert:Certified (prefixPlan 25 9 796 35993619400037410) ∧ LowCertified (prefixPlan 25 9 796 35993619400037410):=
  ⟨ustate103,lstate101⟩

private def state11:=pref 14 10 80 27 12 84215702176287747
private theorem ustate111:Covers state11 1 3 20 9:=
  checked 151 3863201735573957 rfl (by decide) (by unfold Allows; decide)
private theorem ustate112:Covers state11 1 10 20 15:=
  checked 253 6275821265656984 rfl (by decide) (by unfold Allows; decide)
private theorem ustate113:Covers state11 1 3 20 15:=
  byIndex 9 ustate111 ustate112
private theorem ustate114:Covers state11 21 3 40 9:=
  checked 234 4541009117457992 rfl (by decide) (by unfold Allows; decide)
private theorem ustate115:Covers state11 21 10 40 15:=
  checked 266 11145071977967476 rfl (by decide) (by unfold Allows; decide)
private theorem ustate116:Covers state11 21 3 40 15:=
  byIndex 9 ustate114 ustate115
private theorem ustate117:Covers state11 1 3 40 15:=
  byTotal 20 ustate113 ustate116
private theorem ustate118:Covers state11 1 16 40 27:=
  checked 270 37715558931256773 rfl (by decide) (by unfold Allows; decide)
private theorem ustate119:Covers state11 1 3 40 27:=
  byIndex 15 ustate117 ustate118
private theorem ustate1110:Covers state11 41 3 60 9:=
  checked 257 6021932721996922 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1111:Covers state11 41 10 60 15:=
  checked 273 15861585382624459 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1112:Covers state11 41 3 60 15:=
  byIndex 9 ustate1110 ustate1111
private theorem ustate1113:Covers state11 61 3 80 9:=
  checked 268 7586753771473855 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1114:Covers state11 61 10 80 15:=
  checked 278 20460055748327021 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1115:Covers state11 61 3 80 15:=
  byIndex 9 ustate1113 ustate1114
private theorem ustate1116:Covers state11 41 3 80 15:=
  byTotal 60 ustate1112 ustate1115
private theorem ustate1117:Covers state11 41 16 60 21:=
  checked 280 30789923020642799 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1118:Covers state11 41 22 60 27:=
  checked 284 51097563937653065 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1119:Covers state11 41 16 60 27:=
  byIndex 21 ustate1117 ustate1118
private theorem ustate1120:Covers state11 61 16 80 21:=
  checked 283 39871985822145292 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1121:Covers state11 61 22 80 27:=
  checked 286 66127080703473137 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1122:Covers state11 61 16 80 27:=
  byIndex 21 ustate1120 ustate1121
private theorem ustate1123:Covers state11 41 16 80 27:=
  byTotal 60 ustate1119 ustate1122
private theorem ustate1124:Covers state11 41 3 80 27:=
  byIndex 15 ustate1116 ustate1123
private theorem ustate1125:Covers state11 1 3 80 27:=
  byTotal 40 ustate119 ustate1124
private theorem lstate111:LowCovers state11 1 2 80 27:=
  checkedLow 5355219487167564 rfl (by unfold Allows; decide)

theorem state11_cert:Certified (prefixPlan 14 10 587 84215702176287747) ∧ LowCertified (prefixPlan 14 10 587 84215702176287747):=
  ⟨ustate1125,lstate111⟩

private def state12:=pref 15 10 75 25 12 72871794663104366
private theorem ustate121:Covers state12 1 3 19 14:=
  checked 169 6580899427359636 rfl (by decide) (by unfold Allows; decide)
private theorem ustate122:Covers state12 20 3 38 14:=
  checked 240 8405148242266544 rfl (by decide) (by unfold Allows; decide)
private theorem ustate123:Covers state12 1 3 38 14:=
  byTotal 19 ustate121 ustate122
private theorem ustate124:Covers state12 1 15 38 25:=
  checked 272 28479455837427988 rfl (by decide) (by unfold Allows; decide)
private theorem ustate125:Covers state12 1 3 38 25:=
  byIndex 14 ustate123 ustate124
private theorem ustate126:Covers state12 39 3 57 8:=
  checked 261 3013893773956297 rfl (by decide) (by unfold Allows; decide)
private theorem ustate127:Covers state12 39 9 57 14:=
  checked 275 10516336582940871 rfl (by decide) (by unfold Allows; decide)
private theorem ustate128:Covers state12 39 3 57 14:=
  byIndex 8 ustate126 ustate127
private theorem ustate129:Covers state12 58 3 75 8:=
  checked 271 3778262695240397 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1210:Covers state12 58 9 75 14:=
  checked 279 13483809260340990 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1211:Covers state12 58 3 75 14:=
  byIndex 8 ustate129 ustate1210
private theorem ustate1212:Covers state12 39 3 75 14:=
  byTotal 57 ustate128 ustate1211
private theorem ustate1213:Covers state12 39 15 57 25:=
  checked 281 39581777580851753 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1214:Covers state12 58 15 75 20:=
  checked 284 29188040212986681 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1215:Covers state12 58 21 75 25:=
  checked 287 49820998908687527 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1216:Covers state12 58 15 75 25:=
  byIndex 20 ustate1214 ustate1215
private theorem ustate1217:Covers state12 39 15 75 25:=
  byTotal 57 ustate1213 ustate1216
private theorem ustate1218:Covers state12 39 3 75 25:=
  byIndex 14 ustate1212 ustate1217
private theorem ustate1219:Covers state12 1 3 75 25:=
  byTotal 38 ustate125 ustate1218
private theorem lstate121:LowCovers state12 1 2 75 25:=
  checkedLow 4283285926695418 rfl (by unfold Allows; decide)

theorem state12_cert:Certified (prefixPlan 15 10 606 72871794663104366) ∧ LowCertified (prefixPlan 15 10 606 72871794663104366):=
  ⟨ustate1219,lstate121⟩

private def state13:=pref 16 10 69 23 11 61527886097488192
private theorem ustate131:Covers state13 1 3 18 13:=
  checked 187 5282429733388503 rfl (by decide) (by unfold Allows; decide)
private theorem ustate132:Covers state13 19 3 35 13:=
  checked 246 7147560020307537 rfl (by decide) (by unfold Allows; decide)
private theorem ustate133:Covers state13 1 3 35 13:=
  byTotal 18 ustate131 ustate132
private theorem ustate134:Covers state13 1 14 35 23:=
  checked 274 20378564427130516 rfl (by decide) (by unfold Allows; decide)
private theorem ustate135:Covers state13 1 3 35 23:=
  byIndex 13 ustate133 ustate134
private theorem ustate136:Covers state13 36 3 52 8:=
  checked 264 2710681256685735 rfl (by decide) (by unfold Allows; decide)
private theorem ustate137:Covers state13 36 9 52 13:=
  checked 277 9041277694415945 rfl (by decide) (by unfold Allows; decide)
private theorem ustate138:Covers state13 36 3 52 13:=
  byIndex 8 ustate136 ustate137
private theorem ustate139:Covers state13 53 3 69 8:=
  checked 273 3443753117779168 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1310:Covers state13 53 9 69 13:=
  checked 281 11686327965638032 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1311:Covers state13 53 3 69 13:=
  byIndex 8 ustate139 ustate1310
private theorem ustate1312:Covers state13 36 3 69 13:=
  byTotal 52 ustate138 ustate1311
private theorem ustate1313:Covers state13 36 14 69 23:=
  checked 282 36898408613489483 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1314:Covers state13 36 3 69 23:=
  byIndex 13 ustate1312 ustate1313
private theorem ustate1315:Covers state13 1 3 69 23:=
  byTotal 35 ustate135 ustate1314
private theorem lstate131:LowCovers state13 1 2 69 23:=
  checkedLow 3306831760887219 rfl (by unfold Allows; decide)

theorem state13_cert:Certified (prefixPlan 16 10 629 61527886097488192) ∧ LowCertified (prefixPlan 16 10 629 61527886097488192):=
  ⟨ustate1315,lstate131⟩

private def state14:=pref 17 10 63 22 11 50183976334437374
private theorem ustate141:Covers state14 1 3 16 12:=
  checked 205 4023847209219274 rfl (by decide) (by unfold Allows; decide)
private theorem ustate142:Covers state14 17 3 32 12:=
  checked 252 6021253908876905 rfl (by decide) (by unfold Allows; decide)
private theorem ustate143:Covers state14 1 3 32 12:=
  byTotal 16 ustate141 ustate142
private theorem ustate144:Covers state14 1 13 32 22:=
  checked 276 17974733630165402 rfl (by decide) (by unfold Allows; decide)
private theorem ustate145:Covers state14 1 3 32 22:=
  byIndex 12 ustate143 ustate144
private theorem ustate146:Covers state14 33 3 48 7:=
  checked 268 2234638609612742 rfl (by decide) (by unfold Allows; decide)
private theorem ustate147:Covers state14 33 8 48 12:=
  checked 279 7839651182501568 rfl (by decide) (by unfold Allows; decide)
private theorem ustate148:Covers state14 33 3 48 12:=
  byIndex 7 ustate146 ustate147
private theorem ustate149:Covers state14 49 3 63 7:=
  checked 276 2821832825889455 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1410:Covers state14 49 8 63 12:=
  checked 282 10069971370259482 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1411:Covers state14 49 3 63 12:=
  byIndex 7 ustate149 ustate1410
private theorem ustate1412:Covers state14 33 3 63 12:=
  byTotal 48 ustate148 ustate1411
private theorem ustate1413:Covers state14 33 13 48 22:=
  checked 284 25150420159287039 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1414:Covers state14 49 13 63 17:=
  checked 286 17008894635295464 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1415:Covers state14 49 18 63 22:=
  checked 289 31757820717829327 rfl (by decide) (by unfold Allows; decide)
private theorem ustate1416:Covers state14 49 13 63 22:=
  byIndex 17 ustate1414 ustate1415
private theorem ustate1417:Covers state14 33 13 63 22:=
  byTotal 48 ustate1413 ustate1416
private theorem ustate1418:Covers state14 33 3 63 22:=
  byIndex 12 ustate1412 ustate1417
private theorem ustate1419:Covers state14 1 3 63 22:=
  byTotal 32 ustate145 ustate1418
private theorem lstate141:LowCovers state14 1 2 63 22:=
  checkedLow 2724311162171962 rfl (by unfold Allows; decide)

theorem state14_cert:Certified (prefixPlan 17 10 657 50183976334437374) ∧ LowCertified (prefixPlan 17 10 657 50183976334437374):=
  ⟨ustate1419,lstate141⟩

private def state15:=pref 18 10 56 19 10 38840065219595103
private theorem ustate151:Covers state15 1 3 28 11:=
  checked 223 3881460827403380 rfl (by decide) (by unfold Allows; decide)
private theorem ustate152:Covers state15 1 12 28 19:=
  checked 279 11346938785917360 rfl (by decide) (by unfold Allows; decide)
private theorem ustate153:Covers state15 1 3 28 19:=
  byIndex 11 ustate151 ustate152
private theorem ustate154:Covers state15 29 3 56 11:=
  checked 271 6024683519760973 rfl (by decide) (by unfold Allows; decide)
private theorem ustate155:Covers state15 29 12 56 19:=
  checked 286 20988272087039788 rfl (by decide) (by unfold Allows; decide)
private theorem ustate156:Covers state15 29 3 56 19:=
  byIndex 11 ustate154 ustate155
private theorem ustate157:Covers state15 1 3 56 19:=
  byTotal 28 ustate153 ustate156
private theorem lstate151:LowCovers state15 1 2 56 19:=
  checkedLow 1784168183638308 rfl (by unfold Allows; decide)

theorem state15_cert:Certified (prefixPlan 18 10 692 38840065219595103) ∧ LowCertified (prefixPlan 18 10 692 38840065219595103):=
  ⟨ustate157,lstate151⟩

private def state16:=pref 19 10 48 17 9 27496152589249610
private theorem ustate161:Covers state16 1 3 24 10:=
  checked 240 2859411355745539 rfl (by decide) (by unfold Allows; decide)
private theorem ustate162:Covers state16 1 11 24 17:=
  checked 283 6893351694299922 rfl (by decide) (by unfold Allows; decide)
private theorem ustate163:Covers state16 1 3 24 17:=
  byIndex 10 ustate161 ustate162
private theorem ustate164:Covers state16 25 3 48 10:=
  checked 276 4729638572033011 rfl (by decide) (by unfold Allows; decide)
private theorem ustate165:Covers state16 25 11 48 17:=
  checked 288 12930049462656847 rfl (by decide) (by unfold Allows; decide)
private theorem ustate166:Covers state16 25 3 48 17:=
  byIndex 10 ustate164 ustate165
private theorem ustate167:Covers state16 1 3 48 17:=
  byTotal 24 ustate163 ustate166
private theorem lstate161:LowCovers state16 1 2 48 17:=
  checkedLow 1195322457986115 rfl (by unfold Allows; decide)

theorem state16_cert:Certified (prefixPlan 19 10 740 27496152589249610) ∧ LowCertified (prefixPlan 19 10 740 27496152589249610):=
  ⟨ustate167,lstate161⟩

private def state17:=pref 20 10 38 13 8 16152238270334169
private theorem ustate171:Covers state17 1 3 19 8:=
  checked 258 1022540122285624 rfl (by decide) (by unfold Allows; decide)
private theorem ustate172:Covers state17 1 9 19 13:=
  checked 285 3314509700428108 rfl (by decide) (by unfold Allows; decide)
private theorem ustate173:Covers state17 1 3 19 13:=
  byIndex 8 ustate171 ustate172
private theorem ustate174:Covers state17 20 3 38 8:=
  checked 281 1828942766558166 rfl (by decide) (by unfold Allows; decide)
private theorem ustate175:Covers state17 20 9 38 13:=
  checked 289 6282589836104448 rfl (by decide) (by unfold Allows; decide)
private theorem ustate176:Covers state17 20 3 38 13:=
  byIndex 8 ustate174 ustate175
private theorem ustate177:Covers state17 1 3 38 13:=
  byTotal 19 ustate173 ustate176
private theorem lstate171:LowCovers state17 1 2 38 13:=
  checkedLow 531705697983873 rfl (by unfold Allows; decide)

theorem state17_cert:Certified (prefixPlan 20 10 817 16152238270334169) ∧ LowCertified (prefixPlan 20 10 817 16152238270334169):=
  ⟨ustate177,lstate171⟩

set_option maxHeartbeats 16000000 in
private theorem short01:Part27.prefixBound 16 9 530 < Part27.mass:=
  projected_short 530 530 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short02:Part27.prefixBound 17 9 543 < Part27.mass:=
  projected_short 543 543 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short03:Part27.prefixBound 18 9 557 < Part27.mass:=
  projected_short 557 557 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short04:Part27.prefixBound 19 9 574 < Part27.mass:=
  projected_short 574 574 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short05:Part27.prefixBound 20 9 592 < Part27.mass:=
  projected_short 592 592 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short06:Part27.prefixBound 21 9 615 < Part27.mass:=
  projected_short 615 615 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short07:Part27.prefixBound 22 9 642 < Part27.mass:=
  projected_short 642 642 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short08:Part27.prefixBound 23 9 675 < Part27.mass:=
  projected_short 675 675 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short09:Part27.prefixBound 24 9 722 < Part27.mass:=
  projected_short 722 722 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short10:Part27.prefixBound 25 9 796 < Part27.mass:=
  projected_short 796 796 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short11:Part27.prefixBound 14 10 587 < Part27.mass:=
  projected_short 587 587 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short12:Part27.prefixBound 15 10 606 < Part27.mass:=
  projected_short 606 606 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short13:Part27.prefixBound 16 10 629 < Part27.mass:=
  projected_short 629 629 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short14:Part27.prefixBound 17 10 657 < Part27.mass:=
  projected_short 657 657 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short15:Part27.prefixBound 18 10 692 < Part27.mass:=
  projected_short 692 692 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short16:Part27.prefixBound 19 10 740 < Part27.mass:=
  projected_short 740 740 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
private theorem short17:Part27.prefixBound 20 10 817 < Part27.mass:=
  projected_short 817 817 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
theorem end33_7:Part27.prefixBound 33 7 945 < Part27.mass:=
  by rw [Proof07.Prefix.prefix_eq]; decide +kernel
set_option maxHeartbeats 16000000 in
theorem end30_8:Part27.prefixBound 30 8 1037 < Part27.mass:=
  by rw [Proof07.Prefix.prefix_eq]; decide +kernel
set_option maxHeartbeats 16000000 in
theorem end26_9:Part27.prefixBound 26 9 1190 < Part27.mass:=
  by rw [Proof07.Prefix.prefix_eq]; decide +kernel
set_option maxHeartbeats 16000000 in
theorem end21_10:Part27.prefixBound 21 10 1158 < Part27.mass:=
  by rw [Proof07.Prefix.prefix_eq]; decide +kernel
set_option maxHeartbeats 16000000 in
theorem end15_11:Part27.prefixBound 15 11 1069 < Part27.mass:=
  projected_short 1069 993 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)
set_option maxHeartbeats 16000000 in
theorem end7_12:Part27.prefixBound 7 12 993 < Part27.mass:=
  by rw [Proof07.Prefix.prefix_eq]; decide +kernel
set_option maxHeartbeats 16000000 in
theorem end8_12:Part27.prefixBound 8 12 993 < Part27.mass:=
  by rw [Proof07.Prefix.prefix_eq]; decide +kernel
inductive PrefixCase:ℕ → ℕ → ℕ → ℕ → Prop where
  | row01:PrefixCase 16 9 530 112059607522790750
  | row02:PrefixCase 17 9 543 103607838130818774
  | row03:PrefixCase 18 9 557 95156067387055344
  | row04:PrefixCase 19 9 574 86704295127788692
  | row05:PrefixCase 20 9 592 78252521179952094
  | row06:PrefixCase 21 9 615 69800745361123863
  | row07:PrefixCase 22 9 642 61348967479527359
  | row08:PrefixCase 23 9 675 52897187334030981
  | row09:PrefixCase 24 9 722 44445404714148170
  | row10:PrefixCase 25 9 796 35993619400037410
  | row11:PrefixCase 14 10 587 84215702176287747
  | row12:PrefixCase 15 10 606 72871794663104366
  | row13:PrefixCase 16 10 629 61527886097488192
  | row14:PrefixCase 17 10 657 50183976334437374
  | row15:PrefixCase 18 10 692 38840065219595103
  | row16:PrefixCase 19 10 740 27496152589249610
  | row17:PrefixCase 20 10 817 16152238270334169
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
theorem PrefixCase.small {b j n limit:ℕ} (h:PrefixCase b j n limit) :
    (prefixPlan b j n limit).«Z» < K1.p:=by
  cases h <;> decide

end
end Koala6979.Proof08
