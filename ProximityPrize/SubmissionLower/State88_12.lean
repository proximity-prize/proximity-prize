import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_12_5_:Plan:=pref 5 12 52 34 10 200898562982014602
private theorem uack95_12_5_1:Covers ack95_12_5_ 1 3 13 6:=
  checked 15 14758917783633295 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_5_2:Covers ack95_12_5_ 1 7 13 10:=
  checked 156 2696086863780296 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_5_3:Covers ack95_12_5_ 1 3 13 10:=
  byIndex 6 uack95_12_5_1 uack95_12_5_2
private theorem uack95_12_5_4:Covers ack95_12_5_ 14 3 26 10:=
  checked 129 6338246861941178 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_5_5:Covers ack95_12_5_ 1 3 26 10:=
  byTotal 13 uack95_12_5_3 uack95_12_5_4
private theorem uack95_12_5_6:Covers ack95_12_5_ 1 11 26 18:=
  checked 196 15953279930142592 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_5_7:Covers ack95_12_5_ 1 3 26 18:=
  byIndex 10 uack95_12_5_5 uack95_12_5_6
private theorem uack95_12_5_8:Covers ack95_12_5_ 27 3 52 10:=
  checked 172 8898536666494219 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_5_9:Covers ack95_12_5_ 27 11 52 18:=
  checked 219 26051579356650065 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_5_10:Covers ack95_12_5_ 27 3 52 18:=
  byIndex 10 uack95_12_5_8 uack95_12_5_9
private theorem uack95_12_5_11:Covers ack95_12_5_ 1 3 52 18:=
  byTotal 26 uack95_12_5_7 uack95_12_5_10
private theorem uack95_12_5_12:Covers ack95_12_5_ 1 19 52 34:=
  checked 227 84557793774302245 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_5_13:Covers ack95_12_5_ 1 3 52 34:=
  byIndex 18 uack95_12_5_11 uack95_12_5_12
private theorem lack95_12_5_1:LowCovers ack95_12_5_ 1 2 52 34:=
  checkedLow 4594027903020065 rfl (by unfold Allows; decide)
theorem ack95_12_5__cert:Certified ack95_12_5_ ∧ LowCertified ack95_12_5_:=
  ⟨uack95_12_5_13,lack95_12_5_1⟩

def ack95_12_6_:Plan:=pref 6 12 50 34 10 74290879685708264
private theorem uack95_12_6_1:Covers ack95_12_6_ 1 3 13 6:=
  checked 31 6264094476635139 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_2:Covers ack95_12_6_ 1 7 13 10:=
  checked 163 2562312486351556 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_3:Covers ack95_12_6_ 1 3 13 10:=
  byIndex 6 uack95_12_6_1 uack95_12_6_2
private theorem uack95_12_6_4:Covers ack95_12_6_ 14 3 25 10:=
  checked 137 5704935447375314 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_5:Covers ack95_12_6_ 1 3 25 10:=
  byTotal 13 uack95_12_6_3 uack95_12_6_4
private theorem uack95_12_6_6:Covers ack95_12_6_ 1 11 25 18:=
  checked 201 14944917468540090 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_7:Covers ack95_12_6_ 1 3 25 18:=
  byIndex 10 uack95_12_6_5 uack95_12_6_6
private theorem uack95_12_6_8:Covers ack95_12_6_ 26 3 38 10:=
  checked 176 6393301793066786 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_9:Covers ack95_12_6_ 39 3 50 6:=
  checked 198 2957079699913072 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_10:Covers ack95_12_6_ 39 7 50 10:=
  checked 217 6494492782452942 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_11:Covers ack95_12_6_ 39 3 50 10:=
  byIndex 6 uack95_12_6_9 uack95_12_6_10
private theorem uack95_12_6_12:Covers ack95_12_6_ 26 3 50 10:=
  byTotal 38 uack95_12_6_8 uack95_12_6_11
private theorem uack95_12_6_13:Covers ack95_12_6_ 26 11 38 18:=
  checked 222 19240398528765151 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_14:Covers ack95_12_6_ 39 11 50 18:=
  checked 228 23905274741443594 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_15:Covers ack95_12_6_ 26 11 50 18:=
  byTotal 38 uack95_12_6_13 uack95_12_6_14
private theorem uack95_12_6_16:Covers ack95_12_6_ 26 3 50 18:=
  byIndex 10 uack95_12_6_12 uack95_12_6_15
private theorem uack95_12_6_17:Covers ack95_12_6_ 1 3 50 18:=
  byTotal 25 uack95_12_6_7 uack95_12_6_16
private theorem uack95_12_6_18:Covers ack95_12_6_ 1 19 25 26:=
  checked 229 27051029529979098 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_19:Covers ack95_12_6_ 1 27 25 34:=
  checked 241 52037915028350092 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_20:Covers ack95_12_6_ 1 19 25 34:=
  byIndex 26 uack95_12_6_18 uack95_12_6_19
private theorem uack95_12_6_21:Covers ack95_12_6_ 26 19 38 26:=
  checked 237 34965229172358022 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_22:Covers ack95_12_6_ 39 19 50 22:=
  checked 240 32135345020397336 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_23:Covers ack95_12_6_ 39 23 50 26:=
  checked 244 42857087076728676 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_24:Covers ack95_12_6_ 39 19 50 26:=
  byIndex 22 uack95_12_6_22 uack95_12_6_23
private theorem uack95_12_6_25:Covers ack95_12_6_ 26 19 50 26:=
  byTotal 38 uack95_12_6_21 uack95_12_6_24
private theorem uack95_12_6_26:Covers ack95_12_6_ 26 27 38 30:=
  checked 245 51671049290434683 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_27:Covers ack95_12_6_ 26 31 38 34:=
  checked 248 58601718816505078 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_28:Covers ack95_12_6_ 26 27 38 34:=
  byIndex 30 uack95_12_6_26 uack95_12_6_27
private theorem uack95_12_6_29:Covers ack95_12_6_ 39 27 44 30:=
  checked 247 57789720786826784 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_30:Covers ack95_12_6_ 45 27 50 28:=
  checked 248 52421445484807151 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_31:Covers ack95_12_6_ 45 29 47 30:=
  checked 249 60515103565992386 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_32:Covers ack95_12_6_ 48 29 50 29:=
  checked 249 53506337062615791 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_33:Covers ack95_12_6_ 48 30 50 30:=
  checked 250 63480379277872652 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_34:Covers ack95_12_6_ 48 29 50 30:=
  byIndex 29 uack95_12_6_32 uack95_12_6_33
private theorem uack95_12_6_35:Covers ack95_12_6_ 45 29 50 30:=
  byTotal 47 uack95_12_6_31 uack95_12_6_34
private theorem uack95_12_6_36:Covers ack95_12_6_ 45 27 50 30:=
  byIndex 28 uack95_12_6_30 uack95_12_6_35
private theorem uack95_12_6_37:Covers ack95_12_6_ 39 27 50 30:=
  byTotal 44 uack95_12_6_29 uack95_12_6_36
private theorem uack95_12_6_38:Covers ack95_12_6_ 39 31 44 34:=
  checked 249 65756324402320871 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_39:Covers ack95_12_6_ 45 31 50 32:=
  checked 250 66500362511165077 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_40:Covers ack95_12_6_ 45 33 47 34:=
  checked 251 68822980767717351 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_41:Covers ack95_12_6_ 48 33 50 33:=
  checked 251 67691987947730566 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_42:Covers ack95_12_6_ 48 34 50 34:=
  checked 251 72496879051625716 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_6_43:Covers ack95_12_6_ 48 33 50 34:=
  byIndex 33 uack95_12_6_41 uack95_12_6_42
private theorem uack95_12_6_44:Covers ack95_12_6_ 45 33 50 34:=
  byTotal 47 uack95_12_6_40 uack95_12_6_43
private theorem uack95_12_6_45:Covers ack95_12_6_ 45 31 50 34:=
  byIndex 32 uack95_12_6_39 uack95_12_6_44
private theorem uack95_12_6_46:Covers ack95_12_6_ 39 31 50 34:=
  byTotal 44 uack95_12_6_38 uack95_12_6_45
private theorem uack95_12_6_47:Covers ack95_12_6_ 39 27 50 34:=
  byIndex 30 uack95_12_6_37 uack95_12_6_46
private theorem uack95_12_6_48:Covers ack95_12_6_ 26 27 50 34:=
  byTotal 38 uack95_12_6_28 uack95_12_6_47
private theorem uack95_12_6_49:Covers ack95_12_6_ 26 19 50 34:=
  byIndex 26 uack95_12_6_25 uack95_12_6_48
private theorem uack95_12_6_50:Covers ack95_12_6_ 1 19 50 34:=
  byTotal 25 uack95_12_6_20 uack95_12_6_49
private theorem uack95_12_6_51:Covers ack95_12_6_ 1 3 50 34:=
  byIndex 18 uack95_12_6_17 uack95_12_6_50
private theorem lack95_12_6_1:LowCovers ack95_12_6_ 1 2 50 34:=
  checkedLow 4335538836673155 rfl (by unfold Allows; decide)
theorem ack95_12_6__cert:Certified ack95_12_6_ ∧ LowCertified ack95_12_6_:=
  ⟨uack95_12_6_51,lack95_12_6_1⟩

def ack95_12_12_:Plan:=pref 12 12 60 15 2 14729053927798705
private theorem uack95_12_12_1:Covers ack95_12_12_ 1 3 15 9:=
  checked 126 2021623267639206 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_2:Covers ack95_12_12_ 16 3 30 9:=
  checked 195 2410835057169883 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_3:Covers ack95_12_12_ 1 3 30 9:=
  byTotal 15 uack95_12_12_1 uack95_12_12_2
private theorem uack95_12_12_4:Covers ack95_12_12_ 1 10 4 10:=
  checked 224 814569658154519 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_5:Covers ack95_12_12_ 1 11 4 11:=
  empty_tile (by decide)
private theorem uack95_12_12_6:Covers ack95_12_12_ 1 10 4 11:=
  byIndex 10 uack95_12_12_4 uack95_12_12_5
private theorem uack95_12_12_7:Covers ack95_12_12_ 1 12 4 12:=
  empty_tile (by decide)
private theorem uack95_12_12_8:Covers ack95_12_12_ 1 10 4 12:=
  byIndex 11 uack95_12_12_6 uack95_12_12_7
private theorem uack95_12_12_9:Covers ack95_12_12_ 5 10 8 10:=
  checked 227 891606592268662 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_10:Covers ack95_12_12_ 5 11 8 11:=
  checked 231 1180108230824817 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_11:Covers ack95_12_12_ 5 10 8 11:=
  byIndex 10 uack95_12_12_9 uack95_12_12_10
private theorem uack95_12_12_12:Covers ack95_12_12_ 5 12 8 12:=
  checked 234 1514821749543021 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_13:Covers ack95_12_12_ 5 10 8 12:=
  byIndex 11 uack95_12_12_11 uack95_12_12_12
private theorem uack95_12_12_14:Covers ack95_12_12_ 1 10 8 12:=
  byTotal 4 uack95_12_12_8 uack95_12_12_13
private theorem uack95_12_12_15:Covers ack95_12_12_ 9 10 12 10:=
  checked 230 1073044622842709 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_16:Covers ack95_12_12_ 9 11 12 11:=
  checked 233 1335853361136091 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_17:Covers ack95_12_12_ 9 10 12 11:=
  byIndex 10 uack95_12_12_15 uack95_12_12_16
private theorem uack95_12_12_18:Covers ack95_12_12_ 13 10 15 10:=
  checked 233 1305837560861707 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_19:Covers ack95_12_12_ 13 11 15 11:=
  checked 235 1635299345280227 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_20:Covers ack95_12_12_ 13 10 15 11:=
  byIndex 10 uack95_12_12_18 uack95_12_12_19
private theorem uack95_12_12_21:Covers ack95_12_12_ 9 10 15 11:=
  byTotal 12 uack95_12_12_17 uack95_12_12_20
private theorem uack95_12_12_22:Covers ack95_12_12_ 9 12 15 12:=
  checked 236 1997603099620375 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_23:Covers ack95_12_12_ 9 10 15 12:=
  byIndex 11 uack95_12_12_21 uack95_12_12_22
private theorem uack95_12_12_24:Covers ack95_12_12_ 1 10 15 12:=
  byTotal 8 uack95_12_12_14 uack95_12_12_23
private theorem uack95_12_12_25:Covers ack95_12_12_ 1 13 15 15:=
  checked 234 3328284535416162 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_26:Covers ack95_12_12_ 1 10 15 15:=
  byIndex 12 uack95_12_12_24 uack95_12_12_25
private theorem uack95_12_12_27:Covers ack95_12_12_ 16 10 19 10:=
  checked 234 1629526069019545 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_28:Covers ack95_12_12_ 16 11 19 11:=
  checked 237 2031474555927515 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_29:Covers ack95_12_12_ 16 10 19 11:=
  byIndex 10 uack95_12_12_27 uack95_12_12_28
private theorem uack95_12_12_30:Covers ack95_12_12_ 16 12 19 12:=
  checked 239 2472866208686209 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_31:Covers ack95_12_12_ 16 10 19 12:=
  byIndex 11 uack95_12_12_29 uack95_12_12_30
private theorem uack95_12_12_32:Covers ack95_12_12_ 20 10 23 10:=
  checked 236 1939628488098192 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_33:Covers ack95_12_12_ 20 11 23 11:=
  checked 238 2431616712593864 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_34:Covers ack95_12_12_ 20 10 23 11:=
  byIndex 10 uack95_12_12_32 uack95_12_12_33
private theorem uack95_12_12_35:Covers ack95_12_12_ 20 12 23 12:=
  checked 240 2962879511469970 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_36:Covers ack95_12_12_ 20 10 23 12:=
  byIndex 11 uack95_12_12_34 uack95_12_12_35
private theorem uack95_12_12_37:Covers ack95_12_12_ 16 10 23 12:=
  byTotal 19 uack95_12_12_31 uack95_12_12_36
private theorem uack95_12_12_38:Covers ack95_12_12_ 24 10 27 10:=
  checked 238 2243070619875766 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_39:Covers ack95_12_12_ 24 11 27 11:=
  checked 240 2813013128936902 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_40:Covers ack95_12_12_ 24 10 27 11:=
  byIndex 10 uack95_12_12_38 uack95_12_12_39
private theorem uack95_12_12_41:Covers ack95_12_12_ 28 10 30 10:=
  checked 240 2460030619823298 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_42:Covers ack95_12_12_ 28 11 30 11:=
  checked 241 3101660319784509 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_43:Covers ack95_12_12_ 28 10 30 11:=
  byIndex 10 uack95_12_12_41 uack95_12_12_42
private theorem uack95_12_12_44:Covers ack95_12_12_ 24 10 30 11:=
  byTotal 27 uack95_12_12_40 uack95_12_12_43
private theorem uack95_12_12_45:Covers ack95_12_12_ 24 12 30 12:=
  checked 242 3803102835857579 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_46:Covers ack95_12_12_ 24 10 30 12:=
  byIndex 11 uack95_12_12_44 uack95_12_12_45
private theorem uack95_12_12_47:Covers ack95_12_12_ 16 10 30 12:=
  byTotal 23 uack95_12_12_37 uack95_12_12_46
private theorem uack95_12_12_48:Covers ack95_12_12_ 16 13 30 15:=
  checked 241 6347453516342094 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_49:Covers ack95_12_12_ 16 10 30 15:=
  byIndex 12 uack95_12_12_47 uack95_12_12_48
private theorem uack95_12_12_50:Covers ack95_12_12_ 1 10 30 15:=
  byTotal 15 uack95_12_12_26 uack95_12_12_49
private theorem uack95_12_12_51:Covers ack95_12_12_ 1 3 30 15:=
  byIndex 9 uack95_12_12_3 uack95_12_12_50
private theorem uack95_12_12_52:Covers ack95_12_12_ 31 3 45 6:=
  checked 219 2349203981742613 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_53:Covers ack95_12_12_ 31 7 45 9:=
  checked 234 2877276248266638 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_54:Covers ack95_12_12_ 31 3 45 9:=
  byIndex 6 uack95_12_12_52 uack95_12_12_53
private theorem uack95_12_12_55:Covers ack95_12_12_ 46 3 60 6:=
  checked 231 2920069279579618 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_56:Covers ack95_12_12_ 46 7 60 9:=
  checked 241 3683316695594210 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_57:Covers ack95_12_12_ 46 3 60 9:=
  byIndex 6 uack95_12_12_55 uack95_12_12_56
private theorem uack95_12_12_58:Covers ack95_12_12_ 31 3 60 9:=
  byTotal 45 uack95_12_12_54 uack95_12_12_57
private theorem uack95_12_12_59:Covers ack95_12_12_ 31 10 34 10:=
  checked 241 2765682156092250 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_60:Covers ack95_12_12_ 31 11 34 11:=
  checked 242 3487717106189329 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_61:Covers ack95_12_12_ 31 10 34 11:=
  byIndex 10 uack95_12_12_59 uack95_12_12_60
private theorem uack95_12_12_62:Covers ack95_12_12_ 31 12 34 12:=
  checked 244 4256662943217880 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_63:Covers ack95_12_12_ 31 10 34 12:=
  byIndex 11 uack95_12_12_61 uack95_12_12_62
private theorem uack95_12_12_64:Covers ack95_12_12_ 35 10 38 10:=
  checked 242 3068096529213684 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_65:Covers ack95_12_12_ 35 11 38 11:=
  checked 243 3869697926655611 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_66:Covers ack95_12_12_ 35 10 38 11:=
  byIndex 10 uack95_12_12_64 uack95_12_12_65
private theorem uack95_12_12_67:Covers ack95_12_12_ 35 12 38 12:=
  checked 245 4724570861483660 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_68:Covers ack95_12_12_ 35 10 38 12:=
  byIndex 11 uack95_12_12_66 uack95_12_12_67
private theorem uack95_12_12_69:Covers ack95_12_12_ 31 10 38 12:=
  byTotal 34 uack95_12_12_63 uack95_12_12_68
private theorem uack95_12_12_70:Covers ack95_12_12_ 39 10 42 10:=
  checked 243 3367314203726944 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_71:Covers ack95_12_12_ 39 11 42 11:=
  checked 245 4226005981066478 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_72:Covers ack95_12_12_ 39 10 42 11:=
  byIndex 10 uack95_12_12_70 uack95_12_12_71
private theorem uack95_12_12_73:Covers ack95_12_12_ 43 10 45 10:=
  checked 244 3585049041368596 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_74:Covers ack95_12_12_ 43 11 45 11:=
  checked 246 4499718306675338 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_75:Covers ack95_12_12_ 43 10 45 11:=
  byIndex 10 uack95_12_12_73 uack95_12_12_74
private theorem uack95_12_12_76:Covers ack95_12_12_ 39 10 45 11:=
  byTotal 42 uack95_12_12_72 uack95_12_12_75
private theorem uack95_12_12_77:Covers ack95_12_12_ 39 12 45 12:=
  checked 246 5552768320505068 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_78:Covers ack95_12_12_ 39 10 45 12:=
  byIndex 11 uack95_12_12_76 uack95_12_12_77
private theorem uack95_12_12_79:Covers ack95_12_12_ 31 10 45 12:=
  byTotal 38 uack95_12_12_69 uack95_12_12_78
private theorem uack95_12_12_80:Covers ack95_12_12_ 31 13 45 15:=
  checked 245 9333655504118256 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_81:Covers ack95_12_12_ 31 10 45 15:=
  byIndex 12 uack95_12_12_79 uack95_12_12_80
private theorem uack95_12_12_82:Covers ack95_12_12_ 46 10 49 10:=
  checked 245 3878399573998988 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_83:Covers ack95_12_12_ 46 11 49 11:=
  checked 246 4893293899810791 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_84:Covers ack95_12_12_ 46 10 49 11:=
  byIndex 10 uack95_12_12_82 uack95_12_12_83
private theorem uack95_12_12_85:Covers ack95_12_12_ 46 12 49 12:=
  checked 247 6009046918070991 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_86:Covers ack95_12_12_ 46 10 49 12:=
  byIndex 11 uack95_12_12_84 uack95_12_12_85
private theorem uack95_12_12_87:Covers ack95_12_12_ 50 10 53 10:=
  checked 246 4168667472946336 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_88:Covers ack95_12_12_ 50 11 53 11:=
  checked 247 5259978784606214 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_89:Covers ack95_12_12_ 50 10 53 11:=
  byIndex 10 uack95_12_12_87 uack95_12_12_88
private theorem uack95_12_12_90:Covers ack95_12_12_ 50 12 53 12:=
  checked 248 6460559962252794 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_91:Covers ack95_12_12_ 50 10 53 12:=
  byIndex 11 uack95_12_12_89 uack95_12_12_90
private theorem uack95_12_12_92:Covers ack95_12_12_ 46 10 53 12:=
  byTotal 49 uack95_12_12_86 uack95_12_12_91
private theorem uack95_12_12_93:Covers ack95_12_12_ 54 10 57 10:=
  checked 247 4455890639444449 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_94:Covers ack95_12_12_ 54 11 57 11:=
  checked 248 5622829024413758 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_95:Covers ack95_12_12_ 54 10 57 11:=
  byIndex 10 uack95_12_12_93 uack95_12_12_94
private theorem uack95_12_12_96:Covers ack95_12_12_ 58 10 60 10:=
  checked 248 4663390601003100 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_97:Covers ack95_12_12_ 58 11 60 11:=
  checked 249 5885011615154764 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_98:Covers ack95_12_12_ 58 10 60 11:=
  byIndex 10 uack95_12_12_96 uack95_12_12_97
private theorem uack95_12_12_99:Covers ack95_12_12_ 54 10 60 11:=
  byTotal 57 uack95_12_12_95 uack95_12_12_98
private theorem uack95_12_12_100:Covers ack95_12_12_ 54 12 60 12:=
  checked 249 7266935889950090 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_101:Covers ack95_12_12_ 54 10 60 12:=
  byIndex 11 uack95_12_12_99 uack95_12_12_100
private theorem uack95_12_12_102:Covers ack95_12_12_ 46 10 60 12:=
  byTotal 53 uack95_12_12_92 uack95_12_12_101
private theorem uack95_12_12_103:Covers ack95_12_12_ 46 13 60 15:=
  checked 248 12258251038201968 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_12_12_104:Covers ack95_12_12_ 46 10 60 15:=
  byIndex 12 uack95_12_12_102 uack95_12_12_103
private theorem uack95_12_12_105:Covers ack95_12_12_ 31 10 60 15:=
  byTotal 45 uack95_12_12_81 uack95_12_12_104
private theorem uack95_12_12_106:Covers ack95_12_12_ 31 3 60 15:=
  byIndex 9 uack95_12_12_58 uack95_12_12_105
private theorem uack95_12_12_107:Covers ack95_12_12_ 1 3 60 15:=
  byTotal 30 uack95_12_12_51 uack95_12_12_106
private theorem lack95_12_12_1:LowCovers ack95_12_12_ 1 2 60 15:=
  checkedLow 1206056487880548 rfl (by unfold Allows; decide)
theorem ack95_12_12__cert:Certified ack95_12_12_ ∧ LowCertified ack95_12_12_:=
  ⟨uack95_12_12_107,lack95_12_12_1⟩


end
end Koala6979.Proof08
