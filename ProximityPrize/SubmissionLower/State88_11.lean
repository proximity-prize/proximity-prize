import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_11_5_:Plan:=pref 5 11 64 36 11 113944464839734231
private theorem uack95_11_5_1:Covers ack95_11_5_ 1 3 8 5:=
  checked 14 2701664445685309 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_2:Covers ack95_11_5_ 1 6 8 7:=
  checked 97 1379878558094707 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_3:Covers ack95_11_5_ 1 3 8 7:=
  byIndex 5 uack95_11_5_1 uack95_11_5_2
private theorem uack95_11_5_4:Covers ack95_11_5_ 9 3 16 7:=
  checked 46 5486961730057808 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_5:Covers ack95_11_5_ 1 3 16 7:=
  byTotal 8 uack95_11_5_3 uack95_11_5_4
private theorem uack95_11_5_6:Covers ack95_11_5_ 1 8 16 11:=
  checked 139 3978731959844401 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_7:Covers ack95_11_5_ 1 3 16 11:=
  byIndex 7 uack95_11_5_5 uack95_11_5_6
private theorem uack95_11_5_8:Covers ack95_11_5_ 17 3 32 7:=
  checked 102 4552770570036137 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_9:Covers ack95_11_5_ 17 8 32 11:=
  checked 175 5904411398338830 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_10:Covers ack95_11_5_ 17 3 32 11:=
  byIndex 7 uack95_11_5_8 uack95_11_5_9
private theorem uack95_11_5_11:Covers ack95_11_5_ 1 3 32 11:=
  byTotal 16 uack95_11_5_7 uack95_11_5_10
private theorem uack95_11_5_12:Covers ack95_11_5_ 1 12 32 19:=
  checked 181 21914801159903025 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_13:Covers ack95_11_5_ 1 3 32 19:=
  byIndex 11 uack95_11_5_11 uack95_11_5_12
private theorem uack95_11_5_14:Covers ack95_11_5_ 33 3 48 7:=
  checked 158 4159626723738128 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_15:Covers ack95_11_5_ 33 8 48 11:=
  checked 196 7647622111857662 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_16:Covers ack95_11_5_ 33 3 48 11:=
  byIndex 7 uack95_11_5_14 uack95_11_5_15
private theorem uack95_11_5_17:Covers ack95_11_5_ 49 3 64 7:=
  checked 185 4602657099527562 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_18:Covers ack95_11_5_ 49 8 64 11:=
  checked 209 9373263463323880 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_19:Covers ack95_11_5_ 49 3 64 11:=
  byIndex 7 uack95_11_5_17 uack95_11_5_18
private theorem uack95_11_5_20:Covers ack95_11_5_ 33 3 64 11:=
  byTotal 48 uack95_11_5_16 uack95_11_5_19
private theorem uack95_11_5_21:Covers ack95_11_5_ 33 12 64 19:=
  checked 211 34716491192671784 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_22:Covers ack95_11_5_ 33 3 64 19:=
  byIndex 11 uack95_11_5_20 uack95_11_5_21
private theorem uack95_11_5_23:Covers ack95_11_5_ 1 3 64 19:=
  byTotal 32 uack95_11_5_13 uack95_11_5_22
private theorem uack95_11_5_24:Covers ack95_11_5_ 1 20 32 28:=
  checked 216 42630875679394466 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_25:Covers ack95_11_5_ 1 29 32 36:=
  checked 232 68418675940050362 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_26:Covers ack95_11_5_ 1 20 32 36:=
  byIndex 28 uack95_11_5_24 uack95_11_5_25
private theorem uack95_11_5_27:Covers ack95_11_5_ 33 20 48 28:=
  checked 229 56322521889104190 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_28:Covers ack95_11_5_ 49 20 64 24:=
  checked 233 54207535355514261 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_29:Covers ack95_11_5_ 49 25 64 28:=
  checked 238 69491074037737705 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_30:Covers ack95_11_5_ 49 20 64 28:=
  byIndex 24 uack95_11_5_28 uack95_11_5_29
private theorem uack95_11_5_31:Covers ack95_11_5_ 33 20 64 28:=
  byTotal 48 uack95_11_5_27 uack95_11_5_30
private theorem uack95_11_5_32:Covers ack95_11_5_ 33 29 48 36:=
  checked 239 85773015871891773 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_33:Covers ack95_11_5_ 49 29 64 32:=
  checked 241 87329959349369563 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_34:Covers ack95_11_5_ 49 33 56 36:=
  checked 244 95475228880569762 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_35:Covers ack95_11_5_ 57 33 64 34:=
  checked 245 102379278145975594 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_36:Covers ack95_11_5_ 57 35 64 36:=
  checked 246 106164726889694024 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_5_37:Covers ack95_11_5_ 57 33 64 36:=
  byIndex 34 uack95_11_5_35 uack95_11_5_36
private theorem uack95_11_5_38:Covers ack95_11_5_ 49 33 64 36:=
  byTotal 56 uack95_11_5_34 uack95_11_5_37
private theorem uack95_11_5_39:Covers ack95_11_5_ 49 29 64 36:=
  byIndex 32 uack95_11_5_33 uack95_11_5_38
private theorem uack95_11_5_40:Covers ack95_11_5_ 33 29 64 36:=
  byTotal 48 uack95_11_5_32 uack95_11_5_39
private theorem uack95_11_5_41:Covers ack95_11_5_ 33 20 64 36:=
  byIndex 28 uack95_11_5_31 uack95_11_5_40
private theorem uack95_11_5_42:Covers ack95_11_5_ 1 20 64 36:=
  byTotal 32 uack95_11_5_26 uack95_11_5_41
private theorem uack95_11_5_43:Covers ack95_11_5_ 1 3 64 36:=
  byIndex 19 uack95_11_5_23 uack95_11_5_42
private theorem lack95_11_5_1:LowCovers ack95_11_5_ 1 2 64 19:=
  checkedLow 2087522613703868 rfl (by unfold Allows; decide)
private theorem lack95_11_5_2:LowCovers ack95_11_5_ 1 20 64 36:=
  checkedLow 6773281595280324 rfl (by unfold Allows; decide)
private theorem lack95_11_5_3:LowCovers ack95_11_5_ 1 2 64 36:=
  lowIndex 19 lack95_11_5_1 lack95_11_5_2
theorem ack95_11_5__cert:Certified ack95_11_5_ ∧ LowCertified ack95_11_5_:=
  ⟨uack95_11_5_43,lack95_11_5_3⟩

def ack95_11_12_:Plan:=pref 12 11 64 36 11 107299965704229899
private theorem uack95_11_12_1:Covers ack95_11_12_ 1 3 16 7:=
  checked 46 5475327116534766 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_2:Covers ack95_11_12_ 1 8 16 11:=
  checked 182 2900050886282920 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_3:Covers ack95_11_12_ 1 3 16 11:=
  byIndex 7 uack95_11_12_1 uack95_11_12_2
private theorem uack95_11_12_4:Covers ack95_11_12_ 17 3 32 11:=
  checked 158 6581101775785845 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_5:Covers ack95_11_12_ 1 3 32 11:=
  byTotal 16 uack95_11_12_3 uack95_11_12_4
private theorem uack95_11_12_6:Covers ack95_11_12_ 1 12 32 19:=
  checked 211 18063691482516416 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_7:Covers ack95_11_12_ 1 3 32 19:=
  byIndex 11 uack95_11_12_5 uack95_11_12_6
private theorem uack95_11_12_8:Covers ack95_11_12_ 33 3 48 11:=
  checked 195 7641358478924238 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_9:Covers ack95_11_12_ 49 3 64 7:=
  checked 213 3879109725165122 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_10:Covers ack95_11_12_ 49 8 64 11:=
  checked 229 8348278018768019 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_11:Covers ack95_11_12_ 49 3 64 11:=
  byIndex 7 uack95_11_12_9 uack95_11_12_10
private theorem uack95_11_12_12:Covers ack95_11_12_ 33 3 64 11:=
  byTotal 48 uack95_11_12_8 uack95_11_12_11
private theorem uack95_11_12_13:Covers ack95_11_12_ 33 12 64 19:=
  checked 231 30828520895770035 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_14:Covers ack95_11_12_ 33 3 64 19:=
  byIndex 11 uack95_11_12_12 uack95_11_12_13
private theorem uack95_11_12_15:Covers ack95_11_12_ 1 3 64 19:=
  byTotal 32 uack95_11_12_7 uack95_11_12_14
private theorem uack95_11_12_16:Covers ack95_11_12_ 1 20 32 28:=
  checked 234 37772903101880695 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_17:Covers ack95_11_12_ 1 29 32 36:=
  checked 245 62063627721627734 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_18:Covers ack95_11_12_ 1 20 32 36:=
  byIndex 28 uack95_11_12_16 uack95_11_12_17
private theorem uack95_11_12_19:Covers ack95_11_12_ 33 20 48 28:=
  checked 242 51625820719207501 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_20:Covers ack95_11_12_ 49 20 64 24:=
  checked 245 50254353719031162 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_21:Covers ack95_11_12_ 49 25 64 28:=
  checked 248 64979918333583375 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_22:Covers ack95_11_12_ 49 20 64 28:=
  byIndex 24 uack95_11_12_20 uack95_11_12_21
private theorem uack95_11_12_23:Covers ack95_11_12_ 33 20 64 28:=
  byTotal 48 uack95_11_12_19 uack95_11_12_22
private theorem uack95_11_12_24:Covers ack95_11_12_ 33 29 48 36:=
  checked 249 79506928792095375 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_25:Covers ack95_11_12_ 49 29 64 32:=
  checked 251 81538416929470517 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_26:Covers ack95_11_12_ 49 33 56 36:=
  checked 252 89631263982527033 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_27:Covers ack95_11_12_ 57 33 64 34:=
  checked 253 96387082479061944 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_28:Covers ack95_11_12_ 57 35 64 36:=
  checked 254 99920265441527540 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_12_29:Covers ack95_11_12_ 57 33 64 36:=
  byIndex 34 uack95_11_12_27 uack95_11_12_28
private theorem uack95_11_12_30:Covers ack95_11_12_ 49 33 64 36:=
  byTotal 56 uack95_11_12_26 uack95_11_12_29
private theorem uack95_11_12_31:Covers ack95_11_12_ 49 29 64 36:=
  byIndex 32 uack95_11_12_25 uack95_11_12_30
private theorem uack95_11_12_32:Covers ack95_11_12_ 33 29 64 36:=
  byTotal 48 uack95_11_12_24 uack95_11_12_31
private theorem uack95_11_12_33:Covers ack95_11_12_ 33 20 64 36:=
  byIndex 28 uack95_11_12_23 uack95_11_12_32
private theorem uack95_11_12_34:Covers ack95_11_12_ 1 20 64 36:=
  byTotal 32 uack95_11_12_18 uack95_11_12_33
private theorem uack95_11_12_35:Covers ack95_11_12_ 1 3 64 36:=
  byIndex 19 uack95_11_12_15 uack95_11_12_34
private theorem lack95_11_12_1:LowCovers ack95_11_12_ 1 2 64 19:=
  checkedLow 2087522613703868 rfl (by unfold Allows; decide)
private theorem lack95_11_12_2:LowCovers ack95_11_12_ 1 20 64 36:=
  checkedLow 6773281595280324 rfl (by unfold Allows; decide)
private theorem lack95_11_12_3:LowCovers ack95_11_12_ 1 2 64 36:=
  lowIndex 19 lack95_11_12_1 lack95_11_12_2
theorem ack95_11_12__cert:Certified ack95_11_12_ ∧ LowCertified ack95_11_12_:=
  ⟨uack95_11_12_35,lack95_11_12_3⟩

def ack95_11_13_:Plan:=pref 13 11 50 29 8 51147651999282799
private theorem uack95_11_13_1:Covers ack95_11_13_ 1 3 13 6:=
  checked 62 2911863162150457 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_2:Covers ack95_11_13_ 1 7 13 9:=
  checked 177 2145385414996070 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_3:Covers ack95_11_13_ 1 3 13 9:=
  byIndex 6 uack95_11_13_1 uack95_11_13_2
private theorem uack95_11_13_4:Covers ack95_11_13_ 14 3 25 9:=
  checked 155 4614206191324107 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_5:Covers ack95_11_13_ 1 3 25 9:=
  byTotal 13 uack95_11_13_3 uack95_11_13_4
private theorem uack95_11_13_6:Covers ack95_11_13_ 1 10 4 10:=
  checked 204 1508708101006720 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_7:Covers ack95_11_13_ 1 11 4 11:=
  checked 210 1585007916487932 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_8:Covers ack95_11_13_ 1 10 4 11:=
  byIndex 10 uack95_11_13_6 uack95_11_13_7
private theorem uack95_11_13_9:Covers ack95_11_13_ 5 10 7 10:=
  checked 209 1592407923869826 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_10:Covers ack95_11_13_ 5 11 7 11:=
  checked 214 1672423188993084 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_11:Covers ack95_11_13_ 5 10 7 11:=
  byIndex 10 uack95_11_13_9 uack95_11_13_10
private theorem uack95_11_13_12:Covers ack95_11_13_ 1 10 7 11:=
  byTotal 4 uack95_11_13_8 uack95_11_13_11
private theorem uack95_11_13_13:Covers ack95_11_13_ 1 12 7 13:=
  checked 215 3309380598577201 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_14:Covers ack95_11_13_ 1 10 7 13:=
  byIndex 11 uack95_11_13_12 uack95_11_13_13
private theorem uack95_11_13_15:Covers ack95_11_13_ 8 10 10 10:=
  checked 212 1689140565038770 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_16:Covers ack95_11_13_ 8 11 10 11:=
  checked 216 1774424566161736 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_17:Covers ack95_11_13_ 8 10 10 11:=
  byIndex 10 uack95_11_13_15 uack95_11_13_16
private theorem uack95_11_13_18:Covers ack95_11_13_ 11 10 13 10:=
  checked 215 1844956382800984 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_19:Covers ack95_11_13_ 11 11 13 11:=
  checked 219 1931410172833021 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_20:Covers ack95_11_13_ 11 10 13 11:=
  byIndex 10 uack95_11_13_18 uack95_11_13_19
private theorem uack95_11_13_21:Covers ack95_11_13_ 8 10 13 11:=
  byTotal 10 uack95_11_13_17 uack95_11_13_20
private theorem uack95_11_13_22:Covers ack95_11_13_ 8 12 13 13:=
  checked 220 3639115084782265 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_23:Covers ack95_11_13_ 8 10 13 13:=
  byIndex 11 uack95_11_13_21 uack95_11_13_22
private theorem uack95_11_13_24:Covers ack95_11_13_ 1 10 13 13:=
  byTotal 7 uack95_11_13_14 uack95_11_13_23
private theorem uack95_11_13_25:Covers ack95_11_13_ 1 14 13 16:=
  checked 222 6486122636348893 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_26:Covers ack95_11_13_ 1 10 13 16:=
  byIndex 13 uack95_11_13_24 uack95_11_13_25
private theorem uack95_11_13_27:Covers ack95_11_13_ 14 10 16 10:=
  checked 217 2207772610717545 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_28:Covers ack95_11_13_ 14 11 16 11:=
  checked 221 2310999237530312 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_29:Covers ack95_11_13_ 14 10 16 11:=
  byIndex 10 uack95_11_13_27 uack95_11_13_28
private theorem uack95_11_13_30:Covers ack95_11_13_ 17 10 19 10:=
  checked 220 2548729104271247 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_31:Covers ack95_11_13_ 17 11 19 11:=
  checked 223 2682170350659551 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_32:Covers ack95_11_13_ 17 10 19 11:=
  byIndex 10 uack95_11_13_30 uack95_11_13_31
private theorem uack95_11_13_33:Covers ack95_11_13_ 14 10 19 11:=
  byTotal 16 uack95_11_13_29 uack95_11_13_32
private theorem uack95_11_13_34:Covers ack95_11_13_ 14 12 19 13:=
  checked 224 4511656793055450 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_35:Covers ack95_11_13_ 14 10 19 13:=
  byIndex 11 uack95_11_13_33 uack95_11_13_34
private theorem uack95_11_13_36:Covers ack95_11_13_ 20 10 22 10:=
  checked 222 2893680767269634 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_37:Covers ack95_11_13_ 20 11 22 11:=
  checked 225 3045190260058649 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_38:Covers ack95_11_13_ 20 10 22 11:=
  byIndex 10 uack95_11_13_36 uack95_11_13_37
private theorem uack95_11_13_39:Covers ack95_11_13_ 23 10 25 10:=
  checked 224 3230996517492426 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_40:Covers ack95_11_13_ 23 11 25 11:=
  checked 227 3400260072356013 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_41:Covers ack95_11_13_ 23 10 25 11:=
  byIndex 10 uack95_11_13_39 uack95_11_13_40
private theorem uack95_11_13_42:Covers ack95_11_13_ 20 10 25 11:=
  byTotal 22 uack95_11_13_38 uack95_11_13_41
private theorem uack95_11_13_43:Covers ack95_11_13_ 20 12 25 13:=
  checked 228 5676449243774399 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_44:Covers ack95_11_13_ 20 10 25 13:=
  byIndex 11 uack95_11_13_42 uack95_11_13_43
private theorem uack95_11_13_45:Covers ack95_11_13_ 14 10 25 13:=
  byTotal 19 uack95_11_13_35 uack95_11_13_44
private theorem uack95_11_13_46:Covers ack95_11_13_ 14 14 25 16:=
  checked 230 8914189975527627 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_47:Covers ack95_11_13_ 14 10 25 16:=
  byIndex 13 uack95_11_13_45 uack95_11_13_46
private theorem uack95_11_13_48:Covers ack95_11_13_ 1 10 25 16:=
  byTotal 13 uack95_11_13_26 uack95_11_13_47
private theorem uack95_11_13_49:Covers ack95_11_13_ 1 3 25 16:=
  byIndex 9 uack95_11_13_5 uack95_11_13_48
private theorem uack95_11_13_50:Covers ack95_11_13_ 26 3 38 6:=
  checked 188 2421061461970120 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_51:Covers ack95_11_13_ 26 7 38 9:=
  checked 215 4718472939381605 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_52:Covers ack95_11_13_ 26 3 38 9:=
  byIndex 6 uack95_11_13_50 uack95_11_13_51
private theorem uack95_11_13_53:Covers ack95_11_13_ 39 3 50 6:=
  checked 208 2815250610307584 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_54:Covers ack95_11_13_ 39 7 50 9:=
  checked 224 5862398806570163 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_55:Covers ack95_11_13_ 39 3 50 9:=
  byIndex 6 uack95_11_13_53 uack95_11_13_54
private theorem uack95_11_13_56:Covers ack95_11_13_ 26 3 50 9:=
  byTotal 38 uack95_11_13_52 uack95_11_13_55
private theorem uack95_11_13_57:Covers ack95_11_13_ 26 10 29 10:=
  checked 225 3701796685137046 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_58:Covers ack95_11_13_ 26 11 29 11:=
  checked 228 3895559184768300 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_59:Covers ack95_11_13_ 26 10 29 11:=
  byIndex 10 uack95_11_13_57 uack95_11_13_58
private theorem uack95_11_13_60:Covers ack95_11_13_ 30 10 32 10:=
  checked 228 4003520161853068 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_61:Covers ack95_11_13_ 30 11 32 11:=
  checked 230 4235666300350764 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_62:Covers ack95_11_13_ 30 10 32 11:=
  byIndex 10 uack95_11_13_60 uack95_11_13_61
private theorem uack95_11_13_63:Covers ack95_11_13_ 26 10 32 11:=
  byTotal 29 uack95_11_13_59 uack95_11_13_62
private theorem uack95_11_13_64:Covers ack95_11_13_ 26 12 32 13:=
  checked 230 7069190213790335 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_65:Covers ack95_11_13_ 26 10 32 13:=
  byIndex 11 uack95_11_13_63 uack95_11_13_64
private theorem uack95_11_13_66:Covers ack95_11_13_ 33 10 35 10:=
  checked 229 4340584905694287 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_67:Covers ack95_11_13_ 33 11 35 11:=
  checked 231 4592264198338451 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_68:Covers ack95_11_13_ 33 10 35 11:=
  byIndex 10 uack95_11_13_66 uack95_11_13_67
private theorem uack95_11_13_69:Covers ack95_11_13_ 36 10 38 10:=
  checked 230 4674032616593218 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_70:Covers ack95_11_13_ 36 11 38 11:=
  checked 233 4919373375270219 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_71:Covers ack95_11_13_ 36 10 38 11:=
  byIndex 10 uack95_11_13_69 uack95_11_13_70
private theorem uack95_11_13_72:Covers ack95_11_13_ 33 10 38 11:=
  byTotal 35 uack95_11_13_68 uack95_11_13_71
private theorem uack95_11_13_73:Covers ack95_11_13_ 33 12 38 13:=
  checked 233 8184496201558703 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_74:Covers ack95_11_13_ 33 10 38 13:=
  byIndex 11 uack95_11_13_72 uack95_11_13_73
private theorem uack95_11_13_75:Covers ack95_11_13_ 26 10 38 13:=
  byTotal 32 uack95_11_13_65 uack95_11_13_74
private theorem uack95_11_13_76:Covers ack95_11_13_ 26 14 38 16:=
  checked 234 12812839458957344 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_77:Covers ack95_11_13_ 26 10 38 16:=
  byIndex 13 uack95_11_13_75 uack95_11_13_76
private theorem uack95_11_13_78:Covers ack95_11_13_ 39 10 41 10:=
  checked 232 4977705390904396 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_79:Covers ack95_11_13_ 39 11 41 11:=
  checked 234 5266595014108850 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_80:Covers ack95_11_13_ 39 10 41 11:=
  byIndex 10 uack95_11_13_78 uack95_11_13_79
private theorem uack95_11_13_81:Covers ack95_11_13_ 42 10 44 10:=
  checked 233 5302362705302028 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_82:Covers ack95_11_13_ 42 11 44 11:=
  checked 235 5610110592733489 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_83:Covers ack95_11_13_ 42 10 44 11:=
  byIndex 10 uack95_11_13_81 uack95_11_13_82
private theorem uack95_11_13_84:Covers ack95_11_13_ 39 10 44 11:=
  byTotal 41 uack95_11_13_80 uack95_11_13_83
private theorem uack95_11_13_85:Covers ack95_11_13_ 39 12 44 13:=
  checked 236 9264153153397401 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_86:Covers ack95_11_13_ 39 10 44 13:=
  byIndex 11 uack95_11_13_84 uack95_11_13_85
private theorem uack95_11_13_87:Covers ack95_11_13_ 45 10 47 10:=
  checked 234 5623504358309020 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_88:Covers ack95_11_13_ 45 11 47 11:=
  checked 236 5950028370445053 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_89:Covers ack95_11_13_ 45 10 47 11:=
  byIndex 10 uack95_11_13_87 uack95_11_13_88
private theorem uack95_11_13_90:Covers ack95_11_13_ 48 10 50 10:=
  checked 235 5941211449395884 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_91:Covers ack95_11_13_ 48 11 50 11:=
  checked 237 6286278144530588 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_92:Covers ack95_11_13_ 48 10 50 11:=
  byIndex 10 uack95_11_13_90 uack95_11_13_91
private theorem uack95_11_13_93:Covers ack95_11_13_ 45 10 50 11:=
  byTotal 47 uack95_11_13_89 uack95_11_13_92
private theorem uack95_11_13_94:Covers ack95_11_13_ 45 12 50 13:=
  checked 237 10415450384397854 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_95:Covers ack95_11_13_ 45 10 50 13:=
  byIndex 11 uack95_11_13_93 uack95_11_13_94
private theorem uack95_11_13_96:Covers ack95_11_13_ 39 10 50 13:=
  byTotal 44 uack95_11_13_86 uack95_11_13_95
private theorem uack95_11_13_97:Covers ack95_11_13_ 39 14 50 16:=
  checked 239 16158646374480455 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_98:Covers ack95_11_13_ 39 10 50 16:=
  byIndex 13 uack95_11_13_96 uack95_11_13_97
private theorem uack95_11_13_99:Covers ack95_11_13_ 26 10 50 16:=
  byTotal 38 uack95_11_13_77 uack95_11_13_98
private theorem uack95_11_13_100:Covers ack95_11_13_ 26 3 50 16:=
  byIndex 9 uack95_11_13_56 uack95_11_13_99
private theorem uack95_11_13_101:Covers ack95_11_13_ 1 3 50 16:=
  byTotal 25 uack95_11_13_49 uack95_11_13_100
private theorem uack95_11_13_102:Covers ack95_11_13_ 1 17 25 23:=
  checked 230 18734726379658315 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_103:Covers ack95_11_13_ 1 24 25 29:=
  checked 242 31311841606317109 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_104:Covers ack95_11_13_ 1 17 25 29:=
  byIndex 23 uack95_11_13_102 uack95_11_13_103
private theorem uack95_11_13_105:Covers ack95_11_13_ 26 17 38 23:=
  checked 239 25843826506236735 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_106:Covers ack95_11_13_ 39 17 50 20:=
  checked 242 23913916872418854 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_107:Covers ack95_11_13_ 39 21 50 23:=
  checked 246 32027959760545925 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_108:Covers ack95_11_13_ 39 17 50 23:=
  byIndex 20 uack95_11_13_106 uack95_11_13_107
private theorem uack95_11_13_109:Covers ack95_11_13_ 26 17 50 23:=
  byTotal 38 uack95_11_13_105 uack95_11_13_108
private theorem uack95_11_13_110:Covers ack95_11_13_ 26 24 38 29:=
  checked 246 39865945526497372 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_111:Covers ack95_11_13_ 39 24 50 26:=
  checked 248 41672266870301117 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_112:Covers ack95_11_13_ 39 27 44 29:=
  checked 250 44479303987068394 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_113:Covers ack95_11_13_ 45 27 50 28:=
  checked 251 45828675649292851 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_114:Covers ack95_11_13_ 45 29 50 29:=
  checked 251 49608844736271694 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_13_115:Covers ack95_11_13_ 45 27 50 29:=
  byIndex 28 uack95_11_13_113 uack95_11_13_114
private theorem uack95_11_13_116:Covers ack95_11_13_ 39 27 50 29:=
  byTotal 44 uack95_11_13_112 uack95_11_13_115
private theorem uack95_11_13_117:Covers ack95_11_13_ 39 24 50 29:=
  byIndex 26 uack95_11_13_111 uack95_11_13_116
private theorem uack95_11_13_118:Covers ack95_11_13_ 26 24 50 29:=
  byTotal 38 uack95_11_13_110 uack95_11_13_117
private theorem uack95_11_13_119:Covers ack95_11_13_ 26 17 50 29:=
  byIndex 23 uack95_11_13_109 uack95_11_13_118
private theorem uack95_11_13_120:Covers ack95_11_13_ 1 17 50 29:=
  byTotal 25 uack95_11_13_104 uack95_11_13_119
private theorem uack95_11_13_121:Covers ack95_11_13_ 1 3 50 29:=
  byIndex 16 uack95_11_13_101 uack95_11_13_120
private theorem lack95_11_13_1:LowCovers ack95_11_13_ 1 2 50 29:=
  checkedLow 3344138712151453 rfl (by unfold Allows; decide)
theorem ack95_11_13__cert:Certified ack95_11_13_ ∧ LowCertified ack95_11_13_:=
  ⟨uack95_11_13_121,lack95_11_13_1⟩

def ack95_11_18_:Plan:=pref 18 11 54 15 3 21572703996908245
private theorem uack95_11_18_1:Covers ack95_11_18_ 1 3 14 9:=
  checked 142 2912953738779383 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_2:Covers ack95_11_18_ 15 3 27 9:=
  checked 201 3648141174006524 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_3:Covers ack95_11_18_ 1 3 27 9:=
  byTotal 14 uack95_11_18_1 uack95_11_18_2
private theorem uack95_11_18_4:Covers ack95_11_18_ 1 10 4 10:=
  checked 229 1287922525983105 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_5:Covers ack95_11_18_ 1 11 4 11:=
  checked 233 1369773730315715 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_6:Covers ack95_11_18_ 1 10 4 11:=
  byIndex 10 uack95_11_18_4 uack95_11_18_5
private theorem uack95_11_18_7:Covers ack95_11_18_ 5 10 7 10:=
  checked 232 1377941339554863 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_8:Covers ack95_11_18_ 5 11 7 11:=
  checked 235 1463924164453085 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_9:Covers ack95_11_18_ 5 10 7 11:=
  byIndex 10 uack95_11_18_7 uack95_11_18_8
private theorem uack95_11_18_10:Covers ack95_11_18_ 1 10 7 11:=
  byTotal 4 uack95_11_18_6 uack95_11_18_9
private theorem uack95_11_18_11:Covers ack95_11_18_ 1 12 7 12:=
  checked 236 1562884302544002 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_12:Covers ack95_11_18_ 1 10 7 12:=
  byIndex 11 uack95_11_18_10 uack95_11_18_11
private theorem uack95_11_18_13:Covers ack95_11_18_ 8 10 11 10:=
  checked 234 1508656956736347 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_14:Covers ack95_11_18_ 8 11 11 11:=
  checked 237 1591670210808299 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_15:Covers ack95_11_18_ 8 10 11 11:=
  byIndex 10 uack95_11_18_13 uack95_11_18_14
private theorem uack95_11_18_16:Covers ack95_11_18_ 12 10 14 10:=
  checked 236 1735747759650614 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_17:Covers ack95_11_18_ 12 11 14 11:=
  checked 239 1827621388177269 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_18:Covers ack95_11_18_ 12 10 14 11:=
  byIndex 10 uack95_11_18_16 uack95_11_18_17
private theorem uack95_11_18_19:Covers ack95_11_18_ 8 10 14 11:=
  byTotal 11 uack95_11_18_15 uack95_11_18_18
private theorem uack95_11_18_20:Covers ack95_11_18_ 8 12 14 12:=
  checked 239 1945660514527022 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_21:Covers ack95_11_18_ 8 10 14 12:=
  byIndex 11 uack95_11_18_19 uack95_11_18_20
private theorem uack95_11_18_22:Covers ack95_11_18_ 1 10 14 12:=
  byTotal 7 uack95_11_18_12 uack95_11_18_21
private theorem uack95_11_18_23:Covers ack95_11_18_ 1 13 14 15:=
  checked 238 3542670019091636 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_24:Covers ack95_11_18_ 1 10 14 15:=
  byIndex 12 uack95_11_18_22 uack95_11_18_23
private theorem uack95_11_18_25:Covers ack95_11_18_ 15 10 18 10:=
  checked 238 2173472162068171 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_26:Covers ack95_11_18_ 15 11 18 11:=
  checked 240 2300030311307839 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_27:Covers ack95_11_18_ 15 10 18 11:=
  byIndex 10 uack95_11_18_25 uack95_11_18_26
private theorem uack95_11_18_28:Covers ack95_11_18_ 19 10 21 10:=
  checked 239 2502134285443408 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_29:Covers ack95_11_18_ 19 11 21 11:=
  checked 241 2647771437951782 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_30:Covers ack95_11_18_ 19 10 21 11:=
  byIndex 10 uack95_11_18_28 uack95_11_18_29
private theorem uack95_11_18_31:Covers ack95_11_18_ 15 10 21 11:=
  byTotal 18 uack95_11_18_27 uack95_11_18_30
private theorem uack95_11_18_32:Covers ack95_11_18_ 15 12 21 12:=
  checked 242 2804516025929316 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_33:Covers ack95_11_18_ 15 10 21 12:=
  byIndex 11 uack95_11_18_31 uack95_11_18_32
private theorem uack95_11_18_34:Covers ack95_11_18_ 22 10 24 10:=
  checked 241 2813037181561457 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_35:Covers ack95_11_18_ 22 11 24 11:=
  checked 242 2991937915028174 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_36:Covers ack95_11_18_ 22 10 24 11:=
  byIndex 10 uack95_11_18_34 uack95_11_18_35
private theorem uack95_11_18_37:Covers ack95_11_18_ 25 10 27 10:=
  checked 242 3133289769509872 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_38:Covers ack95_11_18_ 25 11 27 11:=
  checked 243 3332524359982229 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_39:Covers ack95_11_18_ 25 10 27 11:=
  byIndex 10 uack95_11_18_37 uack95_11_18_38
private theorem uack95_11_18_40:Covers ack95_11_18_ 22 10 27 11:=
  byTotal 24 uack95_11_18_36 uack95_11_18_39
private theorem uack95_11_18_41:Covers ack95_11_18_ 22 12 27 12:=
  checked 244 3529737490678792 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_42:Covers ack95_11_18_ 22 10 27 12:=
  byIndex 11 uack95_11_18_40 uack95_11_18_41
private theorem uack95_11_18_43:Covers ack95_11_18_ 15 10 27 12:=
  byTotal 21 uack95_11_18_33 uack95_11_18_42
private theorem uack95_11_18_44:Covers ack95_11_18_ 15 13 27 15:=
  checked 243 6038539239881726 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_45:Covers ack95_11_18_ 15 10 27 15:=
  byIndex 12 uack95_11_18_43 uack95_11_18_44
private theorem uack95_11_18_46:Covers ack95_11_18_ 1 10 27 15:=
  byTotal 14 uack95_11_18_24 uack95_11_18_45
private theorem uack95_11_18_47:Covers ack95_11_18_ 1 3 27 15:=
  byIndex 9 uack95_11_18_3 uack95_11_18_46
private theorem uack95_11_18_48:Covers ack95_11_18_ 28 3 41 6:=
  checked 222 2130789811347897 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_49:Covers ack95_11_18_ 28 7 41 9:=
  checked 237 4483996736164920 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_50:Covers ack95_11_18_ 28 3 41 9:=
  byIndex 6 uack95_11_18_48 uack95_11_18_49
private theorem uack95_11_18_51:Covers ack95_11_18_ 42 3 54 6:=
  checked 233 2638293660381250 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_52:Covers ack95_11_18_ 42 7 54 9:=
  checked 242 5719767385213064 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_53:Covers ack95_11_18_ 42 3 54 9:=
  byIndex 6 uack95_11_18_51 uack95_11_18_52
private theorem uack95_11_18_54:Covers ack95_11_18_ 28 3 54 9:=
  byTotal 41 uack95_11_18_50 uack95_11_18_53
private theorem uack95_11_18_55:Covers ack95_11_18_ 28 10 31 10:=
  checked 243 3561117414994976 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_56:Covers ack95_11_18_ 28 11 31 11:=
  checked 244 3787537144129342 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_57:Covers ack95_11_18_ 28 10 31 11:=
  byIndex 10 uack95_11_18_55 uack95_11_18_56
private theorem uack95_11_18_58:Covers ack95_11_18_ 32 10 34 10:=
  checked 244 3874200365336639 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_59:Covers ack95_11_18_ 32 11 34 11:=
  checked 246 4099939130228883 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_60:Covers ack95_11_18_ 32 10 34 11:=
  byIndex 10 uack95_11_18_58 uack95_11_18_59
private theorem uack95_11_18_61:Covers ack95_11_18_ 28 10 34 11:=
  byTotal 31 uack95_11_18_57 uack95_11_18_60
private theorem uack95_11_18_62:Covers ack95_11_18_ 28 12 34 12:=
  checked 246 4364437694080663 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_63:Covers ack95_11_18_ 28 10 34 12:=
  byIndex 11 uack95_11_18_61 uack95_11_18_62
private theorem uack95_11_18_64:Covers ack95_11_18_ 35 10 38 10:=
  checked 245 4293865591539936 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_65:Covers ack95_11_18_ 35 11 38 11:=
  checked 246 4566910208010042 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_66:Covers ack95_11_18_ 35 10 38 11:=
  byIndex 10 uack95_11_18_64 uack95_11_18_65
private theorem uack95_11_18_67:Covers ack95_11_18_ 39 10 41 10:=
  checked 246 4599981175562123 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_68:Covers ack95_11_18_ 39 11 41 11:=
  checked 247 4892525759100884 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_69:Covers ack95_11_18_ 39 10 41 11:=
  byIndex 10 uack95_11_18_67 uack95_11_18_68
private theorem uack95_11_18_70:Covers ack95_11_18_ 35 10 41 11:=
  byTotal 38 uack95_11_18_66 uack95_11_18_69
private theorem uack95_11_18_71:Covers ack95_11_18_ 35 12 41 12:=
  checked 247 5208097964109427 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_72:Covers ack95_11_18_ 35 10 41 12:=
  byIndex 11 uack95_11_18_70 uack95_11_18_71
private theorem uack95_11_18_73:Covers ack95_11_18_ 28 10 41 12:=
  byTotal 34 uack95_11_18_63 uack95_11_18_72
private theorem uack95_11_18_74:Covers ack95_11_18_ 28 13 41 15:=
  checked 247 8855101436575786 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_75:Covers ack95_11_18_ 28 10 41 15:=
  byIndex 12 uack95_11_18_73 uack95_11_18_74
private theorem uack95_11_18_76:Covers ack95_11_18_ 42 10 45 10:=
  checked 247 5011621182029721 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_77:Covers ack95_11_18_ 42 11 45 11:=
  checked 248 5330427936436440 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_78:Covers ack95_11_18_ 42 10 45 11:=
  byIndex 10 uack95_11_18_76 uack95_11_18_77
private theorem uack95_11_18_79:Covers ack95_11_18_ 46 10 48 10:=
  checked 248 5310981740586795 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_80:Covers ack95_11_18_ 46 11 48 11:=
  checked 249 5648840060584866 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_81:Covers ack95_11_18_ 46 10 48 11:=
  byIndex 10 uack95_11_18_79 uack95_11_18_80
private theorem uack95_11_18_82:Covers ack95_11_18_ 42 10 48 11:=
  byTotal 45 uack95_11_18_78 uack95_11_18_81
private theorem uack95_11_18_83:Covers ack95_11_18_ 42 12 48 12:=
  checked 249 6013161921665658 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_84:Covers ack95_11_18_ 42 10 48 12:=
  byIndex 11 uack95_11_18_82 uack95_11_18_83
private theorem uack95_11_18_85:Covers ack95_11_18_ 49 10 51 10:=
  checked 248 5635339203470722 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_86:Covers ack95_11_18_ 49 11 51 11:=
  checked 249 5993793013930539 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_87:Covers ack95_11_18_ 49 10 51 11:=
  byIndex 10 uack95_11_18_85 uack95_11_18_86
private theorem uack95_11_18_88:Covers ack95_11_18_ 52 10 54 10:=
  checked 249 5929967881429555 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_89:Covers ack95_11_18_ 52 11 54 11:=
  checked 250 6307226104720276 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_90:Covers ack95_11_18_ 52 10 54 11:=
  byIndex 10 uack95_11_18_88 uack95_11_18_89
private theorem uack95_11_18_91:Covers ack95_11_18_ 49 10 54 11:=
  byTotal 51 uack95_11_18_87 uack95_11_18_90
private theorem uack95_11_18_92:Covers ack95_11_18_ 49 12 54 12:=
  checked 250 6713972394029815 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_93:Covers ack95_11_18_ 49 10 54 12:=
  byIndex 11 uack95_11_18_91 uack95_11_18_92
private theorem uack95_11_18_94:Covers ack95_11_18_ 42 10 54 12:=
  byTotal 48 uack95_11_18_84 uack95_11_18_93
private theorem uack95_11_18_95:Covers ack95_11_18_ 42 13 54 15:=
  checked 250 11409348379466057 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_18_96:Covers ack95_11_18_ 42 10 54 15:=
  byIndex 12 uack95_11_18_94 uack95_11_18_95
private theorem uack95_11_18_97:Covers ack95_11_18_ 28 10 54 15:=
  byTotal 41 uack95_11_18_75 uack95_11_18_96
private theorem uack95_11_18_98:Covers ack95_11_18_ 28 3 54 15:=
  byIndex 9 uack95_11_18_54 uack95_11_18_97
private theorem uack95_11_18_99:Covers ack95_11_18_ 1 3 54 15:=
  byTotal 27 uack95_11_18_47 uack95_11_18_98
private theorem lack95_11_18_1:LowCovers ack95_11_18_ 1 2 54 15:=
  checkedLow 1069664896103274 rfl (by unfold Allows; decide)
theorem ack95_11_18__cert:Certified ack95_11_18_ ∧ LowCertified ack95_11_18_:=
  ⟨uack95_11_18_99,lack95_11_18_1⟩

def ack95_11_21_:Plan:=pref 21 11 33 13 3 9696784579990464
private theorem uack95_11_21_1:Covers ack95_11_21_ 1 3 17 8:=
  checked 190 1303881093086427 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_2:Covers ack95_11_21_ 1 9 5 10:=
  checked 241 1226462692452958 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_3:Covers ack95_11_21_ 1 11 5 11:=
  checked 246 1295502576109598 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_4:Covers ack95_11_21_ 1 9 5 11:=
  byIndex 10 uack95_11_21_2 uack95_11_21_3
private theorem uack95_11_21_5:Covers ack95_11_21_ 6 9 9 10:=
  checked 244 1345541176188491 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_6:Covers ack95_11_21_ 6 11 9 11:=
  checked 248 1417389499946924 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_7:Covers ack95_11_21_ 6 9 9 11:=
  byIndex 10 uack95_11_21_5 uack95_11_21_6
private theorem uack95_11_21_8:Covers ack95_11_21_ 1 9 9 11:=
  byTotal 5 uack95_11_21_4 uack95_11_21_7
private theorem uack95_11_21_9:Covers ack95_11_21_ 1 12 9 13:=
  checked 248 1953333694368391 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_10:Covers ack95_11_21_ 1 9 9 13:=
  byIndex 11 uack95_11_21_8 uack95_11_21_9
private theorem uack95_11_21_11:Covers ack95_11_21_ 10 9 13 10:=
  checked 246 1521118129984020 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_12:Covers ack95_11_21_ 10 11 13 11:=
  checked 249 1601704951925044 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_13:Covers ack95_11_21_ 10 9 13 11:=
  byIndex 10 uack95_11_21_11 uack95_11_21_12
private theorem uack95_11_21_14:Covers ack95_11_21_ 14 9 17 10:=
  checked 247 1948243155112060 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_15:Covers ack95_11_21_ 14 11 17 11:=
  checked 250 2051470921447245 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_16:Covers ack95_11_21_ 14 9 17 11:=
  byIndex 10 uack95_11_21_14 uack95_11_21_15
private theorem uack95_11_21_17:Covers ack95_11_21_ 10 9 17 11:=
  byTotal 13 uack95_11_21_13 uack95_11_21_16
private theorem uack95_11_21_18:Covers ack95_11_21_ 10 12 17 13:=
  checked 251 2643984186969145 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_19:Covers ack95_11_21_ 10 9 17 13:=
  byIndex 11 uack95_11_21_17 uack95_11_21_18
private theorem uack95_11_21_20:Covers ack95_11_21_ 1 9 17 13:=
  byTotal 9 uack95_11_21_10 uack95_11_21_19
private theorem uack95_11_21_21:Covers ack95_11_21_ 1 3 17 13:=
  byIndex 8 uack95_11_21_1 uack95_11_21_20
private theorem uack95_11_21_22:Covers ack95_11_21_ 18 3 33 8:=
  checked 230 1998921162323930 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_23:Covers ack95_11_21_ 18 9 21 10:=
  checked 249 2359282052557666 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_24:Covers ack95_11_21_ 18 11 21 11:=
  checked 251 2496742925384377 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_25:Covers ack95_11_21_ 18 9 21 11:=
  byIndex 10 uack95_11_21_23 uack95_11_21_24
private theorem uack95_11_21_26:Covers ack95_11_21_ 22 9 25 10:=
  checked 250 2775744071621695 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_27:Covers ack95_11_21_ 22 11 25 11:=
  checked 252 2937536144261638 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_28:Covers ack95_11_21_ 22 9 25 11:=
  byIndex 10 uack95_11_21_26 uack95_11_21_27
private theorem uack95_11_21_29:Covers ack95_11_21_ 18 9 25 11:=
  byTotal 21 uack95_11_21_25 uack95_11_21_28
private theorem uack95_11_21_30:Covers ack95_11_21_ 18 12 25 13:=
  checked 253 3781278064467550 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_31:Covers ack95_11_21_ 18 9 25 13:=
  byIndex 11 uack95_11_21_29 uack95_11_21_30
private theorem uack95_11_21_32:Covers ack95_11_21_ 26 9 29 10:=
  checked 251 3188039224612832 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_33:Covers ack95_11_21_ 26 11 29 11:=
  checked 253 3373921083030712 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_34:Covers ack95_11_21_ 26 9 29 11:=
  byIndex 10 uack95_11_21_32 uack95_11_21_33
private theorem uack95_11_21_35:Covers ack95_11_21_ 30 9 33 10:=
  checked 252 3596176419030010 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_36:Covers ack95_11_21_ 30 11 33 11:=
  checked 254 3805988193663934 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_37:Covers ack95_11_21_ 30 9 33 11:=
  byIndex 10 uack95_11_21_35 uack95_11_21_36
private theorem uack95_11_21_38:Covers ack95_11_21_ 26 9 33 11:=
  byTotal 29 uack95_11_21_34 uack95_11_21_37
private theorem uack95_11_21_39:Covers ack95_11_21_ 26 12 33 13:=
  checked 254 4920176525364930 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_11_21_40:Covers ack95_11_21_ 26 9 33 13:=
  byIndex 11 uack95_11_21_38 uack95_11_21_39
private theorem uack95_11_21_41:Covers ack95_11_21_ 18 9 33 13:=
  byTotal 25 uack95_11_21_31 uack95_11_21_40
private theorem uack95_11_21_42:Covers ack95_11_21_ 18 3 33 13:=
  byIndex 8 uack95_11_21_22 uack95_11_21_41
private theorem uack95_11_21_43:Covers ack95_11_21_ 1 3 33 13:=
  byTotal 17 uack95_11_21_21 uack95_11_21_42
private theorem lack95_11_21_1:LowCovers ack95_11_21_ 1 2 33 13:=
  checkedLow 448778133935068 rfl (by unfold Allows; decide)
theorem ack95_11_21__cert:Certified ack95_11_21_ ∧ LowCertified ack95_11_21_:=
  ⟨uack95_11_21_43,lack95_11_21_1⟩


end
end Koala6979.Proof08
