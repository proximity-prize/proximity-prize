import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_8_7_:Plan:=pref 7 8 86 40 12 192250676926017817
private theorem uack95_8_7_1:Covers ack95_8_7_ 1 3 11 5:=
  checked 14 3761238634635949 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_2:Covers ack95_8_7_ 1 6 11 7:=
  checked 14 15078995830148269 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_3:Covers ack95_8_7_ 1 3 11 7:=
  byIndex 5 uack95_8_7_1 uack95_8_7_2
private theorem uack95_8_7_4:Covers ack95_8_7_ 12 3 22 5:=
  checked 14 7646343994121629 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_5:Covers ack95_8_7_ 12 6 22 7:=
  checked 63 5366185426357302 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_6:Covers ack95_8_7_ 12 3 22 7:=
  byIndex 5 uack95_8_7_4 uack95_8_7_5
private theorem uack95_8_7_7:Covers ack95_8_7_ 1 3 22 7:=
  byTotal 11 uack95_8_7_3 uack95_8_7_6
private theorem uack95_8_7_8:Covers ack95_8_7_ 1 8 22 12:=
  checked 58 22174716232233302 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_9:Covers ack95_8_7_ 1 3 22 12:=
  byIndex 7 uack95_8_7_7 uack95_8_7_8
private theorem uack95_8_7_10:Covers ack95_8_7_ 23 3 33 7:=
  checked 41 12810905423341852 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_11:Covers ack95_8_7_ 34 3 43 7:=
  checked 92 6928932561423883 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_12:Covers ack95_8_7_ 23 3 43 7:=
  byTotal 33 uack95_8_7_10 uack95_8_7_11
private theorem uack95_8_7_13:Covers ack95_8_7_ 23 8 43 12:=
  checked 132 17304566038479935 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_14:Covers ack95_8_7_ 23 3 43 12:=
  byIndex 7 uack95_8_7_12 uack95_8_7_13
private theorem uack95_8_7_15:Covers ack95_8_7_ 1 3 43 12:=
  byTotal 22 uack95_8_7_9 uack95_8_7_14
private theorem uack95_8_7_16:Covers ack95_8_7_ 1 13 43 21:=
  checked 138 52453355568609538 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_17:Covers ack95_8_7_ 1 3 43 21:=
  byIndex 12 uack95_8_7_15 uack95_8_7_16
private theorem uack95_8_7_18:Covers ack95_8_7_ 44 3 65 7:=
  checked 122 7687885321605770 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_19:Covers ack95_8_7_ 44 8 65 12:=
  checked 166 20070717179398415 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_20:Covers ack95_8_7_ 44 3 65 12:=
  byIndex 7 uack95_8_7_18 uack95_8_7_19
private theorem uack95_8_7_21:Covers ack95_8_7_ 66 3 86 7:=
  checked 162 7431334767679963 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_22:Covers ack95_8_7_ 66 8 86 12:=
  checked 187 23094014275652693 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_23:Covers ack95_8_7_ 66 3 86 12:=
  byIndex 7 uack95_8_7_21 uack95_8_7_22
private theorem uack95_8_7_24:Covers ack95_8_7_ 44 3 86 12:=
  byTotal 65 uack95_8_7_20 uack95_8_7_23
private theorem uack95_8_7_25:Covers ack95_8_7_ 44 13 65 21:=
  checked 190 54337389627881806 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_26:Covers ack95_8_7_ 66 13 86 17:=
  checked 203 36093118572864755 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_27:Covers ack95_8_7_ 66 18 86 21:=
  checked 213 62365728201688232 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_28:Covers ack95_8_7_ 66 13 86 21:=
  byIndex 17 uack95_8_7_26 uack95_8_7_27
private theorem uack95_8_7_29:Covers ack95_8_7_ 44 13 86 21:=
  byTotal 65 uack95_8_7_25 uack95_8_7_28
private theorem uack95_8_7_30:Covers ack95_8_7_ 44 3 86 21:=
  byIndex 12 uack95_8_7_24 uack95_8_7_29
private theorem uack95_8_7_31:Covers ack95_8_7_ 1 3 86 21:=
  byTotal 43 uack95_8_7_17 uack95_8_7_30
private theorem uack95_8_7_32:Covers ack95_8_7_ 1 22 43 31:=
  checked 191 79836879774927041 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_33:Covers ack95_8_7_ 1 32 43 40:=
  checked 215 113635045791110281 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_34:Covers ack95_8_7_ 1 22 43 40:=
  byIndex 31 uack95_8_7_32 uack95_8_7_33
private theorem uack95_8_7_35:Covers ack95_8_7_ 44 22 65 31:=
  checked 213 102650116673765407 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_36:Covers ack95_8_7_ 66 22 86 26:=
  checked 220 83591713176764344 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_37:Covers ack95_8_7_ 66 27 86 31:=
  checked 226 124425972663775651 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_38:Covers ack95_8_7_ 66 22 86 31:=
  byIndex 26 uack95_8_7_36 uack95_8_7_37
private theorem uack95_8_7_39:Covers ack95_8_7_ 44 22 86 31:=
  byTotal 65 uack95_8_7_35 uack95_8_7_38
private theorem uack95_8_7_40:Covers ack95_8_7_ 44 32 65 36:=
  checked 226 137741966362921496 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_41:Covers ack95_8_7_ 44 37 65 40:=
  checked 231 150478052708618203 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_42:Covers ack95_8_7_ 44 32 65 40:=
  byIndex 36 uack95_8_7_40 uack95_8_7_41
private theorem uack95_8_7_43:Covers ack95_8_7_ 66 32 76 34:=
  checked 231 131738353164806703 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_44:Covers ack95_8_7_ 66 35 76 36:=
  checked 233 153319143647385879 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_45:Covers ack95_8_7_ 66 32 76 36:=
  byIndex 34 uack95_8_7_43 uack95_8_7_44
private theorem uack95_8_7_46:Covers ack95_8_7_ 77 32 86 34:=
  checked 232 146929435986936626 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_47:Covers ack95_8_7_ 77 35 81 36:=
  checked 235 160942287524580508 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_48:Covers ack95_8_7_ 82 35 84 36:=
  checked 235 166400808222240771 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_49:Covers ack95_8_7_ 85 35 86 35:=
  checked 236 147053174225558486 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_50:Covers ack95_8_7_ 85 36 86 36:=
  checked 236 169222136381134866 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_51:Covers ack95_8_7_ 85 35 86 36:=
  byIndex 35 uack95_8_7_49 uack95_8_7_50
private theorem uack95_8_7_52:Covers ack95_8_7_ 82 35 86 36:=
  byTotal 84 uack95_8_7_48 uack95_8_7_51
private theorem uack95_8_7_53:Covers ack95_8_7_ 77 35 86 36:=
  byTotal 81 uack95_8_7_47 uack95_8_7_52
private theorem uack95_8_7_54:Covers ack95_8_7_ 77 32 86 36:=
  byIndex 34 uack95_8_7_46 uack95_8_7_53
private theorem uack95_8_7_55:Covers ack95_8_7_ 66 32 86 36:=
  byTotal 76 uack95_8_7_45 uack95_8_7_54
private theorem uack95_8_7_56:Covers ack95_8_7_ 66 37 76 40:=
  checked 234 170710289266733309 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_57:Covers ack95_8_7_ 77 37 86 38:=
  checked 236 175730648364373542 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_58:Covers ack95_8_7_ 77 39 81 40:=
  checked 237 178301032610475056 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_59:Covers ack95_8_7_ 82 39 86 40:=
  checked 238 187432861350747529 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_60:Covers ack95_8_7_ 77 39 86 40:=
  byTotal 81 uack95_8_7_58 uack95_8_7_59
private theorem uack95_8_7_61:Covers ack95_8_7_ 77 37 86 40:=
  byIndex 38 uack95_8_7_57 uack95_8_7_60
private theorem uack95_8_7_62:Covers ack95_8_7_ 66 37 86 40:=
  byTotal 76 uack95_8_7_56 uack95_8_7_61
private theorem uack95_8_7_63:Covers ack95_8_7_ 66 32 86 40:=
  byIndex 36 uack95_8_7_55 uack95_8_7_62
private theorem uack95_8_7_64:Covers ack95_8_7_ 44 32 86 40:=
  byTotal 65 uack95_8_7_42 uack95_8_7_63
private theorem uack95_8_7_65:Covers ack95_8_7_ 44 22 86 40:=
  byIndex 31 uack95_8_7_39 uack95_8_7_64
private theorem uack95_8_7_66:Covers ack95_8_7_ 1 22 86 40:=
  byTotal 43 uack95_8_7_34 uack95_8_7_65
private theorem uack95_8_7_67:Covers ack95_8_7_ 1 3 86 40:=
  byIndex 21 uack95_8_7_31 uack95_8_7_66
private theorem lack95_8_7_1:LowCovers ack95_8_7_ 1 2 86 21:=
  checkedLow 3571342400811753 rfl (by unfold Allows; decide)
private theorem lack95_8_7_2:LowCovers ack95_8_7_ 1 22 86 40:=
  checkedLow 12042530773973934 rfl (by unfold Allows; decide)
private theorem lack95_8_7_3:LowCovers ack95_8_7_ 1 2 86 40:=
  lowIndex 21 lack95_8_7_1 lack95_8_7_2
theorem ack95_8_7__cert:Certified ack95_8_7_ ∧ LowCertified ack95_8_7_:=
  ⟨uack95_8_7_67,lack95_8_7_3⟩

def ack95_8_14_:Plan:=pref 14 8 86 40 12 182238677409587568
private theorem uack95_8_14_1:Covers ack95_8_14_ 1 3 11 5:=
  checked 14 3761238634635949 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_2:Covers ack95_8_14_ 1 6 11 7:=
  checked 47 3707754599613693 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_3:Covers ack95_8_14_ 1 3 11 7:=
  byIndex 5 uack95_8_14_1 uack95_8_14_2
private theorem uack95_8_14_4:Covers ack95_8_14_ 12 3 22 5:=
  checked 15 7005648490211347 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_5:Covers ack95_8_14_ 12 6 22 7:=
  checked 105 3077765343397730 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_6:Covers ack95_8_14_ 12 3 22 7:=
  byIndex 5 uack95_8_14_4 uack95_8_14_5
private theorem uack95_8_14_7:Covers ack95_8_14_ 1 3 22 7:=
  byTotal 11 uack95_8_14_3 uack95_8_14_6
private theorem uack95_8_14_8:Covers ack95_8_14_ 1 8 22 12:=
  checked 101 12114688722251167 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_9:Covers ack95_8_14_ 1 3 22 12:=
  byIndex 7 uack95_8_14_7 uack95_8_14_8
private theorem uack95_8_14_10:Covers ack95_8_14_ 23 3 43 7:=
  checked 88 7256933628102889 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_11:Covers ack95_8_14_ 23 8 43 12:=
  checked 160 13907508172555074 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_12:Covers ack95_8_14_ 23 3 43 12:=
  byIndex 7 uack95_8_14_10 uack95_8_14_11
private theorem uack95_8_14_13:Covers ack95_8_14_ 1 3 43 12:=
  byTotal 22 uack95_8_14_9 uack95_8_14_12
private theorem uack95_8_14_14:Covers ack95_8_14_ 1 13 43 21:=
  checked 165 42612308350076179 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_15:Covers ack95_8_14_ 1 3 43 21:=
  byIndex 12 uack95_8_14_13 uack95_8_14_14
private theorem uack95_8_14_16:Covers ack95_8_14_ 44 3 65 7:=
  checked 153 5978892459966736 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_17:Covers ack95_8_14_ 44 8 65 12:=
  checked 187 17466606772841853 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_18:Covers ack95_8_14_ 44 3 65 12:=
  byIndex 7 uack95_8_14_16 uack95_8_14_17
private theorem uack95_8_14_19:Covers ack95_8_14_ 66 3 86 7:=
  checked 184 6430241912976869 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_20:Covers ack95_8_14_ 66 8 86 12:=
  checked 204 20827065688668878 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_21:Covers ack95_8_14_ 66 3 86 12:=
  byIndex 7 uack95_8_14_19 uack95_8_14_20
private theorem uack95_8_14_22:Covers ack95_8_14_ 44 3 86 12:=
  byTotal 65 uack95_8_14_18 uack95_8_14_21
private theorem uack95_8_14_23:Covers ack95_8_14_ 44 13 65 21:=
  checked 206 49078639503609762 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_24:Covers ack95_8_14_ 66 13 86 17:=
  checked 216 33406943097575604 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_25:Covers ack95_8_14_ 66 18 86 21:=
  checked 225 58042371763527450 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_26:Covers ack95_8_14_ 66 13 86 21:=
  byIndex 17 uack95_8_14_24 uack95_8_14_25
private theorem uack95_8_14_27:Covers ack95_8_14_ 44 13 86 21:=
  byTotal 65 uack95_8_14_23 uack95_8_14_26
private theorem uack95_8_14_28:Covers ack95_8_14_ 44 3 86 21:=
  byIndex 12 uack95_8_14_22 uack95_8_14_27
private theorem uack95_8_14_29:Covers ack95_8_14_ 1 3 86 21:=
  byTotal 43 uack95_8_14_15 uack95_8_14_28
private theorem uack95_8_14_30:Covers ack95_8_14_ 1 22 43 31:=
  checked 207 71421777347145463 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_31:Covers ack95_8_14_ 1 32 43 40:=
  checked 226 104316543311466261 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_32:Covers ack95_8_14_ 1 22 43 40:=
  byIndex 31 uack95_8_14_30 uack95_8_14_31
private theorem uack95_8_14_33:Covers ack95_8_14_ 44 22 65 31:=
  checked 224 95347209273274101 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_34:Covers ack95_8_14_ 66 22 86 26:=
  checked 230 78574024727128869 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_35:Covers ack95_8_14_ 66 27 86 31:=
  checked 235 117358737124561585 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_36:Covers ack95_8_14_ 66 22 86 31:=
  byIndex 26 uack95_8_14_34 uack95_8_14_35
private theorem uack95_8_14_37:Covers ack95_8_14_ 44 22 86 31:=
  byTotal 65 uack95_8_14_33 uack95_8_14_36
private theorem uack95_8_14_38:Covers ack95_8_14_ 44 32 65 40:=
  checked 235 144345077532878677 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_39:Covers ack95_8_14_ 66 32 76 34:=
  checked 239 124543312803333942 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_40:Covers ack95_8_14_ 66 35 76 36:=
  checked 240 145484741402545285 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_41:Covers ack95_8_14_ 66 32 76 36:=
  byIndex 34 uack95_8_14_39 uack95_8_14_40
private theorem uack95_8_14_42:Covers ack95_8_14_ 77 32 86 34:=
  checked 240 139161791027398190 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_43:Covers ack95_8_14_ 77 35 81 36:=
  checked 242 152885087699459793 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_44:Covers ack95_8_14_ 82 35 84 36:=
  checked 242 158159318641991021 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_45:Covers ack95_8_14_ 85 35 86 35:=
  checked 242 140633311057873520 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_46:Covers ack95_8_14_ 85 36 86 36:=
  checked 243 160904291690413506 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_47:Covers ack95_8_14_ 85 35 86 36:=
  byIndex 35 uack95_8_14_45 uack95_8_14_46
private theorem uack95_8_14_48:Covers ack95_8_14_ 82 35 86 36:=
  byTotal 84 uack95_8_14_44 uack95_8_14_47
private theorem uack95_8_14_49:Covers ack95_8_14_ 77 35 86 36:=
  byTotal 81 uack95_8_14_43 uack95_8_14_48
private theorem uack95_8_14_50:Covers ack95_8_14_ 77 32 86 36:=
  byIndex 34 uack95_8_14_42 uack95_8_14_49
private theorem uack95_8_14_51:Covers ack95_8_14_ 66 32 86 36:=
  byTotal 76 uack95_8_14_41 uack95_8_14_50
private theorem uack95_8_14_52:Covers ack95_8_14_ 66 37 76 40:=
  checked 242 161077549477547385 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_53:Covers ack95_8_14_ 77 37 86 38:=
  checked 243 167048488989082420 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_54:Covers ack95_8_14_ 77 39 81 40:=
  checked 244 169243572852414928 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_55:Covers ack95_8_14_ 82 39 84 40:=
  checked 244 175059542507188718 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_56:Covers ack95_8_14_ 85 39 86 39:=
  checked 244 169312200184284036 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_57:Covers ack95_8_14_ 85 40 86 40:=
  checked 245 178090050368715368 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_14_58:Covers ack95_8_14_ 85 39 86 40:=
  byIndex 39 uack95_8_14_56 uack95_8_14_57
private theorem uack95_8_14_59:Covers ack95_8_14_ 82 39 86 40:=
  byTotal 84 uack95_8_14_55 uack95_8_14_58
private theorem uack95_8_14_60:Covers ack95_8_14_ 77 39 86 40:=
  byTotal 81 uack95_8_14_54 uack95_8_14_59
private theorem uack95_8_14_61:Covers ack95_8_14_ 77 37 86 40:=
  byIndex 38 uack95_8_14_53 uack95_8_14_60
private theorem uack95_8_14_62:Covers ack95_8_14_ 66 37 86 40:=
  byTotal 76 uack95_8_14_52 uack95_8_14_61
private theorem uack95_8_14_63:Covers ack95_8_14_ 66 32 86 40:=
  byIndex 36 uack95_8_14_51 uack95_8_14_62
private theorem uack95_8_14_64:Covers ack95_8_14_ 44 32 86 40:=
  byTotal 65 uack95_8_14_38 uack95_8_14_63
private theorem uack95_8_14_65:Covers ack95_8_14_ 44 22 86 40:=
  byIndex 31 uack95_8_14_37 uack95_8_14_64
private theorem uack95_8_14_66:Covers ack95_8_14_ 1 22 86 40:=
  byTotal 43 uack95_8_14_32 uack95_8_14_65
private theorem uack95_8_14_67:Covers ack95_8_14_ 1 3 86 40:=
  byIndex 21 uack95_8_14_29 uack95_8_14_66
private theorem lack95_8_14_1:LowCovers ack95_8_14_ 1 2 86 21:=
  checkedLow 3571342400811753 rfl (by unfold Allows; decide)
private theorem lack95_8_14_2:LowCovers ack95_8_14_ 1 22 86 40:=
  checkedLow 12042530773973934 rfl (by unfold Allows; decide)
private theorem lack95_8_14_3:LowCovers ack95_8_14_ 1 2 86 40:=
  lowIndex 21 lack95_8_14_1 lack95_8_14_2
theorem ack95_8_14__cert:Certified ack95_8_14_ ∧ LowCertified ack95_8_14_:=
  ⟨uack95_8_14_67,lack95_8_14_3⟩

def ack95_8_16_:Plan:=pref 16 8 69 40 12 146354998493960210
private theorem uack95_8_16_1:Covers ack95_8_16_ 1 3 9 5:=
  checked 14 3054855842002189 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_2:Covers ack95_8_16_ 1 6 9 7:=
  checked 64 2219009833545368 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_3:Covers ack95_8_16_ 1 3 9 7:=
  byIndex 5 uack95_8_16_1 uack95_8_16_2
private theorem uack95_8_16_4:Covers ack95_8_16_ 10 3 18 5:=
  checked 15 5711219376427448 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_5:Covers ack95_8_16_ 10 6 18 7:=
  checked 110 2394631544101137 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_6:Covers ack95_8_16_ 10 3 18 7:=
  byIndex 5 uack95_8_16_4 uack95_8_16_5
private theorem uack95_8_16_7:Covers ack95_8_16_ 1 3 18 7:=
  byTotal 9 uack95_8_16_3 uack95_8_16_6
private theorem uack95_8_16_8:Covers ack95_8_16_ 1 8 18 12:=
  checked 114 8767346284390533 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_9:Covers ack95_8_16_ 1 3 18 12:=
  byIndex 7 uack95_8_16_7 uack95_8_16_8
private theorem uack95_8_16_10:Covers ack95_8_16_ 19 3 35 7:=
  checked 82 6379045511161543 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_11:Covers ack95_8_16_ 19 8 35 12:=
  checked 161 11290759911063387 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_12:Covers ack95_8_16_ 19 3 35 12:=
  byIndex 7 uack95_8_16_10 uack95_8_16_11
private theorem uack95_8_16_13:Covers ack95_8_16_ 1 3 35 12:=
  byTotal 18 uack95_8_16_9 uack95_8_16_12
private theorem uack95_8_16_14:Covers ack95_8_16_ 1 13 35 21:=
  checked 173 33230849273400966 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_15:Covers ack95_8_16_ 1 3 35 21:=
  byIndex 12 uack95_8_16_13 uack95_8_16_14
private theorem uack95_8_16_16:Covers ack95_8_16_ 36 3 52 7:=
  checked 144 5115561458607625 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_17:Covers ack95_8_16_ 36 8 52 12:=
  checked 185 14188468398736925 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_18:Covers ack95_8_16_ 36 3 52 12:=
  byIndex 7 uack95_8_16_16 uack95_8_16_17
private theorem uack95_8_16_19:Covers ack95_8_16_ 53 3 69 7:=
  checked 175 5458104532432030 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_20:Covers ack95_8_16_ 53 8 69 12:=
  checked 201 17033007156770801 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_21:Covers ack95_8_16_ 53 3 69 12:=
  byIndex 7 uack95_8_16_19 uack95_8_16_20
private theorem uack95_8_16_22:Covers ack95_8_16_ 36 3 69 12:=
  byTotal 52 uack95_8_16_18 uack95_8_16_21
private theorem uack95_8_16_23:Covers ack95_8_16_ 36 13 52 21:=
  checked 206 39546221118327434 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_24:Covers ack95_8_16_ 53 13 69 17:=
  checked 215 27035127275123369 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_25:Covers ack95_8_16_ 53 18 69 21:=
  checked 224 47052792239301654 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_26:Covers ack95_8_16_ 53 13 69 21:=
  byIndex 17 uack95_8_16_24 uack95_8_16_25
private theorem uack95_8_16_27:Covers ack95_8_16_ 36 13 69 21:=
  byTotal 52 uack95_8_16_23 uack95_8_16_26
private theorem uack95_8_16_28:Covers ack95_8_16_ 36 3 69 21:=
  byIndex 12 uack95_8_16_22 uack95_8_16_27
private theorem uack95_8_16_29:Covers ack95_8_16_ 1 3 69 21:=
  byTotal 35 uack95_8_16_15 uack95_8_16_28
private theorem uack95_8_16_30:Covers ack95_8_16_ 1 22 35 31:=
  checked 212 57401310457362950 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_31:Covers ack95_8_16_ 1 32 35 40:=
  checked 229 92729967625044592 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_32:Covers ack95_8_16_ 1 22 35 40:=
  byIndex 31 uack95_8_16_30 uack95_8_16_31
private theorem uack95_8_16_33:Covers ack95_8_16_ 36 22 52 31:=
  checked 225 76723860456255020 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_34:Covers ack95_8_16_ 53 22 69 26:=
  checked 230 63438384905885954 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_35:Covers ack95_8_16_ 53 27 69 31:=
  checked 235 94925377094088252 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_36:Covers ack95_8_16_ 53 22 69 31:=
  byIndex 26 uack95_8_16_34 uack95_8_16_35
private theorem uack95_8_16_37:Covers ack95_8_16_ 36 22 69 31:=
  byTotal 52 uack95_8_16_33 uack95_8_16_36
private theorem uack95_8_16_38:Covers ack95_8_16_ 36 32 52 40:=
  checked 236 116504042427972183 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_39:Covers ack95_8_16_ 53 32 61 34:=
  checked 239 100972590587814230 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_40:Covers ack95_8_16_ 53 35 61 36:=
  checked 241 117492022867290237 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_41:Covers ack95_8_16_ 53 32 61 36:=
  byIndex 34 uack95_8_16_39 uack95_8_16_40
private theorem uack95_8_16_42:Covers ack95_8_16_ 62 32 69 34:=
  checked 240 112659080006093340 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_43:Covers ack95_8_16_ 62 35 65 36:=
  checked 242 123960398915821313 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_44:Covers ack95_8_16_ 66 35 69 35:=
  checked 243 113309577021174936 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_45:Covers ack95_8_16_ 66 36 69 36:=
  checked 243 130365583592521856 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_46:Covers ack95_8_16_ 66 35 69 36:=
  byIndex 35 uack95_8_16_44 uack95_8_16_45
private theorem uack95_8_16_47:Covers ack95_8_16_ 62 35 69 36:=
  byTotal 65 uack95_8_16_43 uack95_8_16_46
private theorem uack95_8_16_48:Covers ack95_8_16_ 62 32 69 36:=
  byIndex 34 uack95_8_16_42 uack95_8_16_47
private theorem uack95_8_16_49:Covers ack95_8_16_ 53 32 69 36:=
  byTotal 61 uack95_8_16_41 uack95_8_16_48
private theorem uack95_8_16_50:Covers ack95_8_16_ 53 37 61 40:=
  checked 242 130782502783924276 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_51:Covers ack95_8_16_ 62 37 69 38:=
  checked 243 135364231261949426 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_52:Covers ack95_8_16_ 62 39 65 40:=
  checked 244 137291718170936000 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_53:Covers ack95_8_16_ 66 39 69 39:=
  checked 245 136553917759625364 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_54:Covers ack95_8_16_ 66 40 69 40:=
  checked 245 144357235230913489 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_16_55:Covers ack95_8_16_ 66 39 69 40:=
  byIndex 39 uack95_8_16_53 uack95_8_16_54
private theorem uack95_8_16_56:Covers ack95_8_16_ 62 39 69 40:=
  byTotal 65 uack95_8_16_52 uack95_8_16_55
private theorem uack95_8_16_57:Covers ack95_8_16_ 62 37 69 40:=
  byIndex 38 uack95_8_16_51 uack95_8_16_56
private theorem uack95_8_16_58:Covers ack95_8_16_ 53 37 69 40:=
  byTotal 61 uack95_8_16_50 uack95_8_16_57
private theorem uack95_8_16_59:Covers ack95_8_16_ 53 32 69 40:=
  byIndex 36 uack95_8_16_49 uack95_8_16_58
private theorem uack95_8_16_60:Covers ack95_8_16_ 36 32 69 40:=
  byTotal 52 uack95_8_16_38 uack95_8_16_59
private theorem uack95_8_16_61:Covers ack95_8_16_ 36 22 69 40:=
  byIndex 31 uack95_8_16_37 uack95_8_16_60
private theorem uack95_8_16_62:Covers ack95_8_16_ 1 22 69 40:=
  byTotal 35 uack95_8_16_32 uack95_8_16_61
private theorem uack95_8_16_63:Covers ack95_8_16_ 1 3 69 40:=
  byIndex 21 uack95_8_16_29 uack95_8_16_62
private theorem lack95_8_16_1:LowCovers ack95_8_16_ 1 2 69 21:=
  checkedLow 2773018042005072 rfl (by unfold Allows; decide)
private theorem lack95_8_16_2:LowCovers ack95_8_16_ 1 22 69 40:=
  checkedLow 8966025036101041 rfl (by unfold Allows; decide)
private theorem lack95_8_16_3:LowCovers ack95_8_16_ 1 2 69 40:=
  lowIndex 21 lack95_8_16_1 lack95_8_16_2
theorem ack95_8_16__cert:Certified ack95_8_16_ ∧ LowCertified ack95_8_16_:=
  ⟨uack95_8_16_63,lack95_8_16_3⟩

def ack95_8_23_:Plan:=pref 23 8 47 40 12 100198255073801770
private theorem uack95_8_23_1:Covers ack95_8_23_ 1 3 12 5:=
  checked 14 4114430030952829 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_2:Covers ack95_8_23_ 1 6 12 7:=
  checked 121 1431238005473414 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_3:Covers ack95_8_23_ 1 3 12 7:=
  byIndex 5 uack95_8_23_1 uack95_8_23_2
private theorem uack95_8_23_4:Covers ack95_8_23_ 13 3 24 7:=
  checked 105 3337167493697371 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_5:Covers ack95_8_23_ 1 3 24 7:=
  byTotal 12 uack95_8_23_3 uack95_8_23_4
private theorem uack95_8_23_6:Covers ack95_8_23_ 1 8 24 12:=
  checked 157 7987319965791974 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_7:Covers ack95_8_23_ 1 3 24 12:=
  byIndex 7 uack95_8_23_5 uack95_8_23_6
private theorem uack95_8_23_8:Covers ack95_8_23_ 25 3 47 7:=
  checked 154 4279179049327789 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_9:Covers ack95_8_23_ 25 8 47 12:=
  checked 198 11801360222429536 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_10:Covers ack95_8_23_ 25 3 47 12:=
  byIndex 7 uack95_8_23_8 uack95_8_23_9
private theorem uack95_8_23_11:Covers ack95_8_23_ 1 3 47 12:=
  byTotal 24 uack95_8_23_7 uack95_8_23_10
private theorem uack95_8_23_12:Covers ack95_8_23_ 1 13 24 21:=
  checked 200 19622397665540477 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_13:Covers ack95_8_23_ 25 13 47 17:=
  checked 218 18120473871356808 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_14:Covers ack95_8_23_ 25 18 47 21:=
  checked 229 31274999441062975 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_15:Covers ack95_8_23_ 25 13 47 21:=
  byIndex 17 uack95_8_23_13 uack95_8_23_14
private theorem uack95_8_23_16:Covers ack95_8_23_ 1 13 47 21:=
  byTotal 24 uack95_8_23_12 uack95_8_23_15
private theorem uack95_8_23_17:Covers ack95_8_23_ 1 3 47 21:=
  byIndex 12 uack95_8_23_11 uack95_8_23_16
private theorem uack95_8_23_18:Covers ack95_8_23_ 1 22 24 31:=
  checked 228 44842864839104632 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_19:Covers ack95_8_23_ 25 22 47 26:=
  checked 235 42202601146412343 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_20:Covers ack95_8_23_ 25 27 47 31:=
  checked 240 63242034967382208 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_21:Covers ack95_8_23_ 25 22 47 31:=
  byIndex 26 uack95_8_23_19 uack95_8_23_20
private theorem uack95_8_23_22:Covers ack95_8_23_ 1 22 47 31:=
  byTotal 24 uack95_8_23_18 uack95_8_23_21
private theorem uack95_8_23_23:Covers ack95_8_23_ 1 32 24 40:=
  checked 240 77711442171999994 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_24:Covers ack95_8_23_ 25 32 36 36:=
  checked 244 73357702726775700 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_25:Covers ack95_8_23_ 37 32 47 34:=
  checked 246 74729212159455268 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_26:Covers ack95_8_23_ 37 35 47 36:=
  checked 247 87361839559147733 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_27:Covers ack95_8_23_ 37 32 47 36:=
  byIndex 34 uack95_8_23_25 uack95_8_23_26
private theorem uack95_8_23_28:Covers ack95_8_23_ 25 32 47 36:=
  byTotal 36 uack95_8_23_24 uack95_8_23_27
private theorem uack95_8_23_29:Covers ack95_8_23_ 25 37 36 40:=
  checked 247 82313439054081303 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_30:Covers ack95_8_23_ 37 37 42 40:=
  checked 248 87701177873554386 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_31:Covers ack95_8_23_ 43 37 47 38:=
  checked 249 89838339771667890 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_32:Covers ack95_8_23_ 43 39 47 40:=
  checked 250 96275026074473658 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_33:Covers ack95_8_23_ 43 37 47 40:=
  byIndex 38 uack95_8_23_31 uack95_8_23_32
private theorem uack95_8_23_34:Covers ack95_8_23_ 37 37 47 40:=
  byTotal 42 uack95_8_23_30 uack95_8_23_33
private theorem uack95_8_23_35:Covers ack95_8_23_ 25 37 47 40:=
  byTotal 36 uack95_8_23_29 uack95_8_23_34
private theorem uack95_8_23_36:Covers ack95_8_23_ 25 32 47 40:=
  byIndex 36 uack95_8_23_28 uack95_8_23_35
private theorem uack95_8_23_37:Covers ack95_8_23_ 1 32 47 40:=
  byTotal 24 uack95_8_23_23 uack95_8_23_36
private theorem uack95_8_23_38:Covers ack95_8_23_ 1 22 47 40:=
  byIndex 31 uack95_8_23_22 uack95_8_23_37
private theorem uack95_8_23_39:Covers ack95_8_23_ 1 3 47 40:=
  byIndex 21 uack95_8_23_17 uack95_8_23_38
private theorem lack95_8_23_1:LowCovers ack95_8_23_ 1 2 47 40:=
  checkedLow 4984664669442003 rfl (by unfold Allows; decide)
theorem ack95_8_23__cert:Certified ack95_8_23_ ∧ LowCertified ack95_8_23_:=
  ⟨uack95_8_23_39,lack95_8_23_1⟩

def ack95_8_32_:Plan:=pref 32 8 47 40 12 89949094904065465
private theorem uack95_8_32_1:Covers ack95_8_32_ 1 3 24 7:=
  checked 126 2713297542304527 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_2:Covers ack95_8_32_ 1 8 24 12:=
  checked 213 5500570994693119 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_3:Covers ack95_8_32_ 1 3 24 12:=
  byIndex 7 uack95_8_32_1 uack95_8_32_2
private theorem uack95_8_32_4:Covers ack95_8_32_ 25 3 47 7:=
  checked 212 2961424506071762 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_5:Covers ack95_8_32_ 25 8 47 12:=
  checked 234 9587165830792615 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_6:Covers ack95_8_32_ 25 3 47 12:=
  byIndex 7 uack95_8_32_4 uack95_8_32_5
private theorem uack95_8_32_7:Covers ack95_8_32_ 1 3 47 12:=
  byTotal 24 uack95_8_32_3 uack95_8_32_6
private theorem uack95_8_32_8:Covers ack95_8_32_ 1 13 24 21:=
  checked 234 15596872968952920 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_9:Covers ack95_8_32_ 25 13 47 21:=
  checked 243 28444347930278159 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_10:Covers ack95_8_32_ 1 13 47 21:=
  byTotal 24 uack95_8_32_8 uack95_8_32_9
private theorem uack95_8_32_11:Covers ack95_8_32_ 1 3 47 21:=
  byIndex 12 uack95_8_32_7 uack95_8_32_10
private theorem uack95_8_32_12:Covers ack95_8_32_ 1 22 24 31:=
  checked 248 38394671329912384 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_13:Covers ack95_8_32_ 25 22 47 26:=
  checked 252 37683058774075298 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_14:Covers ack95_8_32_ 25 27 47 31:=
  checked 255 56665521394480187 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_15:Covers ack95_8_32_ 25 22 47 31:=
  byIndex 26 uack95_8_32_13 uack95_8_32_14
private theorem uack95_8_32_16:Covers ack95_8_32_ 1 22 47 31:=
  byTotal 24 uack95_8_32_12 uack95_8_32_15
private theorem uack95_8_32_17:Covers ack95_8_32_ 1 32 24 40:=
  checked 255 68001709606872664 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_18:Covers ack95_8_32_ 25 32 36 36:=
  checked 257 65303121539063558 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_19:Covers ack95_8_32_ 37 32 47 34:=
  checked 257 68048118044848470 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_20:Covers ack95_8_32_ 37 35 42 36:=
  checked 258 71147282925003824 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_21:Covers ack95_8_32_ 43 35 45 36:=
  checked 258 76038271234259646 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_22:Covers ack95_8_32_ 46 35 47 35:=
  checked 259 68736103338201813 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_23:Covers ack95_8_32_ 46 36 47 36:=
  checked 259 78910758661444764 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_24:Covers ack95_8_32_ 46 35 47 36:=
  byIndex 35 uack95_8_32_22 uack95_8_32_23
private theorem uack95_8_32_25:Covers ack95_8_32_ 43 35 47 36:=
  byTotal 45 uack95_8_32_21 uack95_8_32_24
private theorem uack95_8_32_26:Covers ack95_8_32_ 37 35 47 36:=
  byTotal 42 uack95_8_32_20 uack95_8_32_25
private theorem uack95_8_32_27:Covers ack95_8_32_ 37 32 47 36:=
  byIndex 34 uack95_8_32_19 uack95_8_32_26
private theorem uack95_8_32_28:Covers ack95_8_32_ 25 32 47 36:=
  byTotal 36 uack95_8_32_18 uack95_8_32_27
private theorem uack95_8_32_29:Covers ack95_8_32_ 25 37 36 40:=
  checked 258 73866661089696315 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_30:Covers ack95_8_32_ 37 37 42 40:=
  checked 259 78998142292090146 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_31:Covers ack95_8_32_ 43 37 47 38:=
  checked 259 81875776913640671 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_32:Covers ack95_8_32_ 43 39 45 40:=
  checked 259 84418943099120725 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_33:Covers ack95_8_32_ 46 39 47 39:=
  checked 259 83358286039738625 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_34:Covers ack95_8_32_ 46 40 47 40:=
  checked 260 87601756778005315 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_32_35:Covers ack95_8_32_ 46 39 47 40:=
  byIndex 39 uack95_8_32_33 uack95_8_32_34
private theorem uack95_8_32_36:Covers ack95_8_32_ 43 39 47 40:=
  byTotal 45 uack95_8_32_32 uack95_8_32_35
private theorem uack95_8_32_37:Covers ack95_8_32_ 43 37 47 40:=
  byIndex 38 uack95_8_32_31 uack95_8_32_36
private theorem uack95_8_32_38:Covers ack95_8_32_ 37 37 47 40:=
  byTotal 42 uack95_8_32_30 uack95_8_32_37
private theorem uack95_8_32_39:Covers ack95_8_32_ 25 37 47 40:=
  byTotal 36 uack95_8_32_29 uack95_8_32_38
private theorem uack95_8_32_40:Covers ack95_8_32_ 25 32 47 40:=
  byIndex 36 uack95_8_32_28 uack95_8_32_39
private theorem uack95_8_32_41:Covers ack95_8_32_ 1 32 47 40:=
  byTotal 24 uack95_8_32_17 uack95_8_32_40
private theorem uack95_8_32_42:Covers ack95_8_32_ 1 22 47 40:=
  byIndex 31 uack95_8_32_16 uack95_8_32_41
private theorem uack95_8_32_43:Covers ack95_8_32_ 1 3 47 40:=
  byIndex 21 uack95_8_32_11 uack95_8_32_42
private theorem lack95_8_32_1:LowCovers ack95_8_32_ 1 2 47 21:=
  checkedLow 1739892401196426 rfl (by unfold Allows; decide)
private theorem lack95_8_32_2:LowCovers ack95_8_32_ 1 22 47 40:=
  checkedLow 4984664669442003 rfl (by unfold Allows; decide)
private theorem lack95_8_32_3:LowCovers ack95_8_32_ 1 2 47 40:=
  lowIndex 21 lack95_8_32_1 lack95_8_32_2
theorem ack95_8_32__cert:Certified ack95_8_32_ ∧ LowCertified ack95_8_32_:=
  ⟨uack95_8_32_43,lack95_8_32_3⟩

def ack95_8_34_:Plan:=pref 34 8 24 34 10 74563410862602291
private theorem uack95_8_34_1:Covers ack95_8_34_ 1 3 24 10:=
  checked 158 4633769573277760 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_34_2:Covers ack95_8_34_ 1 11 24 18:=
  checked 237 10981012894621917 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_34_3:Covers ack95_8_34_ 1 3 24 18:=
  byIndex 10 uack95_8_34_1 uack95_8_34_2
private theorem uack95_8_34_4:Covers ack95_8_34_ 1 19 24 26:=
  checked 250 21342769727386816 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_34_5:Covers ack95_8_34_ 1 27 24 34:=
  checked 256 41576933821785777 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_34_6:Covers ack95_8_34_ 1 19 24 34:=
  byIndex 26 uack95_8_34_4 uack95_8_34_5
private theorem uack95_8_34_7:Covers ack95_8_34_ 1 3 24 34:=
  byIndex 18 uack95_8_34_3 uack95_8_34_6
private theorem lack95_8_34_1:LowCovers ack95_8_34_ 1 2 24 34:=
  checkedLow 2282206256684770 rfl (by unfold Allows; decide)
theorem ack95_8_34__cert:Certified ack95_8_34_ ∧ LowCertified ack95_8_34_:=
  ⟨uack95_8_34_7,lack95_8_34_1⟩


end
end Koala6979.Proof08
