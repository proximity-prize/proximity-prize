import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_8_7_:Plan:=pref 7 8 86 40 12 188786527181862069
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
private theorem uack95_8_7_48:Covers ack95_8_7_ 82 35 84 35:=
  checked 235 144583557904666074 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_49:Covers ack95_8_7_ 82 36 84 36:=
  checked 236 165601125385812344 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_50:Covers ack95_8_7_ 82 35 84 36:=
  byIndex 35 uack95_8_7_48 uack95_8_7_49
private theorem uack95_8_7_51:Covers ack95_8_7_ 85 35 86 35:=
  checked 236 147053174225558486 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_52:Covers ack95_8_7_ 85 36 86 36:=
  checked 236 169222136381134866 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_53:Covers ack95_8_7_ 85 35 86 36:=
  byIndex 35 uack95_8_7_51 uack95_8_7_52
private theorem uack95_8_7_54:Covers ack95_8_7_ 82 35 86 36:=
  byTotal 84 uack95_8_7_50 uack95_8_7_53
private theorem uack95_8_7_55:Covers ack95_8_7_ 77 35 86 36:=
  byTotal 81 uack95_8_7_47 uack95_8_7_54
private theorem uack95_8_7_56:Covers ack95_8_7_ 77 32 86 36:=
  byIndex 34 uack95_8_7_46 uack95_8_7_55
private theorem uack95_8_7_57:Covers ack95_8_7_ 66 32 86 36:=
  byTotal 76 uack95_8_7_45 uack95_8_7_56
private theorem uack95_8_7_58:Covers ack95_8_7_ 66 37 76 40:=
  checked 234 170710289266733309 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_59:Covers ack95_8_7_ 77 37 81 38:=
  checked 236 166342870862760757 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_60:Covers ack95_8_7_ 82 37 84 38:=
  checked 237 171152508440205067 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_61:Covers ack95_8_7_ 85 37 86 37:=
  checked 237 171650255322777344 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_62:Covers ack95_8_7_ 85 38 86 38:=
  checked 237 174889107865019986 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_63:Covers ack95_8_7_ 85 37 86 38:=
  byIndex 37 uack95_8_7_61 uack95_8_7_62
private theorem uack95_8_7_64:Covers ack95_8_7_ 82 37 86 38:=
  byTotal 84 uack95_8_7_60 uack95_8_7_63
private theorem uack95_8_7_65:Covers ack95_8_7_ 77 37 86 38:=
  byTotal 81 uack95_8_7_59 uack95_8_7_64
private theorem uack95_8_7_66:Covers ack95_8_7_ 77 39 81 40:=
  checked 237 178301032610475056 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_67:Covers ack95_8_7_ 82 39 84 40:=
  checked 238 183440753098603570 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_68:Covers ack95_8_7_ 85 39 86 39:=
  checked 238 177278309598521568 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_69:Covers ack95_8_7_ 85 40 86 40:=
  checked 239 186543031202123710 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_7_70:Covers ack95_8_7_ 85 39 86 40:=
  byIndex 39 uack95_8_7_68 uack95_8_7_69
private theorem uack95_8_7_71:Covers ack95_8_7_ 82 39 86 40:=
  byTotal 84 uack95_8_7_67 uack95_8_7_70
private theorem uack95_8_7_72:Covers ack95_8_7_ 77 39 86 40:=
  byTotal 81 uack95_8_7_66 uack95_8_7_71
private theorem uack95_8_7_73:Covers ack95_8_7_ 77 37 86 40:=
  byIndex 38 uack95_8_7_65 uack95_8_7_72
private theorem uack95_8_7_74:Covers ack95_8_7_ 66 37 86 40:=
  byTotal 76 uack95_8_7_58 uack95_8_7_73
private theorem uack95_8_7_75:Covers ack95_8_7_ 66 32 86 40:=
  byIndex 36 uack95_8_7_57 uack95_8_7_74
private theorem uack95_8_7_76:Covers ack95_8_7_ 44 32 86 40:=
  byTotal 65 uack95_8_7_42 uack95_8_7_75
private theorem uack95_8_7_77:Covers ack95_8_7_ 44 22 86 40:=
  byIndex 31 uack95_8_7_39 uack95_8_7_76
private theorem uack95_8_7_78:Covers ack95_8_7_ 1 22 86 40:=
  byTotal 43 uack95_8_7_34 uack95_8_7_77
private theorem uack95_8_7_79:Covers ack95_8_7_ 1 3 86 40:=
  byIndex 21 uack95_8_7_31 uack95_8_7_78
private theorem lack95_8_7_1:LowCovers ack95_8_7_ 1 2 86 21:=
  checkedLow 3571342400811753 rfl (by unfold Allows; decide)
private theorem lack95_8_7_2:LowCovers ack95_8_7_ 1 22 86 40:=
  checkedLow 12042530773973934 rfl (by unfold Allows; decide)
private theorem lack95_8_7_3:LowCovers ack95_8_7_ 1 2 86 40:=
  lowIndex 21 lack95_8_7_1 lack95_8_7_2
theorem ack95_8_7__cert:Certified ack95_8_7_ ∧ LowCertified ack95_8_7_:=
  ⟨uack95_8_7_79,lack95_8_7_3⟩

def ack95_8_15_:Plan:=pref 15 8 69 40 12 148662925258090860
private theorem uack95_8_15_1:Covers ack95_8_15_ 1 3 9 5:=
  checked 14 3054855842002189 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_2:Covers ack95_8_15_ 1 6 9 7:=
  checked 56 2566634517493607 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_3:Covers ack95_8_15_ 1 3 9 7:=
  byIndex 5 uack95_8_15_1 uack95_8_15_2
private theorem uack95_8_15_4:Covers ack95_8_15_ 10 3 18 5:=
  checked 14 6233578408854109 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_5:Covers ack95_8_15_ 10 6 18 7:=
  checked 104 2547474392078579 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_6:Covers ack95_8_15_ 10 3 18 7:=
  byIndex 5 uack95_8_15_4 uack95_8_15_5
private theorem uack95_8_15_7:Covers ack95_8_15_ 1 3 18 7:=
  byTotal 9 uack95_8_15_3 uack95_8_15_6
private theorem uack95_8_15_8:Covers ack95_8_15_ 1 8 18 12:=
  checked 108 9313622994483585 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_9:Covers ack95_8_15_ 1 3 18 12:=
  byIndex 7 uack95_8_15_7 uack95_8_15_8
private theorem uack95_8_15_10:Covers ack95_8_15_ 19 3 35 7:=
  checked 74 7131765836595440 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_11:Covers ack95_8_15_ 19 8 35 12:=
  checked 157 11626240312390042 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_12:Covers ack95_8_15_ 19 3 35 12:=
  byIndex 7 uack95_8_15_10 uack95_8_15_11
private theorem uack95_8_15_13:Covers ack95_8_15_ 1 3 35 12:=
  byTotal 18 uack95_8_15_9 uack95_8_15_12
private theorem uack95_8_15_14:Covers ack95_8_15_ 1 13 35 21:=
  checked 169 34189425494004404 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_15:Covers ack95_8_15_ 1 3 35 21:=
  byIndex 12 uack95_8_15_13 uack95_8_15_14
private theorem uack95_8_15_16:Covers ack95_8_15_ 36 3 52 7:=
  checked 139 5321291933095857 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_17:Covers ack95_8_15_ 36 8 52 12:=
  checked 182 14467502290313336 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_18:Covers ack95_8_15_ 36 3 52 12:=
  byIndex 7 uack95_8_15_16 uack95_8_15_17
private theorem uack95_8_15_19:Covers ack95_8_15_ 53 3 69 7:=
  checked 172 5567100010386524 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_20:Covers ack95_8_15_ 53 8 69 12:=
  checked 198 17342208251638511 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_21:Covers ack95_8_15_ 53 3 69 12:=
  byIndex 7 uack95_8_15_19 uack95_8_15_20
private theorem uack95_8_15_22:Covers ack95_8_15_ 36 3 69 12:=
  byTotal 52 uack95_8_15_18 uack95_8_15_21
private theorem uack95_8_15_23:Covers ack95_8_15_ 36 13 52 21:=
  checked 203 40291850979478715 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_24:Covers ack95_8_15_ 53 13 69 17:=
  checked 213 27359483015112749 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_25:Covers ack95_8_15_ 53 18 69 21:=
  checked 223 47375134916811919 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_26:Covers ack95_8_15_ 53 13 69 21:=
  byIndex 17 uack95_8_15_24 uack95_8_15_25
private theorem uack95_8_15_27:Covers ack95_8_15_ 36 13 69 21:=
  byTotal 52 uack95_8_15_23 uack95_8_15_26
private theorem uack95_8_15_28:Covers ack95_8_15_ 36 3 69 21:=
  byIndex 12 uack95_8_15_22 uack95_8_15_27
private theorem uack95_8_15_29:Covers ack95_8_15_ 1 3 69 21:=
  byTotal 35 uack95_8_15_15 uack95_8_15_28
private theorem uack95_8_15_30:Covers ack95_8_15_ 1 22 35 31:=
  checked 209 58576373620732645 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_31:Covers ack95_8_15_ 1 32 35 40:=
  checked 228 93662141786574545 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_32:Covers ack95_8_15_ 1 22 35 40:=
  byIndex 31 uack95_8_15_30 uack95_8_15_31
private theorem uack95_8_15_33:Covers ack95_8_15_ 36 22 52 31:=
  checked 224 77355154692792687 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_34:Covers ack95_8_15_ 53 22 69 26:=
  checked 228 64210123847378420 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_35:Covers ack95_8_15_ 53 27 69 31:=
  checked 234 95633453264591713 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_36:Covers ack95_8_15_ 53 22 69 31:=
  byIndex 26 uack95_8_15_34 uack95_8_15_35
private theorem uack95_8_15_37:Covers ack95_8_15_ 36 22 69 31:=
  byTotal 52 uack95_8_15_33 uack95_8_15_36
private theorem uack95_8_15_38:Covers ack95_8_15_ 36 32 52 40:=
  checked 235 117543007468938522 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_39:Covers ack95_8_15_ 53 32 61 34:=
  checked 238 101780502882158570 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_40:Covers ack95_8_15_ 53 35 61 36:=
  checked 240 118458304287900936 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_41:Covers ack95_8_15_ 53 32 61 36:=
  byIndex 34 uack95_8_15_39 uack95_8_15_40
private theorem uack95_8_15_42:Covers ack95_8_15_ 62 32 69 34:=
  checked 239 113522614395521398 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_43:Covers ack95_8_15_ 62 35 65 36:=
  checked 241 124956195461454863 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_44:Covers ack95_8_15_ 66 35 69 35:=
  checked 241 114729585797007257 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_45:Covers ack95_8_15_ 66 36 69 36:=
  checked 242 131390435384265581 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_46:Covers ack95_8_15_ 66 35 69 36:=
  byIndex 35 uack95_8_15_44 uack95_8_15_45
private theorem uack95_8_15_47:Covers ack95_8_15_ 62 35 69 36:=
  byTotal 65 uack95_8_15_43 uack95_8_15_46
private theorem uack95_8_15_48:Covers ack95_8_15_ 62 32 69 36:=
  byIndex 34 uack95_8_15_42 uack95_8_15_47
private theorem uack95_8_15_49:Covers ack95_8_15_ 53 32 69 36:=
  byTotal 61 uack95_8_15_41 uack95_8_15_48
private theorem uack95_8_15_50:Covers ack95_8_15_ 53 37 61 40:=
  checked 241 131879274593529513 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_51:Covers ack95_8_15_ 62 37 69 38:=
  checked 242 136435082375577631 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_52:Covers ack95_8_15_ 62 39 65 40:=
  checked 243 138415883730197182 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_53:Covers ack95_8_15_ 66 39 69 39:=
  checked 244 137636903199656418 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_54:Covers ack95_8_15_ 66 40 69 40:=
  checked 244 145513019305310410 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_15_55:Covers ack95_8_15_ 66 39 69 40:=
  byIndex 39 uack95_8_15_53 uack95_8_15_54
private theorem uack95_8_15_56:Covers ack95_8_15_ 62 39 69 40:=
  byTotal 65 uack95_8_15_52 uack95_8_15_55
private theorem uack95_8_15_57:Covers ack95_8_15_ 62 37 69 40:=
  byIndex 38 uack95_8_15_51 uack95_8_15_56
private theorem uack95_8_15_58:Covers ack95_8_15_ 53 37 69 40:=
  byTotal 61 uack95_8_15_50 uack95_8_15_57
private theorem uack95_8_15_59:Covers ack95_8_15_ 53 32 69 40:=
  byIndex 36 uack95_8_15_49 uack95_8_15_58
private theorem uack95_8_15_60:Covers ack95_8_15_ 36 32 69 40:=
  byTotal 52 uack95_8_15_38 uack95_8_15_59
private theorem uack95_8_15_61:Covers ack95_8_15_ 36 22 69 40:=
  byIndex 31 uack95_8_15_37 uack95_8_15_60
private theorem uack95_8_15_62:Covers ack95_8_15_ 1 22 69 40:=
  byTotal 35 uack95_8_15_32 uack95_8_15_61
private theorem uack95_8_15_63:Covers ack95_8_15_ 1 3 69 40:=
  byIndex 21 uack95_8_15_29 uack95_8_15_62
private theorem lack95_8_15_1:LowCovers ack95_8_15_ 1 2 69 21:=
  checkedLow 2773018042005072 rfl (by unfold Allows; decide)
private theorem lack95_8_15_2:LowCovers ack95_8_15_ 1 22 69 40:=
  checkedLow 8966025036101041 rfl (by unfold Allows; decide)
private theorem lack95_8_15_3:LowCovers ack95_8_15_ 1 2 69 40:=
  lowIndex 21 lack95_8_15_1 lack95_8_15_2
theorem ack95_8_15__cert:Certified ack95_8_15_ ∧ LowCertified ack95_8_15_:=
  ⟨uack95_8_15_63,lack95_8_15_3⟩

def ack95_8_23_:Plan:=pref 23 8 47 40 12 98484391333631012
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
private theorem uack95_8_23_26:Covers ack95_8_23_ 37 35 42 36:=
  checked 247 78780060142094007 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_27:Covers ack95_8_23_ 43 35 45 36:=
  checked 248 83522229307389263 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_28:Covers ack95_8_23_ 46 35 47 35:=
  checked 248 75518445525833623 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_29:Covers ack95_8_23_ 46 36 47 36:=
  checked 249 86518908564770362 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_30:Covers ack95_8_23_ 46 35 47 36:=
  byIndex 35 uack95_8_23_28 uack95_8_23_29
private theorem uack95_8_23_31:Covers ack95_8_23_ 43 35 47 36:=
  byTotal 45 uack95_8_23_27 uack95_8_23_30
private theorem uack95_8_23_32:Covers ack95_8_23_ 37 35 47 36:=
  byTotal 42 uack95_8_23_26 uack95_8_23_31
private theorem uack95_8_23_33:Covers ack95_8_23_ 37 32 47 36:=
  byIndex 34 uack95_8_23_25 uack95_8_23_32
private theorem uack95_8_23_34:Covers ack95_8_23_ 25 32 47 36:=
  byTotal 36 uack95_8_23_24 uack95_8_23_33
private theorem uack95_8_23_35:Covers ack95_8_23_ 25 37 36 40:=
  checked 247 82313439054081303 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_36:Covers ack95_8_23_ 37 37 42 40:=
  checked 248 87701177873554386 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_37:Covers ack95_8_23_ 43 37 47 38:=
  checked 249 89838339771667890 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_38:Covers ack95_8_23_ 43 39 45 40:=
  checked 250 92506931027995328 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_39:Covers ack95_8_23_ 46 39 47 39:=
  checked 250 91057500695761578 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_40:Covers ack95_8_23_ 46 40 47 40:=
  checked 250 96275026074473658 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_23_41:Covers ack95_8_23_ 46 39 47 40:=
  byIndex 39 uack95_8_23_39 uack95_8_23_40
private theorem uack95_8_23_42:Covers ack95_8_23_ 43 39 47 40:=
  byTotal 45 uack95_8_23_38 uack95_8_23_41
private theorem uack95_8_23_43:Covers ack95_8_23_ 43 37 47 40:=
  byIndex 38 uack95_8_23_37 uack95_8_23_42
private theorem uack95_8_23_44:Covers ack95_8_23_ 37 37 47 40:=
  byTotal 42 uack95_8_23_36 uack95_8_23_43
private theorem uack95_8_23_45:Covers ack95_8_23_ 25 37 47 40:=
  byTotal 36 uack95_8_23_35 uack95_8_23_44
private theorem uack95_8_23_46:Covers ack95_8_23_ 25 32 47 40:=
  byIndex 36 uack95_8_23_34 uack95_8_23_45
private theorem uack95_8_23_47:Covers ack95_8_23_ 1 32 47 40:=
  byTotal 24 uack95_8_23_23 uack95_8_23_46
private theorem uack95_8_23_48:Covers ack95_8_23_ 1 22 47 40:=
  byIndex 31 uack95_8_23_22 uack95_8_23_47
private theorem uack95_8_23_49:Covers ack95_8_23_ 1 3 47 40:=
  byIndex 21 uack95_8_23_17 uack95_8_23_48
private theorem lack95_8_23_1:LowCovers ack95_8_23_ 1 2 47 21:=
  checkedLow 1739892401196426 rfl (by unfold Allows; decide)
private theorem lack95_8_23_2:LowCovers ack95_8_23_ 1 22 47 40:=
  checkedLow 4984664669442003 rfl (by unfold Allows; decide)
private theorem lack95_8_23_3:LowCovers ack95_8_23_ 1 2 47 40:=
  lowIndex 21 lack95_8_23_1 lack95_8_23_2
theorem ack95_8_23__cert:Certified ack95_8_23_ ∧ LowCertified ack95_8_23_:=
  ⟨uack95_8_23_49,lack95_8_23_3⟩

def ack95_8_33_:Plan:=pref 33 8 24 34 10 78398573024740449
private theorem uack95_8_33_1:Covers ack95_8_33_ 1 3 24 10:=
  checked 142 5238851526392955 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_33_2:Covers ack95_8_33_ 1 11 24 18:=
  checked 233 11267252487697160 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_33_3:Covers ack95_8_33_ 1 3 24 18:=
  byIndex 10 uack95_8_33_1 uack95_8_33_2
private theorem uack95_8_33_4:Covers ack95_8_33_ 1 19 24 34:=
  checked 248 43614114828646616 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_8_33_5:Covers ack95_8_33_ 1 3 24 34:=
  byIndex 18 uack95_8_33_3 uack95_8_33_4
private theorem lack95_8_33_1:LowCovers ack95_8_33_ 1 2 24 34:=
  checkedLow 2282206256684770 rfl (by unfold Allows; decide)
theorem ack95_8_33__cert:Certified ack95_8_33_ ∧ LowCertified ack95_8_33_:=
  ⟨uack95_8_33_5,lack95_8_33_1⟩


end
end Koala6979.Proof08
