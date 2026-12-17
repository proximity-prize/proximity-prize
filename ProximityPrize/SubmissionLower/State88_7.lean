import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_7_11_:Plan:=pref 11 7 90 41 12 206440543203041349
private theorem uack95_7_11_1:Covers ack95_7_11_ 1 3 12 5:=
  checked 14 4114430030952829 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_2:Covers ack95_7_11_ 1 6 12 7:=
  checked 14 16432890578066836 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_3:Covers ack95_7_11_ 1 3 12 7:=
  byIndex 5 uack95_7_11_1 uack95_7_11_2
private theorem uack95_7_11_4:Covers ack95_7_11_ 13 3 23 5:=
  checked 14 7999535390438509 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_5:Covers ack95_7_11_ 13 6 23 7:=
  checked 62 5713079174956845 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_6:Covers ack95_7_11_ 13 3 23 7:=
  byIndex 5 uack95_7_11_4 uack95_7_11_5
private theorem uack95_7_11_7:Covers ack95_7_11_ 1 3 23 7:=
  byTotal 12 uack95_7_11_3 uack95_7_11_6
private theorem uack95_7_11_8:Covers ack95_7_11_ 1 8 23 12:=
  checked 52 26023974546404629 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_9:Covers ack95_7_11_ 1 3 23 12:=
  byIndex 7 uack95_7_11_7 uack95_7_11_8
private theorem uack95_7_11_10:Covers ack95_7_11_ 24 3 34 7:=
  checked 41 13211385272738952 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_11:Covers ack95_7_11_ 35 3 45 7:=
  checked 91 7362873946397139 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_12:Covers ack95_7_11_ 24 3 45 7:=
  byTotal 34 uack95_7_11_10 uack95_7_11_11
private theorem uack95_7_11_13:Covers ack95_7_11_ 24 8 45 12:=
  checked 130 18457749888166047 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_14:Covers ack95_7_11_ 24 3 45 12:=
  byIndex 7 uack95_7_11_12 uack95_7_11_13
private theorem uack95_7_11_15:Covers ack95_7_11_ 1 3 45 12:=
  byTotal 23 uack95_7_11_9 uack95_7_11_14
private theorem uack95_7_11_16:Covers ack95_7_11_ 1 13 45 22:=
  checked 134 58367535112905060 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_17:Covers ack95_7_11_ 1 3 45 22:=
  byIndex 12 uack95_7_11_15 uack95_7_11_16
private theorem uack95_7_11_18:Covers ack95_7_11_ 46 3 68 7:=
  checked 123 8018780049588878 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_19:Covers ack95_7_11_ 46 8 68 12:=
  checked 165 21270695953608944 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_20:Covers ack95_7_11_ 46 3 68 12:=
  byIndex 7 uack95_7_11_18 uack95_7_11_19
private theorem uack95_7_11_21:Covers ack95_7_11_ 69 3 90 7:=
  checked 163 7793350422282030 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_22:Covers ack95_7_11_ 69 8 90 12:=
  checked 187 24382516155828560 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_23:Covers ack95_7_11_ 69 3 90 12:=
  byIndex 7 uack95_7_11_21 uack95_7_11_22
private theorem uack95_7_11_24:Covers ack95_7_11_ 46 3 90 12:=
  byTotal 68 uack95_7_11_20 uack95_7_11_23
private theorem uack95_7_11_25:Covers ack95_7_11_ 46 13 68 22:=
  checked 189 59187821255405961 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_26:Covers ack95_7_11_ 69 13 90 17:=
  checked 202 38291416933747032 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_27:Covers ack95_7_11_ 69 18 90 22:=
  checked 213 67794001600194065 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_28:Covers ack95_7_11_ 69 13 90 22:=
  byIndex 17 uack95_7_11_26 uack95_7_11_27
private theorem uack95_7_11_29:Covers ack95_7_11_ 46 13 90 22:=
  byTotal 68 uack95_7_11_25 uack95_7_11_28
private theorem uack95_7_11_30:Covers ack95_7_11_ 46 3 90 22:=
  byIndex 12 uack95_7_11_24 uack95_7_11_29
private theorem uack95_7_11_31:Covers ack95_7_11_ 1 3 90 22:=
  byTotal 45 uack95_7_11_17 uack95_7_11_30
private theorem uack95_7_11_32:Covers ack95_7_11_ 1 23 45 32:=
  checked 192 84161332775872887 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_33:Covers ack95_7_11_ 1 33 45 41:=
  checked 215 123681792444859300 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_34:Covers ack95_7_11_ 1 23 45 41:=
  byIndex 32 uack95_7_11_32 uack95_7_11_33
private theorem uack95_7_11_35:Covers ack95_7_11_ 46 23 68 32:=
  checked 214 109008117474646924 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_36:Covers ack95_7_11_ 69 23 90 27:=
  checked 221 105401476017196947 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_37:Covers ack95_7_11_ 69 28 90 32:=
  checked 226 133442097308812051 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_38:Covers ack95_7_11_ 69 23 90 32:=
  byIndex 27 uack95_7_11_36 uack95_7_11_37
private theorem uack95_7_11_39:Covers ack95_7_11_ 46 23 90 32:=
  byTotal 68 uack95_7_11_35 uack95_7_11_38
private theorem uack95_7_11_40:Covers ack95_7_11_ 46 33 68 37:=
  checked 227 145395134219546798 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_41:Covers ack95_7_11_ 46 38 68 41:=
  checked 231 165151444408053935 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_42:Covers ack95_7_11_ 46 33 68 41:=
  byIndex 37 uack95_7_11_40 uack95_7_11_41
private theorem uack95_7_11_43:Covers ack95_7_11_ 69 33 79 37:=
  checked 231 163733893022445556 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_44:Covers ack95_7_11_ 80 33 90 35:=
  checked 233 156318570542353146 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_45:Covers ack95_7_11_ 80 36 85 37:=
  checked 235 171912065952345898 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_46:Covers ack95_7_11_ 86 36 88 37:=
  checked 235 177572698077330450 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_47:Covers ack95_7_11_ 89 36 90 37:=
  checked 236 180476783863763650 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_48:Covers ack95_7_11_ 86 36 90 37:=
  byTotal 88 uack95_7_11_46 uack95_7_11_47
private theorem uack95_7_11_49:Covers ack95_7_11_ 80 36 90 37:=
  byTotal 85 uack95_7_11_45 uack95_7_11_48
private theorem uack95_7_11_50:Covers ack95_7_11_ 80 33 90 37:=
  byIndex 35 uack95_7_11_44 uack95_7_11_49
private theorem uack95_7_11_51:Covers ack95_7_11_ 69 33 90 37:=
  byTotal 79 uack95_7_11_43 uack95_7_11_50
private theorem uack95_7_11_52:Covers ack95_7_11_ 69 38 79 41:=
  checked 235 185890936655672773 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_53:Covers ack95_7_11_ 80 38 85 39:=
  checked 236 177502433240283945 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_54:Covers ack95_7_11_ 80 40 85 41:=
  checked 237 197030666204532669 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_55:Covers ack95_7_11_ 80 38 85 41:=
  byIndex 39 uack95_7_11_53 uack95_7_11_54
private theorem uack95_7_11_56:Covers ack95_7_11_ 86 38 90 39:=
  checked 237 186338042035750274 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_57:Covers ack95_7_11_ 86 40 88 40:=
  checked 238 191914576213483250 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_58:Covers ack95_7_11_ 86 41 88 41:=
  checked 238 202518581477951903 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_59:Covers ack95_7_11_ 86 40 88 41:=
  byIndex 40 uack95_7_11_57 uack95_7_11_58
private theorem uack95_7_11_60:Covers ack95_7_11_ 89 40 90 40:=
  checked 238 195980260298284446 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_61:Covers ack95_7_11_ 89 41 90 41:=
  checked 239 205821806105607707 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_11_62:Covers ack95_7_11_ 89 40 90 41:=
  byIndex 40 uack95_7_11_60 uack95_7_11_61
private theorem uack95_7_11_63:Covers ack95_7_11_ 86 40 90 41:=
  byTotal 88 uack95_7_11_59 uack95_7_11_62
private theorem uack95_7_11_64:Covers ack95_7_11_ 86 38 90 41:=
  byIndex 39 uack95_7_11_56 uack95_7_11_63
private theorem uack95_7_11_65:Covers ack95_7_11_ 80 38 90 41:=
  byTotal 85 uack95_7_11_55 uack95_7_11_64
private theorem uack95_7_11_66:Covers ack95_7_11_ 69 38 90 41:=
  byTotal 79 uack95_7_11_52 uack95_7_11_65
private theorem uack95_7_11_67:Covers ack95_7_11_ 69 33 90 41:=
  byIndex 37 uack95_7_11_51 uack95_7_11_66
private theorem uack95_7_11_68:Covers ack95_7_11_ 46 33 90 41:=
  byTotal 68 uack95_7_11_42 uack95_7_11_67
private theorem uack95_7_11_69:Covers ack95_7_11_ 46 23 90 41:=
  byIndex 32 uack95_7_11_39 uack95_7_11_68
private theorem uack95_7_11_70:Covers ack95_7_11_ 1 23 90 41:=
  byTotal 45 uack95_7_11_34 uack95_7_11_69
private theorem uack95_7_11_71:Covers ack95_7_11_ 1 3 90 41:=
  byIndex 22 uack95_7_11_31 uack95_7_11_70
private theorem lack95_7_11_1:LowCovers ack95_7_11_ 1 2 90 21:=
  checkedLow 3759183426413325 rfl (by unfold Allows; decide)
private theorem lack95_7_11_2:LowCovers ack95_7_11_ 1 22 90 41:=
  checkedLow 13338884459430285 rfl (by unfold Allows; decide)
private theorem lack95_7_11_3:LowCovers ack95_7_11_ 1 2 90 41:=
  lowIndex 21 lack95_7_11_1 lack95_7_11_2
theorem ack95_7_11__cert:Certified ack95_7_11_ ∧ LowCertified ack95_7_11_:=
  ⟨uack95_7_11_71,lack95_7_11_3⟩

def ack95_7_16_:Plan:=pref 16 7 70 42 13 174954816074831143
private theorem uack95_7_16_1:Covers ack95_7_16_ 1 3 9 5:=
  checked 14 3054855842002189 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_2:Covers ack95_7_16_ 1 6 9 7:=
  checked 23 6918128200952003 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_3:Covers ack95_7_16_ 1 3 9 7:=
  byIndex 5 uack95_7_16_1 uack95_7_16_2
private theorem uack95_7_16_4:Covers ack95_7_16_ 10 3 18 5:=
  checked 14 6233578408854109 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_5:Covers ack95_7_16_ 10 6 18 7:=
  checked 78 3489356317810432 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_6:Covers ack95_7_16_ 10 3 18 7:=
  byIndex 5 uack95_7_16_4 uack95_7_16_5
private theorem uack95_7_16_7:Covers ack95_7_16_ 1 3 18 7:=
  byTotal 9 uack95_7_16_3 uack95_7_16_6
private theorem uack95_7_16_8:Covers ack95_7_16_ 1 8 18 12:=
  checked 83 12410289559995339 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_9:Covers ack95_7_16_ 1 3 18 12:=
  byIndex 7 uack95_7_16_7 uack95_7_16_8
private theorem uack95_7_16_10:Covers ack95_7_16_ 19 3 27 7:=
  checked 44 9713597867610751 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_11:Covers ack95_7_16_ 28 3 35 7:=
  checked 91 5723973726458830 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_12:Covers ack95_7_16_ 19 3 35 7:=
  byTotal 27 uack95_7_16_10 uack95_7_16_11
private theorem uack95_7_16_13:Covers ack95_7_16_ 19 8 35 12:=
  checked 140 13280165638502188 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_14:Covers ack95_7_16_ 19 3 35 12:=
  byIndex 7 uack95_7_16_12 uack95_7_16_13
private theorem uack95_7_16_15:Covers ack95_7_16_ 1 3 35 12:=
  byTotal 18 uack95_7_16_9 uack95_7_16_14
private theorem uack95_7_16_16:Covers ack95_7_16_ 1 13 35 22:=
  checked 153 39590011396436083 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_17:Covers ack95_7_16_ 1 3 35 22:=
  byIndex 12 uack95_7_16_15 uack95_7_16_16
private theorem uack95_7_16_18:Covers ack95_7_16_ 36 3 53 7:=
  checked 119 6474124156046618 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_19:Covers ack95_7_16_ 36 8 53 12:=
  checked 168 16271512179799879 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_20:Covers ack95_7_16_ 36 3 53 12:=
  byIndex 7 uack95_7_16_18 uack95_7_16_19
private theorem uack95_7_16_21:Covers ack95_7_16_ 54 3 70 7:=
  checked 158 6267674700910050 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_22:Covers ack95_7_16_ 54 8 70 12:=
  checked 188 18862530786054192 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_23:Covers ack95_7_16_ 54 3 70 12:=
  byIndex 7 uack95_7_16_21 uack95_7_16_22
private theorem uack95_7_16_24:Covers ack95_7_16_ 36 3 70 12:=
  byTotal 53 uack95_7_16_20 uack95_7_16_23
private theorem uack95_7_16_25:Covers ack95_7_16_ 36 13 53 22:=
  checked 193 45219925737792922 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_26:Covers ack95_7_16_ 54 13 70 17:=
  checked 205 29319791011934475 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_27:Covers ack95_7_16_ 54 18 70 22:=
  checked 216 52001268476332929 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_28:Covers ack95_7_16_ 54 13 70 22:=
  byIndex 17 uack95_7_16_26 uack95_7_16_27
private theorem uack95_7_16_29:Covers ack95_7_16_ 36 13 70 22:=
  byTotal 53 uack95_7_16_25 uack95_7_16_28
private theorem uack95_7_16_30:Covers ack95_7_16_ 36 3 70 22:=
  byIndex 12 uack95_7_16_24 uack95_7_16_29
private theorem uack95_7_16_31:Covers ack95_7_16_ 1 3 70 22:=
  byTotal 35 uack95_7_16_17 uack95_7_16_30
private theorem uack95_7_16_32:Covers ack95_7_16_ 1 23 35 32:=
  checked 203 62046114710002709 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_33:Covers ack95_7_16_ 1 33 35 42:=
  checked 223 110636710501659561 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_34:Covers ack95_7_16_ 1 23 35 42:=
  byIndex 32 uack95_7_16_32 uack95_7_16_33
private theorem uack95_7_16_35:Covers ack95_7_16_ 36 23 53 32:=
  checked 218 83590018215377397 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_36:Covers ack95_7_16_ 54 23 70 27:=
  checked 224 80957434594648540 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_37:Covers ack95_7_16_ 54 28 70 32:=
  checked 230 102054498702850712 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_38:Covers ack95_7_16_ 54 23 70 32:=
  byIndex 27 uack95_7_16_36 uack95_7_16_37
private theorem uack95_7_16_39:Covers ack95_7_16_ 36 23 70 32:=
  byTotal 53 uack95_7_16_35 uack95_7_16_38
private theorem uack95_7_16_40:Covers ack95_7_16_ 36 33 53 42:=
  checked 231 136577606607400117 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_41:Covers ack95_7_16_ 54 33 62 37:=
  checked 234 127092105431346620 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_42:Covers ack95_7_16_ 63 33 70 35:=
  checked 235 120799716937586444 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_43:Covers ack95_7_16_ 63 36 70 37:=
  checked 237 140200236859178289 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_44:Covers ack95_7_16_ 63 33 70 37:=
  byIndex 35 uack95_7_16_42 uack95_7_16_43
private theorem uack95_7_16_45:Covers ack95_7_16_ 54 33 70 37:=
  byTotal 62 uack95_7_16_41 uack95_7_16_44
private theorem uack95_7_16_46:Covers ack95_7_16_ 54 38 62 42:=
  checked 238 152263481936340990 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_47:Covers ack95_7_16_ 63 38 66 40:=
  checked 239 155100073035561959 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_48:Covers ack95_7_16_ 67 38 70 38:=
  checked 239 141457846548056936 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_49:Covers ack95_7_16_ 67 39 70 39:=
  checked 240 160160562820719753 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_50:Covers ack95_7_16_ 67 38 70 39:=
  byIndex 38 uack95_7_16_48 uack95_7_16_49
private theorem uack95_7_16_51:Covers ack95_7_16_ 67 40 70 40:=
  checked 240 162992857758986356 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_52:Covers ack95_7_16_ 67 38 70 40:=
  byIndex 39 uack95_7_16_50 uack95_7_16_51
private theorem uack95_7_16_53:Covers ack95_7_16_ 63 38 70 40:=
  byTotal 66 uack95_7_16_47 uack95_7_16_52
private theorem uack95_7_16_54:Covers ack95_7_16_ 63 41 70 42:=
  checked 240 168657447635519563 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_16_55:Covers ack95_7_16_ 63 38 70 42:=
  byIndex 40 uack95_7_16_53 uack95_7_16_54
private theorem uack95_7_16_56:Covers ack95_7_16_ 54 38 70 42:=
  byTotal 62 uack95_7_16_46 uack95_7_16_55
private theorem uack95_7_16_57:Covers ack95_7_16_ 54 33 70 42:=
  byIndex 37 uack95_7_16_45 uack95_7_16_56
private theorem uack95_7_16_58:Covers ack95_7_16_ 36 33 70 42:=
  byTotal 53 uack95_7_16_40 uack95_7_16_57
private theorem uack95_7_16_59:Covers ack95_7_16_ 36 23 70 42:=
  byIndex 32 uack95_7_16_39 uack95_7_16_58
private theorem uack95_7_16_60:Covers ack95_7_16_ 1 23 70 42:=
  byTotal 35 uack95_7_16_34 uack95_7_16_59
private theorem uack95_7_16_61:Covers ack95_7_16_ 1 3 70 42:=
  byIndex 22 uack95_7_16_31 uack95_7_16_60
private theorem lack95_7_16_1:LowCovers ack95_7_16_ 1 2 70 22:=
  checkedLow 3087209008025351 rfl (by unfold Allows; decide)
private theorem lack95_7_16_2:LowCovers ack95_7_16_ 1 23 70 42:=
  checkedLow 9915807331859751 rfl (by unfold Allows; decide)
private theorem lack95_7_16_3:LowCovers ack95_7_16_ 1 2 70 42:=
  lowIndex 22 lack95_7_16_1 lack95_7_16_2
theorem ack95_7_16__cert:Certified ack95_7_16_ ∧ LowCertified ack95_7_16_:=
  ⟨uack95_7_16_61,lack95_7_16_3⟩

def ack95_7_25_:Plan:=pref 25 7 70 42 13 160976971029050276
private theorem uack95_7_25_1:Covers ack95_7_25_ 1 3 9 5:=
  checked 14 3054855842002189 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_2:Covers ack95_7_25_ 1 6 9 7:=
  checked 97 1400753871323911 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_3:Covers ack95_7_25_ 1 3 9 7:=
  byIndex 5 uack95_7_25_1 uack95_7_25_2
private theorem uack95_7_25_4:Covers ack95_7_25_ 10 3 18 7:=
  checked 55 5075047936146480 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_5:Covers ack95_7_25_ 1 3 18 7:=
  byTotal 9 uack95_7_25_3 uack95_7_25_4
private theorem uack95_7_25_6:Covers ack95_7_25_ 1 8 18 12:=
  checked 139 6961157354143412 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_7:Covers ack95_7_25_ 1 3 18 12:=
  byIndex 7 uack95_7_25_5 uack95_7_25_6
private theorem uack95_7_25_8:Covers ack95_7_25_ 19 3 35 7:=
  checked 112 4554107913033828 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_9:Covers ack95_7_25_ 19 8 35 12:=
  checked 178 10055456658324096 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_10:Covers ack95_7_25_ 19 3 35 12:=
  byIndex 7 uack95_7_25_8 uack95_7_25_9
private theorem uack95_7_25_11:Covers ack95_7_25_ 1 3 35 12:=
  byTotal 18 uack95_7_25_7 uack95_7_25_10
private theorem uack95_7_25_12:Covers ack95_7_25_ 1 13 35 22:=
  checked 188 30763134709657648 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_13:Covers ack95_7_25_ 1 3 35 22:=
  byIndex 12 uack95_7_25_11 uack95_7_25_12
private theorem uack95_7_25_14:Covers ack95_7_25_ 36 3 53 7:=
  checked 164 4538396736388560 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_15:Covers ack95_7_25_ 36 8 53 12:=
  checked 199 13336651235472307 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_16:Covers ack95_7_25_ 36 3 53 12:=
  byIndex 7 uack95_7_25_14 uack95_7_25_15
private theorem uack95_7_25_17:Covers ack95_7_25_ 54 3 70 7:=
  checked 191 5059518509139350 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_18:Covers ack95_7_25_ 54 8 70 12:=
  checked 212 16345203796272323 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_19:Covers ack95_7_25_ 54 3 70 12:=
  byIndex 7 uack95_7_25_17 uack95_7_25_18
private theorem uack95_7_25_20:Covers ack95_7_25_ 36 3 70 12:=
  byTotal 53 uack95_7_25_16 uack95_7_25_19
private theorem uack95_7_25_21:Covers ack95_7_25_ 36 13 53 22:=
  checked 216 39087489083596586 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_22:Covers ack95_7_25_ 54 13 70 22:=
  checked 224 49154227451336585 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_23:Covers ack95_7_25_ 36 13 70 22:=
  byTotal 53 uack95_7_25_21 uack95_7_25_22
private theorem uack95_7_25_24:Covers ack95_7_25_ 36 3 70 22:=
  byIndex 12 uack95_7_25_20 uack95_7_25_23
private theorem uack95_7_25_25:Covers ack95_7_25_ 1 3 70 22:=
  byTotal 35 uack95_7_25_13 uack95_7_25_24
private theorem uack95_7_25_26:Covers ack95_7_25_ 1 23 35 32:=
  checked 223 53584075822772589 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_27:Covers ack95_7_25_ 1 33 35 42:=
  checked 237 98311634767567502 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_28:Covers ack95_7_25_ 1 23 35 42:=
  byIndex 32 uack95_7_25_26 uack95_7_25_27
private theorem uack95_7_25_29:Covers ack95_7_25_ 36 23 53 32:=
  checked 234 74901870113356994 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_30:Covers ack95_7_25_ 54 23 70 27:=
  checked 237 74394465638477964 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_31:Covers ack95_7_25_ 54 28 70 32:=
  checked 241 94528386701891141 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_32:Covers ack95_7_25_ 54 23 70 32:=
  byIndex 27 uack95_7_25_30 uack95_7_25_31
private theorem uack95_7_25_33:Covers ack95_7_25_ 36 23 70 32:=
  byTotal 53 uack95_7_25_29 uack95_7_25_32
private theorem uack95_7_25_34:Covers ack95_7_25_ 36 33 53 42:=
  checked 242 124588716812888693 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_35:Covers ack95_7_25_ 54 33 62 37:=
  checked 245 116884221066335844 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_36:Covers ack95_7_25_ 63 33 70 35:=
  checked 245 112231081743210202 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_37:Covers ack95_7_25_ 63 36 70 37:=
  checked 247 130014596796772474 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_38:Covers ack95_7_25_ 63 33 70 37:=
  byIndex 35 uack95_7_25_36 uack95_7_25_37
private theorem uack95_7_25_39:Covers ack95_7_25_ 54 33 70 37:=
  byTotal 62 uack95_7_25_35 uack95_7_25_38
private theorem uack95_7_25_40:Covers ack95_7_25_ 54 38 62 42:=
  checked 247 140999515532152737 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_41:Covers ack95_7_25_ 63 38 66 40:=
  checked 248 143971732066516245 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_42:Covers ack95_7_25_ 67 38 70 38:=
  checked 248 131787887663113033 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_43:Covers ack95_7_25_ 67 39 70 39:=
  checked 249 148960068287994374 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_44:Covers ack95_7_25_ 67 38 70 39:=
  byIndex 38 uack95_7_25_42 uack95_7_25_43
private theorem uack95_7_25_45:Covers ack95_7_25_ 67 40 70 40:=
  checked 249 151558673575429690 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_46:Covers ack95_7_25_ 67 38 70 40:=
  byIndex 39 uack95_7_25_44 uack95_7_25_45
private theorem uack95_7_25_47:Covers ack95_7_25_ 63 38 70 40:=
  byTotal 66 uack95_7_25_41 uack95_7_25_46
private theorem uack95_7_25_48:Covers ack95_7_25_ 63 41 70 42:=
  checked 249 156755884150300321 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_25_49:Covers ack95_7_25_ 63 38 70 42:=
  byIndex 40 uack95_7_25_47 uack95_7_25_48
private theorem uack95_7_25_50:Covers ack95_7_25_ 54 38 70 42:=
  byTotal 62 uack95_7_25_40 uack95_7_25_49
private theorem uack95_7_25_51:Covers ack95_7_25_ 54 33 70 42:=
  byIndex 37 uack95_7_25_39 uack95_7_25_50
private theorem uack95_7_25_52:Covers ack95_7_25_ 36 33 70 42:=
  byTotal 53 uack95_7_25_34 uack95_7_25_51
private theorem uack95_7_25_53:Covers ack95_7_25_ 36 23 70 42:=
  byIndex 32 uack95_7_25_33 uack95_7_25_52
private theorem uack95_7_25_54:Covers ack95_7_25_ 1 23 70 42:=
  byTotal 35 uack95_7_25_28 uack95_7_25_53
private theorem uack95_7_25_55:Covers ack95_7_25_ 1 3 70 42:=
  byIndex 22 uack95_7_25_25 uack95_7_25_54
private theorem lack95_7_25_1:LowCovers ack95_7_25_ 1 2 70 22:=
  checkedLow 3087209008025351 rfl (by unfold Allows; decide)
private theorem lack95_7_25_2:LowCovers ack95_7_25_ 1 23 70 42:=
  checkedLow 9915807331859751 rfl (by unfold Allows; decide)
private theorem lack95_7_25_3:LowCovers ack95_7_25_ 1 2 70 42:=
  lowIndex 22 lack95_7_25_1 lack95_7_25_2
theorem ack95_7_25__cert:Certified ack95_7_25_ ∧ LowCertified ack95_7_25_:=
  ⟨uack95_7_25_55,lack95_7_25_3⟩

def ack95_7_29_:Plan:=pref 29 7 46 43 13 122525633375709507
private theorem uack95_7_29_1:Covers ack95_7_29_ 1 3 12 5:=
  checked 14 4114430030952829 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_2:Covers ack95_7_29_ 1 6 12 8:=
  checked 129 1452219590420888 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_3:Covers ack95_7_29_ 1 3 12 8:=
  byIndex 5 uack95_7_29_1 uack95_7_29_2
private theorem uack95_7_29_4:Covers ack95_7_29_ 13 3 23 8:=
  checked 115 3177961717284962 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_5:Covers ack95_7_29_ 1 3 23 8:=
  byTotal 12 uack95_7_29_3 uack95_7_29_4
private theorem uack95_7_29_6:Covers ack95_7_29_ 1 9 6 10:=
  checked 175 1820044360717120 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_7:Covers ack95_7_29_ 1 11 6 11:=
  checked 192 1761458487333615 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_8:Covers ack95_7_29_ 1 9 6 11:=
  byIndex 10 uack95_7_29_6 uack95_7_29_7
private theorem uack95_7_29_9:Covers ack95_7_29_ 7 9 12 10:=
  checked 186 1996960334597975 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_10:Covers ack95_7_29_ 7 11 12 11:=
  checked 199 1968646027015477 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_11:Covers ack95_7_29_ 7 9 12 11:=
  byIndex 10 uack95_7_29_9 uack95_7_29_10
private theorem uack95_7_29_12:Covers ack95_7_29_ 1 9 12 11:=
  byTotal 6 uack95_7_29_8 uack95_7_29_11
private theorem uack95_7_29_13:Covers ack95_7_29_ 1 12 12 13:=
  checked 198 3865123090678435 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_14:Covers ack95_7_29_ 1 9 12 13:=
  byIndex 11 uack95_7_29_12 uack95_7_29_13
private theorem uack95_7_29_15:Covers ack95_7_29_ 13 9 18 10:=
  checked 194 2797102311716772 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_16:Covers ack95_7_29_ 13 11 18 11:=
  checked 205 2800016777134125 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_17:Covers ack95_7_29_ 13 9 18 11:=
  byIndex 10 uack95_7_29_15 uack95_7_29_16
private theorem uack95_7_29_18:Covers ack95_7_29_ 19 9 23 10:=
  checked 201 3427410676605299 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_19:Covers ack95_7_29_ 19 11 23 11:=
  checked 210 3478102563972994 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_20:Covers ack95_7_29_ 19 9 23 11:=
  byIndex 10 uack95_7_29_18 uack95_7_29_19
private theorem uack95_7_29_21:Covers ack95_7_29_ 13 9 23 11:=
  byTotal 18 uack95_7_29_17 uack95_7_29_20
private theorem uack95_7_29_22:Covers ack95_7_29_ 13 12 23 13:=
  checked 210 5762555283973599 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_23:Covers ack95_7_29_ 13 9 23 13:=
  byIndex 11 uack95_7_29_21 uack95_7_29_22
private theorem uack95_7_29_24:Covers ack95_7_29_ 1 9 23 13:=
  byTotal 12 uack95_7_29_14 uack95_7_29_23
private theorem uack95_7_29_25:Covers ack95_7_29_ 1 3 23 13:=
  byIndex 8 uack95_7_29_5 uack95_7_29_24
private theorem uack95_7_29_26:Covers ack95_7_29_ 24 3 46 8:=
  checked 158 4495643013502484 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_27:Covers ack95_7_29_ 24 9 29 10:=
  checked 206 4198714191565514 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_28:Covers ack95_7_29_ 24 11 29 11:=
  checked 214 4290506355501776 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_29:Covers ack95_7_29_ 24 9 29 11:=
  byIndex 10 uack95_7_29_27 uack95_7_29_28
private theorem uack95_7_29_30:Covers ack95_7_29_ 30 9 35 10:=
  checked 211 4928307464946683 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_31:Covers ack95_7_29_ 30 11 35 11:=
  checked 218 5068879652492151 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_32:Covers ack95_7_29_ 30 9 35 11:=
  byIndex 10 uack95_7_29_30 uack95_7_29_31
private theorem uack95_7_29_33:Covers ack95_7_29_ 24 9 35 11:=
  byTotal 29 uack95_7_29_29 uack95_7_29_32
private theorem uack95_7_29_34:Covers ack95_7_29_ 24 12 35 13:=
  checked 217 8401362776490984 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_35:Covers ack95_7_29_ 24 9 35 13:=
  byIndex 11 uack95_7_29_33 uack95_7_29_34
private theorem uack95_7_29_36:Covers ack95_7_29_ 36 9 41 10:=
  checked 216 5619127837705076 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_37:Covers ack95_7_29_ 36 11 41 11:=
  checked 221 5845490031025675 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_38:Covers ack95_7_29_ 36 9 41 11:=
  byIndex 10 uack95_7_29_36 uack95_7_29_37
private theorem uack95_7_29_39:Covers ack95_7_29_ 42 9 46 10:=
  checked 219 6204986336509296 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_40:Covers ack95_7_29_ 42 11 46 11:=
  checked 224 6457719657545744 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_41:Covers ack95_7_29_ 42 9 46 11:=
  byIndex 10 uack95_7_29_39 uack95_7_29_40
private theorem uack95_7_29_42:Covers ack95_7_29_ 36 9 46 11:=
  byTotal 41 uack95_7_29_38 uack95_7_29_41
private theorem uack95_7_29_43:Covers ack95_7_29_ 36 12 46 13:=
  checked 224 10621916803030453 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_44:Covers ack95_7_29_ 36 9 46 13:=
  byIndex 11 uack95_7_29_42 uack95_7_29_43
private theorem uack95_7_29_45:Covers ack95_7_29_ 24 9 46 13:=
  byTotal 35 uack95_7_29_35 uack95_7_29_44
private theorem uack95_7_29_46:Covers ack95_7_29_ 24 3 46 13:=
  byIndex 8 uack95_7_29_26 uack95_7_29_45
private theorem uack95_7_29_47:Covers ack95_7_29_ 1 3 46 13:=
  byTotal 23 uack95_7_29_25 uack95_7_29_46
private theorem uack95_7_29_48:Covers ack95_7_29_ 1 14 46 23:=
  checked 208 36360468676206768 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_49:Covers ack95_7_29_ 1 3 46 23:=
  byIndex 13 uack95_7_29_47 uack95_7_29_48
private theorem uack95_7_29_50:Covers ack95_7_29_ 1 24 23 33:=
  checked 233 53223531286832816 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_51:Covers ack95_7_29_ 24 24 46 28:=
  checked 239 49673299381121423 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_52:Covers ack95_7_29_ 24 29 46 33:=
  checked 243 71674843904209045 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_53:Covers ack95_7_29_ 24 24 46 33:=
  byIndex 28 uack95_7_29_51 uack95_7_29_52
private theorem uack95_7_29_54:Covers ack95_7_29_ 1 24 46 33:=
  byTotal 23 uack95_7_29_50 uack95_7_29_53
private theorem uack95_7_29_55:Covers ack95_7_29_ 1 34 23 43:=
  checked 244 90396263687555465 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_56:Covers ack95_7_29_ 24 34 46 38:=
  checked 247 87197343730196706 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_57:Covers ack95_7_29_ 24 39 46 43:=
  checked 249 108636360049039183 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_7_29_58:Covers ack95_7_29_ 24 34 46 43:=
  byIndex 38 uack95_7_29_56 uack95_7_29_57
private theorem uack95_7_29_59:Covers ack95_7_29_ 1 34 46 43:=
  byTotal 23 uack95_7_29_55 uack95_7_29_58
private theorem uack95_7_29_60:Covers ack95_7_29_ 1 24 46 43:=
  byIndex 33 uack95_7_29_54 uack95_7_29_59
private theorem uack95_7_29_61:Covers ack95_7_29_ 1 3 46 43:=
  byIndex 23 uack95_7_29_49 uack95_7_29_60
private theorem lack95_7_29_1:LowCovers ack95_7_29_ 1 2 46 43:=
  checkedLow 5261405236406966 rfl (by unfold Allows; decide)
theorem ack95_7_29__cert:Certified ack95_7_29_ ∧ LowCertified ack95_7_29_:=
  ⟨uack95_7_29_61,lack95_7_29_1⟩


end
end Koala6979.Proof08
