import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_9_6_:Plan:=pref 6 9 80 39 12 172111362472245854
private theorem uack95_9_6_1:Covers ack95_9_6_ 1 3 10 5:=
  checked 14 3408047238319069 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_2:Covers ack95_9_6_ 1 6 10 7:=
  checked 23 7521012167258980 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_3:Covers ack95_9_6_ 1 3 10 7:=
  byIndex 5 uack95_9_6_1 uack95_9_6_2
private theorem uack95_9_6_4:Covers ack95_9_6_ 11 3 20 5:=
  checked 14 6939961201487869 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_5:Covers ack95_9_6_ 11 6 20 7:=
  checked 83 3615939965138391 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_6:Covers ack95_9_6_ 11 3 20 7:=
  byIndex 5 uack95_9_6_4 uack95_9_6_5
private theorem uack95_9_6_7:Covers ack95_9_6_ 1 3 20 7:=
  byTotal 10 uack95_9_6_3 uack95_9_6_6
private theorem uack95_9_6_8:Covers ack95_9_6_ 1 8 20 12:=
  checked 83 13762467503280387 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_9:Covers ack95_9_6_ 1 3 20 12:=
  byIndex 7 uack95_9_6_7 uack95_9_6_8
private theorem uack95_9_6_10:Covers ack95_9_6_ 21 3 40 7:=
  checked 57 10800014313802318 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_11:Covers ack95_9_6_ 21 8 40 12:=
  checked 144 14575387354343067 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_12:Covers ack95_9_6_ 21 3 40 12:=
  byIndex 7 uack95_9_6_10 uack95_9_6_11
private theorem uack95_9_6_13:Covers ack95_9_6_ 1 3 40 12:=
  byTotal 20 uack95_9_6_9 uack95_9_6_12
private theorem uack95_9_6_14:Covers ack95_9_6_ 1 13 40 21:=
  checked 153 43633563502216584 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_15:Covers ack95_9_6_ 1 3 40 21:=
  byIndex 12 uack95_9_6_13 uack95_9_6_14
private theorem uack95_9_6_16:Covers ack95_9_6_ 41 3 60 7:=
  checked 133 6410451680448517 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_17:Covers ack95_9_6_ 41 8 60 12:=
  checked 175 17334266344030058 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_18:Covers ack95_9_6_ 41 3 60 12:=
  byIndex 7 uack95_9_6_16 uack95_9_6_17
private theorem uack95_9_6_19:Covers ack95_9_6_ 61 3 80 7:=
  checked 168 6572606702240859 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_20:Covers ack95_9_6_ 61 8 80 12:=
  checked 193 20516798226611060 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_21:Covers ack95_9_6_ 61 3 80 12:=
  byIndex 7 uack95_9_6_19 uack95_9_6_20
private theorem uack95_9_6_22:Covers ack95_9_6_ 41 3 80 12:=
  byTotal 60 uack95_9_6_18 uack95_9_6_21
private theorem uack95_9_6_23:Covers ack95_9_6_ 41 13 60 21:=
  checked 197 47946968619027230 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_24:Covers ack95_9_6_ 61 13 80 17:=
  checked 208 32332002781071092 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_25:Covers ack95_9_6_ 61 18 80 21:=
  checked 218 56022520335751914 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_26:Covers ack95_9_6_ 61 13 80 21:=
  byIndex 17 uack95_9_6_24 uack95_9_6_25
private theorem uack95_9_6_27:Covers ack95_9_6_ 41 13 80 21:=
  byTotal 60 uack95_9_6_23 uack95_9_6_26
private theorem uack95_9_6_28:Covers ack95_9_6_ 41 3 80 21:=
  byIndex 12 uack95_9_6_22 uack95_9_6_27
private theorem uack95_9_6_29:Covers ack95_9_6_ 1 3 80 21:=
  byTotal 40 uack95_9_6_15 uack95_9_6_28
private theorem uack95_9_6_30:Covers ack95_9_6_ 1 22 40 30:=
  checked 200 69343149744492829 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_31:Covers ack95_9_6_ 1 31 40 39:=
  checked 220 98233086149327957 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_32:Covers ack95_9_6_ 1 22 40 39:=
  byIndex 30 uack95_9_6_30 uack95_9_6_31
private theorem uack95_9_6_33:Covers ack95_9_6_ 41 22 60 30:=
  checked 218 90154381362303394 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_34:Covers ack95_9_6_ 61 22 80 26:=
  checked 224 75614107260230619 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_35:Covers ack95_9_6_ 61 27 80 30:=
  checked 230 110297184611423297 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_36:Covers ack95_9_6_ 61 22 80 30:=
  byIndex 26 uack95_9_6_34 uack95_9_6_35
private theorem uack95_9_6_37:Covers ack95_9_6_ 41 22 80 30:=
  byTotal 60 uack95_9_6_33 uack95_9_6_36
private theorem uack95_9_6_38:Covers ack95_9_6_ 41 31 60 39:=
  checked 230 132233813392256427 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_39:Covers ack95_9_6_ 61 31 70 35:=
  checked 234 121822392106296999 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_40:Covers ack95_9_6_ 71 31 80 33:=
  checked 235 131325136313013180 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_41:Covers ack95_9_6_ 71 34 80 35:=
  checked 237 135524629599949096 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_42:Covers ack95_9_6_ 71 31 80 35:=
  byIndex 33 uack95_9_6_40 uack95_9_6_41
private theorem uack95_9_6_43:Covers ack95_9_6_ 61 31 80 35:=
  byTotal 70 uack95_9_6_39 uack95_9_6_42
private theorem uack95_9_6_44:Covers ack95_9_6_ 61 36 70 39:=
  checked 237 146502716231789385 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_45:Covers ack95_9_6_ 71 36 80 37:=
  checked 238 158361354338448097 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_46:Covers ack95_9_6_ 71 38 80 39:=
  checked 240 162808316729385998 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_47:Covers ack95_9_6_ 71 36 80 39:=
  byIndex 37 uack95_9_6_45 uack95_9_6_46
private theorem uack95_9_6_48:Covers ack95_9_6_ 61 36 80 39:=
  byTotal 70 uack95_9_6_44 uack95_9_6_47
private theorem uack95_9_6_49:Covers ack95_9_6_ 61 31 80 39:=
  byIndex 35 uack95_9_6_43 uack95_9_6_48
private theorem uack95_9_6_50:Covers ack95_9_6_ 41 31 80 39:=
  byTotal 60 uack95_9_6_38 uack95_9_6_49
private theorem uack95_9_6_51:Covers ack95_9_6_ 41 22 80 39:=
  byIndex 30 uack95_9_6_37 uack95_9_6_50
private theorem uack95_9_6_52:Covers ack95_9_6_ 1 22 80 39:=
  byTotal 40 uack95_9_6_32 uack95_9_6_51
private theorem uack95_9_6_53:Covers ack95_9_6_ 1 3 80 39:=
  byIndex 21 uack95_9_6_29 uack95_9_6_52
private theorem lack95_9_6_1:LowCovers ack95_9_6_ 1 2 80 20:=
  checkedLow 2985659247425140 rfl (by unfold Allows; decide)
private theorem lack95_9_6_2:LowCovers ack95_9_6_ 1 21 80 39:=
  checkedLow 10484145788323968 rfl (by unfold Allows; decide)
private theorem lack95_9_6_3:LowCovers ack95_9_6_ 1 2 80 39:=
  lowIndex 20 lack95_9_6_1 lack95_9_6_2
theorem ack95_9_6__cert:Certified ack95_9_6_ ∧ LowCertified ack95_9_6_:=
  ⟨uack95_9_6_53,lack95_9_6_3⟩

def ack95_9_13_:Plan:=pref 13 9 80 39 12 159028293493405664
private theorem uack95_9_13_1:Covers ack95_9_13_ 1 3 10 5:=
  checked 14 3408047238319069 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_2:Covers ack95_9_13_ 1 6 10 7:=
  checked 80 1894388281590776 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_3:Covers ack95_9_13_ 1 3 10 7:=
  byIndex 5 uack95_9_13_1 uack95_9_13_2
private theorem uack95_9_13_4:Covers ack95_9_13_ 11 3 20 7:=
  checked 44 7190586901555903 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_5:Covers ack95_9_13_ 1 3 20 7:=
  byTotal 10 uack95_9_13_3 uack95_9_13_4
private theorem uack95_9_13_6:Covers ack95_9_13_ 1 8 20 12:=
  checked 126 8677069803138245 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_7:Covers ack95_9_13_ 1 3 20 12:=
  byIndex 7 uack95_9_13_5 uack95_9_13_6
private theorem uack95_9_13_8:Covers ack95_9_13_ 21 3 40 7:=
  checked 106 5487088598474390 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_9:Covers ack95_9_13_ 21 8 40 12:=
  checked 173 11784251485064222 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_10:Covers ack95_9_13_ 21 3 40 12:=
  byIndex 7 uack95_9_13_8 uack95_9_13_9
private theorem uack95_9_13_11:Covers ack95_9_13_ 1 3 40 12:=
  byTotal 20 uack95_9_13_7 uack95_9_13_10
private theorem uack95_9_13_12:Covers ack95_9_13_ 1 13 40 21:=
  checked 180 35930958009104198 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_13:Covers ack95_9_13_ 1 3 40 21:=
  byIndex 12 uack95_9_13_11 uack95_9_13_12
private theorem uack95_9_13_14:Covers ack95_9_13_ 41 3 60 7:=
  checked 164 5060836981830672 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_15:Covers ack95_9_13_ 41 8 60 12:=
  checked 197 15051323793351190 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_16:Covers ack95_9_13_ 41 3 60 12:=
  byIndex 7 uack95_9_13_14 uack95_9_13_15
private theorem uack95_9_13_17:Covers ack95_9_13_ 61 3 80 7:=
  checked 192 5630115138450177 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_18:Covers ack95_9_13_ 61 8 80 12:=
  checked 211 18414466557705558 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_19:Covers ack95_9_13_ 61 3 80 12:=
  byIndex 7 uack95_9_13_17 uack95_9_13_18
private theorem uack95_9_13_20:Covers ack95_9_13_ 41 3 80 12:=
  byTotal 60 uack95_9_13_16 uack95_9_13_19
private theorem uack95_9_13_21:Covers ack95_9_13_ 41 13 60 21:=
  checked 214 43096934284113125 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_22:Covers ack95_9_13_ 61 13 80 17:=
  checked 222 29761788939536515 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_23:Covers ack95_9_13_ 61 18 80 21:=
  checked 230 52109838127623092 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_24:Covers ack95_9_13_ 61 13 80 21:=
  byIndex 17 uack95_9_13_22 uack95_9_13_23
private theorem uack95_9_13_25:Covers ack95_9_13_ 41 13 80 21:=
  byTotal 60 uack95_9_13_21 uack95_9_13_24
private theorem uack95_9_13_26:Covers ack95_9_13_ 41 3 80 21:=
  byIndex 12 uack95_9_13_20 uack95_9_13_25
private theorem uack95_9_13_27:Covers ack95_9_13_ 1 3 80 21:=
  byTotal 40 uack95_9_13_13 uack95_9_13_26
private theorem uack95_9_13_28:Covers ack95_9_13_ 1 22 40 30:=
  checked 216 62083050970487441 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_29:Covers ack95_9_13_ 1 31 40 39:=
  checked 231 90090138289304678 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_30:Covers ack95_9_13_ 1 22 40 39:=
  byIndex 30 uack95_9_13_28 uack95_9_13_29
private theorem uack95_9_13_31:Covers ack95_9_13_ 41 22 60 30:=
  checked 230 83235484141427188 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_32:Covers ack95_9_13_ 61 22 80 26:=
  checked 235 70652650580192518 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_33:Covers ack95_9_13_ 61 27 80 30:=
  checked 239 103921248022435685 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_34:Covers ack95_9_13_ 61 22 80 30:=
  byIndex 26 uack95_9_13_32 uack95_9_13_33
private theorem uack95_9_13_35:Covers ack95_9_13_ 41 22 80 30:=
  byTotal 60 uack95_9_13_31 uack95_9_13_34
private theorem uack95_9_13_36:Covers ack95_9_13_ 41 31 60 39:=
  checked 239 123613341140427776 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_37:Covers ack95_9_13_ 61 31 70 35:=
  checked 242 114957192923626201 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_38:Covers ack95_9_13_ 71 31 80 33:=
  checked 243 124221298210626095 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_39:Covers ack95_9_13_ 71 34 80 35:=
  checked 245 128171666413708954 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_40:Covers ack95_9_13_ 71 31 80 35:=
  byIndex 33 uack95_9_13_38 uack95_9_13_39
private theorem uack95_9_13_41:Covers ack95_9_13_ 61 31 80 35:=
  byTotal 70 uack95_9_13_37 uack95_9_13_40
private theorem uack95_9_13_42:Covers ack95_9_13_ 61 36 70 39:=
  checked 245 138044369441520433 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_43:Covers ack95_9_13_ 71 36 75 37:=
  checked 246 140988480958743147 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_44:Covers ack95_9_13_ 76 36 78 37:=
  checked 246 146156634459663012 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_45:Covers ack95_9_13_ 79 36 80 36:=
  checked 246 146781912179082627 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_46:Covers ack95_9_13_ 79 37 80 37:=
  checked 247 148891718048958831 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_47:Covers ack95_9_13_ 79 36 80 37:=
  byIndex 36 uack95_9_13_45 uack95_9_13_46
private theorem uack95_9_13_48:Covers ack95_9_13_ 76 36 80 37:=
  byTotal 78 uack95_9_13_44 uack95_9_13_47
private theorem uack95_9_13_49:Covers ack95_9_13_ 71 36 80 37:=
  byTotal 75 uack95_9_13_43 uack95_9_13_48
private theorem uack95_9_13_50:Covers ack95_9_13_ 71 38 75 39:=
  checked 246 146315601830321330 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_51:Covers ack95_9_13_ 76 38 80 39:=
  checked 247 154505512588802572 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_13_52:Covers ack95_9_13_ 71 38 80 39:=
  byTotal 75 uack95_9_13_50 uack95_9_13_51
private theorem uack95_9_13_53:Covers ack95_9_13_ 71 36 80 39:=
  byIndex 37 uack95_9_13_49 uack95_9_13_52
private theorem uack95_9_13_54:Covers ack95_9_13_ 61 36 80 39:=
  byTotal 70 uack95_9_13_42 uack95_9_13_53
private theorem uack95_9_13_55:Covers ack95_9_13_ 61 31 80 39:=
  byIndex 35 uack95_9_13_41 uack95_9_13_54
private theorem uack95_9_13_56:Covers ack95_9_13_ 41 31 80 39:=
  byTotal 60 uack95_9_13_36 uack95_9_13_55
private theorem uack95_9_13_57:Covers ack95_9_13_ 41 22 80 39:=
  byIndex 30 uack95_9_13_35 uack95_9_13_56
private theorem uack95_9_13_58:Covers ack95_9_13_ 1 22 80 39:=
  byTotal 40 uack95_9_13_30 uack95_9_13_57
private theorem uack95_9_13_59:Covers ack95_9_13_ 1 3 80 39:=
  byIndex 21 uack95_9_13_27 uack95_9_13_58
private theorem lack95_9_13_1:LowCovers ack95_9_13_ 1 2 80 20:=
  checkedLow 2985659247425140 rfl (by unfold Allows; decide)
private theorem lack95_9_13_2:LowCovers ack95_9_13_ 1 21 80 39:=
  checkedLow 10484145788323968 rfl (by unfold Allows; decide)
private theorem lack95_9_13_3:LowCovers ack95_9_13_ 1 2 80 39:=
  lowIndex 20 lack95_9_13_1 lack95_9_13_2
theorem ack95_9_13__cert:Certified ack95_9_13_ ∧ LowCertified ack95_9_13_:=
  ⟨uack95_9_13_59,lack95_9_13_3⟩

def ack95_9_15_:Plan:=pref 15 9 62 38 11 117403348157209184
private theorem uack95_9_15_1:Covers ack95_9_15_ 1 3 8 5:=
  checked 14 2701664445685309 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_2:Covers ack95_9_15_ 1 6 8 7:=
  checked 97 1367415050616228 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_3:Covers ack95_9_15_ 1 3 8 7:=
  byIndex 5 uack95_9_15_1 uack95_9_15_2
private theorem uack95_9_15_4:Covers ack95_9_15_ 9 3 16 7:=
  checked 46 5487014887993292 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_5:Covers ack95_9_15_ 1 3 16 7:=
  byTotal 8 uack95_9_15_3 uack95_9_15_4
private theorem uack95_9_15_6:Covers ack95_9_15_ 1 8 16 11:=
  checked 139 3946728085400303 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_7:Covers ack95_9_15_ 1 3 16 11:=
  byIndex 7 uack95_9_15_5 uack95_9_15_6
private theorem uack95_9_15_8:Covers ack95_9_15_ 17 3 31 7:=
  checked 102 4439065250570796 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_9:Covers ack95_9_15_ 17 8 31 11:=
  checked 175 5767668831964086 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_10:Covers ack95_9_15_ 17 3 31 11:=
  byIndex 7 uack95_9_15_8 uack95_9_15_9
private theorem uack95_9_15_11:Covers ack95_9_15_ 1 3 31 11:=
  byTotal 16 uack95_9_15_7 uack95_9_15_10
private theorem uack95_9_15_12:Covers ack95_9_15_ 1 12 31 20:=
  checked 181 21884376348249138 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_13:Covers ack95_9_15_ 1 3 31 20:=
  byIndex 11 uack95_9_15_11 uack95_9_15_12
private theorem uack95_9_15_14:Covers ack95_9_15_ 32 3 47 7:=
  checked 155 4225810927605913 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_15:Covers ack95_9_15_ 32 8 47 11:=
  checked 195 7653619652207648 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_16:Covers ack95_9_15_ 32 3 47 11:=
  byIndex 7 uack95_9_15_14 uack95_9_15_15
private theorem uack95_9_15_17:Covers ack95_9_15_ 48 3 62 7:=
  checked 184 4583664537334467 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_18:Covers ack95_9_15_ 48 8 62 11:=
  checked 208 9326249303500822 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_19:Covers ack95_9_15_ 48 3 62 11:=
  byIndex 7 uack95_9_15_17 uack95_9_15_18
private theorem uack95_9_15_20:Covers ack95_9_15_ 32 3 62 11:=
  byTotal 47 uack95_9_15_16 uack95_9_15_19
private theorem uack95_9_15_21:Covers ack95_9_15_ 32 12 62 20:=
  checked 211 35265251321026868 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_22:Covers ack95_9_15_ 32 3 62 20:=
  byIndex 11 uack95_9_15_20 uack95_9_15_21
private theorem uack95_9_15_23:Covers ack95_9_15_ 1 3 62 20:=
  byTotal 31 uack95_9_15_13 uack95_9_15_22
private theorem uack95_9_15_24:Covers ack95_9_15_ 1 21 31 29:=
  checked 219 40692385300061063 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_25:Covers ack95_9_15_ 1 30 31 38:=
  checked 234 75653237778126472 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_26:Covers ack95_9_15_ 1 21 31 38:=
  byIndex 29 uack95_9_15_24 uack95_9_15_25
private theorem uack95_9_15_27:Covers ack95_9_15_ 32 21 47 29:=
  checked 230 55773580807983552 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_28:Covers ack95_9_15_ 48 21 62 25:=
  checked 234 54088874412840766 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_29:Covers ack95_9_15_ 48 26 62 29:=
  checked 239 68835436034532235 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_30:Covers ack95_9_15_ 48 21 62 29:=
  byIndex 25 uack95_9_15_28 uack95_9_15_29
private theorem uack95_9_15_31:Covers ack95_9_15_ 32 21 62 29:=
  byTotal 47 uack95_9_15_27 uack95_9_15_30
private theorem uack95_9_15_32:Covers ack95_9_15_ 32 30 47 38:=
  checked 240 92599665673504944 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_33:Covers ack95_9_15_ 48 30 55 34:=
  checked 242 89830874376896755 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_34:Covers ack95_9_15_ 56 30 62 32:=
  checked 243 83682305396864410 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_35:Covers ack95_9_15_ 56 33 62 34:=
  checked 245 98742836225951713 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_36:Covers ack95_9_15_ 56 30 62 34:=
  byIndex 32 uack95_9_15_34 uack95_9_15_35
private theorem uack95_9_15_37:Covers ack95_9_15_ 48 30 62 34:=
  byTotal 55 uack95_9_15_33 uack95_9_15_36
private theorem uack95_9_15_38:Covers ack95_9_15_ 48 35 55 38:=
  checked 245 103988265409627570 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_39:Covers ack95_9_15_ 56 35 62 36:=
  checked 246 102315846289759180 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_40:Covers ack95_9_15_ 56 37 59 38:=
  checked 247 109729846912869771 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_41:Covers ack95_9_15_ 60 37 62 37:=
  checked 247 108204826222651679 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_42:Covers ack95_9_15_ 60 38 62 38:=
  checked 248 114231581219083568 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_15_43:Covers ack95_9_15_ 60 37 62 38:=
  byIndex 37 uack95_9_15_41 uack95_9_15_42
private theorem uack95_9_15_44:Covers ack95_9_15_ 56 37 62 38:=
  byTotal 59 uack95_9_15_40 uack95_9_15_43
private theorem uack95_9_15_45:Covers ack95_9_15_ 56 35 62 38:=
  byIndex 36 uack95_9_15_39 uack95_9_15_44
private theorem uack95_9_15_46:Covers ack95_9_15_ 48 35 62 38:=
  byTotal 55 uack95_9_15_38 uack95_9_15_45
private theorem uack95_9_15_47:Covers ack95_9_15_ 48 30 62 38:=
  byIndex 34 uack95_9_15_37 uack95_9_15_46
private theorem uack95_9_15_48:Covers ack95_9_15_ 32 30 62 38:=
  byTotal 47 uack95_9_15_32 uack95_9_15_47
private theorem uack95_9_15_49:Covers ack95_9_15_ 32 21 62 38:=
  byIndex 29 uack95_9_15_31 uack95_9_15_48
private theorem uack95_9_15_50:Covers ack95_9_15_ 1 21 62 38:=
  byTotal 31 uack95_9_15_26 uack95_9_15_49
private theorem uack95_9_15_51:Covers ack95_9_15_ 1 3 62 38:=
  byIndex 20 uack95_9_15_23 uack95_9_15_50
private theorem lack95_9_15_1:LowCovers ack95_9_15_ 1 2 62 20:=
  checkedLow 2223914106114658 rfl (by unfold Allows; decide)
private theorem lack95_9_15_2:LowCovers ack95_9_15_ 1 21 62 38:=
  checkedLow 7087454574381919 rfl (by unfold Allows; decide)
private theorem lack95_9_15_3:LowCovers ack95_9_15_ 1 2 62 38:=
  lowIndex 20 lack95_9_15_1 lack95_9_15_2
theorem ack95_9_15__cert:Certified ack95_9_15_ ∧ LowCertified ack95_9_15_:=
  ⟨uack95_9_15_51,lack95_9_15_3⟩

def ack95_9_21_:Plan:=pref 21 9 45 36 11 81903651843200773
private theorem uack95_9_21_1:Covers ack95_9_21_ 1 3 12 7:=
  checked 31 6386733144723324 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_2:Covers ack95_9_21_ 13 3 23 7:=
  checked 133 2453615781008920 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_3:Covers ack95_9_21_ 1 3 23 7:=
  byTotal 12 uack95_9_21_1 uack95_9_21_2
private theorem uack95_9_21_4:Covers ack95_9_21_ 1 8 23 11:=
  checked 176 4247927167384073 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_5:Covers ack95_9_21_ 1 3 23 11:=
  byIndex 7 uack95_9_21_3 uack95_9_21_4
private theorem uack95_9_21_6:Covers ack95_9_21_ 24 3 45 7:=
  checked 171 3610466263393375 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_7:Covers ack95_9_21_ 24 8 45 11:=
  checked 209 6724183335299045 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_8:Covers ack95_9_21_ 24 3 45 11:=
  byIndex 7 uack95_9_21_6 uack95_9_21_7
private theorem uack95_9_21_9:Covers ack95_9_21_ 1 3 45 11:=
  byTotal 23 uack95_9_21_5 uack95_9_21_8
private theorem uack95_9_21_10:Covers ack95_9_21_ 1 12 45 19:=
  checked 206 25479587567712114 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_11:Covers ack95_9_21_ 1 3 45 19:=
  byIndex 11 uack95_9_21_9 uack95_9_21_10
private theorem uack95_9_21_12:Covers ack95_9_21_ 1 20 23 28:=
  checked 231 33063162825136108 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_13:Covers ack95_9_21_ 24 20 45 24:=
  checked 238 37549475695075399 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_14:Covers ack95_9_21_ 24 25 45 28:=
  checked 243 48004840232820827 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_15:Covers ack95_9_21_ 24 20 45 28:=
  byIndex 24 uack95_9_21_13 uack95_9_21_14
private theorem uack95_9_21_16:Covers ack95_9_21_ 1 20 45 28:=
  byTotal 23 uack95_9_21_12 uack95_9_21_15
private theorem uack95_9_21_17:Covers ack95_9_21_ 1 29 23 36:=
  checked 243 56111249243717183 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_18:Covers ack95_9_21_ 24 29 45 32:=
  checked 246 60152619634225881 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_19:Covers ack95_9_21_ 24 33 45 36:=
  checked 249 73603704467260445 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_20:Covers ack95_9_21_ 24 29 45 36:=
  byIndex 32 uack95_9_21_18 uack95_9_21_19
private theorem uack95_9_21_21:Covers ack95_9_21_ 1 29 45 36:=
  byTotal 23 uack95_9_21_17 uack95_9_21_20
private theorem uack95_9_21_22:Covers ack95_9_21_ 1 20 45 36:=
  byIndex 28 uack95_9_21_16 uack95_9_21_21
private theorem uack95_9_21_23:Covers ack95_9_21_ 1 3 45 36:=
  byIndex 19 uack95_9_21_11 uack95_9_21_22
private theorem lack95_9_21_1:LowCovers ack95_9_21_ 1 2 45 36:=
  checkedLow 4008367024051617 rfl (by unfold Allows; decide)
theorem ack95_9_21__cert:Certified ack95_9_21_ ∧ LowCertified ack95_9_21_:=
  ⟨uack95_9_21_23,lack95_9_21_1⟩

def ack95_9_26_:Plan:=pref 26 9 45 36 11 74794180886337223
private theorem uack95_9_26_1:Covers ack95_9_26_ 1 3 23 7:=
  checked 110 3017274939874299 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_2:Covers ack95_9_26_ 1 8 23 11:=
  checked 207 3484037607697323 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_3:Covers ack95_9_26_ 1 3 23 11:=
  byIndex 7 uack95_9_26_1 uack95_9_26_2
private theorem uack95_9_26_4:Covers ack95_9_26_ 24 3 45 7:=
  checked 204 2935675689327851 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_5:Covers ack95_9_26_ 24 8 45 11:=
  checked 229 6000617138518294 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_6:Covers ack95_9_26_ 24 3 45 11:=
  byIndex 7 uack95_9_26_4 uack95_9_26_5
private theorem uack95_9_26_7:Covers ack95_9_26_ 1 3 45 11:=
  byTotal 23 uack95_9_26_3 uack95_9_26_6
private theorem uack95_9_26_8:Covers ack95_9_26_ 1 12 45 19:=
  checked 227 22470143345429283 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_9:Covers ack95_9_26_ 1 3 45 19:=
  byIndex 11 uack95_9_26_7 uack95_9_26_8
private theorem uack95_9_26_10:Covers ack95_9_26_ 1 20 23 28:=
  checked 244 30101117957567256 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_11:Covers ack95_9_26_ 24 20 45 24:=
  checked 248 35153205525682524 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_12:Covers ack95_9_26_ 24 25 45 28:=
  checked 252 45080383927910193 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_13:Covers ack95_9_26_ 24 20 45 28:=
  byIndex 24 uack95_9_26_11 uack95_9_26_12
private theorem uack95_9_26_14:Covers ack95_9_26_ 1 20 45 28:=
  byTotal 23 uack95_9_26_10 uack95_9_26_13
private theorem uack95_9_26_15:Covers ack95_9_26_ 1 29 23 36:=
  checked 251 52295319288589513 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_16:Covers ack95_9_26_ 24 29 45 32:=
  checked 254 56648876906200043 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_17:Covers ack95_9_26_ 24 33 34 36:=
  checked 255 56265679265013986 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_18:Covers ack95_9_26_ 35 33 40 36:=
  checked 256 62323926829816779 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_19:Covers ack95_9_26_ 41 33 45 34:=
  checked 257 66459754425588265 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_20:Covers ack95_9_26_ 41 35 45 36:=
  checked 257 69172708695922591 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_26_21:Covers ack95_9_26_ 41 33 45 36:=
  byIndex 34 uack95_9_26_19 uack95_9_26_20
private theorem uack95_9_26_22:Covers ack95_9_26_ 35 33 45 36:=
  byTotal 40 uack95_9_26_18 uack95_9_26_21
private theorem uack95_9_26_23:Covers ack95_9_26_ 24 33 45 36:=
  byTotal 34 uack95_9_26_17 uack95_9_26_22
private theorem uack95_9_26_24:Covers ack95_9_26_ 24 29 45 36:=
  byIndex 32 uack95_9_26_16 uack95_9_26_23
private theorem uack95_9_26_25:Covers ack95_9_26_ 1 29 45 36:=
  byTotal 23 uack95_9_26_15 uack95_9_26_24
private theorem uack95_9_26_26:Covers ack95_9_26_ 1 20 45 36:=
  byIndex 28 uack95_9_26_14 uack95_9_26_25
private theorem uack95_9_26_27:Covers ack95_9_26_ 1 3 45 36:=
  byIndex 19 uack95_9_26_9 uack95_9_26_26
private theorem lack95_9_26_1:LowCovers ack95_9_26_ 1 2 45 36:=
  checkedLow 4008367024051617 rfl (by unfold Allows; decide)
theorem ack95_9_26__cert:Certified ack95_9_26_ ∧ LowCertified ack95_9_26_:=
  ⟨uack95_9_26_27,lack95_9_26_1⟩

def ack95_9_27_:Plan:=pref 27 9 31 32 9 41945611220610623
private theorem uack95_9_27_1:Covers ack95_9_27_ 1 3 16 6:=
  checked 126 1632026520876942 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_2:Covers ack95_9_27_ 1 7 16 10:=
  checked 205 2305258543576144 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_3:Covers ack95_9_27_ 1 3 16 10:=
  byIndex 6 uack95_9_27_1 uack95_9_27_2
private theorem uack95_9_27_4:Covers ack95_9_27_ 17 3 31 6:=
  checked 197 1897930205027845 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_5:Covers ack95_9_27_ 17 7 31 10:=
  checked 225 3958311787201036 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_6:Covers ack95_9_27_ 17 3 31 10:=
  byIndex 6 uack95_9_27_4 uack95_9_27_5
private theorem uack95_9_27_7:Covers ack95_9_27_ 1 3 31 10:=
  byTotal 16 uack95_9_27_3 uack95_9_27_6
private theorem uack95_9_27_8:Covers ack95_9_27_ 1 11 31 17:=
  checked 228 11232821088938586 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_9:Covers ack95_9_27_ 1 3 31 17:=
  byIndex 10 uack95_9_27_7 uack95_9_27_8
private theorem uack95_9_27_10:Covers ack95_9_27_ 1 18 16 25:=
  checked 244 20089493229927991 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_11:Covers ack95_9_27_ 17 18 31 21:=
  checked 248 18642638601771240 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_12:Covers ack95_9_27_ 17 22 31 25:=
  checked 251 24938191356500497 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_13:Covers ack95_9_27_ 17 18 31 25:=
  byIndex 21 uack95_9_27_11 uack95_9_27_12
private theorem uack95_9_27_14:Covers ack95_9_27_ 1 18 31 25:=
  byTotal 16 uack95_9_27_10 uack95_9_27_13
private theorem uack95_9_27_15:Covers ack95_9_27_ 1 26 16 29:=
  checked 251 27496569203391173 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_16:Covers ack95_9_27_ 1 30 16 32:=
  checked 254 33722339496440654 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_17:Covers ack95_9_27_ 1 26 16 32:=
  byIndex 29 uack95_9_27_15 uack95_9_27_16
private theorem uack95_9_27_18:Covers ack95_9_27_ 17 26 31 29:=
  checked 253 32272014618114381 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_19:Covers ack95_9_27_ 17 30 31 32:=
  checked 255 38813143409124056 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_20:Covers ack95_9_27_ 17 26 31 32:=
  byIndex 29 uack95_9_27_18 uack95_9_27_19
private theorem uack95_9_27_21:Covers ack95_9_27_ 1 26 31 32:=
  byTotal 16 uack95_9_27_17 uack95_9_27_20
private theorem uack95_9_27_22:Covers ack95_9_27_ 1 18 31 32:=
  byIndex 25 uack95_9_27_14 uack95_9_27_21
private theorem uack95_9_27_23:Covers ack95_9_27_ 1 3 31 32:=
  byIndex 17 uack95_9_27_9 uack95_9_27_22
private theorem lack95_9_27_1:LowCovers ack95_9_27_ 1 2 31 32:=
  checkedLow 1897956867169680 rfl (by unfold Allows; decide)
theorem ack95_9_27__cert:Certified ack95_9_27_ ∧ LowCertified ack95_9_27_:=
  ⟨uack95_9_27_23,lack95_9_27_1⟩


end
end Koala6979.Proof08
