import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_9_6_:Plan:=pref 6 9 80 39 12 167552382305021189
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
private theorem uack95_9_6_45:Covers ack95_9_6_ 71 36 75 37:=
  checked 238 149400336900575045 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_46:Covers ack95_9_6_ 76 36 78 37:=
  checked 239 154035995155265923 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_47:Covers ack95_9_6_ 79 36 80 36:=
  checked 239 154609355848222786 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_48:Covers ack95_9_6_ 79 37 80 37:=
  checked 240 156850080291424406 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_49:Covers ack95_9_6_ 79 36 80 37:=
  byIndex 36 uack95_9_6_47 uack95_9_6_48
private theorem uack95_9_6_50:Covers ack95_9_6_ 76 36 80 37:=
  byTotal 78 uack95_9_6_46 uack95_9_6_49
private theorem uack95_9_6_51:Covers ack95_9_6_ 71 36 80 37:=
  byTotal 75 uack95_9_6_45 uack95_9_6_50
private theorem uack95_9_6_52:Covers ack95_9_6_ 71 38 80 39:=
  checked 240 162808316729385998 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_6_53:Covers ack95_9_6_ 71 36 80 39:=
  byIndex 37 uack95_9_6_51 uack95_9_6_52
private theorem uack95_9_6_54:Covers ack95_9_6_ 61 36 80 39:=
  byTotal 70 uack95_9_6_44 uack95_9_6_53
private theorem uack95_9_6_55:Covers ack95_9_6_ 61 31 80 39:=
  byIndex 35 uack95_9_6_43 uack95_9_6_54
private theorem uack95_9_6_56:Covers ack95_9_6_ 41 31 80 39:=
  byTotal 60 uack95_9_6_38 uack95_9_6_55
private theorem uack95_9_6_57:Covers ack95_9_6_ 41 22 80 39:=
  byIndex 30 uack95_9_6_37 uack95_9_6_56
private theorem uack95_9_6_58:Covers ack95_9_6_ 1 22 80 39:=
  byTotal 40 uack95_9_6_32 uack95_9_6_57
private theorem uack95_9_6_59:Covers ack95_9_6_ 1 3 80 39:=
  byIndex 21 uack95_9_6_29 uack95_9_6_58
private theorem lack95_9_6_1:LowCovers ack95_9_6_ 1 2 80 20:=
  checkedLow 2985659247425140 rfl (by unfold Allows; decide)
private theorem lack95_9_6_2:LowCovers ack95_9_6_ 1 21 80 39:=
  checkedLow 10484145788323968 rfl (by unfold Allows; decide)
private theorem lack95_9_6_3:LowCovers ack95_9_6_ 1 2 80 39:=
  lowIndex 20 lack95_9_6_1 lack95_9_6_2
theorem ack95_9_6__cert:Certified ack95_9_6_ ∧ LowCertified ack95_9_6_:=
  ⟨uack95_9_6_59,lack95_9_6_3⟩

def ack95_9_14_:Plan:=pref 14 9 62 38 11 120236349952280828
private theorem uack95_9_14_1:Covers ack95_9_14_ 1 3 8 5:=
  checked 14 2701664445685309 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_2:Covers ack95_9_14_ 1 6 8 7:=
  checked 88 1521741745841138 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_3:Covers ack95_9_14_ 1 3 8 7:=
  byIndex 5 uack95_9_14_1 uack95_9_14_2
private theorem uack95_9_14_4:Covers ack95_9_14_ 9 3 16 7:=
  checked 36 7192822037525031 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_5:Covers ack95_9_14_ 1 3 16 7:=
  byTotal 8 uack95_9_14_3 uack95_9_14_4
private theorem uack95_9_14_6:Covers ack95_9_14_ 1 8 16 11:=
  checked 132 4185503830282350 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_7:Covers ack95_9_14_ 1 3 16 11:=
  byIndex 7 uack95_9_14_5 uack95_9_14_6
private theorem uack95_9_14_8:Covers ack95_9_14_ 17 3 31 7:=
  checked 94 4855510305075300 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_9:Covers ack95_9_14_ 17 8 31 11:=
  checked 171 5927903689590429 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_10:Covers ack95_9_14_ 17 3 31 11:=
  byIndex 7 uack95_9_14_8 uack95_9_14_9
private theorem uack95_9_14_11:Covers ack95_9_14_ 1 3 31 11:=
  byTotal 16 uack95_9_14_7 uack95_9_14_10
private theorem uack95_9_14_12:Covers ack95_9_14_ 1 12 31 20:=
  checked 177 22497946137354876 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_13:Covers ack95_9_14_ 1 3 31 20:=
  byIndex 11 uack95_9_14_11 uack95_9_14_12
private theorem uack95_9_14_14:Covers ack95_9_14_ 32 3 47 7:=
  checked 150 4386010909728875 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_15:Covers ack95_9_14_ 32 8 47 11:=
  checked 191 7845704043228796 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_16:Covers ack95_9_14_ 32 3 47 11:=
  byIndex 7 uack95_9_14_14 uack95_9_14_15
private theorem uack95_9_14_17:Covers ack95_9_14_ 48 3 62 7:=
  checked 180 4702635432720769 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_18:Covers ack95_9_14_ 48 8 62 11:=
  checked 205 9492454853475460 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_19:Covers ack95_9_14_ 48 3 62 11:=
  byIndex 7 uack95_9_14_17 uack95_9_14_18
private theorem uack95_9_14_20:Covers ack95_9_14_ 32 3 62 11:=
  byTotal 47 uack95_9_14_16 uack95_9_14_19
private theorem uack95_9_14_21:Covers ack95_9_14_ 32 12 62 20:=
  checked 208 35910006584655129 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_22:Covers ack95_9_14_ 32 3 62 20:=
  byIndex 11 uack95_9_14_20 uack95_9_14_21
private theorem uack95_9_14_23:Covers ack95_9_14_ 1 3 62 20:=
  byTotal 31 uack95_9_14_13 uack95_9_14_22
private theorem uack95_9_14_24:Covers ack95_9_14_ 1 21 31 29:=
  checked 216 41519144380075596 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_25:Covers ack95_9_14_ 1 30 31 38:=
  checked 232 76799817922259257 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_26:Covers ack95_9_14_ 1 21 31 38:=
  byIndex 29 uack95_9_14_24 uack95_9_14_25
private theorem uack95_9_14_27:Covers ack95_9_14_ 32 21 47 29:=
  checked 228 56522256404796517 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_28:Covers ack95_9_14_ 48 21 62 25:=
  checked 232 54758428937430430 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_29:Covers ack95_9_14_ 48 26 62 29:=
  checked 237 69697881184774994 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_30:Covers ack95_9_14_ 48 21 62 29:=
  byIndex 25 uack95_9_14_28 uack95_9_14_29
private theorem uack95_9_14_31:Covers ack95_9_14_ 32 21 62 29:=
  byTotal 47 uack95_9_14_27 uack95_9_14_30
private theorem uack95_9_14_32:Covers ack95_9_14_ 32 30 47 38:=
  checked 238 93901006286866241 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_33:Covers ack95_9_14_ 48 30 55 34:=
  checked 241 90582828654934008 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_34:Covers ack95_9_14_ 56 30 62 32:=
  checked 242 84334358846760466 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_35:Covers ack95_9_14_ 56 33 62 34:=
  checked 244 99534312064013681 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_36:Covers ack95_9_14_ 56 30 62 34:=
  byIndex 32 uack95_9_14_34 uack95_9_14_35
private theorem uack95_9_14_37:Covers ack95_9_14_ 48 30 62 34:=
  byTotal 55 uack95_9_14_33 uack95_9_14_36
private theorem uack95_9_14_38:Covers ack95_9_14_ 48 35 55 38:=
  checked 244 104883677718634034 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_39:Covers ack95_9_14_ 56 35 62 36:=
  checked 245 103141231536101933 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_40:Covers ack95_9_14_ 56 37 62 38:=
  checked 246 115720357509943297 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_14_41:Covers ack95_9_14_ 56 35 62 38:=
  byIndex 36 uack95_9_14_39 uack95_9_14_40
private theorem uack95_9_14_42:Covers ack95_9_14_ 48 35 62 38:=
  byTotal 55 uack95_9_14_38 uack95_9_14_41
private theorem uack95_9_14_43:Covers ack95_9_14_ 48 30 62 38:=
  byIndex 34 uack95_9_14_37 uack95_9_14_42
private theorem uack95_9_14_44:Covers ack95_9_14_ 32 30 62 38:=
  byTotal 47 uack95_9_14_32 uack95_9_14_43
private theorem uack95_9_14_45:Covers ack95_9_14_ 32 21 62 38:=
  byIndex 29 uack95_9_14_31 uack95_9_14_44
private theorem uack95_9_14_46:Covers ack95_9_14_ 1 21 62 38:=
  byTotal 31 uack95_9_14_26 uack95_9_14_45
private theorem uack95_9_14_47:Covers ack95_9_14_ 1 3 62 38:=
  byIndex 20 uack95_9_14_23 uack95_9_14_46
private theorem lack95_9_14_1:LowCovers ack95_9_14_ 1 2 62 20:=
  checkedLow 2223914106114658 rfl (by unfold Allows; decide)
private theorem lack95_9_14_2:LowCovers ack95_9_14_ 1 21 62 38:=
  checkedLow 7087454574381919 rfl (by unfold Allows; decide)
private theorem lack95_9_14_3:LowCovers ack95_9_14_ 1 2 62 38:=
  lowIndex 20 lack95_9_14_1 lack95_9_14_2
theorem ack95_9_14__cert:Certified ack95_9_14_ ∧ LowCertified ack95_9_14_:=
  ⟨uack95_9_14_47,lack95_9_14_3⟩

def ack95_9_21_:Plan:=pref 21 9 45 36 11 78514235554915074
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
private theorem uack95_9_21_19:Covers ack95_9_21_ 24 33 34 36:=
  checked 249 59628401183354476 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_20:Covers ack95_9_21_ 35 33 40 36:=
  checked 250 65857115956026665 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_21:Covers ack95_9_21_ 41 33 45 34:=
  checked 250 70348653147074283 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_22:Covers ack95_9_21_ 41 35 45 36:=
  checked 251 72898112941347326 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_21_23:Covers ack95_9_21_ 41 33 45 36:=
  byIndex 34 uack95_9_21_21 uack95_9_21_22
private theorem uack95_9_21_24:Covers ack95_9_21_ 35 33 45 36:=
  byTotal 40 uack95_9_21_20 uack95_9_21_23
private theorem uack95_9_21_25:Covers ack95_9_21_ 24 33 45 36:=
  byTotal 34 uack95_9_21_19 uack95_9_21_24
private theorem uack95_9_21_26:Covers ack95_9_21_ 24 29 45 36:=
  byIndex 32 uack95_9_21_18 uack95_9_21_25
private theorem uack95_9_21_27:Covers ack95_9_21_ 1 29 45 36:=
  byTotal 23 uack95_9_21_17 uack95_9_21_26
private theorem uack95_9_21_28:Covers ack95_9_21_ 1 20 45 36:=
  byIndex 28 uack95_9_21_16 uack95_9_21_27
private theorem uack95_9_21_29:Covers ack95_9_21_ 1 3 45 36:=
  byIndex 19 uack95_9_21_11 uack95_9_21_28
private theorem lack95_9_21_1:LowCovers ack95_9_21_ 1 2 45 36:=
  checkedLow 4008367024051617 rfl (by unfold Allows; decide)
theorem ack95_9_21__cert:Certified ack95_9_21_ ∧ LowCertified ack95_9_21_:=
  ⟨uack95_9_21_29,lack95_9_21_1⟩

def ack95_9_27_:Plan:=pref 27 9 31 32 9 46404610776580139
private theorem uack95_9_27_1:Covers ack95_9_27_ 1 3 16 10:=
  checked 126 4037265614225644 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_2:Covers ack95_9_27_ 17 3 31 6:=
  checked 197 1897930205027845 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_3:Covers ack95_9_27_ 17 7 31 10:=
  checked 225 3958311787201036 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_4:Covers ack95_9_27_ 17 3 31 10:=
  byIndex 6 uack95_9_27_2 uack95_9_27_3
private theorem uack95_9_27_5:Covers ack95_9_27_ 1 3 31 10:=
  byTotal 16 uack95_9_27_1 uack95_9_27_4
private theorem uack95_9_27_6:Covers ack95_9_27_ 1 11 31 17:=
  checked 228 11232821088938586 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_7:Covers ack95_9_27_ 1 3 31 17:=
  byIndex 10 uack95_9_27_5 uack95_9_27_6
private theorem uack95_9_27_8:Covers ack95_9_27_ 1 18 31 25:=
  checked 244 25827097274111500 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_9:Covers ack95_9_27_ 1 26 16 32:=
  checked 251 34229942415470403 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_10:Covers ack95_9_27_ 17 26 31 29:=
  checked 253 32272014618114381 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_11:Covers ack95_9_27_ 17 30 31 32:=
  checked 255 38813143409124056 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_9_27_12:Covers ack95_9_27_ 17 26 31 32:=
  byIndex 29 uack95_9_27_10 uack95_9_27_11
private theorem uack95_9_27_13:Covers ack95_9_27_ 1 26 31 32:=
  byTotal 16 uack95_9_27_9 uack95_9_27_12
private theorem uack95_9_27_14:Covers ack95_9_27_ 1 18 31 32:=
  byIndex 25 uack95_9_27_8 uack95_9_27_13
private theorem uack95_9_27_15:Covers ack95_9_27_ 1 3 31 32:=
  byIndex 17 uack95_9_27_7 uack95_9_27_14
private theorem lack95_9_27_1:LowCovers ack95_9_27_ 1 2 31 32:=
  checkedLow 1897956867169680 rfl (by unfold Allows; decide)
theorem ack95_9_27__cert:Certified ack95_9_27_ ∧ LowCertified ack95_9_27_:=
  ⟨uack95_9_27_15,lack95_9_27_1⟩


end
end Koala6979.Proof08
