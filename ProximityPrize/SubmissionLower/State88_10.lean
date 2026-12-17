import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_10_5_:Plan:=pref 5 10 74 38 11 144776878483438215
private theorem uack95_10_5_1:Covers ack95_10_5_ 1 3 10 5:=
  checked 14 3408047238319069 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_2:Covers ack95_10_5_ 1 6 10 7:=
  checked 56 2797311080450849 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_3:Covers ack95_10_5_ 1 3 10 7:=
  byIndex 5 uack95_10_5_1 uack95_10_5_2
private theorem uack95_10_5_4:Covers ack95_10_5_ 11 3 19 5:=
  checked 15 6034529236023951 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_5:Covers ack95_10_5_ 11 6 19 7:=
  checked 108 2574031785147379 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_6:Covers ack95_10_5_ 11 3 19 7:=
  byIndex 5 uack95_10_5_4 uack95_10_5_5
private theorem uack95_10_5_7:Covers ack95_10_5_ 1 3 19 7:=
  byTotal 10 uack95_10_5_3 uack95_10_5_6
private theorem uack95_10_5_8:Covers ack95_10_5_ 1 8 19 11:=
  checked 108 6182195145723422 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_9:Covers ack95_10_5_ 1 3 19 11:=
  byIndex 7 uack95_10_5_7 uack95_10_5_8
private theorem uack95_10_5_10:Covers ack95_10_5_ 20 3 37 7:=
  checked 80 6890681582297094 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_11:Covers ack95_10_5_ 20 8 37 11:=
  checked 159 7641408267312686 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_12:Covers ack95_10_5_ 20 3 37 11:=
  byIndex 7 uack95_10_5_10 uack95_10_5_11
private theorem uack95_10_5_13:Covers ack95_10_5_ 1 3 37 11:=
  byTotal 19 uack95_10_5_9 uack95_10_5_12
private theorem uack95_10_5_14:Covers ack95_10_5_ 1 12 37 20:=
  checked 160 29956546482390741 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_15:Covers ack95_10_5_ 1 3 37 20:=
  byIndex 11 uack95_10_5_13 uack95_10_5_14
private theorem uack95_10_5_16:Covers ack95_10_5_ 38 3 56 7:=
  checked 144 5435901282392055 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_17:Covers ack95_10_5_ 38 8 56 11:=
  checked 184 9677136259118153 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_18:Covers ack95_10_5_ 38 3 56 11:=
  byIndex 7 uack95_10_5_16 uack95_10_5_17
private theorem uack95_10_5_19:Covers ack95_10_5_ 57 3 74 7:=
  checked 177 5666032690433759 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_20:Covers ack95_10_5_ 57 8 74 11:=
  checked 201 11470854008438817 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_21:Covers ack95_10_5_ 57 3 74 11:=
  byIndex 7 uack95_10_5_19 uack95_10_5_20
private theorem uack95_10_5_22:Covers ack95_10_5_ 38 3 74 11:=
  byTotal 56 uack95_10_5_18 uack95_10_5_21
private theorem uack95_10_5_23:Covers ack95_10_5_ 38 12 74 20:=
  checked 201 44222540752444968 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_24:Covers ack95_10_5_ 38 3 74 20:=
  byIndex 11 uack95_10_5_22 uack95_10_5_23
private theorem uack95_10_5_25:Covers ack95_10_5_ 1 3 74 20:=
  byTotal 37 uack95_10_5_15 uack95_10_5_24
private theorem uack95_10_5_26:Covers ack95_10_5_ 1 21 37 29:=
  checked 207 52157163725625136 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_27:Covers ack95_10_5_ 1 30 37 38:=
  checked 225 86144116056168383 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_28:Covers ack95_10_5_ 1 21 37 38:=
  byIndex 29 uack95_10_5_26 uack95_10_5_27
private theorem uack95_10_5_29:Covers ack95_10_5_ 38 21 56 29:=
  checked 223 68957620025309397 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_30:Covers ack95_10_5_ 57 21 74 25:=
  checked 228 66253703594436849 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_31:Covers ack95_10_5_ 57 26 74 29:=
  checked 234 83981652333377829 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_32:Covers ack95_10_5_ 57 21 74 29:=
  byIndex 25 uack95_10_5_30 uack95_10_5_31
private theorem uack95_10_5_33:Covers ack95_10_5_ 38 21 74 29:=
  byTotal 56 uack95_10_5_29 uack95_10_5_32
private theorem uack95_10_5_34:Covers ack95_10_5_ 38 30 56 34:=
  checked 234 97129743979821198 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_35:Covers ack95_10_5_ 38 35 56 38:=
  checked 238 112187896101199779 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_36:Covers ack95_10_5_ 38 30 56 38:=
  byIndex 34 uack95_10_5_34 uack95_10_5_35
private theorem uack95_10_5_37:Covers ack95_10_5_ 57 30 65 34:=
  checked 237 109119318678833084 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_38:Covers ack95_10_5_ 66 30 74 32:=
  checked 238 102209782488283677 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_39:Covers ack95_10_5_ 66 33 74 34:=
  checked 240 120737509083978183 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_40:Covers ack95_10_5_ 66 30 74 34:=
  byIndex 32 uack95_10_5_38 uack95_10_5_39
private theorem uack95_10_5_41:Covers ack95_10_5_ 57 30 74 34:=
  byTotal 65 uack95_10_5_37 uack95_10_5_40
private theorem uack95_10_5_42:Covers ack95_10_5_ 57 35 65 38:=
  checked 240 126495366075729622 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_43:Covers ack95_10_5_ 66 35 74 36:=
  checked 241 125143047188309724 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_44:Covers ack95_10_5_ 66 37 74 38:=
  checked 243 139842969843026115 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_45:Covers ack95_10_5_ 66 35 74 38:=
  byIndex 36 uack95_10_5_43 uack95_10_5_44
private theorem uack95_10_5_46:Covers ack95_10_5_ 57 35 74 38:=
  byTotal 65 uack95_10_5_42 uack95_10_5_45
private theorem uack95_10_5_47:Covers ack95_10_5_ 57 30 74 38:=
  byIndex 34 uack95_10_5_41 uack95_10_5_46
private theorem uack95_10_5_48:Covers ack95_10_5_ 38 30 74 38:=
  byTotal 56 uack95_10_5_36 uack95_10_5_47
private theorem uack95_10_5_49:Covers ack95_10_5_ 38 21 74 38:=
  byIndex 29 uack95_10_5_33 uack95_10_5_48
private theorem uack95_10_5_50:Covers ack95_10_5_ 1 21 74 38:=
  byTotal 37 uack95_10_5_28 uack95_10_5_49
private theorem uack95_10_5_51:Covers ack95_10_5_ 1 3 74 38:=
  byIndex 20 uack95_10_5_25 uack95_10_5_50
private theorem lack95_10_5_1:LowCovers ack95_10_5_ 1 2 74 20:=
  checkedLow 2731744200321646 rfl (by unfold Allows; decide)
private theorem lack95_10_5_2:LowCovers ack95_10_5_ 1 21 74 38:=
  checkedLow 9040621979177251 rfl (by unfold Allows; decide)
private theorem lack95_10_5_3:LowCovers ack95_10_5_ 1 2 74 38:=
  lowIndex 20 lack95_10_5_1 lack95_10_5_2
theorem ack95_10_5__cert:Certified ack95_10_5_ ∧ LowCertified ack95_10_5_:=
  ⟨uack95_10_5_51,lack95_10_5_3⟩

def ack95_10_13_:Plan:=pref 13 10 66 34 10 102094323764716434
private theorem uack95_10_13_1:Covers ack95_10_13_ 1 3 9 4:=
  checked 14 2641921644873490 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_2:Covers ack95_10_13_ 1 5 9 6:=
  checked 93 1338910517435044 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_3:Covers ack95_10_13_ 1 3 9 6:=
  byIndex 4 uack95_10_13_1 uack95_10_13_2
private theorem uack95_10_13_4:Covers ack95_10_13_ 10 3 17 6:=
  checked 86 2658885743993345 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_5:Covers ack95_10_13_ 1 3 17 6:=
  byTotal 9 uack95_10_13_3 uack95_10_13_4
private theorem uack95_10_13_6:Covers ack95_10_13_ 1 7 17 10:=
  checked 142 3813586121010934 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_7:Covers ack95_10_13_ 1 3 17 10:=
  byIndex 6 uack95_10_13_5 uack95_10_13_6
private theorem uack95_10_13_8:Covers ack95_10_13_ 18 3 33 10:=
  checked 130 7957051615466045 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_9:Covers ack95_10_13_ 1 3 33 10:=
  byTotal 17 uack95_10_13_7 uack95_10_13_8
private theorem uack95_10_13_10:Covers ack95_10_13_ 1 11 33 18:=
  checked 187 20687101474254001 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_11:Covers ack95_10_13_ 1 3 33 18:=
  byIndex 10 uack95_10_13_9 uack95_10_13_10
private theorem uack95_10_13_12:Covers ack95_10_13_ 34 3 50 10:=
  checked 175 8531243083061761 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_13:Covers ack95_10_13_ 51 3 66 6:=
  checked 200 3939888169069316 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_14:Covers ack95_10_13_ 51 7 66 10:=
  checked 216 8762451736152541 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_15:Covers ack95_10_13_ 51 3 66 10:=
  byIndex 6 uack95_10_13_13 uack95_10_13_14
private theorem uack95_10_13_16:Covers ack95_10_13_ 34 3 66 10:=
  byTotal 50 uack95_10_13_12 uack95_10_13_15
private theorem uack95_10_13_17:Covers ack95_10_13_ 34 11 50 18:=
  checked 217 25638350432092258 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_18:Covers ack95_10_13_ 51 11 66 18:=
  checked 226 31796607987073225 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_19:Covers ack95_10_13_ 34 11 66 18:=
  byTotal 50 uack95_10_13_17 uack95_10_13_18
private theorem uack95_10_13_20:Covers ack95_10_13_ 34 3 66 18:=
  byIndex 10 uack95_10_13_16 uack95_10_13_19
private theorem uack95_10_13_21:Covers ack95_10_13_ 1 3 66 18:=
  byTotal 33 uack95_10_13_11 uack95_10_13_20
private theorem uack95_10_13_22:Covers ack95_10_13_ 1 19 33 26:=
  checked 221 33274784931453969 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_23:Covers ack95_10_13_ 1 27 33 34:=
  checked 235 55625220280278540 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_24:Covers ack95_10_13_ 1 19 33 34:=
  byIndex 26 uack95_10_13_22 uack95_10_13_23
private theorem uack95_10_13_25:Covers ack95_10_13_ 34 19 50 26:=
  checked 233 45432557954611868 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_26:Covers ack95_10_13_ 51 19 66 22:=
  checked 238 42420797677345494 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_27:Covers ack95_10_13_ 51 23 66 26:=
  checked 241 56424365573727372 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_28:Covers ack95_10_13_ 51 19 66 26:=
  byIndex 22 uack95_10_13_26 uack95_10_13_27
private theorem uack95_10_13_29:Covers ack95_10_13_ 34 19 66 26:=
  byTotal 50 uack95_10_13_25 uack95_10_13_28
private theorem uack95_10_13_30:Covers ack95_10_13_ 34 27 50 34:=
  checked 242 75265585363709124 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_31:Covers ack95_10_13_ 51 27 58 30:=
  checked 244 74434755979466761 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_32:Covers ack95_10_13_ 59 27 66 28:=
  checked 245 68575671806359909 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_33:Covers ack95_10_13_ 59 29 66 30:=
  checked 246 82931848230292434 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_34:Covers ack95_10_13_ 59 27 66 30:=
  byIndex 28 uack95_10_13_32 uack95_10_13_33
private theorem uack95_10_13_35:Covers ack95_10_13_ 51 27 66 30:=
  byTotal 58 uack95_10_13_31 uack95_10_13_34
private theorem uack95_10_13_36:Covers ack95_10_13_ 51 31 58 34:=
  checked 247 83898507018819892 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_37:Covers ack95_10_13_ 59 31 66 32:=
  checked 247 86345864825184469 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_38:Covers ack95_10_13_ 59 33 66 34:=
  checked 248 93866761132825101 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_13_39:Covers ack95_10_13_ 59 31 66 34:=
  byIndex 32 uack95_10_13_37 uack95_10_13_38
private theorem uack95_10_13_40:Covers ack95_10_13_ 51 31 66 34:=
  byTotal 58 uack95_10_13_36 uack95_10_13_39
private theorem uack95_10_13_41:Covers ack95_10_13_ 51 27 66 34:=
  byIndex 30 uack95_10_13_35 uack95_10_13_40
private theorem uack95_10_13_42:Covers ack95_10_13_ 34 27 66 34:=
  byTotal 50 uack95_10_13_30 uack95_10_13_41
private theorem uack95_10_13_43:Covers ack95_10_13_ 34 19 66 34:=
  byIndex 26 uack95_10_13_29 uack95_10_13_42
private theorem uack95_10_13_44:Covers ack95_10_13_ 1 19 66 34:=
  byTotal 33 uack95_10_13_24 uack95_10_13_43
private theorem uack95_10_13_45:Covers ack95_10_13_ 1 3 66 34:=
  byIndex 18 uack95_10_13_21 uack95_10_13_44
private theorem lack95_10_13_1:LowCovers ack95_10_13_ 1 2 66 18:=
  checkedLow 1943010340599843 rfl (by unfold Allows; decide)
private theorem lack95_10_13_2:LowCovers ack95_10_13_ 1 19 66 34:=
  checkedLow 6403451367448435 rfl (by unfold Allows; decide)
private theorem lack95_10_13_3:LowCovers ack95_10_13_ 1 2 66 34:=
  lowIndex 18 lack95_10_13_1 lack95_10_13_2
theorem ack95_10_13__cert:Certified ack95_10_13_ ∧ LowCertified ack95_10_13_:=
  ⟨uack95_10_13_45,lack95_10_13_3⟩

def ack95_10_18_:Plan:=pref 18 10 54 32 3 56308486308338451
private theorem uack95_10_18_1:Covers ack95_10_18_ 1 3 14 6:=
  checked 62 3130371271809364 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_2:Covers ack95_10_18_ 1 7 14 10:=
  checked 177 2450081005935600 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_3:Covers ack95_10_18_ 1 3 14 10:=
  byIndex 6 uack95_10_18_1 uack95_10_18_2
private theorem uack95_10_18_4:Covers ack95_10_18_ 15 3 27 10:=
  checked 159 5194088231045602 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_5:Covers ack95_10_18_ 1 3 27 10:=
  byTotal 14 uack95_10_18_3 uack95_10_18_4
private theorem uack95_10_18_6:Covers ack95_10_18_ 1 11 27 17:=
  checked 210 9629186581829202 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_7:Covers ack95_10_18_ 1 3 27 17:=
  byIndex 10 uack95_10_18_5 uack95_10_18_6
private theorem uack95_10_18_8:Covers ack95_10_18_ 28 3 41 6:=
  checked 192 2569607478251061 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_9:Covers ack95_10_18_ 28 7 41 10:=
  checked 216 5467329897862396 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_10:Covers ack95_10_18_ 28 3 41 10:=
  byIndex 6 uack95_10_18_8 uack95_10_18_9
private theorem uack95_10_18_11:Covers ack95_10_18_ 42 3 54 6:=
  checked 211 3022225773761157 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_12:Covers ack95_10_18_ 42 7 54 10:=
  checked 226 6786220392394902 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_13:Covers ack95_10_18_ 42 3 54 10:=
  byIndex 6 uack95_10_18_11 uack95_10_18_12
private theorem uack95_10_18_14:Covers ack95_10_18_ 28 3 54 10:=
  byTotal 41 uack95_10_18_10 uack95_10_18_13
private theorem uack95_10_18_15:Covers ack95_10_18_ 28 11 54 17:=
  checked 229 17138547966270047 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_16:Covers ack95_10_18_ 28 3 54 17:=
  byIndex 10 uack95_10_18_14 uack95_10_18_15
private theorem uack95_10_18_17:Covers ack95_10_18_ 1 3 54 17:=
  byTotal 27 uack95_10_18_7 uack95_10_18_16
private theorem uack95_10_18_18:Covers ack95_10_18_ 1 18 27 25:=
  checked 233 18658417731116398 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_19:Covers ack95_10_18_ 1 26 27 32:=
  checked 244 31423430212706525 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_20:Covers ack95_10_18_ 1 18 27 32:=
  byIndex 25 uack95_10_18_18 uack95_10_18_19
private theorem uack95_10_18_21:Covers ack95_10_18_ 28 18 41 25:=
  checked 241 27622547084570301 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_22:Covers ack95_10_18_ 42 18 54 21:=
  checked 244 25140772254410036 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_23:Covers ack95_10_18_ 42 22 54 25:=
  checked 247 35555646120505483 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_24:Covers ack95_10_18_ 42 18 54 25:=
  byIndex 21 uack95_10_18_22 uack95_10_18_23
private theorem uack95_10_18_25:Covers ack95_10_18_ 28 18 54 25:=
  byTotal 41 uack95_10_18_21 uack95_10_18_24
private theorem uack95_10_18_26:Covers ack95_10_18_ 28 26 41 32:=
  checked 248 42593613797443971 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_27:Covers ack95_10_18_ 42 26 48 29:=
  checked 250 41578877136294777 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_28:Covers ack95_10_18_ 49 26 54 27:=
  checked 250 40889535219384786 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_29:Covers ack95_10_18_ 49 28 54 29:=
  checked 251 46832496535726365 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_30:Covers ack95_10_18_ 49 26 54 29:=
  byIndex 27 uack95_10_18_28 uack95_10_18_29
private theorem uack95_10_18_31:Covers ack95_10_18_ 42 26 54 29:=
  byTotal 48 uack95_10_18_27 uack95_10_18_30
private theorem uack95_10_18_32:Covers ack95_10_18_ 42 30 48 32:=
  checked 252 49592445318437493 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_33:Covers ack95_10_18_ 49 30 51 31:=
  checked 252 49867581589056607 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_34:Covers ack95_10_18_ 52 30 54 31:=
  checked 253 52745234405655821 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_35:Covers ack95_10_18_ 49 30 54 31:=
  byTotal 51 uack95_10_18_33 uack95_10_18_34
private theorem uack95_10_18_36:Covers ack95_10_18_ 49 32 54 32:=
  checked 253 56024368135368812 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_37:Covers ack95_10_18_ 49 30 54 32:=
  byIndex 31 uack95_10_18_35 uack95_10_18_36
private theorem uack95_10_18_38:Covers ack95_10_18_ 42 30 54 32:=
  byTotal 48 uack95_10_18_32 uack95_10_18_37
private theorem uack95_10_18_39:Covers ack95_10_18_ 42 26 54 32:=
  byIndex 29 uack95_10_18_31 uack95_10_18_38
private theorem uack95_10_18_40:Covers ack95_10_18_ 28 26 54 32:=
  byTotal 41 uack95_10_18_26 uack95_10_18_39
private theorem uack95_10_18_41:Covers ack95_10_18_ 28 18 54 32:=
  byIndex 25 uack95_10_18_25 uack95_10_18_40
private theorem uack95_10_18_42:Covers ack95_10_18_ 1 18 54 32:=
  byTotal 27 uack95_10_18_20 uack95_10_18_41
private theorem uack95_10_18_43:Covers ack95_10_18_ 1 3 54 32:=
  byIndex 17 uack95_10_18_17 uack95_10_18_42
private theorem lack95_10_18_1:LowCovers ack95_10_18_ 1 2 54 17:=
  checkedLow 1374381631660257 rfl (by unfold Allows; decide)
private theorem lack95_10_18_2:LowCovers ack95_10_18_ 1 18 54 32:=
  checkedLow 4391598213084654 rfl (by unfold Allows; decide)
private theorem lack95_10_18_3:LowCovers ack95_10_18_ 1 2 54 32:=
  lowIndex 17 lack95_10_18_1 lack95_10_18_2
theorem ack95_10_18__cert:Certified ack95_10_18_ ∧ LowCertified ack95_10_18_:=
  ⟨uack95_10_18_43,lack95_10_18_3⟩

def ack95_10_23_:Plan:=pref 23 10 70 25 1 28581952987100588
private theorem uack95_10_23_1:Covers ack95_10_23_ 1 3 18 8:=
  checked 142 1095084172517098 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_2:Covers ack95_10_23_ 1 9 5 10:=
  checked 225 471907700090282 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_3:Covers ack95_10_23_ 1 11 5 11:=
  checked 233 592570044985722 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_4:Covers ack95_10_23_ 1 9 5 11:=
  byIndex 10 uack95_10_23_2 uack95_10_23_3
private theorem uack95_10_23_5:Covers ack95_10_23_ 6 9 9 10:=
  checked 229 532098589713098 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_6:Covers ack95_10_23_ 6 11 9 11:=
  checked 236 670178510362228 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_7:Covers ack95_10_23_ 6 9 9 11:=
  byIndex 10 uack95_10_23_5 uack95_10_23_6
private theorem uack95_10_23_8:Covers ack95_10_23_ 1 9 9 11:=
  byTotal 5 uack95_10_23_4 uack95_10_23_7
private theorem uack95_10_23_9:Covers ack95_10_23_ 1 12 9 14:=
  checked 236 1287699843435994 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_10:Covers ack95_10_23_ 1 9 9 14:=
  byIndex 11 uack95_10_23_8 uack95_10_23_9
private theorem uack95_10_23_11:Covers ack95_10_23_ 10 9 14 10:=
  checked 232 782550173244087 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_12:Covers ack95_10_23_ 10 11 14 11:=
  checked 238 923653786217793 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_13:Covers ack95_10_23_ 10 9 14 11:=
  byIndex 10 uack95_10_23_11 uack95_10_23_12
private theorem uack95_10_23_14:Covers ack95_10_23_ 15 9 18 10:=
  checked 235 1018756303266345 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_15:Covers ack95_10_23_ 15 11 18 11:=
  checked 240 1218379737535751 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_16:Covers ack95_10_23_ 15 9 18 11:=
  byIndex 10 uack95_10_23_14 uack95_10_23_15
private theorem uack95_10_23_17:Covers ack95_10_23_ 10 9 18 11:=
  byTotal 14 uack95_10_23_13 uack95_10_23_16
private theorem uack95_10_23_18:Covers ack95_10_23_ 10 12 18 14:=
  checked 240 1965735224936867 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_19:Covers ack95_10_23_ 10 9 18 14:=
  byIndex 11 uack95_10_23_17 uack95_10_23_18
private theorem uack95_10_23_20:Covers ack95_10_23_ 1 9 18 14:=
  byTotal 9 uack95_10_23_10 uack95_10_23_19
private theorem uack95_10_23_21:Covers ack95_10_23_ 1 3 18 14:=
  byIndex 8 uack95_10_23_1 uack95_10_23_20
private theorem uack95_10_23_22:Covers ack95_10_23_ 19 3 35 8:=
  checked 209 1398210158051774 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_23:Covers ack95_10_23_ 19 9 23 10:=
  checked 237 1315465593226508 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_24:Covers ack95_10_23_ 19 11 23 11:=
  checked 241 1590516827612144 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_25:Covers ack95_10_23_ 19 9 23 11:=
  byIndex 10 uack95_10_23_23 uack95_10_23_24
private theorem uack95_10_23_26:Covers ack95_10_23_ 24 9 27 10:=
  checked 239 1545456126520508 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_27:Covers ack95_10_23_ 24 11 27 11:=
  checked 243 1874036097108307 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_28:Covers ack95_10_23_ 24 9 27 11:=
  byIndex 10 uack95_10_23_26 uack95_10_23_27
private theorem uack95_10_23_29:Covers ack95_10_23_ 19 9 27 11:=
  byTotal 23 uack95_10_23_25 uack95_10_23_28
private theorem uack95_10_23_30:Covers ack95_10_23_ 19 12 27 14:=
  checked 243 3116592085010995 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_31:Covers ack95_10_23_ 19 9 27 14:=
  byIndex 11 uack95_10_23_29 uack95_10_23_30
private theorem uack95_10_23_32:Covers ack95_10_23_ 28 9 31 10:=
  checked 241 1770578877415715 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_33:Covers ack95_10_23_ 28 11 31 11:=
  checked 244 2162799181548123 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_34:Covers ack95_10_23_ 28 9 31 11:=
  byIndex 10 uack95_10_23_32 uack95_10_23_33
private theorem uack95_10_23_35:Covers ack95_10_23_ 32 9 35 10:=
  checked 242 2001324989144549 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_36:Covers ack95_10_23_ 32 11 35 11:=
  checked 246 2436297799919910 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_37:Covers ack95_10_23_ 32 9 35 11:=
  byIndex 10 uack95_10_23_35 uack95_10_23_36
private theorem uack95_10_23_38:Covers ack95_10_23_ 28 9 35 11:=
  byTotal 31 uack95_10_23_34 uack95_10_23_37
private theorem uack95_10_23_39:Covers ack95_10_23_ 28 12 35 14:=
  checked 246 4103813475683463 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_40:Covers ack95_10_23_ 28 9 35 14:=
  byIndex 11 uack95_10_23_38 uack95_10_23_39
private theorem uack95_10_23_41:Covers ack95_10_23_ 19 9 35 14:=
  byTotal 27 uack95_10_23_31 uack95_10_23_40
private theorem uack95_10_23_42:Covers ack95_10_23_ 19 3 35 14:=
  byIndex 8 uack95_10_23_22 uack95_10_23_41
private theorem uack95_10_23_43:Covers ack95_10_23_ 1 3 35 14:=
  byTotal 18 uack95_10_23_21 uack95_10_23_42
private theorem uack95_10_23_44:Covers ack95_10_23_ 1 15 35 25:=
  checked 242 12602971118700125 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_45:Covers ack95_10_23_ 1 3 35 25:=
  byIndex 14 uack95_10_23_43 uack95_10_23_44
private theorem uack95_10_23_46:Covers ack95_10_23_ 36 3 53 8:=
  checked 229 1914733691836537 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_47:Covers ack95_10_23_ 36 9 40 10:=
  checked 244 2277708084580939 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_48:Covers ack95_10_23_ 36 11 40 11:=
  checked 247 2791377705255479 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_49:Covers ack95_10_23_ 36 9 40 11:=
  byIndex 10 uack95_10_23_47 uack95_10_23_48
private theorem uack95_10_23_50:Covers ack95_10_23_ 41 9 44 10:=
  checked 245 2502455361291122 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_51:Covers ack95_10_23_ 41 11 44 11:=
  checked 248 3069914623233925 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_52:Covers ack95_10_23_ 41 9 44 11:=
  byIndex 10 uack95_10_23_50 uack95_10_23_51
private theorem uack95_10_23_53:Covers ack95_10_23_ 36 9 44 11:=
  byTotal 40 uack95_10_23_49 uack95_10_23_52
private theorem uack95_10_23_54:Covers ack95_10_23_ 36 12 44 14:=
  checked 248 5215208396043190 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_55:Covers ack95_10_23_ 36 9 44 14:=
  byIndex 11 uack95_10_23_53 uack95_10_23_54
private theorem uack95_10_23_56:Covers ack95_10_23_ 45 9 49 10:=
  checked 246 2783320825864021 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_57:Covers ack95_10_23_ 45 11 49 11:=
  checked 249 3417927950965487 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_58:Covers ack95_10_23_ 45 9 49 11:=
  byIndex 10 uack95_10_23_56 uack95_10_23_57
private theorem uack95_10_23_59:Covers ack95_10_23_ 50 9 53 10:=
  checked 247 3003310334873732 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_60:Covers ack95_10_23_ 50 11 53 11:=
  checked 250 3690627226965296 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_61:Covers ack95_10_23_ 50 9 53 11:=
  byIndex 10 uack95_10_23_59 uack95_10_23_60
private theorem uack95_10_23_62:Covers ack95_10_23_ 45 9 53 11:=
  byTotal 49 uack95_10_23_58 uack95_10_23_61
private theorem uack95_10_23_63:Covers ack95_10_23_ 45 12 53 14:=
  checked 250 6303899798944715 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_64:Covers ack95_10_23_ 45 9 53 14:=
  byIndex 11 uack95_10_23_62 uack95_10_23_63
private theorem uack95_10_23_65:Covers ack95_10_23_ 36 9 53 14:=
  byTotal 44 uack95_10_23_55 uack95_10_23_64
private theorem uack95_10_23_66:Covers ack95_10_23_ 36 3 53 14:=
  byIndex 8 uack95_10_23_46 uack95_10_23_65
private theorem uack95_10_23_67:Covers ack95_10_23_ 54 3 70 8:=
  checked 239 2411379287945954 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_68:Covers ack95_10_23_ 54 9 58 10:=
  checked 248 3279254283806122 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_69:Covers ack95_10_23_ 54 11 58 11:=
  checked 250 4052275984856080 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_70:Covers ack95_10_23_ 54 9 58 11:=
  byIndex 10 uack95_10_23_68 uack95_10_23_69
private theorem uack95_10_23_71:Covers ack95_10_23_ 59 9 62 10:=
  checked 249 3494173354755976 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_72:Covers ack95_10_23_ 59 11 62 11:=
  checked 251 4320554484219587 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_73:Covers ack95_10_23_ 59 9 62 11:=
  byIndex 10 uack95_10_23_71 uack95_10_23_72
private theorem uack95_10_23_74:Covers ack95_10_23_ 54 9 62 11:=
  byTotal 58 uack95_10_23_70 uack95_10_23_73
private theorem uack95_10_23_75:Covers ack95_10_23_ 54 12 62 14:=
  checked 251 7408002542776041 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_76:Covers ack95_10_23_ 54 9 62 14:=
  byIndex 11 uack95_10_23_74 uack95_10_23_75
private theorem uack95_10_23_77:Covers ack95_10_23_ 63 9 66 10:=
  checked 250 3707402806696728 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_78:Covers ack95_10_23_ 63 11 66 11:=
  checked 252 4585553711357444 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_79:Covers ack95_10_23_ 63 9 66 11:=
  byIndex 10 uack95_10_23_77 uack95_10_23_78
private theorem uack95_10_23_80:Covers ack95_10_23_ 67 9 70 10:=
  checked 251 3918537162186748 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_81:Covers ack95_10_23_ 67 11 70 11:=
  checked 252 4872037962701690 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_82:Covers ack95_10_23_ 67 9 70 11:=
  byIndex 10 uack95_10_23_80 uack95_10_23_81
private theorem uack95_10_23_83:Covers ack95_10_23_ 63 9 70 11:=
  byTotal 66 uack95_10_23_79 uack95_10_23_82
private theorem uack95_10_23_84:Covers ack95_10_23_ 63 12 70 14:=
  checked 252 8374563695408352 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_85:Covers ack95_10_23_ 63 9 70 14:=
  byIndex 11 uack95_10_23_83 uack95_10_23_84
private theorem uack95_10_23_86:Covers ack95_10_23_ 54 9 70 14:=
  byTotal 62 uack95_10_23_76 uack95_10_23_85
private theorem uack95_10_23_87:Covers ack95_10_23_ 54 3 70 14:=
  byIndex 8 uack95_10_23_67 uack95_10_23_86
private theorem uack95_10_23_88:Covers ack95_10_23_ 36 3 70 14:=
  byTotal 53 uack95_10_23_66 uack95_10_23_87
private theorem uack95_10_23_89:Covers ack95_10_23_ 36 15 53 20:=
  checked 251 13125819851430937 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_90:Covers ack95_10_23_ 36 21 53 25:=
  checked 254 19904298148537861 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_91:Covers ack95_10_23_ 36 15 53 25:=
  byIndex 20 uack95_10_23_89 uack95_10_23_90
private theorem uack95_10_23_92:Covers ack95_10_23_ 54 15 62 20:=
  checked 253 15485509290333606 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_93:Covers ack95_10_23_ 63 15 70 17:=
  checked 254 12578869688435465 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_94:Covers ack95_10_23_ 63 18 70 20:=
  checked 256 17441763122248462 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_95:Covers ack95_10_23_ 63 15 70 20:=
  byIndex 17 uack95_10_23_93 uack95_10_23_94
private theorem uack95_10_23_96:Covers ack95_10_23_ 54 15 70 20:=
  byTotal 62 uack95_10_23_92 uack95_10_23_95
private theorem uack95_10_23_97:Covers ack95_10_23_ 54 21 62 25:=
  checked 256 23686206717104000 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_98:Covers ack95_10_23_ 63 21 70 23:=
  checked 257 22993039282414841 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_99:Covers ack95_10_23_ 63 24 70 25:=
  checked 258 26957125018878243 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_23_100:Covers ack95_10_23_ 63 21 70 25:=
  byIndex 23 uack95_10_23_98 uack95_10_23_99
private theorem uack95_10_23_101:Covers ack95_10_23_ 54 21 70 25:=
  byTotal 62 uack95_10_23_97 uack95_10_23_100
private theorem uack95_10_23_102:Covers ack95_10_23_ 54 15 70 25:=
  byIndex 20 uack95_10_23_96 uack95_10_23_101
private theorem uack95_10_23_103:Covers ack95_10_23_ 36 15 70 25:=
  byTotal 53 uack95_10_23_91 uack95_10_23_102
private theorem uack95_10_23_104:Covers ack95_10_23_ 36 3 70 25:=
  byIndex 14 uack95_10_23_88 uack95_10_23_103
private theorem uack95_10_23_105:Covers ack95_10_23_ 1 3 70 25:=
  byTotal 35 uack95_10_23_45 uack95_10_23_104
private theorem lack95_10_23_1:LowCovers ack95_10_23_ 1 2 70 13:=
  checkedLow 1062442107896225 rfl (by unfold Allows; decide)
private theorem lack95_10_23_2:LowCovers ack95_10_23_ 1 14 70 25:=
  checkedLow 3943602450826073 rfl (by unfold Allows; decide)
private theorem lack95_10_23_3:LowCovers ack95_10_23_ 1 2 70 25:=
  lowIndex 13 lack95_10_23_1 lack95_10_23_2
theorem ack95_10_23__cert:Certified ack95_10_23_ ∧ LowCertified ack95_10_23_:=
  ⟨uack95_10_23_105,lack95_10_23_3⟩

def ack95_10_26_:Plan:=pref 26 10 40 14 3 13960757237615876
private theorem uack95_10_26_1:Covers ack95_10_26_ 1 3 20 8:=
  checked 190 1536178417820854 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_2:Covers ack95_10_26_ 1 9 5 10:=
  checked 241 1199839422619105 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_3:Covers ack95_10_26_ 1 11 5 11:=
  checked 246 1266014302341906 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_4:Covers ack95_10_26_ 1 9 5 11:=
  byIndex 10 uack95_10_26_2 uack95_10_26_3
private theorem uack95_10_26_5:Covers ack95_10_26_ 6 9 10 10:=
  checked 244 1356710047006637 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_6:Covers ack95_10_26_ 6 11 10 11:=
  checked 248 1425011566548115 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_7:Covers ack95_10_26_ 6 9 10 11:=
  byIndex 10 uack95_10_26_5 uack95_10_26_6
private theorem uack95_10_26_8:Covers ack95_10_26_ 1 9 10 11:=
  byTotal 5 uack95_10_26_4 uack95_10_26_7
private theorem uack95_10_26_9:Covers ack95_10_26_ 1 12 10 14:=
  checked 248 2454779381072721 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_10:Covers ack95_10_26_ 1 9 10 14:=
  byIndex 11 uack95_10_26_8 uack95_10_26_9
private theorem uack95_10_26_11:Covers ack95_10_26_ 11 9 15 10:=
  checked 246 1723991771329217 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_12:Covers ack95_10_26_ 11 11 15 11:=
  checked 250 1804664810580955 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_13:Covers ack95_10_26_ 11 9 15 11:=
  byIndex 10 uack95_10_26_11 uack95_10_26_12
private theorem uack95_10_26_14:Covers ack95_10_26_ 16 9 20 10:=
  checked 248 2258516870775687 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_15:Covers ack95_10_26_ 16 11 20 11:=
  checked 251 2376830962126557 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_16:Covers ack95_10_26_ 16 9 20 11:=
  byIndex 10 uack95_10_26_14 uack95_10_26_15
private theorem uack95_10_26_17:Covers ack95_10_26_ 11 9 20 11:=
  byTotal 15 uack95_10_26_13 uack95_10_26_16
private theorem uack95_10_26_18:Covers ack95_10_26_ 11 12 20 14:=
  checked 251 3653074678267693 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_19:Covers ack95_10_26_ 11 9 20 14:=
  byIndex 11 uack95_10_26_17 uack95_10_26_18
private theorem uack95_10_26_20:Covers ack95_10_26_ 1 9 20 14:=
  byTotal 10 uack95_10_26_10 uack95_10_26_19
private theorem uack95_10_26_21:Covers ack95_10_26_ 1 3 20 14:=
  byIndex 8 uack95_10_26_1 uack95_10_26_20
private theorem uack95_10_26_22:Covers ack95_10_26_ 21 3 40 8:=
  checked 234 2396584311050581 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_23:Covers ack95_10_26_ 21 9 25 10:=
  checked 250 2782482291822403 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_24:Covers ack95_10_26_ 21 11 25 11:=
  checked 252 2943376179490870 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_25:Covers ack95_10_26_ 21 9 25 11:=
  byIndex 10 uack95_10_26_23 uack95_10_26_24
private theorem uack95_10_26_26:Covers ack95_10_26_ 26 9 30 10:=
  checked 251 3312428565550916 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_27:Covers ack95_10_26_ 26 11 30 11:=
  checked 253 3504415976931475 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_28:Covers ack95_10_26_ 26 9 30 11:=
  byIndex 10 uack95_10_26_26 uack95_10_26_27
private theorem uack95_10_26_29:Covers ack95_10_26_ 21 9 30 11:=
  byTotal 25 uack95_10_26_25 uack95_10_26_28
private theorem uack95_10_26_30:Covers ack95_10_26_ 21 12 30 14:=
  checked 253 5386069485791082 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_31:Covers ack95_10_26_ 21 9 30 14:=
  byIndex 11 uack95_10_26_29 uack95_10_26_30
private theorem uack95_10_26_32:Covers ack95_10_26_ 31 9 35 10:=
  checked 252 3837155789641169 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_33:Covers ack95_10_26_ 31 11 35 11:=
  checked 254 4059995512781664 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_34:Covers ack95_10_26_ 31 9 35 11:=
  byIndex 10 uack95_10_26_32 uack95_10_26_33
private theorem uack95_10_26_35:Covers ack95_10_26_ 36 9 40 10:=
  checked 253 4356777550227745 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_36:Covers ack95_10_26_ 36 11 40 11:=
  checked 255 4610132994835761 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_37:Covers ack95_10_26_ 36 9 40 11:=
  byIndex 10 uack95_10_26_35 uack95_10_26_36
private theorem uack95_10_26_38:Covers ack95_10_26_ 31 9 40 11:=
  byTotal 35 uack95_10_26_34 uack95_10_26_37
private theorem uack95_10_26_39:Covers ack95_10_26_ 31 12 40 14:=
  checked 255 7085428352149006 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_26_40:Covers ack95_10_26_ 31 9 40 14:=
  byIndex 11 uack95_10_26_38 uack95_10_26_39
private theorem uack95_10_26_41:Covers ack95_10_26_ 21 9 40 14:=
  byTotal 30 uack95_10_26_31 uack95_10_26_40
private theorem uack95_10_26_42:Covers ack95_10_26_ 21 3 40 14:=
  byIndex 8 uack95_10_26_22 uack95_10_26_41
private theorem uack95_10_26_43:Covers ack95_10_26_ 1 3 40 14:=
  byTotal 20 uack95_10_26_21 uack95_10_26_42
private theorem lack95_10_26_1:LowCovers ack95_10_26_ 1 2 40 14:=
  checkedLow 655639137839525 rfl (by unfold Allows; decide)
theorem ack95_10_26__cert:Certified ack95_10_26_ ∧ LowCertified ack95_10_26_:=
  ⟨uack95_10_26_43,lack95_10_26_1⟩


end
end Koala6979.Proof08
