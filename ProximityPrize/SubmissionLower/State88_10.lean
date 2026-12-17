import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Proof08
noncomputable section
def ack95_10_5_:Plan:=pref 5 10 74 38 11 142318428409017147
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
private theorem uack95_10_5_44:Covers ack95_10_5_ 66 37 70 38:=
  checked 243 133114966626112490 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_45:Covers ack95_10_5_ 71 37 74 37:=
  checked 243 131773734548772054 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_46:Covers ack95_10_5_ 71 38 74 38:=
  checked 244 139180424763414130 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_5_47:Covers ack95_10_5_ 71 37 74 38:=
  byIndex 37 uack95_10_5_45 uack95_10_5_46
private theorem uack95_10_5_48:Covers ack95_10_5_ 66 37 74 38:=
  byTotal 70 uack95_10_5_44 uack95_10_5_47
private theorem uack95_10_5_49:Covers ack95_10_5_ 66 35 74 38:=
  byIndex 36 uack95_10_5_43 uack95_10_5_48
private theorem uack95_10_5_50:Covers ack95_10_5_ 57 35 74 38:=
  byTotal 65 uack95_10_5_42 uack95_10_5_49
private theorem uack95_10_5_51:Covers ack95_10_5_ 57 30 74 38:=
  byIndex 34 uack95_10_5_41 uack95_10_5_50
private theorem uack95_10_5_52:Covers ack95_10_5_ 38 30 74 38:=
  byTotal 56 uack95_10_5_36 uack95_10_5_51
private theorem uack95_10_5_53:Covers ack95_10_5_ 38 21 74 38:=
  byIndex 29 uack95_10_5_33 uack95_10_5_52
private theorem uack95_10_5_54:Covers ack95_10_5_ 1 21 74 38:=
  byTotal 37 uack95_10_5_28 uack95_10_5_53
private theorem uack95_10_5_55:Covers ack95_10_5_ 1 3 74 38:=
  byIndex 20 uack95_10_5_25 uack95_10_5_54
private theorem lack95_10_5_1:LowCovers ack95_10_5_ 1 2 74 20:=
  checkedLow 2731744200321646 rfl (by unfold Allows; decide)
private theorem lack95_10_5_2:LowCovers ack95_10_5_ 1 21 74 38:=
  checkedLow 9040621979177251 rfl (by unfold Allows; decide)
private theorem lack95_10_5_3:LowCovers ack95_10_5_ 1 2 74 38:=
  lowIndex 20 lack95_10_5_1 lack95_10_5_2
theorem ack95_10_5__cert:Certified ack95_10_5_ ∧ LowCertified ack95_10_5_:=
  ⟨uack95_10_5_55,lack95_10_5_3⟩

def ack95_10_13_:Plan:=pref 13 10 66 34 10 98770941717828278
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

def ack95_10_18_:Plan:=pref 18 10 54 32 3 61655114499639896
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
private theorem uack95_10_18_18:Covers ack95_10_18_ 1 18 27 32:=
  checked 233 33197702530180263 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_19:Covers ack95_10_18_ 28 18 41 25:=
  checked 241 27622547084570301 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_20:Covers ack95_10_18_ 42 18 54 21:=
  checked 244 25140772254410036 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_21:Covers ack95_10_18_ 42 22 54 25:=
  checked 247 35555646120505483 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_22:Covers ack95_10_18_ 42 18 54 25:=
  byIndex 21 uack95_10_18_20 uack95_10_18_21
private theorem uack95_10_18_23:Covers ack95_10_18_ 28 18 54 25:=
  byTotal 41 uack95_10_18_19 uack95_10_18_22
private theorem uack95_10_18_24:Covers ack95_10_18_ 28 26 41 32:=
  checked 248 42593613797443971 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_25:Covers ack95_10_18_ 42 26 54 29:=
  checked 250 47058395083765662 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_26:Covers ack95_10_18_ 42 30 54 32:=
  checked 252 56292543123264611 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_18_27:Covers ack95_10_18_ 42 26 54 32:=
  byIndex 29 uack95_10_18_25 uack95_10_18_26
private theorem uack95_10_18_28:Covers ack95_10_18_ 28 26 54 32:=
  byTotal 41 uack95_10_18_24 uack95_10_18_27
private theorem uack95_10_18_29:Covers ack95_10_18_ 28 18 54 32:=
  byIndex 25 uack95_10_18_23 uack95_10_18_28
private theorem uack95_10_18_30:Covers ack95_10_18_ 1 18 54 32:=
  byTotal 27 uack95_10_18_18 uack95_10_18_29
private theorem uack95_10_18_31:Covers ack95_10_18_ 1 3 54 32:=
  byIndex 17 uack95_10_18_17 uack95_10_18_30
private theorem lack95_10_18_1:LowCovers ack95_10_18_ 1 2 54 17:=
  checkedLow 1374381631660257 rfl (by unfold Allows; decide)
private theorem lack95_10_18_2:LowCovers ack95_10_18_ 1 18 54 32:=
  checkedLow 4391598213084654 rfl (by unfold Allows; decide)
private theorem lack95_10_18_3:LowCovers ack95_10_18_ 1 2 54 32:=
  lowIndex 17 lack95_10_18_1 lack95_10_18_2
theorem ack95_10_18__cert:Certified ack95_10_18_ ∧ LowCertified ack95_10_18_:=
  ⟨uack95_10_18_31,lack95_10_18_3⟩

def ack95_10_22_:Plan:=pref 22 10 65 29 1 33375237777476087
private theorem uack95_10_22_1:Covers ack95_10_22_ 1 3 33 9:=
  checked 126 3123079320373892 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_2:Covers ack95_10_22_ 1 10 3 11:=
  empty_tile (by decide)
private theorem uack95_10_22_3:Covers ack95_10_22_ 4 10 5 10:=
  checked 227 468870407499384 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_4:Covers ack95_10_22_ 4 11 5 11:=
  checked 230 604457367926388 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_5:Covers ack95_10_22_ 4 10 5 11:=
  byIndex 10 uack95_10_22_3 uack95_10_22_4
private theorem uack95_10_22_6:Covers ack95_10_22_ 1 10 5 11:=
  byTotal 3 uack95_10_22_2 uack95_10_22_5
private theorem uack95_10_22_7:Covers ack95_10_22_ 6 10 9 10:=
  checked 228 536842274257111 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_8:Covers ack95_10_22_ 6 11 9 11:=
  checked 231 690276599885490 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_9:Covers ack95_10_22_ 6 10 9 11:=
  byIndex 10 uack95_10_22_7 uack95_10_22_8
private theorem uack95_10_22_10:Covers ack95_10_22_ 1 10 9 11:=
  byTotal 5 uack95_10_22_6 uack95_10_22_9
private theorem uack95_10_22_11:Covers ack95_10_22_ 1 12 9 13:=
  checked 231 1088215343975422 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_12:Covers ack95_10_22_ 1 10 9 13:=
  byIndex 11 uack95_10_22_10 uack95_10_22_11
private theorem uack95_10_22_13:Covers ack95_10_22_ 10 10 13 10:=
  checked 231 725190388489850 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_14:Covers ack95_10_22_ 10 11 13 11:=
  checked 234 866946154874013 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_15:Covers ack95_10_22_ 10 10 13 11:=
  byIndex 10 uack95_10_22_13 uack95_10_22_14
private theorem uack95_10_22_16:Covers ack95_10_22_ 14 10 17 10:=
  checked 233 968626828993705 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_17:Covers ack95_10_22_ 14 11 17 11:=
  checked 236 1168561816411645 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_18:Covers ack95_10_22_ 14 10 17 11:=
  byIndex 10 uack95_10_22_16 uack95_10_22_17
private theorem uack95_10_22_19:Covers ack95_10_22_ 10 10 17 11:=
  byTotal 13 uack95_10_22_15 uack95_10_22_18
private theorem uack95_10_22_20:Covers ack95_10_22_ 10 12 17 13:=
  checked 236 1632041600517206 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_21:Covers ack95_10_22_ 10 10 17 13:=
  byIndex 11 uack95_10_22_19 uack95_10_22_20
private theorem uack95_10_22_22:Covers ack95_10_22_ 1 10 17 13:=
  byTotal 9 uack95_10_22_12 uack95_10_22_21
private theorem uack95_10_22_23:Covers ack95_10_22_ 1 14 17 16:=
  checked 237 2359173149193582 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_24:Covers ack95_10_22_ 1 10 17 16:=
  byIndex 13 uack95_10_22_22 uack95_10_22_23
private theorem uack95_10_22_25:Covers ack95_10_22_ 18 10 21 10:=
  checked 235 1206922871108804 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_26:Covers ack95_10_22_ 18 11 21 11:=
  checked 238 1463869667690865 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_27:Covers ack95_10_22_ 18 10 21 11:=
  byIndex 10 uack95_10_22_25 uack95_10_22_26
private theorem uack95_10_22_28:Covers ack95_10_22_ 22 10 25 10:=
  checked 237 1440282037449934 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_29:Covers ack95_10_22_ 22 11 25 11:=
  checked 239 1762194983429516 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_30:Covers ack95_10_22_ 22 10 25 11:=
  byIndex 10 uack95_10_22_28 uack95_10_22_29
private theorem uack95_10_22_31:Covers ack95_10_22_ 18 10 25 11:=
  byTotal 21 uack95_10_22_27 uack95_10_22_30
private theorem uack95_10_22_32:Covers ack95_10_22_ 18 12 25 13:=
  checked 240 2497837761881081 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_33:Covers ack95_10_22_ 18 10 25 13:=
  byIndex 11 uack95_10_22_31 uack95_10_22_32
private theorem uack95_10_22_34:Covers ack95_10_22_ 26 10 29 10:=
  checked 239 1669034805211449 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_35:Covers ack95_10_22_ 26 11 29 11:=
  checked 241 2046943651537575 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_36:Covers ack95_10_22_ 26 10 29 11:=
  byIndex 10 uack95_10_22_34 uack95_10_22_35
private theorem uack95_10_22_37:Covers ack95_10_22_ 30 10 33 10:=
  checked 240 1902452277985337 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_38:Covers ack95_10_22_ 30 11 33 11:=
  checked 242 2337821229804941 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_39:Covers ack95_10_22_ 30 10 33 11:=
  byIndex 10 uack95_10_22_37 uack95_10_22_38
private theorem uack95_10_22_40:Covers ack95_10_22_ 26 10 33 11:=
  byTotal 29 uack95_10_22_36 uack95_10_22_39
private theorem uack95_10_22_41:Covers ack95_10_22_ 26 12 33 13:=
  checked 242 3362885043529702 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_42:Covers ack95_10_22_ 26 10 33 13:=
  byIndex 11 uack95_10_22_40 uack95_10_22_41
private theorem uack95_10_22_43:Covers ack95_10_22_ 18 10 33 13:=
  byTotal 25 uack95_10_22_33 uack95_10_22_42
private theorem uack95_10_22_44:Covers ack95_10_22_ 18 14 33 16:=
  checked 243 5125861493437261 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_45:Covers ack95_10_22_ 18 10 33 16:=
  byIndex 13 uack95_10_22_43 uack95_10_22_44
private theorem uack95_10_22_46:Covers ack95_10_22_ 1 10 33 16:=
  byTotal 17 uack95_10_22_24 uack95_10_22_45
private theorem uack95_10_22_47:Covers ack95_10_22_ 1 3 33 16:=
  byIndex 9 uack95_10_22_1 uack95_10_22_46
private theorem uack95_10_22_48:Covers ack95_10_22_ 34 3 65 9:=
  checked 222 3276388595400001 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_49:Covers ack95_10_22_ 34 10 37 10:=
  checked 242 2123069339866394 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_50:Covers ack95_10_22_ 34 11 37 11:=
  checked 243 2625432083132547 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_51:Covers ack95_10_22_ 34 10 37 11:=
  byIndex 10 uack95_10_22_49 uack95_10_22_50
private theorem uack95_10_22_52:Covers ack95_10_22_ 38 10 41 10:=
  checked 243 2350608514352783 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_53:Covers ack95_10_22_ 38 11 41 11:=
  checked 244 2910484121444118 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_54:Covers ack95_10_22_ 38 10 41 11:=
  byIndex 10 uack95_10_22_52 uack95_10_22_53
private theorem uack95_10_22_55:Covers ack95_10_22_ 34 10 41 11:=
  byTotal 37 uack95_10_22_51 uack95_10_22_54
private theorem uack95_10_22_56:Covers ack95_10_22_ 34 12 41 13:=
  checked 245 4189326139027221 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_57:Covers ack95_10_22_ 34 10 41 13:=
  byIndex 11 uack95_10_22_55 uack95_10_22_56
private theorem uack95_10_22_58:Covers ack95_10_22_ 42 10 45 10:=
  checked 244 2576139235433366 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_59:Covers ack95_10_22_ 42 11 45 11:=
  checked 245 3192698971146853 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_60:Covers ack95_10_22_ 42 10 45 11:=
  byIndex 10 uack95_10_22_58 uack95_10_22_59
private theorem uack95_10_22_61:Covers ack95_10_22_ 46 10 49 10:=
  checked 245 2799421252141795 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_62:Covers ack95_10_22_ 46 11 49 11:=
  checked 246 3471626373311428 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_63:Covers ack95_10_22_ 46 10 49 11:=
  byIndex 10 uack95_10_22_61 uack95_10_22_62
private theorem uack95_10_22_64:Covers ack95_10_22_ 42 10 49 11:=
  byTotal 45 uack95_10_22_60 uack95_10_22_63
private theorem uack95_10_22_65:Covers ack95_10_22_ 42 12 49 13:=
  checked 246 5040257096081032 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_66:Covers ack95_10_22_ 42 10 49 13:=
  byIndex 11 uack95_10_22_64 uack95_10_22_65
private theorem uack95_10_22_67:Covers ack95_10_22_ 34 10 49 13:=
  byTotal 41 uack95_10_22_57 uack95_10_22_66
private theorem uack95_10_22_68:Covers ack95_10_22_ 34 14 49 16:=
  checked 247 7806216883864231 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_69:Covers ack95_10_22_ 34 10 49 16:=
  byIndex 13 uack95_10_22_67 uack95_10_22_68
private theorem uack95_10_22_70:Covers ack95_10_22_ 50 10 53 10:=
  checked 246 3020088270475377 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_71:Covers ack95_10_22_ 50 11 53 11:=
  checked 247 3748229405421991 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_72:Covers ack95_10_22_ 50 10 53 11:=
  byIndex 10 uack95_10_22_70 uack95_10_22_71
private theorem uack95_10_22_73:Covers ack95_10_22_ 54 10 57 10:=
  checked 247 3238924957406415 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_74:Covers ack95_10_22_ 54 11 57 11:=
  checked 248 4022098961487917 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_75:Covers ack95_10_22_ 54 10 57 11:=
  byIndex 10 uack95_10_22_73 uack95_10_22_74
private theorem uack95_10_22_76:Covers ack95_10_22_ 50 10 57 11:=
  byTotal 53 uack95_10_22_72 uack95_10_22_75
private theorem uack95_10_22_77:Covers ack95_10_22_ 50 12 57 13:=
  checked 248 5854703567170613 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_78:Covers ack95_10_22_ 50 10 57 13:=
  byIndex 11 uack95_10_22_76 uack95_10_22_77
private theorem uack95_10_22_79:Covers ack95_10_22_ 58 10 61 10:=
  checked 248 3455595120297609 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_80:Covers ack95_10_22_ 58 11 61 11:=
  checked 249 4292658272074741 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_81:Covers ack95_10_22_ 58 10 61 11:=
  byIndex 10 uack95_10_22_79 uack95_10_22_80
private theorem uack95_10_22_82:Covers ack95_10_22_ 62 10 65 10:=
  checked 248 3688116619317621 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_83:Covers ack95_10_22_ 62 11 65 11:=
  checked 249 4583390151516109 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_84:Covers ack95_10_22_ 62 10 65 11:=
  byIndex 10 uack95_10_22_82 uack95_10_22_83
private theorem uack95_10_22_85:Covers ack95_10_22_ 58 10 65 11:=
  byTotal 61 uack95_10_22_81 uack95_10_22_84
private theorem uack95_10_22_86:Covers ack95_10_22_ 58 12 65 13:=
  checked 250 6652137939963043 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_87:Covers ack95_10_22_ 58 10 65 13:=
  byIndex 11 uack95_10_22_85 uack95_10_22_86
private theorem uack95_10_22_88:Covers ack95_10_22_ 50 10 65 13:=
  byTotal 57 uack95_10_22_78 uack95_10_22_87
private theorem uack95_10_22_89:Covers ack95_10_22_ 50 14 65 16:=
  checked 250 10431967429167260 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_90:Covers ack95_10_22_ 50 10 65 16:=
  byIndex 13 uack95_10_22_88 uack95_10_22_89
private theorem uack95_10_22_91:Covers ack95_10_22_ 34 10 65 16:=
  byTotal 49 uack95_10_22_69 uack95_10_22_90
private theorem uack95_10_22_92:Covers ack95_10_22_ 34 3 65 16:=
  byIndex 9 uack95_10_22_48 uack95_10_22_91
private theorem uack95_10_22_93:Covers ack95_10_22_ 1 3 65 16:=
  byTotal 33 uack95_10_22_47 uack95_10_22_92
private theorem uack95_10_22_94:Covers ack95_10_22_ 1 17 33 29:=
  checked 242 14768416325914917 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_95:Covers ack95_10_22_ 34 17 49 23:=
  checked 250 15821871425671591 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_96:Covers ack95_10_22_ 50 17 65 20:=
  checked 252 16404806761967049 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_97:Covers ack95_10_22_ 50 21 65 23:=
  checked 254 21480577711614314 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_98:Covers ack95_10_22_ 50 17 65 23:=
  byIndex 20 uack95_10_22_96 uack95_10_22_97
private theorem uack95_10_22_99:Covers ack95_10_22_ 34 17 65 23:=
  byTotal 49 uack95_10_22_95 uack95_10_22_98
private theorem uack95_10_22_100:Covers ack95_10_22_ 34 24 49 29:=
  checked 254 23713776655275652 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_101:Covers ack95_10_22_ 50 24 65 26:=
  checked 255 27120941023748790 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_102:Covers ack95_10_22_ 50 27 57 29:=
  checked 257 28199985427310764 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_103:Covers ack95_10_22_ 58 27 61 29:=
  checked 257 30613428534880092 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_104:Covers ack95_10_22_ 62 27 65 28:=
  checked 257 30924573339388960 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_105:Covers ack95_10_22_ 62 29 65 29:=
  checked 258 32864371513184647 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_22_106:Covers ack95_10_22_ 62 27 65 29:=
  byIndex 28 uack95_10_22_104 uack95_10_22_105
private theorem uack95_10_22_107:Covers ack95_10_22_ 58 27 65 29:=
  byTotal 61 uack95_10_22_103 uack95_10_22_106
private theorem uack95_10_22_108:Covers ack95_10_22_ 50 27 65 29:=
  byTotal 57 uack95_10_22_102 uack95_10_22_107
private theorem uack95_10_22_109:Covers ack95_10_22_ 50 24 65 29:=
  byIndex 26 uack95_10_22_101 uack95_10_22_108
private theorem uack95_10_22_110:Covers ack95_10_22_ 34 24 65 29:=
  byTotal 49 uack95_10_22_100 uack95_10_22_109
private theorem uack95_10_22_111:Covers ack95_10_22_ 34 17 65 29:=
  byIndex 23 uack95_10_22_99 uack95_10_22_110
private theorem uack95_10_22_112:Covers ack95_10_22_ 1 17 65 29:=
  byTotal 33 uack95_10_22_94 uack95_10_22_111
private theorem uack95_10_22_113:Covers ack95_10_22_ 1 3 65 29:=
  byIndex 16 uack95_10_22_93 uack95_10_22_112
private theorem lack95_10_22_1:LowCovers ack95_10_22_ 1 2 65 15:=
  checkedLow 1319716147694943 rfl (by unfold Allows; decide)
private theorem lack95_10_22_2:LowCovers ack95_10_22_ 1 16 65 29:=
  checkedLow 4735726391143228 rfl (by unfold Allows; decide)
private theorem lack95_10_22_3:LowCovers ack95_10_22_ 1 2 65 29:=
  lowIndex 15 lack95_10_22_1 lack95_10_22_2
theorem ack95_10_22__cert:Certified ack95_10_22_ ∧ LowCertified ack95_10_22_:=
  ⟨uack95_10_22_113,lack95_10_22_3⟩

def ack95_10_25_:Plan:=pref 25 10 27 19 5 14490227472321587
private theorem uack95_10_25_1:Covers ack95_10_25_ 1 3 14 7:=
  checked 174 1089849780573385 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_25_2:Covers ack95_10_25_ 1 8 14 11:=
  checked 232 1858596756676798 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_25_3:Covers ack95_10_25_ 1 3 14 11:=
  byIndex 7 uack95_10_25_1 uack95_10_25_2
private theorem uack95_10_25_4:Covers ack95_10_25_ 15 3 27 7:=
  checked 218 1607097214179045 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_25_5:Covers ack95_10_25_ 15 8 27 11:=
  checked 241 3361909476352009 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_25_6:Covers ack95_10_25_ 15 3 27 11:=
  byIndex 7 uack95_10_25_4 uack95_10_25_5
private theorem uack95_10_25_7:Covers ack95_10_25_ 1 3 27 11:=
  byTotal 14 uack95_10_25_3 uack95_10_25_6
private theorem uack95_10_25_8:Covers ack95_10_25_ 1 12 14 19:=
  checked 244 7188815218712531 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_25_9:Covers ack95_10_25_ 15 12 27 15:=
  checked 249 8063592294767215 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_25_10:Covers ack95_10_25_ 15 16 27 19:=
  checked 253 10171583624322482 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_25_11:Covers ack95_10_25_ 15 12 27 19:=
  byIndex 15 uack95_10_25_9 uack95_10_25_10
private theorem uack95_10_25_12:Covers ack95_10_25_ 1 12 27 19:=
  byTotal 14 uack95_10_25_8 uack95_10_25_11
private theorem uack95_10_25_13:Covers ack95_10_25_ 1 3 27 19:=
  byIndex 11 uack95_10_25_7 uack95_10_25_12
private theorem lack95_10_25_1:LowCovers ack95_10_25_ 1 2 27 19:=
  checkedLow 684508374650653 rfl (by unfold Allows; decide)
theorem ack95_10_25__cert:Certified ack95_10_25_ ∧ LowCertified ack95_10_25_:=
  ⟨uack95_10_25_13,lack95_10_25_1⟩

def ack95_10_27_:Plan:=pref 27 10 40 14 3 8927151377378778
private theorem uack95_10_27_1:Covers ack95_10_27_ 1 3 20 8:=
  checked 205 1401560798826927 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_2:Covers ack95_10_27_ 1 9 5 10:=
  checked 247 1156791059837313 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_3:Covers ack95_10_27_ 1 11 5 11:=
  checked 251 1227028819985484 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_4:Covers ack95_10_27_ 1 9 5 11:=
  byIndex 10 uack95_10_27_2 uack95_10_27_3
private theorem uack95_10_27_5:Covers ack95_10_27_ 6 9 10 10:=
  checked 249 1315999391339202 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_6:Covers ack95_10_27_ 6 11 10 11:=
  checked 252 1389261883710582 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_7:Covers ack95_10_27_ 6 9 10 11:=
  byIndex 10 uack95_10_27_5 uack95_10_27_6
private theorem uack95_10_27_8:Covers ack95_10_27_ 1 9 10 11:=
  byTotal 5 uack95_10_27_4 uack95_10_27_7
private theorem uack95_10_27_9:Covers ack95_10_27_ 1 12 10 14:=
  checked 252 2392355751172947 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_10:Covers ack95_10_27_ 1 9 10 14:=
  byIndex 11 uack95_10_27_8 uack95_10_27_9
private theorem uack95_10_27_11:Covers ack95_10_27_ 11 9 15 10:=
  checked 251 1674546002387804 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_12:Covers ack95_10_27_ 11 11 15 11:=
  checked 253 1770483352630468 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_13:Covers ack95_10_27_ 11 9 15 11:=
  byIndex 10 uack95_10_27_11 uack95_10_27_12
private theorem uack95_10_27_14:Covers ack95_10_27_ 16 9 20 10:=
  checked 252 2207237441195477 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_15:Covers ack95_10_27_ 16 11 20 11:=
  checked 255 2322980637068148 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_16:Covers ack95_10_27_ 16 9 20 11:=
  byIndex 10 uack95_10_27_14 uack95_10_27_15
private theorem uack95_10_27_17:Covers ack95_10_27_ 11 9 20 11:=
  byTotal 15 uack95_10_27_13 uack95_10_27_16
private theorem uack95_10_27_18:Covers ack95_10_27_ 11 12 20 14:=
  checked 255 3567965239168629 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_19:Covers ack95_10_27_ 11 9 20 14:=
  byIndex 11 uack95_10_27_17 uack95_10_27_18
private theorem uack95_10_27_20:Covers ack95_10_27_ 1 9 20 14:=
  byTotal 10 uack95_10_27_10 uack95_10_27_19
private theorem uack95_10_27_21:Covers ack95_10_27_ 1 3 20 14:=
  byIndex 8 uack95_10_27_1 uack95_10_27_20
private theorem uack95_10_27_22:Covers ack95_10_27_ 21 3 30 8:=
  checked 241 1730872068069245 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_23:Covers ack95_10_27_ 31 3 40 5:=
  checked 247 531167864454514 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_24:Covers ack95_10_27_ 31 6 40 8:=
  checked 252 2186155382930808 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_25:Covers ack95_10_27_ 31 3 40 8:=
  byIndex 5 uack95_10_27_23 uack95_10_27_24
private theorem uack95_10_27_26:Covers ack95_10_27_ 21 3 40 8:=
  byTotal 30 uack95_10_27_22 uack95_10_27_25
private theorem uack95_10_27_27:Covers ack95_10_27_ 21 9 25 10:=
  checked 253 2734746302306752 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_28:Covers ack95_10_27_ 21 11 25 11:=
  checked 256 2878800126591218 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_29:Covers ack95_10_27_ 21 9 25 11:=
  byIndex 10 uack95_10_27_27 uack95_10_27_28
private theorem uack95_10_27_30:Covers ack95_10_27_ 26 9 30 10:=
  checked 255 3241233070548100 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_31:Covers ack95_10_27_ 26 11 30 11:=
  checked 256 3445952224983431 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_32:Covers ack95_10_27_ 26 9 30 11:=
  byIndex 10 uack95_10_27_30 uack95_10_27_31
private theorem uack95_10_27_33:Covers ack95_10_27_ 21 9 30 11:=
  byTotal 25 uack95_10_27_29 uack95_10_27_32
private theorem uack95_10_27_34:Covers ack95_10_27_ 21 12 30 14:=
  checked 256 5293938311965158 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_35:Covers ack95_10_27_ 21 9 30 14:=
  byIndex 11 uack95_10_27_33 uack95_10_27_34
private theorem uack95_10_27_36:Covers ack95_10_27_ 31 9 35 10:=
  checked 256 3756095900685522 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_37:Covers ack95_10_27_ 31 11 35 11:=
  checked 257 3993695099648594 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_38:Covers ack95_10_27_ 31 9 35 11:=
  byIndex 10 uack95_10_27_36 uack95_10_27_37
private theorem uack95_10_27_39:Covers ack95_10_27_ 36 9 40 10:=
  checked 256 4286701788063686 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_40:Covers ack95_10_27_ 36 11 40 11:=
  checked 258 4536121408689266 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_41:Covers ack95_10_27_ 36 9 40 11:=
  byIndex 10 uack95_10_27_39 uack95_10_27_40
private theorem uack95_10_27_42:Covers ack95_10_27_ 31 9 40 11:=
  byTotal 35 uack95_10_27_38 uack95_10_27_41
private theorem uack95_10_27_43:Covers ack95_10_27_ 31 12 40 14:=
  checked 258 6969401627910888 rfl (by decide) (by unfold Allows; decide)
private theorem uack95_10_27_44:Covers ack95_10_27_ 31 9 40 14:=
  byIndex 11 uack95_10_27_42 uack95_10_27_43
private theorem uack95_10_27_45:Covers ack95_10_27_ 21 9 40 14:=
  byTotal 30 uack95_10_27_35 uack95_10_27_44
private theorem uack95_10_27_46:Covers ack95_10_27_ 21 3 40 14:=
  byIndex 8 uack95_10_27_26 uack95_10_27_45
private theorem uack95_10_27_47:Covers ack95_10_27_ 1 3 40 14:=
  byTotal 20 uack95_10_27_21 uack95_10_27_46
private theorem lack95_10_27_1:LowCovers ack95_10_27_ 1 2 40 14:=
  checkedLow 655639137839525 rfl (by unfold Allows; decide)
theorem ack95_10_27__cert:Certified ack95_10_27_ ∧ LowCertified ack95_10_27_:=
  ⟨uack95_10_27_47,lack95_10_27_1⟩


end
end Koala6979.Proof08
