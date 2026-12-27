import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option linter.all false
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
open B6401Params
open B6401ContactKerD B6407IntSmallCerts
open B6410WeightedQuadratic (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open B6407WeightedQuadratic (Model)
open B6410WeightedQuadratic (A mult mult_le)
open B6407HybridP64 (BadOn6407)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def slice36_0canr0:Plan:=⟨(403/50),(81/10),2,10,6,2,6,8,0,106235711,8493458,972498479,1000000000,3475000000000,(8767566253103/1174738827013521408),⟨195312501,0,43402778,0,0,0,43402778,5425348⟩⟩
private theorem slice36_0canr0_ok68 : Valid slice36_0canr0 ∧ Priced slice36_0canr0 :=
  tested68_sound slice36_0canr0 (by decide +kernel) (fastPoints68 slice36_0canr0 ⟨0,0,0,43402778,0⟩ ⟨43402778,0,0,6,0⟩ (by decide +kernel))
theorem slice36_0canr0_cover:Covers 6 2 6 8 0 (403/50) (81/10):=
  cover_leaf slice36_0canr0 slice36_0canr0_ok68.1 slice36_0canr0_ok68.2
theorem slice36_0can_cover:Covers 6 2 6 8 0 (403/50) (81/10):=
  slice36_0canr0_cover
theorem coverX36_cover:Covers 6 2 6 8 0 (403/50) (81/10):= slice36_0can_cover
def slice37_0canr0:Plan:=⟨(81/10),(263/32),2,8,6,2,7,8,0,94169555,8617976,1066130793,1000000000,2827000000000,(93257000345/17886706598412288),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_0canr0_ok68 : Valid slice37_0canr0 ∧ Priced slice37_0canr0 :=
  tested68_sound slice37_0canr0 (by decide +kernel) (fastPoints68 slice37_0canr0 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_0canr0_cover:Covers 6 2 7 8 0 (81/10) (263/32):=
  cover_leaf slice37_0canr0 slice37_0canr0_ok68.1 slice37_0canr0_ok68.2
theorem slice37_0can_cover:Covers 6 2 7 8 0 (81/10) (263/32):=
  slice37_0canr0_cover
def slice37_1canr0:Plan:=⟨(263/32),(533/64),2,8,6,2,7,8,0,93940179,8732664,1066130793,1000000000,2827000000000,(838377765473/160980359385710592),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_1canr0_ok68 : Valid slice37_1canr0 ∧ Priced slice37_1canr0 :=
  tested68_sound slice37_1canr0 (by decide +kernel) (fastPoints68 slice37_1canr0 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_1canr0_cover:Covers 6 2 7 8 0 (263/32) (533/64):=
  cover_leaf slice37_1canr0 slice37_1canr0_ok68.1 slice37_1canr0_ok68.2
theorem slice37_1can_cover:Covers 6 2 7 8 0 (263/32) (533/64):=
  slice37_1canr0_cover
def slice37_2canr0:Plan:=⟨(533/64),(135/16),2,8,6,2,7,8,0,93710803,8847352,1061485340,1000000000,2827000000000,(837442527841/160278919470120960),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_2canr0_ok68 : Valid slice37_2canr0 ∧ Priced slice37_2canr0 :=
  tested68_sound slice37_2canr0 (by decide +kernel) (fastPoints68 slice37_2canr0 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_2canr0_cover:Covers 6 2 7 8 0 (533/64) (135/16):=
  cover_leaf slice37_2canr0 slice37_2canr0_ok68.1 slice37_2canr0_ok68.2
theorem slice37_2can_cover:Covers 6 2 7 8 0 (533/64) (135/16):=
  slice37_2canr0_cover
def slice37_3canr0:Plan:=⟨(135/16),(547/64),2,8,6,2,7,8,0,93481427,8962040,1061485340,1000000000,2827000000000,(278835763403/53426306490040320),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_3canr0_ok68 : Valid slice37_3canr0 ∧ Priced slice37_3canr0 :=
  tested68_sound slice37_3canr0 (by decide +kernel) (fastPoints68 slice37_3canr0 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_3canr0_cover:Covers 6 2 7 8 0 (135/16) (547/64):=
  cover_leaf slice37_3canr0 slice37_3canr0_ok68.1 slice37_3canr0_ok68.2
theorem slice37_3can_cover:Covers 6 2 7 8 0 (135/16) (547/64):=
  slice37_3canr0_cover
def slice37_4canr0:Plan:=⟨(547/64),(277/32),2,8,6,2,7,8,0,93252051,9076728,1056880194,1000000000,2827000000000,(208382037035/39895891426934784),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_4canr0_ok68 : Valid slice37_4canr0 ∧ Priced slice37_4canr0 :=
  tested68_sound slice37_4canr0 (by decide +kernel) (fastPoints68 slice37_4canr0 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_4canr0_cover:Covers 6 2 7 8 0 (547/64) (277/32):=
  cover_leaf slice37_4canr0 slice37_4canr0_ok68.1 slice37_4canr0_ok68.2
theorem slice37_4can_cover:Covers 6 2 7 8 0 (547/64) (277/32):=
  slice37_4canr0_cover
def slice37_5canr0:Plan:=⟨(277/32),(561/64),2,10,6,2,7,8,0,104839795,9191416,960989612,1000000000,3521977777536,(8667405103831/1160836581188173824),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_5canr0_ok68 : Valid slice37_5canr0 ∧ Priced slice37_5canr0 :=
  tested68_sound slice37_5canr0 (by decide +kernel) (fastPoints68 slice37_5canr0 ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_5canr0_cover:Covers 6 2 7 8 0 (277/32) (561/64):=
  cover_leaf slice37_5canr0 slice37_5canr0_ok68.1 slice37_5canr0_ok68.2
theorem slice37_5can_cover:Covers 6 2 7 8 0 (277/32) (561/64):=
  slice37_5canr0_cover
def slice37_6canr0:Plan:=⟨(561/64),(569/64),2,10,6,2,7,8,0,104577651,9322488,960989612,1000000000,3521977777536,(8656790631127/1160836581188173824),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_6canr0_ok68 : Valid slice37_6canr0 ∧ Priced slice37_6canr0 :=
  tested68_sound slice37_6canr0 (by decide +kernel) (fastPoints68 slice37_6canr0 ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_6canr0_cover:Covers 6 2 7 8 0 (561/64) (569/64):=
  cover_leaf slice37_6canr0 slice37_6canr0_ok68.1 slice37_6canr0_ok68.2
theorem slice37_6can_cover:Covers 6 2 7 8 0 (561/64) (569/64):=
  slice37_6canr0_cover
def slice37_7canr0:Plan:=⟨(569/64),(577/64),2,10,6,2,7,8,0,104315509,9453559,957213618,1000000000,3521977777536,(8646176239405/1156275333167579136),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_7canr0_ok68 : Valid slice37_7canr0 ∧ Priced slice37_7canr0 :=
  tested68_sound slice37_7canr0 (by decide +kernel) (fastPoints68 slice37_7canr0 ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_7canr0_cover:Covers 6 2 7 8 0 (569/64) (577/64):=
  cover_leaf slice37_7canr0 slice37_7canr0_ok68.1 slice37_7canr0_ok68.2
theorem slice37_7can_cover:Covers 6 2 7 8 0 (569/64) (577/64):=
  slice37_7canr0_cover
def slice37_8canr0:Plan:=⟨(577/64),(293/32),2,10,6,2,7,8,0,104020597,9601015,957213618,1000000000,3521977777536,(8634234957613/1156275333167579136),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_8canr0_ok68 : Valid slice37_8canr0 ∧ Priced slice37_8canr0 :=
  tested68_sound slice37_8canr0 (by decide +kernel) (fastPoints68 slice37_8canr0 ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_8canr0_cover:Covers 6 2 7 8 0 (577/64) (293/32):=
  cover_leaf slice37_8canr0 slice37_8canr0_ok68.1 slice37_8canr0_ok68.2
theorem slice37_8can_cover:Covers 6 2 7 8 0 (577/64) (293/32):=
  slice37_8canr0_cover
def slice37_9canr0:Plan:=⟨(293/32),(595/64),2,10,6,2,7,8,0,103725685,9748471,953467182,1000000000,3521977777536,(477884063027/63986099445301248),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_9canr0_ok68 : Valid slice37_9canr0 ∧ Priced slice37_9canr0 :=
  tested68_sound slice37_9canr0 (by decide +kernel) (fastPoints68 slice37_9canr0 ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_9canr0_cover:Covers 6 2 7 8 0 (293/32) (595/64):=
  cover_leaf slice37_9canr0 slice37_9canr0_ok68.1 slice37_9canr0_ok68.2
theorem slice37_9can_cover:Covers 6 2 7 8 0 (293/32) (595/64):=
  slice37_9canr0_cover
def slice37_10canr0:Plan:=⟨(595/64),(605/64),2,10,6,2,7,8,0,103398005,9912311,953467182,1000000000,3521977777536,(477161528627/63986099445301248),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_10canr0_ok68 : Valid slice37_10canr0 ∧ Priced slice37_10canr0 :=
  tested68_sound slice37_10canr0 (by decide +kernel) (fastPoints68 slice37_10canr0 ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_10canr0_cover:Covers 6 2 7 8 0 (595/64) (605/64):=
  cover_leaf slice37_10canr0 slice37_10canr0_ok68.1 slice37_10canr0_ok68.2
theorem slice37_10can_cover:Covers 6 2 7 8 0 (595/64) (605/64):=
  slice37_10canr0_cover
def slice37_11canr0:Plan:=⟨(605/64),(615/64),2,10,6,2,7,8,0,103070325,10076151,949749958,1000000000,3521977777536,(476438994227/63736640765427712),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_11canr0_ok68 : Valid slice37_11canr0 ∧ Priced slice37_11canr0 :=
  tested68_sound slice37_11canr0 (by decide +kernel) (fastPoints68 slice37_11canr0 ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_11canr0_cover:Covers 6 2 7 8 0 (605/64) (615/64):=
  cover_leaf slice37_11canr0 slice37_11canr0_ok68.1 slice37_11canr0_ok68.2
theorem slice37_11can_cover:Covers 6 2 7 8 0 (605/64) (615/64):=
  slice37_11canr0_cover
def slice37_12canr0:Plan:=⟨(615/64),(1241/128),2,10,6,2,7,8,0,102890101,10166263,949749958,1000000000,3521977777536,(476041600307/63736640765427712),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_12canr0_ok68 : Valid slice37_12canr0 ∧ Priced slice37_12canr0 :=
  tested68_sound slice37_12canr0 (by decide +kernel) (fastPoints68 slice37_12canr0 ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_12canr0_cover:Covers 6 2 7 8 0 (615/64) (1241/128):=
  cover_leaf slice37_12canr0 slice37_12canr0_ok68.1 slice37_12canr0_ok68.2
def slice37_12canr1:Plan:=⟨(1241/128),(313/32),2,10,6,2,7,8,0,102709877,10256375,946061606,1000000000,3521977777536,(2847205214633/380934717916053504),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_12canr1_ok68 : Valid slice37_12canr1 ∧ Priced slice37_12canr1 :=
  tested68_sound slice37_12canr1 (by decide +kernel) (fastPoints68 slice37_12canr1 ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_12canr1_cover:Covers 6 2 7 8 0 (1241/128) (313/32):=
  cover_leaf slice37_12canr1 slice37_12canr1_ok68.1 slice37_12canr1_ok68.2
theorem slice37_12can_cover:Covers 6 2 7 8 0 (615/64) (313/32):=
  (join slice37_12canr0_cover slice37_12canr1_cover)
def slice37_13canr0:Plan:=⟨(313/32),(637/64),2,10,6,2,7,8,0,102349429,10436599,946061606,1000000000,3521977777536,(2842537593257/380934717916053504),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_13canr0_ok68 : Valid slice37_13canr0 ∧ Priced slice37_13canr0 :=
  tested68_sound slice37_13canr0 (by decide +kernel) (fastPoints68 slice37_13canr0 ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_13canr0_cover:Covers 6 2 7 8 0 (313/32) (637/64):=
  cover_leaf slice37_13canr0 slice37_13canr0_ok68.1 slice37_13canr0_ok68.2
theorem slice37_13can_cover:Covers 6 2 7 8 0 (313/32) (637/64):=
  slice37_13canr0_cover
def slice37_14canr0:Plan:=⟨(637/64),(81/8),2,10,6,2,7,8,0,101988983,10616822,942401790,1000000000,3521977777536,(141893499889/18973054067539968),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_14canr0_ok68 : Valid slice37_14canr0 ∧ Priced slice37_14canr0 :=
  tested68_sound slice37_14canr0 (by decide +kernel) (fastPoints68 slice37_14canr0 ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_14canr0_cover:Covers 6 2 7 8 0 (637/64) (81/8):=
  cover_leaf slice37_14canr0 slice37_14canr0_ok68.1 slice37_14canr0_ok68.2
theorem slice37_14can_cover:Covers 6 2 7 8 0 (637/64) (81/8):=
  slice37_14canr0_cover
def slice37_15canr0:Plan:=⟨(81/8),(659/64),2,10,6,2,7,8,0,101628535,10797046,938770181,1000000000,3521977777792,(33125272819/4429673465905152),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_15canr0_ok68 : Valid slice37_15canr0 ∧ Priced slice37_15canr0 :=
  tested68_sound slice37_15canr0 (by decide +kernel) (fastPoints68 slice37_15canr0 ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_15canr0_cover:Covers 6 2 7 8 0 (81/8) (659/64):=
  cover_leaf slice37_15canr0 slice37_15canr0_ok68.1 slice37_15canr0_ok68.2
theorem slice37_15can_cover:Covers 6 2 7 8 0 (81/8) (659/64):=
  slice37_15canr0_cover
def slice37_16canr0:Plan:=⟨(659/64),(665/64),2,10,6,2,7,8,0,101431927,10895350,938770181,1000000000,3521977777792,(33096039667/4429673465905152),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_16canr0_ok68 : Valid slice37_16canr0 ∧ Priced slice37_16canr0 :=
  tested68_sound slice37_16canr0 (by decide +kernel) (fastPoints68 slice37_16canr0 ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_16canr0_cover:Covers 6 2 7 8 0 (659/64) (665/64):=
  cover_leaf slice37_16canr0 slice37_16canr0_ok68.1 slice37_16canr0_ok68.2
def slice37_16canr1:Plan:=⟨(665/64),(671/64),2,10,6,2,7,8,0,101235319,10993654,938770181,1000000000,3521977777792,(33066806515/4429673465905152),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_16canr1_ok68 : Valid slice37_16canr1 ∧ Priced slice37_16canr1 :=
  tested68_sound slice37_16canr1 (by decide +kernel) (fastPoints68 slice37_16canr1 ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_16canr1_cover:Covers 6 2 7 8 0 (665/64) (671/64):=
  cover_leaf slice37_16canr1 slice37_16canr1_ok68.1 slice37_16canr1_ok68.2
theorem slice37_16can_cover:Covers 6 2 7 8 0 (659/64) (671/64):=
  (join slice37_16canr0_cover slice37_16canr1_cover)
def slice37_17canr0:Plan:=⟨(671/64),(341/32),2,10,6,2,7,8,0,100874871,11173878,935166453,1000000000,3521977777792,(1435357061/191855171469312),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_17canr0_ok68 : Valid slice37_17canr0 ∧ Priced slice37_17canr0 :=
  tested68_sound slice37_17canr0 (by decide +kernel) (fastPoints68 slice37_17canr0 ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_17canr0_cover:Covers 6 2 7 8 0 (671/64) (341/32):=
  cover_leaf slice37_17canr0 slice37_17canr0_ok68.1 slice37_17canr0_ok68.2
theorem slice37_17can_cover:Covers 6 2 7 8 0 (671/64) (341/32):=
  slice37_17canr0_cover
def slice37_18canr0:Plan:=⟨(341/32),(693/64),2,10,6,2,7,8,0,100514423,11354102,931590288,1000000000,3521977777792,(1052324755627/140665423367503872),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_18canr0_ok68 : Valid slice37_18canr0 ∧ Priced slice37_18canr0 :=
  tested68_sound slice37_18canr0 (by decide +kernel) (fastPoints68 slice37_18canr0 ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_18canr0_cover:Covers 6 2 7 8 0 (341/32) (693/64):=
  cover_leaf slice37_18canr0 slice37_18canr0_ok68.1 slice37_18canr0_ok68.2
theorem slice37_18can_cover:Covers 6 2 7 8 0 (341/32) (693/64):=
  slice37_18canr0_cover
def slice37_19canr0:Plan:=⟨(693/64),(11),2,10,6,2,7,8,0,100153977,11534325,928041370,1000000000,3521977777792,(350215626499/46709851564277760),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_19canr0_ok68 : Valid slice37_19canr0 ∧ Priced slice37_19canr0 :=
  tested68_sound slice37_19canr0 (by decide +kernel) (fastPoints68 slice37_19canr0 ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_19canr0_cover:Covers 6 2 7 8 0 (693/64) (11):=
  cover_leaf slice37_19canr0 slice37_19canr0_ok68.1 slice37_19canr0_ok68.2
theorem slice37_19can_cover:Covers 6 2 7 8 0 (693/64) (11/1):=
  by simpa using slice37_19canr0_cover
def slice37_20canr0:Plan:=⟨(11),(179/16),2,10,6,2,7,8,0,99760761,11730933,928041370,1000000000,3521977777536,(116535162113/15569950521425920),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_20canr0_ok68 : Valid slice37_20canr0 ∧ Priced slice37_20canr0 :=
  tested68_sound slice37_20canr0 (by decide +kernel) (fastPoints68 slice37_20canr0 ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_20canr0_cover:Covers 6 2 7 8 0 (11) (179/16):=
  cover_leaf slice37_20canr0 slice37_20canr0_ok68.1 slice37_20canr0_ok68.2
theorem slice37_20can_cover:Covers 6 2 7 8 0 (11/1) (179/16):=
  by simpa using slice37_20canr0_cover
def slice37_21canr0:Plan:=⟨(179/16),(91/8),2,10,6,2,7,8,0,99367545,11927541,924519388,1000000000,3521977777536,(348220928245/46532584405991424),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_21canr0_ok68 : Valid slice37_21canr0 ∧ Priced slice37_21canr0 :=
  tested68_sound slice37_21canr0 (by decide +kernel) (fastPoints68 slice37_21canr0 ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_21canr0_cover:Covers 6 2 7 8 0 (179/16) (91/8):=
  cover_leaf slice37_21canr0 slice37_21canr0_ok68.1 slice37_21canr0_ok68.2
theorem slice37_21can_cover:Covers 6 2 7 8 0 (179/16) (91/8):=
  slice37_21canr0_cover
def slice37_22canr0:Plan:=⟨(91/8),(741/64),2,10,6,2,7,8,0,98941561,12140533,921024038,1000000000,3521977777536,(1042720723679/139069973040463872),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_22canr0_ok68 : Valid slice37_22canr0 ∧ Priced slice37_22canr0 :=
  tested68_sound slice37_22canr0 (by decide +kernel) (fastPoints68 slice37_22canr0 ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_22canr0_cover:Covers 6 2 7 8 0 (91/8) (741/64):=
  cover_leaf slice37_22canr0 slice37_22canr0_ok68.1 slice37_22canr0_ok68.2
theorem slice37_22can_cover:Covers 6 2 7 8 0 (91/8) (741/64):=
  slice37_22canr0_cover
def slice37_23canr0:Plan:=⟨(741/64),(377/32),2,10,6,2,7,8,0,98515577,12353525,917555018,1000000000,3521977777536,(2076975266581/277092337119657984),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_23canr0_ok68 : Valid slice37_23canr0 ∧ Priced slice37_23canr0 :=
  tested68_sound slice37_23canr0 (by decide +kernel) (fastPoints68 slice37_23canr0 ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_23canr0_cover:Covers 6 2 7 8 0 (741/64) (377/32):=
  cover_leaf slice37_23canr0 slice37_23canr0_ok68.1 slice37_23canr0_ok68.2
theorem slice37_23can_cover:Covers 6 2 7 8 0 (741/64) (377/32):=
  slice37_23canr0_cover
def slice37_24canr0:Plan:=⟨(377/32),(12),2,10,6,2,7,8,0,98056827,12582900,914112031,1000000000,3521977777536,(1184505645457/157744337063510016),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_24canr0_ok68 : Valid slice37_24canr0 ∧ Priced slice37_24canr0 :=
  tested68_sound slice37_24canr0 (by decide +kernel) (fastPoints68 slice37_24canr0 ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_24canr0_cover:Covers 6 2 7 8 0 (377/32) (12):=
  cover_leaf slice37_24canr0 slice37_24canr0_ok68.1 slice37_24canr0_ok68.2
theorem slice37_24can_cover:Covers 6 2 7 8 0 (377/32) (12/1):=
  by simpa using slice37_24canr0_cover
def slice37_25canr0:Plan:=⟨(12),(391/32),2,10,6,2,7,8,0,97598075,12812276,914112031,1000000000,3521977777536,(1182168271249/157744337063510016),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_25canr0_ok68 : Valid slice37_25canr0 ∧ Priced slice37_25canr0 :=
  tested68_sound slice37_25canr0 (by decide +kernel) (fastPoints68 slice37_25canr0 ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_25canr0_cover:Covers 6 2 7 8 0 (12) (391/32):=
  cover_leaf slice37_25canr0 slice37_25canr0_ok68.1 slice37_25canr0_ok68.2
theorem slice37_25can_cover:Covers 6 2 7 8 0 (12/1) (391/32):=
  by simpa using slice37_25canr0_cover
def slice37_26canr0:Plan:=⟨(391/32),(199/16),2,10,6,2,7,8,0,97139323,13041652,910694787,1000000000,3521977777536,(228920379121/30557846303145984),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_26canr0_ok68 : Valid slice37_26canr0 ∧ Priced slice37_26canr0 :=
  tested68_sound slice37_26canr0 (by decide +kernel) (fastPoints68 slice37_26canr0 ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_26canr0_cover:Covers 6 2 7 8 0 (391/32) (199/16):=
  cover_leaf slice37_26canr0 slice37_26canr0_ok68.1 slice37_26canr0_ok68.2
theorem slice37_26can_cover:Covers 6 2 7 8 0 (391/32) (199/16):=
  slice37_26canr0_cover
def slice37_27canr0:Plan:=⟨(199/16),(405/32),2,10,6,2,7,8,0,96680571,13271028,907302997,1000000000,3521977777536,(685426398419/91332110148698112),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_27canr0_ok68 : Valid slice37_27canr0 ∧ Priced slice37_27canr0 :=
  tested68_sound slice37_27canr0 (by decide +kernel) (fastPoints68 slice37_27canr0 ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_27canr0_cover:Covers 6 2 7 8 0 (199/16) (405/32):=
  cover_leaf slice37_27canr0 slice37_27canr0_ok68.1 slice37_27canr0_ok68.2
theorem slice37_27can_cover:Covers 6 2 7 8 0 (199/16) (405/32):=
  slice37_27canr0_cover
def slice37_28canr0:Plan:=⟨(405/32),(103/8),2,10,6,2,7,8,0,96221819,13500404,903936378,1000000000,3521977777536,(2730575327431/363972860735127552),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_28canr0_ok68 : Valid slice37_28canr0 ∧ Priced slice37_28canr0 :=
  tested68_sound slice37_28canr0 (by decide +kernel) (fastPoints68 slice37_28canr0 ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_28canr0_cover:Covers 6 2 7 8 0 (405/32) (103/8):=
  cover_leaf slice37_28canr0 slice37_28canr0_ok68.1 slice37_28canr0_ok68.2
theorem slice37_28can_cover:Covers 6 2 7 8 0 (405/32) (103/8):=
  slice37_28canr0_cover
def slice37_29canr0:Plan:=⟨(103/8),(1663/128),1,8,6,2,7,8,0,77530829,13623284,1038852373,1000000000,2317749996544,(4079623525277/1254891647083216896),⟨68359375,7595487,7595487,0,0,77256945,0,9657119⟩⟩
private theorem slice37_29canr0_ok68 : Valid slice37_29canr0 ∧ Priced slice37_29canr0 :=
  tested68_sound slice37_29canr0 (by decide +kernel) (fastPoints68 slice37_29canr0 ⟨0,0,77256945,0,0⟩ ⟨7595487,0,77256945,0,0⟩ (by decide +kernel))
theorem slice37_29canr0_cover:Covers 6 2 7 8 0 (103/8) (1663/128):=
  cover_leaf slice37_29canr0 slice37_29canr0_ok68.1 slice37_29canr0_ok68.2
def slice37_29canr1:Plan:=⟨(1663/128),(839/64),1,8,6,2,7,8,0,77407950,13746163,1034441107,1000000000,2317749996544,(2038472965889/624781508091052032),⟨68359375,7595487,7595487,0,0,77256945,0,9657119⟩⟩
private theorem slice37_29canr1_ok68 : Valid slice37_29canr1 ∧ Priced slice37_29canr1 :=
  tested68_sound slice37_29canr1 (by decide +kernel) (fastPoints68 slice37_29canr1 ⟨0,0,77256945,0,0⟩ ⟨7595487,0,77256945,0,0⟩ (by decide +kernel))
theorem slice37_29canr1_cover:Covers 6 2 7 8 0 (1663/128) (839/64):=
  cover_leaf slice37_29canr1 slice37_29canr1_ok68.1 slice37_29canr1_ok68.2
theorem slice37_29can_cover:Covers 6 2 7 8 0 (103/8) (839/64):=
  (join slice37_29canr0_cover slice37_29canr1_cover)
def slice37_30canr0:Plan:=⟨(839/64),(1979/100),0,6,6,2,7,8,0,70902719,20751300,881051893,1000000000,1807199997696,(271124052699/118252783328559104),⟨101562501,11284723,11284723,0,0,156944445,0,19618056⟩⟩
private theorem slice37_30canr0_ok68 : Valid slice37_30canr0 ∧ Priced slice37_30canr0 :=
  tested68_sound slice37_30canr0 (by decide +kernel) (fastPoints68 slice37_30canr0 ⟨0,0,156944445,0,0⟩ ⟨11284723,0,156944445,0,0⟩ (by decide +kernel))
theorem slice37_30canr0_cover:Covers 6 2 7 8 0 (839/64) (1979/100):=
  cover_leaf slice37_30canr0 slice37_30canr0_ok68.1 slice37_30canr0_ok68.2
theorem slice37_30can_cover:Covers 6 2 7 8 0 (839/64) (1979/100):=
  slice37_30canr0_cover
theorem coverX37_cover:Covers 6 2 7 8 0 (81/10) (1979/100):= (join (join (join (join slice37_0can_cover (join slice37_1can_cover slice37_2can_cover)) (join (join slice37_3can_cover slice37_4can_cover) (join slice37_5can_cover slice37_6can_cover))) (join (join (join slice37_7can_cover slice37_8can_cover) (join slice37_9can_cover slice37_10can_cover)) (join (join slice37_11can_cover slice37_12can_cover) (join slice37_13can_cover slice37_14can_cover)))) (join (join (join (join slice37_15can_cover slice37_16can_cover) (join slice37_17can_cover slice37_18can_cover)) (join (join slice37_19can_cover slice37_20can_cover) (join slice37_21can_cover slice37_22can_cover))) (join (join (join slice37_23can_cover slice37_24can_cover) (join slice37_25can_cover slice37_26can_cover)) (join (join slice37_27can_cover slice37_28can_cover) (join slice37_29can_cover slice37_30can_cover)))))
