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
def slice36_0can:Plan:=⟨(403/50),(81/10),2,10,6,2,6,8,0,106235711,8493458,972498479,1000000000,3475000000000,(8767566253103/1174738827013521408),⟨195312501,0,43402778,0,0,0,43402778,5425348⟩⟩
private theorem slice36_0can_ok68 : Valid slice36_0can ∧ Priced slice36_0can :=
  tested68_sound slice36_0can (by decide +kernel) (fastPoints68 slice36_0can ⟨0,0,0,43402778,0⟩ ⟨43402778,0,0,6,0⟩ (by decide +kernel))
theorem slice36_0can_cover:Covers 6 2 6 8 0 (403/50) (81/10):=
  cover_leaf slice36_0can slice36_0can_ok68.1 slice36_0can_ok68.2
theorem coverX36_cover:Covers 6 2 6 8 0 (403/50) (81/10):= slice36_0can_cover
def slice37_0can:Plan:=⟨(81/10),(4209/512),2,8,6,2,7,8,0,94165459,8620024,1066130793,1000000000,2827000000000,(839296302433/160980359385710592),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_0can_ok68 : Valid slice37_0can ∧ Priced slice37_0can :=
  tested68_sound slice37_0can (by decide +kernel) (fastPoints68 slice37_0can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_0can_cover:Covers 6 2 7 8 0 (81/10) (4209/512):=
  cover_leaf slice37_0can slice37_0can_ok68.1 slice37_0can_ok68.2
def slice37_1can:Plan:=⟨(4209/512),(4271/512),2,8,6,2,7,8,0,93911507,8747000,1066130793,1000000000,2827000000000,(31046698547/5962235532804096),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_1can_ok68 : Valid slice37_1can ∧ Priced slice37_1can :=
  tested68_sound slice37_1can (by decide +kernel) (fastPoints68 slice37_1can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_1can_cover:Covers 6 2 7 8 0 (4209/512) (4271/512):=
  cover_leaf slice37_1can slice37_1can_ok68.1 slice37_1can_ok68.2
def slice37_2can:Plan:=⟨(4271/512),(1083/128),2,8,6,2,7,8,0,93661651,8871928,1061485340,1000000000,2827000000000,(837242119777/160278919470120960),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_2can_ok68 : Valid slice37_2can ∧ Priced slice37_2can :=
  tested68_sound slice37_2can (by decide +kernel) (fastPoints68 slice37_2can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_2can_cover:Covers 6 2 7 8 0 (4271/512) (1083/128):=
  cover_leaf slice37_2can slice37_2can_ok68.1 slice37_2can_ok68.2
def slice37_3can:Plan:=⟨(1083/128),(549/64),2,8,6,2,7,8,0,93415891,8994808,1061485340,1000000000,2827000000000,(836240079457/160278919470120960),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_3can_ok68 : Valid slice37_3can ∧ Priced slice37_3can :=
  tested68_sound slice37_3can (by decide +kernel) (fastPoints68 slice37_3can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_3can_cover:Covers 6 2 7 8 0 (1083/128) (549/64):=
  cover_leaf slice37_3can slice37_3can_ok68.1 slice37_3can_ok68.2
def slice37_4can:Plan:=⟨(549/64),(4451/512),2,8,6,2,7,8,0,93174227,9115640,1056880194,1000000000,2827000000000,(69434818745/13298630475644928),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_4can_ok68 : Valid slice37_4can ∧ Priced slice37_4can :=
  tested68_sound slice37_4can (by decide +kernel) (fastPoints68 slice37_4can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_4can_cover:Covers 6 2 7 8 0 (549/64) (4451/512):=
  cover_leaf slice37_4can slice37_4can_ok68.1 slice37_4can_ok68.2
def slice37_5can:Plan:=⟨(4451/512),(141/16),2,10,6,2,7,8,0,104741491,9240568,960989612,1000000000,3521977777536,(8663424676567/1160836581188173824),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_5can_ok68 : Valid slice37_5can ∧ Priced slice37_5can :=
  tested68_sound slice37_5can (by decide +kernel) (fastPoints68 slice37_5can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_5can_cover:Covers 6 2 7 8 0 (4451/512) (141/16):=
  cover_leaf slice37_5can slice37_5can_ok68.1 slice37_5can_ok68.2
def slice37_6can:Plan:=⟨(141/16),(2289/256),2,10,6,2,7,8,0,104471155,9375736,960989612,1000000000,3521977777536,(8652478501591/1160836581188173824),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_6can_ok68 : Valid slice37_6can ∧ Priced slice37_6can :=
  tested68_sound slice37_6can (by decide +kernel) (fastPoints68 slice37_6can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_6can_cover:Covers 6 2 7 8 0 (141/16) (2289/256):=
  cover_leaf slice37_6can slice37_6can_ok68.1 slice37_6can_ok68.2
def slice37_7can:Plan:=⟨(2289/256),(4649/512),2,10,6,2,7,8,0,104180341,9521143,957213618,1000000000,3521977777536,(8640703151917/1156275333167579136),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_7can_ok68 : Valid slice37_7can ∧ Priced slice37_7can :=
  tested68_sound slice37_7can (by decide +kernel) (fastPoints68 slice37_7can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_7can_cover:Covers 6 2 7 8 0 (2289/256) (4649/512):=
  cover_leaf slice37_7can slice37_7can_ok68.1 slice37_7can_ok68.2
def slice37_8can:Plan:=⟨(4649/512),(1181/128),2,10,6,2,7,8,0,103873141,9674743,957213618,1000000000,3521977777536,(8628264316717/1156275333167579136),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_8can_ok68 : Valid slice37_8can ∧ Priced slice37_8can :=
  tested68_sound slice37_8can (by decide +kernel) (fastPoints68 slice37_8can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_8can_cover:Covers 6 2 7 8 0 (4649/512) (1181/128):=
  cover_leaf slice37_8can slice37_8can_ok68.1 slice37_8can_ok68.2
def slice37_9can:Plan:=⟨(1181/128),(4803/512),2,10,6,2,7,8,0,103549557,9836535,953467182,1000000000,3521977777536,(477495700787/63986099445301248),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_9can_ok68 : Valid slice37_9can ∧ Priced slice37_9can :=
  tested68_sound slice37_9can (by decide +kernel) (fastPoints68 slice37_9can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_9can_cover:Covers 6 2 7 8 0 (1181/128) (4803/512):=
  cover_leaf slice37_9can slice37_9can_ok68.1 slice37_9can_ok68.2
def slice37_10can:Plan:=⟨(4803/512),(4887/512),2,10,6,2,7,8,0,103205493,10008567,949749958,1000000000,3521977777536,(476737039667/63736640765427712),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_10can_ok68 : Valid slice37_10can ∧ Priced slice37_10can :=
  tested68_sound slice37_10can (by decide +kernel) (fastPoints68 slice37_10can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_10can_cover:Covers 6 2 7 8 0 (4803/512) (4887/512):=
  cover_leaf slice37_10can slice37_10can_ok68.1 slice37_10can_ok68.2
def slice37_11can:Plan:=⟨(4887/512),(4973/512),2,10,6,2,7,8,0,102853237,10184695,949749958,1000000000,3521977777536,(475960315187/63736640765427712),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_11can_ok68 : Valid slice37_11can ∧ Priced slice37_11can :=
  tested68_sound slice37_11can (by decide +kernel) (fastPoints68 slice37_11can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_11can_cover:Covers 6 2 7 8 0 (4887/512) (4973/512):=
  cover_leaf slice37_11can slice37_11can_ok68.1 slice37_11can_ok68.2
def slice37_12can:Plan:=⟨(4973/512),(5063/512),2,10,6,2,7,8,0,102484597,10369015,946061606,1000000000,3521977777536,(2844287951273/380934717916053504),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_12can_ok68 : Valid slice37_12can ∧ Priced slice37_12can :=
  tested68_sound slice37_12can (by decide +kernel) (fastPoints68 slice37_12can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_12can_cover:Covers 6 2 7 8 0 (4973/512) (5063/512):=
  cover_leaf slice37_12can slice37_12can_ok68.1 slice37_12can_ok68.2
def slice37_13can:Plan:=⟨(5063/512),(5155/512),2,10,6,2,7,8,0,102107767,10557430,942401790,1000000000,3521977777536,(709852047797/94865270337699840),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_13can_ok68 : Valid slice37_13can ∧ Priced slice37_13can :=
  tested68_sound slice37_13can (by decide +kernel) (fastPoints68 slice37_13can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_13can_cover:Covers 6 2 7 8 0 (5063/512) (5155/512):=
  cover_leaf slice37_13can slice37_13can_ok68.1 slice37_13can_ok68.2
def slice37_14can:Plan:=⟨(5155/512),(41/4),2,10,6,2,7,8,0,101726839,10747894,938770181,1000000000,3521977777536,(708618841013/94499700605976576),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_14can_ok68 : Valid slice37_14can ∧ Priced slice37_14can :=
  tested68_sound slice37_14can (by decide +kernel) (fastPoints68 slice37_14can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_14can_cover:Covers 6 2 7 8 0 (5155/512) (41/4):=
  cover_leaf slice37_14can slice37_14can_ok68.1 slice37_14can_ok68.2
def slice37_15can:Plan:=⟨(41/4),(2671/256),2,10,6,2,7,8,0,101341815,10940406,938770181,1000000000,3521977777536,(33082641139/4429673465905152),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_15can_ok68 : Valid slice37_15can ∧ Priced slice37_15can :=
  tested68_sound slice37_15can (by decide +kernel) (fastPoints68 slice37_15can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_15can_cover:Covers 6 2 7 8 0 (41/4) (2671/256):=
  cover_leaf slice37_15can slice37_15can_ok68.1 slice37_15can_ok68.2
def slice37_16can:Plan:=⟨(2671/256),(1359/128),2,10,6,2,7,8,0,100956791,11132918,935166453,1000000000,3521977777536,(33025392883/4412668943794176),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_16can_ok68 : Valid slice37_16can ∧ Priced slice37_16can :=
  tested68_sound slice37_16can (by decide +kernel) (fastPoints68 slice37_16can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_16can_cover:Covers 6 2 7 8 0 (2671/256) (1359/128):=
  cover_leaf slice37_16can slice37_16can_ok68.1 slice37_16can_ok68.2
def slice37_17can:Plan:=⟨(1359/128),(5529/512),2,10,6,2,7,8,0,100575863,11323382,931590288,1000000000,3521977777792,(1052610758827/140665423367503872),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_17can_ok68 : Valid slice37_17can ∧ Priced slice37_17can :=
  tested68_sound slice37_17can (by decide +kernel) (fastPoints68 slice37_17can ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_17can_cover:Covers 6 2 7 8 0 (1359/128) (5529/512):=
  cover_leaf slice37_17can slice37_17can_ok68.1 slice37_17can_ok68.2
def slice37_18can:Plan:=⟨(5529/512),(5621/512),2,10,6,2,7,8,0,100199031,11511798,931590288,1000000000,3521977777792,(350285535289/46888474455834624),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_18can_ok68 : Valid slice37_18can ∧ Priced slice37_18can :=
  tested68_sound slice37_18can (by decide +kernel) (fastPoints68 slice37_18can ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_18can_cover:Covers 6 2 7 8 0 (5529/512) (5621/512):=
  cover_leaf slice37_18can slice37_18can_ok68.1 slice37_18can_ok68.2
def slice37_19can:Plan:=⟨(5621/512),(1429/128),2,10,6,2,7,8,0,99809913,11706357,928041370,1000000000,3521977777536,(349681753859/46709851564277760),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_19can_ok68 : Valid slice37_19can ∧ Priced slice37_19can :=
  tested68_sound slice37_19can (by decide +kernel) (fastPoints68 slice37_19can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_19can_cover:Covers 6 2 7 8 0 (5621/512) (1429/128):=
  cover_leaf slice37_19can slice37_19can_ok68.1 slice37_19can_ok68.2
def slice37_20can:Plan:=⟨(1429/128),(5817/512),2,10,6,2,7,8,0,99396217,11913205,924519388,1000000000,3521977777536,(1044793500383/139597753217974272),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_20can_ok68 : Valid slice37_20can ∧ Priced slice37_20can :=
  tested68_sound slice37_20can (by decide +kernel) (fastPoints68 slice37_20can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_20can_cover:Covers 6 2 7 8 0 (1429/128) (5817/512):=
  cover_leaf slice37_20can slice37_20can_ok68.1 slice37_20can_ok68.2
def slice37_21can:Plan:=⟨(5817/512),(5923/512),2,10,6,2,7,8,0,98962041,12130293,921024038,1000000000,3521977777536,(347604697333/46356657680154624),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_21can_ok68 : Valid slice37_21can ∧ Priced slice37_21can :=
  tested68_sound slice37_21can (by decide +kernel) (fastPoints68 slice37_21can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_21can_cover:Covers 6 2 7 8 0 (5817/512) (5923/512):=
  cover_leaf slice37_21can slice37_21can_ok68.1 slice37_21can_ok68.2
def slice37_22can:Plan:=⟨(5923/512),(377/32),2,10,6,2,7,8,0,98515577,12353525,917555018,1000000000,3521977777536,(2076975266581/277092337119657984),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_22can_ok68 : Valid slice37_22can ∧ Priced slice37_22can :=
  tested68_sound slice37_22can (by decide +kernel) (fastPoints68 slice37_22can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_22can_cover:Covers 6 2 7 8 0 (5923/512) (377/32):=
  cover_leaf slice37_22can slice37_22can_ok68.1 slice37_22can_ok68.2
def slice37_23can:Plan:=⟨(377/32),(6145/512),2,10,6,2,7,8,0,98052731,12584948,914112031,1000000000,3521977777536,(8291393432311/1104210359444570112),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_23can_ok68 : Valid slice37_23can ∧ Priced slice37_23can :=
  tested68_sound slice37_23can (by decide +kernel) (fastPoints68 slice37_23can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_23can_cover:Covers 6 2 7 8 0 (377/32) (6145/512):=
  cover_leaf slice37_23can slice37_23can_ok68.1 slice37_23can_ok68.2
def slice37_24can:Plan:=⟨(6145/512),(1565/128),2,10,6,2,7,8,0,97581691,12820468,914112031,1000000000,3521977777536,(8274593555191/1104210359444570112),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_24can_ok68 : Valid slice37_24can ∧ Priced slice37_24can :=
  tested68_sound slice37_24can (by decide +kernel) (fastPoints68 slice37_24can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_24can_cover:Covers 6 2 7 8 0 (6145/512) (1565/128):=
  cover_leaf slice37_24can slice37_24can_ok68.1 slice37_24can_ok68.2
def slice37_25can:Plan:=⟨(1565/128),(797/64),2,10,6,2,7,8,0,97106555,13058036,910694787,1000000000,3521977777536,(686665798867/91673538909437952),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_25can_ok68 : Valid slice37_25can ∧ Priced slice37_25can :=
  tested68_sound slice37_25can (by decide +kernel) (fastPoints68 slice37_25can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_25can_cover:Covers 6 2 7 8 0 (1565/128) (797/64):=
  cover_leaf slice37_25can slice37_25can_ok68.1 slice37_25can_ok68.2
def slice37_26can:Plan:=⟨(797/64),(6491/512),2,10,6,2,7,8,0,96635515,13293556,907302997,1000000000,3521977777536,(228431769329/30444036716232704),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_26can_ok68 : Valid slice37_26can ∧ Priced slice37_26can :=
  tested68_sound slice37_26can (by decide +kernel) (fastPoints68 slice37_26can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_26can_cover:Covers 6 2 7 8 0 (797/64) (6491/512):=
  cover_leaf slice37_26can slice37_26can_ok68.1 slice37_26can_ok68.2
def slice37_27can:Plan:=⟨(6491/512),(6605/512),2,10,6,2,7,8,0,96168571,13527028,903936378,1000000000,3521977777536,(2729969631431/363972860735127552),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_27can_ok68 : Valid slice37_27can ∧ Priced slice37_27can :=
  tested68_sound slice37_27can (by decide +kernel) (fastPoints68 slice37_27can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_27can_cover:Covers 6 2 7 8 0 (6491/512) (6605/512):=
  cover_leaf slice37_27can slice37_27can_ok68.1 slice37_27can_ok68.2
def slice37_28can:Plan:=⟨(6605/512),(6725/512),1,8,6,2,7,8,0,77381326,13772787,1034441107,1000000000,2317749996544,(2038182890753/624781508091052032),⟨68359375,7595487,7595487,0,0,77256945,0,9657119⟩⟩
private theorem slice37_28can_ok68 : Valid slice37_28can ∧ Priced slice37_28can :=
  tested68_sound slice37_28can (by decide +kernel) (fastPoints68 slice37_28can ⟨0,0,77256945,0,0⟩ ⟨7595487,0,77256945,0,0⟩ (by decide +kernel))
theorem slice37_28can_cover:Covers 6 2 7 8 0 (6605/512) (6725/512):=
  cover_leaf slice37_28can slice37_28can_ok68.1 slice37_28can_ok68.2
def slice37_29can:Plan:=⟨(6725/512),(1979/100),0,6,6,2,7,8,0,70902719,20751300,881051893,1000000000,1807199997696,(271124052699/118252783328559104),⟨101562501,11284723,11284723,0,0,156944445,0,19618056⟩⟩
private theorem slice37_29can_ok68 : Valid slice37_29can ∧ Priced slice37_29can :=
  tested68_sound slice37_29can (by decide +kernel) (fastPoints68 slice37_29can ⟨0,0,156944445,0,0⟩ ⟨11284723,0,156944445,0,0⟩ (by decide +kernel))
theorem slice37_29can_cover:Covers 6 2 7 8 0 (6725/512) (1979/100):=
  cover_leaf slice37_29can slice37_29can_ok68.1 slice37_29can_ok68.2
theorem coverX37_cover:Covers 6 2 7 8 0 (81/10) (1979/100):= (join (join (join (join slice37_0can_cover (join slice37_1can_cover slice37_2can_cover)) (join (join slice37_3can_cover slice37_4can_cover) (join slice37_5can_cover slice37_6can_cover))) (join (join (join slice37_7can_cover slice37_8can_cover) (join slice37_9can_cover slice37_10can_cover)) (join (join slice37_11can_cover slice37_12can_cover) (join slice37_13can_cover slice37_14can_cover)))) (join (join (join slice37_15can_cover (join slice37_16can_cover slice37_17can_cover)) (join (join slice37_18can_cover slice37_19can_cover) (join slice37_20can_cover slice37_21can_cover))) (join (join (join slice37_22can_cover slice37_23can_cover) (join slice37_24can_cover slice37_25can_cover)) (join (join slice37_26can_cover slice37_27can_cover) (join slice37_28can_cover slice37_29can_cover)))))
