import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option Elab.async false

set_option linter.all false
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
def slice36_0can:Plan:=⟨(403/50),(81/10),2,10,6,2,6,8,0,106229151,8493458,972316943,1000000000,3475000000000,(2922429878101/391506512956096512),⟨195312501,0,43402778,0,0,0,43402778,5425348⟩⟩
private theorem slice36_0can_ok68 : Valid slice36_0can ∧ Priced slice36_0can :=
  tested68_sound slice36_0can (by decide +kernel) (fastPoints68 slice36_0can ⟨0,0,0,43402778,0⟩ ⟨43402778,0,0,6,0⟩ (by decide +kernel))
theorem slice36_0can_cover:Covers 6 2 6 8 0 (403/50) (81/10):=
  cover_leaf slice36_0can slice36_0can_ok68.1 slice36_0can_ok68.2
theorem coverX36_cover:Covers 6 2 6 8 0 (403/50) (81/10):= slice36_0can_cover
def slice37_0can:Plan:=⟨(81/10),(4207/512),2,8,6,2,7,8,0,94167731,8615928,1065931779,1000000000,2827000000000,(279768522029/53650103092641792),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_0can_ok68 : Valid slice37_0can ∧ Priced slice37_0can :=
  tested68_sound slice37_0can (by decide +kernel) (fastPoints68 slice37_0can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_0can_cover:Covers 6 2 7 8 0 (81/10) (4207/512):=
  cover_leaf slice37_0can slice37_0can_ok68.1 slice37_0can_ok68.2
def slice37_1can:Plan:=⟨(4207/512),(4267/512),2,8,6,2,7,8,0,93921971,8738808,1065931779,1000000000,2827000000000,(279434508589/53650103092641792),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_1can_ok68 : Valid slice37_1can ∧ Priced slice37_1can :=
  tested68_sound slice37_1can (by decide +kernel) (fastPoints68 slice37_1can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_1can_cover:Covers 6 2 7 8 0 (4207/512) (4267/512):=
  cover_leaf slice37_1can slice37_1can_ok68.1 slice37_1can_ok68.2
def slice37_2can:Plan:=⟨(4267/512),(4327/512),2,8,6,2,7,8,0,93676211,8861688,1061287193,1000000000,2827000000000,(93033498383/17805444474994688),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_2can_ok68 : Valid slice37_2can ∧ Priced slice37_2can :=
  tested68_sound slice37_2can (by decide +kernel) (fastPoints68 slice37_2can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_2can_cover:Covers 6 2 7 8 0 (4267/512) (4327/512):=
  cover_leaf slice37_2can slice37_2can_ok68.1 slice37_2can_ok68.2
def slice37_3can:Plan:=⟨(4327/512),(4385/512),2,8,6,2,7,8,0,93438643,8980472,1061287193,1000000000,2827000000000,(836332846471/160249000274952192),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_3can_ok68 : Valid slice37_3can ∧ Priced slice37_3can :=
  tested68_sound slice37_3can (by decide +kernel) (fastPoints68 slice37_3can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_3can_cover:Covers 6 2 7 8 0 (4327/512) (4385/512):=
  cover_leaf slice37_3can slice37_3can_ok68.1 slice37_3can_ok68.2
def slice37_4can:Plan:=⟨(4385/512),(2221/256),2,8,6,2,7,8,0,93205171,9097208,1056682907,1000000000,2827000000000,(208335303535/39888444092055552),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_4can_ok68 : Valid slice37_4can ∧ Priced slice37_4can :=
  tested68_sound slice37_4can (by decide +kernel) (fastPoints68 slice37_4can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_4can_cover:Covers 6 2 7 8 0 (4385/512) (2221/256):=
  cover_leaf slice37_4can slice37_4can_ok68.1 slice37_4can_ok68.2
def slice37_5can:Plan:=⟨(2221/256),(1125/128),2,10,6,2,7,8,0,104784083,9215992,960810224,1000000000,3521977777536,(8665149269239/1160619887740059648),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_5can_ok68 : Valid slice37_5can ∧ Priced slice37_5can :=
  tested68_sound slice37_5can (by decide +kernel) (fastPoints68 slice37_5can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_5can_cover:Covers 6 2 7 8 0 (2221/256) (1125/128):=
  cover_leaf slice37_5can slice37_5can_ok68.1 slice37_5can_ok68.2
def slice37_6can:Plan:=⟨(1125/128),(1141/128),2,10,6,2,7,8,0,104521939,9347064,960810224,1000000000,3521977777536,(8654534796535/1160619887740059648),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_6can_ok68 : Valid slice37_6can ∧ Priced slice37_6can :=
  tested68_sound slice37_6can (by decide +kernel) (fastPoints68 slice37_6can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_6can_cover:Covers 6 2 7 8 0 (1125/128) (1141/128):=
  cover_leaf slice37_6can slice37_6can_ok68.1 slice37_6can_ok68.2
def slice37_7can:Plan:=⟨(1141/128),(579/64),2,10,6,2,7,8,0,104243413,9486327,957034935,1000000000,3521977777536,(8643257000269/1156059491330949120),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_7can_ok68 : Valid slice37_7can ∧ Priced slice37_7can :=
  tested68_sound slice37_7can (by decide +kernel) (fastPoints68 slice37_7can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_7can_cover:Covers 6 2 7 8 0 (1141/128) (579/64):=
  cover_leaf slice37_7can slice37_7can_ok68.1 slice37_7can_ok68.2
def slice37_8can:Plan:=⟨(579/64),(147/16),2,10,6,2,7,8,0,103948501,9633783,957034935,1000000000,3521977777536,(8631315718477/1156059491330949120),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_8can_ok68 : Valid slice37_8can ∧ Priced slice37_8can :=
  tested68_sound slice37_8can (by decide +kernel) (fastPoints68 slice37_8can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_8can_cover:Covers 6 2 7 8 0 (579/64) (147/16):=
  cover_leaf slice37_8can slice37_8can_ok68.1 slice37_8can_ok68.2
def slice37_9can:Plan:=⟨(147/16),(4781/512),2,10,6,2,7,8,0,103633109,9791479,953289199,1000000000,3521977777536,(477679932947/63974155208359936),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_9can_ok68 : Valid slice37_9can ∧ Priced slice37_9can :=
  tested68_sound slice37_9can (by decide +kernel) (fastPoints68 slice37_9can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_9can_cover:Covers 6 2 7 8 0 (147/16) (4781/512):=
  cover_leaf slice37_9can slice37_9can_ok68.1 slice37_9can_ok68.2
def slice37_10can:Plan:=⟨(4781/512),(2431/256),2,10,6,2,7,8,0,103301333,9957367,949572669,1000000000,3521977777536,(476948366867/63724743102038016),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_10can_ok68 : Valid slice37_10can ∧ Priced slice37_10can :=
  tested68_sound slice37_10can (by decide +kernel) (fastPoints68 slice37_10can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_10can_cover:Covers 6 2 7 8 0 (4781/512) (2431/256):=
  cover_leaf slice37_10can slice37_10can_ok68.1 slice37_10can_ok68.2
def slice37_11can:Plan:=⟨(2431/256),(2473/256),2,10,6,2,7,8,0,102957269,10129399,949572669,1000000000,3521977777536,(11614383067/1554262026878976),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_11can_ok68 : Valid slice37_11can ∧ Priced slice37_11can :=
  tested68_sound slice37_11can (by decide +kernel) (fastPoints68 slice37_11can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_11can_cover:Covers 6 2 7 8 0 (2431/256) (2473/256):=
  cover_leaf slice37_11can slice37_11can_ok68.1 slice37_11can_ok68.2
def slice37_12can:Plan:=⟨(2473/256),(5033/512),2,10,6,2,7,8,0,102600917,10307575,945885005,1000000000,3521977777536,(2845794237113/380863608961105920),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_12can_ok68 : Valid slice37_12can ∧ Priced slice37_12can :=
  tested68_sound slice37_12can (by decide +kernel) (fastPoints68 slice37_12can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_12can_cover:Covers 6 2 7 8 0 (2473/256) (5033/512):=
  cover_leaf slice37_12can slice37_12can_ok68.1 slice37_12can_ok68.2
def slice37_13can:Plan:=⟨(5033/512),(5123/512),2,10,6,2,7,8,0,102232279,10491894,942225872,1000000000,3521977777536,(710255139833/94847561851994112),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_13can_ok68 : Valid slice37_13can ∧ Priced slice37_13can :=
  tested68_sound slice37_13can (by decide +kernel) (fastPoints68 slice37_13can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_13can_cover:Covers 6 2 7 8 0 (5033/512) (5123/512):=
  cover_leaf slice37_13can slice37_13can_ok68.1 slice37_13can_ok68.2
def slice37_14can:Plan:=⟨(5123/512),(2607/256),2,10,6,2,7,8,0,101859543,10678262,942225872,1000000000,3521977777536,(709048453625/94847561851994112),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_14can_ok68 : Valid slice37_14can ∧ Priced slice37_14can :=
  tested68_sound slice37_14can (by decide +kernel) (fastPoints68 slice37_14can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_14can_cover:Covers 6 2 7 8 0 (5123/512) (2607/256):=
  cover_leaf slice37_14can slice37_14can_ok68.1 slice37_14can_ok68.2
def slice37_15can:Plan:=⟨(2607/256),(2653/256),2,10,6,2,7,8,0,101482711,10866678,938594941,1000000000,3521977777536,(33103590613/4428846579843072),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_15can_ok68 : Valid slice37_15can ∧ Priced slice37_15can :=
  tested68_sound slice37_15can (by decide +kernel) (fastPoints68 slice37_15can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_15can_cover:Covers 6 2 7 8 0 (2607/256) (2653/256):=
  cover_leaf slice37_15can slice37_15can_ok68.1 slice37_15can_ok68.2
def slice37_16can:Plan:=⟨(2653/256),(5399/512),2,10,6,2,7,8,0,101101783,11057142,934991886,1000000000,3521977777792,(33046951381/4411845233344512),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_16can_ok68 : Valid slice37_16can ∧ Priced slice37_16can :=
  tested68_sound slice37_16can (by decide +kernel) (fastPoints68 slice37_16can ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_16can_cover:Covers 6 2 7 8 0 (2653/256) (5399/512):=
  cover_leaf slice37_16can slice37_16can_ok68.1 slice37_16can_ok68.2
def slice37_17can:Plan:=⟨(5399/512),(5491/512),2,10,6,2,7,8,0,100724951,11245558,934991886,1000000000,3521977777792,(32990921173/4411845233344512),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_17can_ok68 : Valid slice37_17can ∧ Priced slice37_17can :=
  tested68_sound slice37_17can (by decide +kernel) (fastPoints68 slice37_17can ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_17can_cover:Covers 6 2 7 8 0 (5399/512) (5491/512):=
  cover_leaf slice37_17can slice37_17can_ok68.1 slice37_17can_ok68.2
def slice37_18can:Plan:=⟨(5491/512),(2791/256),2,10,6,2,7,8,0,100352215,11431926,931416388,1000000000,3521977777792,(1051569677387/140639165346742272),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_18can_ok68 : Valid slice37_18can ∧ Priced slice37_18can :=
  tested68_sound slice37_18can (by decide +kernel) (fastPoints68 slice37_18can ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_18can_cover:Covers 6 2 7 8 0 (5491/512) (2791/256):=
  cover_leaf slice37_18can slice37_18can_ok68.1 slice37_18can_ok68.2
def slice37_19can:Plan:=⟨(2791/256),(5673/512),2,10,6,2,7,8,0,99979481,11618293,927868132,1000000000,3521977777536,(1049834600617/140103396630724608),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_19can_ok68 : Valid slice37_19can ∧ Priced slice37_19can :=
  tested68_sound slice37_19can (by decide +kernel) (fastPoints68 slice37_19can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_19can_cover:Covers 6 2 7 8 0 (2791/256) (5673/512):=
  cover_leaf slice37_19can slice37_19can_ok68.1 slice37_19can_ok68.2
def slice37_20can:Plan:=⟨(5673/512),(5769/512),2,10,6,2,7,8,0,99586265,11814901,924346808,1000000000,3521977777536,(95059993565/12688335864594432),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_20can_ok68 : Valid slice37_20can ∧ Priced slice37_20can :=
  tested68_sound slice37_20can (by decide +kernel) (fastPoints68 slice37_20can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_20can_cover:Covers 6 2 7 8 0 (5673/512) (5769/512):=
  cover_leaf slice37_20can slice37_20can_ok68.1 slice37_20can_ok68.2
def slice37_21can:Plan:=⟨(5769/512),(5871/512),2,10,6,2,7,8,0,99168473,12023797,924346808,1000000000,3521977777536,(1043755215487/139571694510538752),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_21can_ok68 : Valid slice37_21can ∧ Priced slice37_21can :=
  tested68_sound slice37_21can (by decide +kernel) (fastPoints68 slice37_21can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_21can_cover:Covers 6 2 7 8 0 (5769/512) (5871/512):=
  cover_leaf slice37_21can slice37_21can_ok68.1 slice37_21can_ok68.2
def slice37_22can:Plan:=⟨(5871/512),(5977/512),2,10,6,2,7,8,0,98734297,12240885,920852110,1000000000,3521977777536,(1041775807103/139044012781731840),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_22can_ok68 : Valid slice37_22can ∧ Priced slice37_22can :=
  tested68_sound slice37_22can (by decide +kernel) (fastPoints68 slice37_22can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_22can_cover:Covers 6 2 7 8 0 (5871/512) (5977/512):=
  cover_leaf slice37_22can slice37_22can_ok68.1 slice37_22can_ok68.2
def slice37_23can:Plan:=⟨(5977/512),(6087/512),2,10,6,2,7,8,0,98283737,12466165,917383738,1000000000,3521977777536,(2074908094201/277040612291641344),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_23can_ok68 : Valid slice37_23can ∧ Priced slice37_23can :=
  tested68_sound slice37_23can (by decide +kernel) (fastPoints68 slice37_23can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_23can_cover:Covers 6 2 7 8 0 (5977/512) (6087/512):=
  cover_leaf slice37_23can slice37_23can_ok68.1 slice37_23can_ok68.2
def slice37_24can:Plan:=⟨(6087/512),(775/64),2,10,6,2,7,8,0,97820891,12697588,913941394,1000000000,3521977777536,(8283124742791/1104004236850495488),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_24can_ok68 : Valid slice37_24can ∧ Priced slice37_24can :=
  tested68_sound slice37_24can (by decide +kernel) (fastPoints68 slice37_24can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_24can_cover:Covers 6 2 7 8 0 (6087/512) (775/64):=
  cover_leaf slice37_24can slice37_24can_ok68.1 slice37_24can_ok68.2
def slice37_25can:Plan:=⟨(775/64),(3157/256),2,10,6,2,7,8,0,97353947,12931060,910524788,1000000000,3521977777536,(687385585891/91656426249781248),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_25can_ok68 : Valid slice37_25can ∧ Priced slice37_25can :=
  tested68_sound slice37_25can (by decide +kernel) (fastPoints68 slice37_25can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_25can_cover:Covers 6 2 7 8 0 (775/64) (3157/256):=
  cover_leaf slice37_25can slice37_25can_ok68.1 slice37_25can_ok68.2
def slice37_26can:Plan:=⟨(3157/256),(1607/128),2,10,6,2,7,8,0,96887003,13164532,907133631,1000000000,3521977777536,(686027012323/91315061208907776),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_26can_ok68 : Valid slice37_26can ∧ Priced slice37_26can :=
  tested68_sound slice37_26can (by decide +kernel) (fastPoints68 slice37_26can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_26can_cover:Covers 6 2 7 8 0 (3157/256) (1607/128):=
  cover_leaf slice37_26can slice37_26can_ok68.1 slice37_26can_ok68.2
def slice37_27can:Plan:=⟨(1607/128),(1635/128),2,10,6,2,7,8,0,96428251,13393908,903767641,1000000000,3521977777536,(390417641633/51986416892116992),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_27can_ok68 : Valid slice37_27can ∧ Priced slice37_27can :=
  tested68_sound slice37_27can (by decide +kernel) (fastPoints68 slice37_27can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_27can_cover:Covers 6 2 7 8 0 (1607/128) (1635/128):=
  cover_leaf slice37_27can slice37_27can_ok68.1 slice37_27can_ok68.2
def slice37_28can:Plan:=⟨(1635/128),(6651/512),2,10,6,2,7,8,0,95973595,13621236,903767641,1000000000,3521977777536,(389678825633/51986416892116992),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_28can_ok68 : Valid slice37_28can ∧ Priced slice37_28can :=
  tested68_sound slice37_28can (by decide +kernel) (fastPoints68 slice37_28can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_28can_cover:Covers 6 2 7 8 0 (1635/128) (6651/512):=
  cover_leaf slice37_28can slice37_28can_ok68.1 slice37_28can_ok68.2
def slice37_29can:Plan:=⟨(6651/512),(3389/256),1,8,6,2,7,8,0,77267902,13881331,1029874864,1000000000,2317749996544,(2036947107917/622023589666750464),⟨68359375,7595487,7595487,0,0,77256945,0,9657119⟩⟩
private theorem slice37_29can_ok68 : Valid slice37_29can ∧ Priced slice37_29can :=
  tested68_sound slice37_29can (by decide +kernel) (fastPoints68 slice37_29can ⟨0,0,77256945,0,0⟩ ⟨7595487,0,77256945,0,0⟩ (by decide +kernel))
theorem slice37_29can_cover:Covers 6 2 7 8 0 (6651/512) (3389/256):=
  cover_leaf slice37_29can slice37_29can_ok68.1 slice37_29can_ok68.2
def slice37_30can:Plan:=⟨(3389/256),(1979/100),0,6,6,2,7,8,0,70898879,20751300,880887428,1000000000,1807199997696,(271116248539/118230709209923584),⟨101562501,11284723,11284723,0,0,156944445,0,19618056⟩⟩
private theorem slice37_30can_ok68 : Valid slice37_30can ∧ Priced slice37_30can :=
  tested68_sound slice37_30can (by decide +kernel) (fastPoints68 slice37_30can ⟨0,0,156944445,0,0⟩ ⟨11284723,0,156944445,0,0⟩ (by decide +kernel))
theorem slice37_30can_cover:Covers 6 2 7 8 0 (3389/256) (1979/100):=
  cover_leaf slice37_30can slice37_30can_ok68.1 slice37_30can_ok68.2
theorem coverX37_cover:Covers 6 2 7 8 0 (81/10) (1979/100):= (join (join (join (join slice37_0can_cover (join slice37_1can_cover slice37_2can_cover)) (join (join slice37_3can_cover slice37_4can_cover) (join slice37_5can_cover slice37_6can_cover))) (join (join (join slice37_7can_cover slice37_8can_cover) (join slice37_9can_cover slice37_10can_cover)) (join (join slice37_11can_cover slice37_12can_cover) (join slice37_13can_cover slice37_14can_cover)))) (join (join (join (join slice37_15can_cover slice37_16can_cover) (join slice37_17can_cover slice37_18can_cover)) (join (join slice37_19can_cover slice37_20can_cover) (join slice37_21can_cover slice37_22can_cover))) (join (join (join slice37_23can_cover slice37_24can_cover) (join slice37_25can_cover slice37_26can_cover)) (join (join slice37_27can_cover slice37_28can_cover) (join slice37_29can_cover slice37_30can_cover)))))
