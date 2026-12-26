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
def slice0_0can:Plan:=⟨(8388598/1048575),(521/64),2,10,6,6,7,8,0,106157075,8536056,972680015,1000000000,3439285725696,(8764250369573/1174958115158753280),⟨237475198,42534722,67336310,0,427636558,427636558,0,3100198⟩⟩
private theorem slice0_0can_ok68 : Valid slice0_0can ∧ Priced slice0_0can :=
  tested68_sound slice0_0can (by decide +kernel) (fastPoints68 slice0_0can ⟨0,0,427636558,0,402834974⟩ ⟨67336310,0,427636554,0,427636558⟩ (by decide +kernel))
theorem slice0_0can_cover:Covers 6 6 7 8 0 (8388598/1048575) (521/64):=
  cover_leaf slice0_0can slice0_0can_ok68.1 slice0_0can_ok68.2
def slice0_1can:Plan:=⟨(521/64),(4241/512),2,10,6,6,7,8,0,105858067,8685560,968812497,1000000000,3439285727424,(2182592881669/292571577462030336),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_1can_ok68 : Valid slice0_1can ∧ Priced slice0_1can :=
  tested68_sound slice0_1can (by decide +kernel) (fastPoints68 slice0_1can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_1can_cover:Covers 6 6 7 8 0 (521/64) (4241/512):=
  cover_leaf slice0_1can slice0_1can_ok68.1 slice0_1can_ok68.2
def slice0_2can:Plan:=⟨(4241/512),(4319/512),2,10,6,6,7,8,0,105538579,8845304,968812497,1000000000,3439285727424,(2179290174469/292571577462030336),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_2can_ok68 : Valid slice0_2can ∧ Priced slice0_2can :=
  tested68_sound slice0_2can (by decide +kernel) (fastPoints68 slice0_2can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_2can_cover:Covers 6 6 7 8 0 (4241/512) (4319/512):=
  cover_leaf slice0_2can slice0_2can_ok68.1 slice0_2can_ok68.2
def slice0_3can:Plan:=⟨(4319/512),(4401/512),2,10,6,6,7,8,0,105202707,9013240,964975612,1000000000,3439285725696,(725272699223/97137625663537152),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_3can_ok68 : Valid slice0_3can ∧ Priced slice0_3can :=
  tested68_sound slice0_3can (by decide +kernel) (fastPoints68 slice0_3can ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_3can_cover:Covers 6 6 7 8 0 (4319/512) (4401/512):=
  cover_leaf slice0_3can slice0_3can_ok68.1 slice0_3can_ok68.2
def slice0_4can:Plan:=⟨(4401/512),(4489/512),2,10,6,6,7,8,0,104842259,9193464,961168999,1000000000,3439285725696,(8667504873655/1161053273428328448),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_4can_ok68 : Valid slice0_4can ∧ Priced slice0_4can :=
  tested68_sound slice0_4can (by decide +kernel) (fastPoints68 slice0_4can ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_4can_cover:Covers 6 6 7 8 0 (4401/512) (4489/512):=
  cover_leaf slice0_4can slice0_4can_ok68.1 slice0_4can_ok68.2
def slice0_5can:Plan:=⟨(4489/512),(89/10),2,10,6,6,7,8,0,104564551,9332318,961168999,1000000000,3439285727424,(1236608599861/165864753346904064),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_5can_ok68 : Valid slice0_5can ∧ Priced slice0_5can :=
  tested68_sound slice0_5can (by decide +kernel) (fastPoints68 slice0_5can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_5can_cover:Covers 6 6 7 8 0 (4489/512) (89/10):=
  cover_leaf slice0_5can slice0_5can_ok68.1 slice0_5can_ok68.2
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):= (join (join slice0_0can_cover (join slice0_1can_cover slice0_2can_cover)) (join slice0_3can_cover (join slice0_4can_cover slice0_5can_cover)))
def slice1_0can:Plan:=⟨(11534323/1048575),(5733/512),2,10,8,4,10,11,0,99746841,11741173,928214607,1000000000,3525033455552,(349583887139/46718570867982336),⟨3819444,0,636574,0,2630471,461720209,0,57870⟩⟩
private theorem slice1_0can_ok68 : Valid slice1_0can ∧ Priced slice1_0can :=
  tested68_sound slice1_0can (by decide +kernel) (fastPoints68 slice1_0can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_0can_cover:Covers 8 4 10 11 0 (11534323/1048575) (5733/512):=
  cover_leaf slice1_0can slice1_0can_ok68.1 slice1_0can_ok68.2
def slice1_1can:Plan:=⟨(5733/512),(365/32),2,10,8,4,10,11,0,99308569,11960309,924691968,1000000000,3525033455552,(1044393913151/139623811925409792),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_1can_ok68 : Valid slice1_1can ∧ Priced slice1_1can :=
  tested68_sound slice1_1can (by decide +kernel) (fastPoints68 slice1_1can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_1can_cover:Covers 8 4 10 11 0 (5733/512) (365/32):=
  cover_leaf slice1_1can slice1_1can_ok68.1 slice1_1can_ok68.2
def slice1_2can:Plan:=⟨(365/32),(2877/250),2,10,8,4,10,11,0,99095183,12067002,921195965,1000000000,3525033455552,(1043421086377/139095933148200960),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_2can_ok68 : Valid slice1_2can ∧ Priced slice1_2can :=
  tested68_sound slice1_2can (by decide +kernel) (fastPoints68 slice1_2can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_2can_cover:Covers 8 4 10 11 0 (365/32) (2877/250):=
  cover_leaf slice1_2can slice1_2can_ok68.1 slice1_2can_ok68.2
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):= (join slice1_0can_cover (join slice1_1can_cover slice1_2can_cover))
def slice2_0can:Plan:=⟨(10485748/1048575),(5273/512),1,10,8,8,9,10,1,86268779,10799094,1061683487,10000000000,25313333333056,(2456649216277/641235354661158912),⟨5358796296,570023148,1938657407,0,2180705376,1477580376,0,66550926⟩⟩
private theorem slice2_0can_ok68 : Valid slice2_0can ∧ Priced slice2_0can :=
  tested68_sound slice2_0can (by decide +kernel) (fastPoints68 slice2_0can ⟨0,0,1477580376,0,812071116⟩ ⟨1938657407,0,1477580376,0,2180705375⟩ (by decide +kernel))
theorem slice2_0can_cover:Covers 8 8 9 10 1 (10485748/1048575) (5273/512):=
  cover_leaf slice2_0can slice2_0can_ok68.1 slice2_0can_ok68.2
def slice2_1can:Plan:=⟨(5273/512),(2681/256),2,8,8,8,9,10,1,89448695,10981366,1025921490,1000000000,2809857156096,(1300773712115/247854332689514496),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_1can_ok68 : Valid slice2_1can ∧ Priced slice2_1can :=
  tested68_sound slice2_1can (by decide +kernel) (fastPoints68 slice2_1can ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_1can_cover:Covers 8 8 9 10 1 (5273/512) (2681/256):=
  cover_leaf slice2_1can slice2_1can_ok68.1 slice2_1can_ok68.2
def slice2_2can:Plan:=⟨(2681/256),(5445/512),2,8,8,8,9,10,1,89108727,11151350,1021619929,1000000000,2809857156096,(1619718401387/308518887937277952),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_2can_ok68 : Valid slice2_2can ∧ Priced slice2_2can :=
  tested68_sound slice2_2can (by decide +kernel) (fastPoints68 slice2_2can ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_2can_cover:Covers 8 8 9 10 1 (2681/256) (5445/512):=
  cover_leaf slice2_2can slice2_2can_ok68.1 slice2_2can_ok68.2
def slice2_3can:Plan:=⟨(5445/512),(1383/128),2,10,8,8,9,10,1,100570135,11329526,931764188,10000000000,35203827160320,(1052584094987/140691681388265472),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_3can_ok68 : Valid slice2_3can ∧ Priced slice2_3can :=
  tested68_sound slice2_3can (by decide +kernel) (fastPoints68 slice2_3can ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_3can_cover:Covers 8 8 9 10 1 (5445/512) (1383/128):=
  cover_leaf slice2_3can slice2_3can_ok68.1 slice2_3can_ok68.2
def slice2_4can:Plan:=⟨(1383/128),(2813/256),2,10,8,8,9,10,1,100185111,11522038,931764188,10000000000,35203827160320,(116754645363/15632409043140608),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_4can_ok68 : Valid slice2_4can ∧ Priced slice2_4can :=
  tested68_sound slice2_4can (by decide +kernel) (fastPoints68 slice2_4can ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_4can_cover:Covers 8 8 9 10 1 (1383/128) (2813/256):=
  cover_leaf slice2_4can slice2_4can_ok68.1 slice2_4can_ok68.2
def slice2_5can:Plan:=⟨(2813/256),(2863/256),2,10,8,8,9,10,1,99775513,11726837,928214607,10000000000,35203827160320,(1048885129577/140155712603947008),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_5can_ok68 : Valid slice2_5can ∧ Priced slice2_5can :=
  tested68_sound slice2_5can (by decide +kernel) (fastPoints68 slice2_5can ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_5can_cover:Covers 8 8 9 10 1 (2813/256) (2863/256):=
  cover_leaf slice2_5can slice2_5can_ok68.1 slice2_5can_ok68.2
def slice2_6can:Plan:=⟨(2863/256),(5853/512),1,8,8,8,9,10,1,79172060,11986933,1080516024,1000000000,2251333335040,(459928953307/145024405808873472),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_6can_ok68 : Valid slice2_6can ∧ Priced slice2_6can :=
  tested68_sound slice2_6can (by decide +kernel) (fastPoints68 slice2_6can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_6can_cover:Covers 8 8 9 10 1 (2863/256) (5853/512):=
  cover_leaf slice2_6can slice2_6can_ok68.1 slice2_6can_ok68.2
def slice2_7can:Plan:=⟨(5853/512),(6021/512),1,8,8,8,9,10,1,78827996,12330997,1071016975,1000000000,2251333335040,(459048722907/143749465033932800),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_7can_ok68 : Valid slice2_7can ∧ Priced slice2_7can :=
  tested68_sound slice2_7can (by decide +kernel) (fastPoints68 slice2_7can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_7can_cover:Covers 8 8 9 10 1 (5853/512) (6021/512):=
  cover_leaf slice2_7can slice2_7can_ok68.1 slice2_7can_ok68.2
def slice2_8can:Plan:=⟨(6021/512),(6241/512),1,8,8,8,9,10,1,78377437,12781556,1057077481,1000000000,2251333335040,(2054868201433/638453420189024256),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_8can_ok68 : Valid slice2_8can ∧ Priced slice2_8can :=
  tested68_sound slice2_8can (by decide +kernel) (fastPoints68 slice2_8can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_8can_cover:Covers 8 8 9 10 1 (6021/512) (6241/512):=
  cover_leaf slice2_8can slice2_8can_ok68.1 slice2_8can_ok68.2
def slice2_9can:Plan:=⟨(6241/512),(51/4),1,14,8,8,9,10,1,95516301,13369332,910864786,1000000000,3139333333504,(6479390391743/1100287818829135872),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_9can_ok68 : Valid slice2_9can ∧ Priced slice2_9can :=
  tested68_sound slice2_9can (by decide +kernel) (fastPoints68 slice2_9can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_9can_cover:Covers 8 8 9 10 1 (6241/512) (51/4):=
  cover_leaf slice2_9can slice2_9can_ok68.1 slice2_9can_ok68.2
def slice2_10can:Plan:=⟨(51/4),(6897/512),1,14,8,8,9,10,1,94760590,14125043,897445036,1000000000,3139333333504,(357606166607/60226516868399104),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_10can_ok68 : Valid slice2_10can ∧ Priced slice2_10can :=
  tested68_sound slice2_10can (by decide +kernel) (fastPoints68 slice2_10can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_10can_cover:Covers 8 8 9 10 1 (51/4) (6897/512):=
  cover_leaf slice2_10can slice2_10can_ok68.1 slice2_10can_ok68.2
def slice2_11can:Plan:=⟨(6897/512),(7353/512),1,14,8,8,9,10,1,93826703,15058930,881216359,1000000000,3139333333504,(3194681186207/532236859116355584),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_11can_ok68 : Valid slice2_11can ∧ Priced slice2_11can :=
  tested68_sound slice2_11can (by decide +kernel) (fastPoints68 slice2_11can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_11can_cover:Covers 8 8 9 10 1 (6897/512) (7353/512):=
  cover_leaf slice2_11can slice2_11can_ok68.1 slice2_11can_ok68.2
def slice2_12can:Plan:=⟨(7353/512),(7887/512),1,14,8,8,9,10,1,92733072,16152561,859457911,1000000000,3139333333504,(60939532909/9982599933984768),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_12can_ok68 : Valid slice2_12can ∧ Priced slice2_12can :=
  tested68_sound slice2_12can (by decide +kernel) (fastPoints68 slice2_12can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_12can_cover:Covers 8 8 9 10 1 (7353/512) (7887/512):=
  cover_leaf slice2_12can slice2_12can_ok68.1 slice2_12can_ok68.2
def slice2_13can:Plan:=⟨(7887/512),(8475/512),1,14,8,8,9,10,1,91528849,17356784,841645295,1000000000,3139333333504,(1047306128851/169445578915184640),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_13can_ok68 : Valid slice2_13can ∧ Priced slice2_13can :=
  tested68_sound slice2_13can (by decide +kernel) (fastPoints68 slice2_13can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_13can_cover:Covers 8 8 9 10 1 (7887/512) (8475/512):=
  cover_leaf slice2_13can slice2_13can_ok68.1 slice2_13can_ok68.2
def slice2_14can:Plan:=⟨(8475/512),(74448821/4194300),1,10,8,8,9,10,1,78455667,18612206,887636885,1000000000,2609111110656,(769463395993/178704908990545920),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem slice2_14can_ok68 : Valid slice2_14can ∧ Priced slice2_14can :=
  tested68_sound slice2_14can (by decide +kernel) (fastPoints68 slice2_14can ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem slice2_14can_cover:Covers 8 8 9 10 1 (8475/512) (74448821/4194300):=
  cover_leaf slice2_14can slice2_14can_ok68.1 slice2_14can_ok68.2
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):= (join (join (join slice2_0can_cover (join slice2_1can_cover slice2_2can_cover)) (join (join slice2_3can_cover slice2_4can_cover) (join slice2_5can_cover slice2_6can_cover))) (join (join (join slice2_7can_cover slice2_8can_cover) (join slice2_9can_cover slice2_10can_cover)) (join (join slice2_11can_cover slice2_12can_cover) (join slice2_13can_cover slice2_14can_cover))))
def slice3_0can:Plan:=⟨(9437173/1048575),(2351/256),2,10,6,6,8,9,0,103969813,9629687,957392301,1000000000,3444999999616,(8632178662669/1156491175004209152),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_0can_ok68 : Valid slice3_0can ∧ Priced slice3_0can :=
  tested68_sound slice3_0can (by decide +kernel) (fastPoints68 slice3_0can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_0can_cover:Covers 6 6 8 9 0 (9437173/1048575) (2351/256):=
  cover_leaf slice3_0can slice3_0can_ok68.1 slice3_0can_ok68.2
def slice3_1can:Plan:=⟨(2351/256),(2401/256),2,10,6,6,8,9,0,103560213,9834487,953645165,1000000000,3444999999616,(477519197267/63998043682242560),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_1can_ok68 : Valid slice3_1can ∧ Priced slice3_1can :=
  tested68_sound slice3_1can (by decide +kernel) (fastPoints68 slice3_1can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_1can_cover:Covers 6 6 8 9 0 (2351/256) (2401/256):=
  cover_leaf slice3_1can slice3_1can_ok68.1 slice3_1can_ok68.2
def slice3_2can:Plan:=⟨(2401/256),(19/2),2,10,6,6,8,9,0,103306261,9961463,949927247,1000000000,3444999999616,(476959233107/63748538428817408),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_2can_ok68 : Valid slice3_2can ∧ Priced slice3_2can :=
  tested68_sound slice3_2can (by decide +kernel) (fastPoints68 slice3_2can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_2can_cover:Covers 6 6 8 9 0 (2401/256) (19/2):=
  cover_leaf slice3_2can slice3_2can_ok68.1 slice3_2can_ok68.2
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):= (join slice3_0can_cover (join slice3_1can_cover slice3_2can_cover))
def slice4_0can:Plan:=⟨(10485748/1048575),(2609/256),2,10,8,4,8,10,0,101856279,10686454,942577708,1000000000,3524571430400,(709037886833/94882978823405568),⟨300843254,42534722,43154762,0,436140780,0,3173144,62004⟩⟩
private theorem slice4_0can_ok68 : Valid slice4_0can ∧ Priced slice4_0can :=
  tested68_sound slice4_0can (by decide +kernel) (fastPoints68 slice4_0can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,3173144,3173144⟩ (by decide +kernel))
theorem slice4_0can_cover:Covers 8 4 8 10 0 (10485748/1048575) (2609/256):=
  cover_leaf slice4_0can slice4_0can_ok68.1 slice4_0can_ok68.2
def slice4_1can:Plan:=⟨(2609/256),(5317/512),2,10,8,4,8,10,0,101450775,10889206,938945420,1000000000,3524571430400,(33098842129/4430500347248640),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_1can_ok68 : Valid slice4_1can ∧ Priced slice4_1can :=
  tested68_sound slice4_1can (by decide +kernel) (fastPoints68 slice4_1can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_1can_cover:Covers 8 4 8 10 0 (2609/256) (5317/512):=
  cover_leaf slice4_1can slice4_1can_ok68.1 slice4_1can_ok68.2
def slice4_2can:Plan:=⟨(5317/512),(21/2),2,10,8,4,8,10,0,101209111,11010038,935341020,1000000000,3524571430400,(33062909713/4413492654243840),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_2can_ok68 : Valid slice4_2can ∧ Priced slice4_2can :=
  tested68_sound slice4_2can (by decide +kernel) (fastPoints68 slice4_2can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_2can_cover:Covers 8 4 8 10 0 (5317/512) (21/2):=
  cover_leaf slice4_2can slice4_2can_ok68.1 slice4_2can_ok68.2
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):= (join slice4_0can_cover (join slice4_1can_cover slice4_2can_cover))
