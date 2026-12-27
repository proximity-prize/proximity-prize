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
def slice0_0canr0:Plan:=⟨(8388598/1048575),(1083177847/134217600),2,10,6,6,7,8,0,106297973,8462327,972498479,1000000000,3439285725696,(2192547921497/293684706753380352),⟨237475198,42534722,67336310,0,427636558,427636558,0,3100198⟩⟩
private theorem slice0_0canr0_ok68 : Valid slice0_0canr0 ∧ Priced slice0_0canr0 :=
  tested68_sound slice0_0canr0 (by decide +kernel) (fastPoints68 slice0_0canr0 ⟨0,0,427636558,0,402834974⟩ ⟨67336310,0,427636554,0,427636558⟩ (by decide +kernel))
theorem slice0_0canr0_cover:Covers 6 6 7 8 0 (8388598/1048575) (1083177847/134217600):=
  cover_leaf slice0_0canr0 slice0_0canr0_ok68.1 slice0_0canr0_ok68.2
def slice0_0canr1:Plan:=⟨(1083177847/134217600),(521/64),2,10,6,6,7,8,0,106150515,8536056,972498479,1000000000,3439285727424,(973774861197/130526536334835712),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_0canr1_ok68 : Valid slice0_0canr1 ∧ Priced slice0_0canr1 :=
  tested68_sound slice0_0canr1 (by decide +kernel) (fastPoints68 slice0_0canr1 ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_0canr1_cover:Covers 6 6 7 8 0 (1083177847/134217600) (521/64):=
  cover_leaf slice0_0canr1 slice0_0canr1_ok68.1 slice0_0canr1_ok68.2
theorem slice0_0can_cover:Covers 6 6 7 8 0 (8388598/1048575) (521/64):=
  (join slice0_0canr0_cover slice0_0canr1_cover)
def slice0_1canr0:Plan:=⟨(521/64),(8409/1024),2,10,6,6,7,8,0,106001011,8610808,972498479,1000000000,3439285727424,(8757669540853/1174738827013521408),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_1canr0_ok68 : Valid slice0_1canr0 ∧ Priced slice0_1canr0 :=
  tested68_sound slice0_1canr0 (by decide +kernel) (fastPoints68 slice0_1canr0 ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_1canr0_cover:Covers 6 6 7 8 0 (521/64) (8409/1024):=
  cover_leaf slice0_1canr0 slice0_1canr0_ok68.1 slice0_1canr0_ok68.2
def slice0_1canr1:Plan:=⟨(8409/1024),(4241/512),2,10,6,6,7,8,0,105851507,8685560,968631683,1000000000,3439285727424,(2182525067669/292516973462421504),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_1canr1_ok68 : Valid slice0_1canr1 ∧ Priced slice0_1canr1 :=
  tested68_sound slice0_1canr1 (by decide +kernel) (fastPoints68 slice0_1canr1 ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_1canr1_cover:Covers 6 6 7 8 0 (8409/1024) (4241/512):=
  cover_leaf slice0_1canr1 slice0_1canr1_ok68.1 slice0_1canr1_ok68.2
theorem slice0_1can_cover:Covers 6 6 7 8 0 (521/64) (4241/512):=
  (join slice0_1canr0_cover slice0_1canr1_cover)
def slice0_2canr0:Plan:=⟨(4241/512),(535/64),2,10,6,6,7,8,0,105691763,8765432,968631683,1000000000,3439285727424,(2180873714069/292516973462421504),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_2canr0_ok68 : Valid slice0_2canr0 ∧ Priced slice0_2canr0 :=
  tested68_sound slice0_2canr0 (by decide +kernel) (fastPoints68 slice0_2canr0 ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_2canr0_cover:Covers 6 6 7 8 0 (4241/512) (535/64):=
  cover_leaf slice0_2canr0 slice0_2canr0_ok68.1 slice0_2canr0_ok68.2
def slice0_2canr1:Plan:=⟨(535/64),(4319/512),2,10,6,6,7,8,0,105532019,8845304,968631683,1000000000,3439285727424,(2179222360469/292516973462421504),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_2canr1_ok68 : Valid slice0_2canr1 ∧ Priced slice0_2canr1 :=
  tested68_sound slice0_2canr1 (by decide +kernel) (fastPoints68 slice0_2canr1 ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_2canr1_cover:Covers 6 6 7 8 0 (535/64) (4319/512):=
  cover_leaf slice0_2canr1 slice0_2canr1_ok68.1 slice0_2canr1_ok68.2
theorem slice0_2can_cover:Covers 6 6 7 8 0 (4241/512) (4319/512):=
  (join slice0_2canr0_cover slice0_2canr1_cover)
def slice0_3canr0:Plan:=⟨(4319/512),(545/64),2,10,6,6,7,8,0,105364083,8929272,964795514,1000000000,3439285725696,(725828774023/97119496405254144),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_3canr0_ok68 : Valid slice0_3canr0 ∧ Priced slice0_3canr0 :=
  tested68_sound slice0_3canr0 (by decide +kernel) (fastPoints68 slice0_3canr0 ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_3canr0_cover:Covers 6 6 7 8 0 (4319/512) (545/64):=
  cover_leaf slice0_3canr0 slice0_3canr0_ok68.1 slice0_3canr0_ok68.2
def slice0_3canr1:Plan:=⟨(545/64),(4401/512),2,10,6,6,7,8,0,105196147,9013240,964795514,1000000000,3439285725696,(2175750283669/291358489215762432),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_3canr1_ok68 : Valid slice0_3canr1 ∧ Priced slice0_3canr1 :=
  tested68_sound slice0_3canr1 (by decide +kernel) (fastPoints68 slice0_3canr1 ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_3canr1_cover:Covers 6 6 7 8 0 (545/64) (4401/512):=
  cover_leaf slice0_3canr1 slice0_3canr1_ok68.1 slice0_3canr1_ok68.2
theorem slice0_3can_cover:Covers 6 6 7 8 0 (4319/512) (4401/512):=
  (join slice0_3canr0_cover slice0_3canr1_cover)
def slice0_4canr0:Plan:=⟨(4401/512),(4445/512),2,10,6,6,7,8,0,105015923,9103352,964795514,1000000000,3439285725696,(2173887218069/291358489215762432),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_4canr0_ok68 : Valid slice0_4canr0 ∧ Priced slice0_4canr0 :=
  tested68_sound slice0_4canr0 (by decide +kernel) (fastPoints68 slice0_4canr0 ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_4canr0_cover:Covers 6 6 7 8 0 (4401/512) (4445/512):=
  cover_leaf slice0_4canr0 slice0_4canr0_ok68.1 slice0_4canr0_ok68.2
def slice0_4canr1:Plan:=⟨(4445/512),(4489/512),2,10,6,6,7,8,0,104835699,9193464,960989612,1000000000,3439285725696,(8667239252695/1160836581188173824),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_4canr1_ok68 : Valid slice0_4canr1 ∧ Priced slice0_4canr1 :=
  tested68_sound slice0_4canr1 (by decide +kernel) (fastPoints68 slice0_4canr1 ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_4canr1_cover:Covers 6 6 7 8 0 (4445/512) (4489/512):=
  cover_leaf slice0_4canr1 slice0_4canr1_ok68.1 slice0_4canr1_ok68.2
theorem slice0_4can_cover:Covers 6 6 7 8 0 (4401/512) (4489/512):=
  (join slice0_4canr0_cover slice0_4canr1_cover)
def slice0_5canr0:Plan:=⟨(4489/512),(89/10),2,10,6,6,7,8,0,104557991,9332318,960989612,1000000000,3439285727424,(8655994578067/1160836581188173824),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_5canr0_ok68 : Valid slice0_5canr0 ∧ Priced slice0_5canr0 :=
  tested68_sound slice0_5canr0 (by decide +kernel) (fastPoints68 slice0_5canr0 ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_5canr0_cover:Covers 6 6 7 8 0 (4489/512) (89/10):=
  cover_leaf slice0_5canr0 slice0_5canr0_ok68.1 slice0_5canr0_ok68.2
theorem slice0_5can_cover:Covers 6 6 7 8 0 (4489/512) (89/10):=
  slice0_5canr0_cover
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):= (join (join slice0_0can_cover (join slice0_1can_cover slice0_2can_cover)) (join slice0_3can_cover (join slice0_4can_cover slice0_5can_cover)))
def slice1_0canr0:Plan:=⟨(11534323/1048575),(11917053851/1073740800),2,10,8,4,10,11,0,99947131,11637748,928041370,1000000000,3525033455552,(1049684011367/140129554692833280),⟨3819444,0,636574,0,2630471,461720209,0,57870⟩⟩
private theorem slice1_0canr0_ok68 : Valid slice1_0canr0 ∧ Priced slice1_0canr0 :=
  tested68_sound slice1_0canr0 (by decide +kernel) (fastPoints68 slice1_0canr0 ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_0canr0_cover:Covers 8 4 10 11 0 (11534323/1048575) (11917053851/1073740800):=
  cover_leaf slice1_0canr0 slice1_0canr0_ok68.1 slice1_0canr0_ok68.2
def slice1_0canr1:Plan:=⟨(11917053851/1073740800),(5733/512),2,10,8,4,10,11,0,99740281,11741173,928041370,1000000000,3525033455552,(1048721124617/140129554692833280),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_0canr1_ok68 : Valid slice1_0canr1 ∧ Priced slice1_0canr1 :=
  tested68_sound slice1_0canr1 (by decide +kernel) (fastPoints68 slice1_0canr1 ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_0canr1_cover:Covers 8 4 10 11 0 (11917053851/1073740800) (5733/512):=
  cover_leaf slice1_0canr1 slice1_0canr1_ok68.1 slice1_0canr1_ok68.2
theorem slice1_0can_cover:Covers 8 4 10 11 0 (11534323/1048575) (5733/512):=
  (join slice1_0canr0_cover slice1_0canr1_cover)
def slice1_1canr0:Plan:=⟨(5733/512),(11573/1024),2,10,8,4,10,11,0,99521145,11850741,924519388,1000000000,3525033455552,(348454349045/46532584405991424),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_1canr0_ok68 : Valid slice1_1canr0 ∧ Priced slice1_1canr0 :=
  tested68_sound slice1_1canr0 (by decide +kernel) (fastPoints68 slice1_1canr0 ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_1canr0_cover:Covers 8 4 10 11 0 (5733/512) (11573/1024):=
  cover_leaf slice1_1canr0 slice1_1canr0_ok68.1 slice1_1canr0_ok68.2
def slice1_1canr1:Plan:=⟨(11573/1024),(365/32),2,10,8,4,10,11,0,99302009,11960309,924519388,1000000000,3525033455552,(1044364006111/139597753217974272),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_1canr1_ok68 : Valid slice1_1canr1 ∧ Priced slice1_1canr1 :=
  tested68_sound slice1_1canr1 (by decide +kernel) (fastPoints68 slice1_1canr1 ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_1canr1_cover:Covers 8 4 10 11 0 (11573/1024) (365/32):=
  cover_leaf slice1_1canr1 slice1_1canr1_ok68.1 slice1_1canr1_ok68.2
theorem slice1_1can_cover:Covers 8 4 10 11 0 (5733/512) (365/32):=
  (join slice1_1canr0_cover slice1_1canr1_cover)
def slice1_2canr0:Plan:=⟨(365/32),(2877/250),2,10,8,4,10,11,0,99088623,12067002,921024038,1000000000,3525033455552,(347797059779/46356657680154624),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_2canr0_ok68 : Valid slice1_2canr0 ∧ Priced slice1_2canr0 :=
  tested68_sound slice1_2canr0 (by decide +kernel) (fastPoints68 slice1_2canr0 ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_2canr0_cover:Covers 8 4 10 11 0 (365/32) (2877/250):=
  cover_leaf slice1_2canr0 slice1_2canr0_ok68.1 slice1_2canr0_ok68.2
theorem slice1_2can_cover:Covers 8 4 10 11 0 (365/32) (2877/250):=
  slice1_2canr0_cover
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):= (join slice1_0can_cover (join slice1_1can_cover slice1_2can_cover))
def slice2_0canr0:Plan:=⟨(10485748/1048575),(10897838951/1073740800),1,10,8,8,9,10,1,86420252,10642421,1061485340,10000000000,25313333333056,(2458742119579/641115677880483840),⟨5358796296,570023148,1938657407,0,2180705376,1477580376,0,66550926⟩⟩
private theorem slice2_0canr0_ok68 : Valid slice2_0canr0 ∧ Priced slice2_0canr0 :=
  tested68_sound slice2_0canr0 (by decide +kernel) (fastPoints68 slice2_0canr0 ⟨0,0,1477580376,0,812071116⟩ ⟨1938657407,0,1477580376,0,2180705375⟩ (by decide +kernel))
theorem slice2_0canr0_cover:Covers 8 8 9 10 1 (10485748/1048575) (10897838951/1073740800):=
  cover_leaf slice2_0canr0 slice2_0canr0_ok68.1 slice2_0canr0_ok68.2
def slice2_0canr1:Plan:=⟨(10897838951/1073740800),(5273/512),2,8,8,8,9,10,1,89807319,10799094,1030067146,1000000000,2809857156096,(6514522383055/1244279448212078592),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_0canr1_ok68 : Valid slice2_0canr1 ∧ Priced slice2_0canr1 :=
  tested68_sound slice2_0canr1 (by decide +kernel) (fastPoints68 slice2_0canr1 ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_0canr1_cover:Covers 8 8 9 10 1 (10897838951/1073740800) (5273/512):=
  cover_leaf slice2_0canr1 slice2_0canr1_ok68.1 slice2_0canr1_ok68.2
theorem slice2_0can_cover:Covers 8 8 9 10 1 (10485748/1048575) (5273/512):=
  (join slice2_0canr0_cover slice2_0canr1_cover)
def slice2_1canr0:Plan:=⟨(5273/512),(10635/1024),2,8,8,8,9,10,1,89625047,10890230,1025730018,1000000000,2809857156096,(6509107537615/1239040373016231936),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_1canr0_ok68 : Valid slice2_1canr0 ∧ Priced slice2_1canr0 :=
  tested68_sound slice2_1canr0 (by decide +kernel) (fastPoints68 slice2_1canr0 ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_1canr0_cover:Covers 8 8 9 10 1 (5273/512) (10635/1024):=
  cover_leaf slice2_1canr0 slice2_1canr0_ok68.1 slice2_1canr0_ok68.2
def slice2_1canr1:Plan:=⟨(10635/1024),(2681/256),2,8,8,8,9,10,1,89442775,10981366,1025730018,1000000000,2809857156096,(6503692692175/1239040373016231936),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_1canr1_ok68 : Valid slice2_1canr1 ∧ Priced slice2_1canr1 :=
  tested68_sound slice2_1canr1 (by decide +kernel) (fastPoints68 slice2_1canr1 ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_1canr1_cover:Covers 8 8 9 10 1 (10635/1024) (2681/256):=
  cover_leaf slice2_1canr1 slice2_1canr1_ok68.1 slice2_1canr1_ok68.2
theorem slice2_1can_cover:Covers 8 8 9 10 1 (5273/512) (2681/256):=
  (join slice2_1canr0_cover slice2_1canr1_cover)
def slice2_2canr0:Plan:=⟨(2681/256),(10807/1024),2,8,8,8,9,10,1,89272791,11066358,1025730018,1000000000,2809857156096,(6498642892495/1239040373016231936),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_2canr0_ok68 : Valid slice2_2canr0 ∧ Priced slice2_2canr0 :=
  tested68_sound slice2_2canr0 (by decide +kernel) (fastPoints68 slice2_2canr0 ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_2canr0_cover:Covers 8 8 9 10 1 (2681/256) (10807/1024):=
  cover_leaf slice2_2canr0 slice2_2canr0_ok68.1 slice2_2canr0_ok68.2
def slice2_2canr1:Plan:=⟨(10807/1024),(5445/512),2,8,8,8,9,10,1,89102807,11151350,1021429260,1000000000,2809857156096,(1619675448827/308461307827322880),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_2canr1_ok68 : Valid slice2_2canr1 ∧ Priced slice2_2canr1 :=
  tested68_sound slice2_2canr1 (by decide +kernel) (fastPoints68 slice2_2canr1 ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_2canr1_cover:Covers 8 8 9 10 1 (10807/1024) (5445/512):=
  cover_leaf slice2_2canr1 slice2_2canr1_ok68.1 slice2_2canr1_ok68.2
theorem slice2_2can_cover:Covers 8 8 9 10 1 (2681/256) (5445/512):=
  (join slice2_2canr0_cover slice2_2canr1_cover)
def slice2_3canr0:Plan:=⟨(5445/512),(10977/1024),2,10,8,8,9,10,1,100741751,11240438,935166453,10000000000,35203827160320,(32993419123/4412668943794176),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_3canr0_ok68 : Valid slice2_3canr0 ∧ Priced slice2_3canr0 :=
  tested68_sound slice2_3canr0 (by decide +kernel) (fastPoints68 slice2_3canr0 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_3canr0_cover:Covers 8 8 9 10 1 (5445/512) (10977/1024):=
  cover_leaf slice2_3canr0 slice2_3canr0_ok68.1 slice2_3canr0_ok68.2
def slice2_3canr1:Plan:=⟨(10977/1024),(1383/128),2,10,8,8,9,10,1,100563575,11329526,931590288,10000000000,35203827160320,(1052553558187/140665423367503872),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_3canr1_ok68 : Valid slice2_3canr1 ∧ Priced slice2_3canr1 :=
  tested68_sound slice2_3canr1 (by decide +kernel) (fastPoints68 slice2_3canr1 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_3canr1_cover:Covers 8 8 9 10 1 (10977/1024) (1383/128):=
  cover_leaf slice2_3canr1 slice2_3canr1_ok68.1 slice2_3canr1_ok68.2
theorem slice2_3can_cover:Covers 8 8 9 10 1 (5445/512) (1383/128):=
  (join slice2_3canr0_cover slice2_3canr1_cover)
def slice2_4canr0:Plan:=⟨(1383/128),(5579/512),2,10,8,8,9,10,1,100371063,11425782,931590288,10000000000,35203827160320,(350552471609/46888474455834624),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_4canr0_ok68 : Valid slice2_4canr0 ∧ Priced slice2_4canr0 :=
  tested68_sound slice2_4canr0 (by decide +kernel) (fastPoints68 slice2_4canr0 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_4canr0_cover:Covers 8 8 9 10 1 (1383/128) (5579/512):=
  cover_leaf slice2_4canr0 slice2_4canr0_ok68.1 slice2_4canr0_ok68.2
def slice2_4canr1:Plan:=⟨(5579/512),(2813/256),2,10,8,8,9,10,1,100178551,11522038,931590288,10000000000,35203827160320,(1050761271467/140665423367503872),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_4canr1_ok68 : Valid slice2_4canr1 ∧ Priced slice2_4canr1 :=
  tested68_sound slice2_4canr1 (by decide +kernel) (fastPoints68 slice2_4canr1 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_4canr1_cover:Covers 8 8 9 10 1 (5579/512) (2813/256):=
  cover_leaf slice2_4canr1 slice2_4canr1_ok68.1 slice2_4canr1_ok68.2
theorem slice2_4can_cover:Covers 8 8 9 10 1 (1383/128) (2813/256):=
  (join slice2_4canr0_cover slice2_4canr1_cover)
def slice2_5canr0:Plan:=⟨(2813/256),(1419/128),2,10,8,8,9,10,1,99973753,11624437,928041370,10000000000,35203827160320,(1049807936777/140129554692833280),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_5canr0_ok68 : Valid slice2_5canr0 ∧ Priced slice2_5canr0 :=
  tested68_sound slice2_5canr0 (by decide +kernel) (fastPoints68 slice2_5canr0 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_5canr0_cover:Covers 8 8 9 10 1 (2813/256) (1419/128):=
  cover_leaf slice2_5canr0 slice2_5canr0_ok68.1 slice2_5canr0_ok68.2
def slice2_5canr1:Plan:=⟨(1419/128),(2863/256),2,10,8,8,9,10,1,99768953,11726837,928041370,10000000000,35203827160320,(1048854592777/140129554692833280),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_5canr1_ok68 : Valid slice2_5canr1 ∧ Priced slice2_5canr1 :=
  tested68_sound slice2_5canr1 (by decide +kernel) (fastPoints68 slice2_5canr1 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_5canr1_cover:Covers 8 8 9 10 1 (1419/128) (2863/256):=
  cover_leaf slice2_5canr1 slice2_5canr1_ok68.1 slice2_5canr1_ok68.2
theorem slice2_5can_cover:Covers 8 8 9 10 1 (2813/256) (2863/256):=
  (join slice2_5canr0_cover slice2_5canr1_cover)
def slice2_6canr0:Plan:=⟨(2863/256),(11579/1024),1,8,8,8,9,10,1,79297228,11856885,1085126456,1000000000,2251333335040,(1380747524321/436929622551035904),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_6canr0_ok68 : Valid slice2_6canr0 ∧ Priced slice2_6canr0 :=
  tested68_sound slice2_6canr0 (by decide +kernel) (fastPoints68 slice2_6canr0 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_6canr0_cover:Covers 8 8 9 10 1 (2863/256) (11579/1024):=
  cover_leaf slice2_6canr0 slice2_6canr0_ok68.1 slice2_6canr0_ok68.2
def slice2_6canr1:Plan:=⟨(11579/1024),(5853/512),1,8,8,8,9,10,1,79167180,11986933,1080314362,1000000000,2251333335040,(1379749405921/434992017580228608),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_6canr1_ok68 : Valid slice2_6canr1 ∧ Priced slice2_6canr1 :=
  tested68_sound slice2_6canr1 (by decide +kernel) (fastPoints68 slice2_6canr1 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_6canr1_cover:Covers 8 8 9 10 1 (11579/1024) (5853/512):=
  cover_leaf slice2_6canr1 slice2_6canr1_ok68.1 slice2_6canr1_ok68.2
theorem slice2_6can_cover:Covers 8 8 9 10 1 (2863/256) (5853/512):=
  (join slice2_6canr0_cover slice2_6canr1_cover)
def slice2_7canr0:Plan:=⟨(5853/512),(5937/512),1,8,8,8,9,10,1,78995148,12158965,1075544759,1000000000,2251333335040,(1378429060321/433071521745862656),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_7canr0_ok68 : Valid slice2_7canr0 ∧ Priced slice2_7canr0 :=
  tested68_sound slice2_7canr0 (by decide +kernel) (fastPoints68 slice2_7canr0 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_7canr0_cover:Covers 8 8 9 10 1 (5853/512) (5937/512):=
  cover_leaf slice2_7canr0 slice2_7canr0_ok68.1 slice2_7canr0_ok68.2
def slice2_7canr1:Plan:=⟨(5937/512),(6021/512),1,8,8,8,9,10,1,78823116,12330997,1070817086,1000000000,2251333335040,(1377108714721/431167909159501824),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_7canr1_ok68 : Valid slice2_7canr1 ∧ Priced slice2_7canr1 :=
  tested68_sound slice2_7canr1 (by decide +kernel) (fastPoints68 slice2_7canr1 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_7canr1_cover:Covers 8 8 9 10 1 (5937/512) (6021/512):=
  cover_leaf slice2_7canr1 slice2_7canr1_ok68.1 slice2_7canr1_ok68.2
theorem slice2_7can_cover:Covers 8 8 9 10 1 (5853/512) (6021/512):=
  (join slice2_7canr0_cover slice2_7canr1_cover)
def slice2_8canr0:Plan:=⟨(6021/512),(6131/512),1,8,8,8,9,10,1,78597836,12556277,1066130793,1000000000,2251333335040,(2057339095325/643921437542842368),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_8canr0_ok68 : Valid slice2_8canr0 ∧ Priced slice2_8canr0 :=
  tested68_sound slice2_8canr0 (by decide +kernel) (fastPoints68 slice2_8canr0 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_8canr0_cover:Covers 8 8 9 10 1 (6021/512) (6131/512):=
  cover_leaf slice2_8canr0 slice2_8canr0_ok68.1 slice2_8canr0_ok68.2
def slice2_8canr1:Plan:=⟨(6131/512),(6241/512),1,8,8,8,9,10,1,78372557,12781556,1061485340,1000000000,2251333335040,(2054813491753/641115677880483840),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_8canr1_ok68 : Valid slice2_8canr1 ∧ Priced slice2_8canr1 :=
  tested68_sound slice2_8canr1 (by decide +kernel) (fastPoints68 slice2_8canr1 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_8canr1_cover:Covers 8 8 9 10 1 (6131/512) (6241/512):=
  cover_leaf slice2_8canr1 slice2_8canr1_ok68.1 slice2_8canr1_ok68.2
theorem slice2_8can_cover:Covers 8 8 9 10 1 (6021/512) (6241/512):=
  (join slice2_8canr0_cover slice2_8canr1_cover)
def slice2_9canr0:Plan:=⟨(6241/512),(12769/1024),1,14,8,8,9,10,1,95804349,13075444,917555018,1000000000,3139333333504,(6489220029743/1108369348478631936),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_9canr0_ok68 : Valid slice2_9canr0 ∧ Priced slice2_9canr0 :=
  tested68_sound slice2_9canr0 (by decide +kernel) (fastPoints68 slice2_9canr0 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_9canr0_cover:Covers 8 8 9 10 1 (6241/512) (12769/1024):=
  cover_leaf slice2_9canr0 slice2_9canr0_ok68.1 slice2_9canr0_ok68.2
def slice2_9canr1:Plan:=⟨(12769/1024),(51/4),1,14,8,8,9,10,1,95510461,13369332,910694787,1000000000,3139333333504,(6479191101743/1100082466913255424),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_9canr1_ok68 : Valid slice2_9canr1 ∧ Priced slice2_9canr1 :=
  tested68_sound slice2_9canr1 (by decide +kernel) (fastPoints68 slice2_9canr1 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_9canr1_cover:Covers 8 8 9 10 1 (12769/1024) (51/4):=
  cover_leaf slice2_9canr1 slice2_9canr1_ok68.1 slice2_9canr1_ok68.2
theorem slice2_9can_cover:Covers 8 8 9 10 1 (6241/512) (51/4):=
  (join slice2_9canr0_cover slice2_9canr1_cover)
def slice2_10canr0:Plan:=⟨(51/4),(13425/1024),1,14,8,8,9,10,1,95132606,13747187,903936378,1000000000,3139333333504,(119432085429/20220714485284864),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_10canr0_ok68 : Valid slice2_10canr0 ∧ Priced slice2_10canr0 :=
  tested68_sound slice2_10canr0 (by decide +kernel) (fastPoints68 slice2_10canr0 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_10canr0_cover:Covers 8 8 9 10 1 (51/4) (13425/1024):=
  cover_leaf slice2_10canr0 slice2_10canr0_ok68.1 slice2_10canr0_ok68.2
def slice2_10canr1:Plan:=⟨(13425/1024),(6897/512),1,14,8,8,9,10,1,94754750,14125043,897277541,1000000000,3139333333504,(357595333407/60215276469223424),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_10canr1_ok68 : Valid slice2_10canr1 ∧ Priced slice2_10canr1 :=
  tested68_sound slice2_10canr1 (by decide +kernel) (fastPoints68 slice2_10canr1 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_10canr1_cover:Covers 8 8 9 10 1 (13425/1024) (6897/512):=
  cover_leaf slice2_10canr1 slice2_10canr1_ok68.1 slice2_10canr1_ok68.2
theorem slice2_10can_cover:Covers 8 8 9 10 1 (51/4) (6897/512):=
  (join slice2_10canr0_cover slice2_10canr1_cover)
def slice2_11canr0:Plan:=⟨(6897/512),(7125/512),1,14,8,8,9,10,1,94287806,14591987,887471221,1000000000,3139333333504,(3202201431311/536014669266026496),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_11canr0_ok68 : Valid slice2_11canr0 ∧ Priced slice2_11canr0 :=
  tested68_sound slice2_11canr0 (by decide +kernel) (fastPoints68 slice2_11canr0 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_11canr0_cover:Covers 8 8 9 10 1 (6897/512) (7125/512):=
  cover_leaf slice2_11canr0 slice2_11canr0_ok68.1 slice2_11canr0_ok68.2
def slice2_11canr1:Plan:=⟨(7125/512),(7353/512),1,14,8,8,9,10,1,93820863,15058930,881051893,1000000000,3139333333504,(3194585940187/532137524978515968),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_11canr1_ok68 : Valid slice2_11canr1 ∧ Priced slice2_11canr1 :=
  tested68_sound slice2_11canr1 (by decide +kernel) (fastPoints68 slice2_11canr1 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_11canr1_cover:Covers 8 8 9 10 1 (7125/512) (7353/512):=
  cover_leaf slice2_11canr1 slice2_11canr1_ok68.1 slice2_11canr1_ok68.2
theorem slice2_11can_cover:Covers 8 8 9 10 1 (6897/512) (7353/512):=
  (join slice2_11canr0_cover slice2_11canr1_cover)
def slice2_12canr0:Plan:=⟨(7353/512),(1905/128),1,14,8,8,9,10,1,93274047,15605746,871595156,1000000000,3139333333504,(397185532691/65803230885445632),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_12canr0_ok68 : Valid slice2_12canr0 ∧ Priced slice2_12canr0 :=
  tested68_sound slice2_12canr0 (by decide +kernel) (fastPoints68 slice2_12canr0 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_12canr0_cover:Covers 8 8 9 10 1 (7353/512) (1905/128):=
  cover_leaf slice2_12canr0 slice2_12canr0_ok68.1 slice2_12canr0_ok68.2
def slice2_12canr1:Plan:=⟨(1905/128),(7887/512),1,14,8,8,9,10,1,92727232,16152561,859297506,1000000000,3139333333504,(88021182313/14416619866423296),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_12canr1_ok68 : Valid slice2_12canr1 ∧ Priced slice2_12canr1 :=
  tested68_sound slice2_12canr1 (by decide +kernel) (fastPoints68 slice2_12canr1 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_12canr1_cover:Covers 8 8 9 10 1 (1905/128) (7887/512):=
  cover_leaf slice2_12canr1 slice2_12canr1_ok68.1 slice2_12canr1_ok68.2
theorem slice2_12can_cover:Covers 8 8 9 10 1 (7353/512) (7887/512):=
  (join slice2_12canr0_cover slice2_12canr1_cover)
def slice2_13canr0:Plan:=⟨(7887/512),(8181/512),1,14,8,8,9,10,1,92125120,16754673,850299618,1000000000,3139333333504,(1050401371931/171187924270841856),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_13canr0_ok68 : Valid slice2_13canr0 ∧ Priced slice2_13canr0 :=
  tested68_sound slice2_13canr0 (by decide +kernel) (fastPoints68 slice2_13canr0 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_13canr0_cover:Covers 8 8 9 10 1 (7887/512) (8181/512):=
  cover_leaf slice2_13canr0 slice2_13canr0_ok68.1 slice2_13canr0_ok68.2
def slice2_13canr1:Plan:=⟨(8181/512),(8475/512),1,14,8,8,9,10,1,91523009,17356784,841488215,1000000000,3139333333504,(1047275813411/169413954534113280),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_13canr1_ok68 : Valid slice2_13canr1 ∧ Priced slice2_13canr1 :=
  tested68_sound slice2_13canr1 (by decide +kernel) (fastPoints68 slice2_13canr1 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_13canr1_cover:Covers 8 8 9 10 1 (8181/512) (8475/512):=
  cover_leaf slice2_13canr1 slice2_13canr1_ok68.1 slice2_13canr1_ok68.2
theorem slice2_13can_cover:Covers 8 8 9 10 1 (7887/512) (8475/512):=
  (join slice2_13canr0_cover slice2_13canr1_cover)
def slice2_14canr0:Plan:=⟨(8475/512),(74448821/4194300),1,10,8,8,9,10,1,78450467,18612206,887471221,1000000000,2609111110656,(769443963593/178671556422008832),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem slice2_14canr0_ok68 : Valid slice2_14canr0 ∧ Priced slice2_14canr0 :=
  tested68_sound slice2_14canr0 (by decide +kernel) (fastPoints68 slice2_14canr0 ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem slice2_14canr0_cover:Covers 8 8 9 10 1 (8475/512) (74448821/4194300):=
  cover_leaf slice2_14canr0 slice2_14canr0_ok68.1 slice2_14canr0_ok68.2
theorem slice2_14can_cover:Covers 8 8 9 10 1 (8475/512) (74448821/4194300):=
  slice2_14canr0_cover
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):= (join (join (join slice2_0can_cover (join slice2_1can_cover slice2_2can_cover)) (join (join slice2_3can_cover slice2_4can_cover) (join slice2_5can_cover slice2_6can_cover))) (join (join (join slice2_7can_cover slice2_8can_cover) (join slice2_9can_cover slice2_10can_cover)) (join (join slice2_11can_cover slice2_12can_cover) (join slice2_13can_cover slice2_14can_cover))))
def slice3_0canr0:Plan:=⟨(9437173/1048575),(4881116113/536870400),2,10,6,6,8,9,0,104155767,9533430,957213618,1000000000,3444999999616,(8639708126083/1156275333167579136),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_0canr0_ok68 : Valid slice3_0canr0 ∧ Priced slice3_0canr0 :=
  tested68_sound slice3_0canr0 (by decide +kernel) (fastPoints68 slice3_0canr0 ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_0canr0_cover:Covers 6 6 8 9 0 (9437173/1048575) (4881116113/536870400):=
  cover_leaf slice3_0canr0 slice3_0canr0_ok68.1 slice3_0canr0_ok68.2
def slice3_0canr1:Plan:=⟨(4881116113/536870400),(2351/256),2,10,6,6,8,9,0,103963253,9629687,957213618,1000000000,3444999999616,(8631913041709/1156275333167579136),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_0canr1_ok68 : Valid slice3_0canr1 ∧ Priced slice3_0canr1 :=
  tested68_sound slice3_0canr1 (by decide +kernel) (fastPoints68 slice3_0canr1 ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_0canr1_cover:Covers 6 6 8 9 0 (4881116113/536870400) (2351/256):=
  cover_leaf slice3_0canr1 slice3_0canr1_ok68.1 slice3_0canr1_ok68.2
theorem slice3_0can_cover:Covers 6 6 8 9 0 (9437173/1048575) (2351/256):=
  (join slice3_0canr0_cover slice3_0canr1_cover)
def slice3_1canr0:Plan:=⟨(2351/256),(297/32),2,10,6,6,8,9,0,103758453,9732087,953467182,1000000000,3444999999616,(477956316467/63986099445301248),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_1canr0_ok68 : Valid slice3_1canr0 ∧ Priced slice3_1canr0 :=
  tested68_sound slice3_1canr0 (by decide +kernel) (fastPoints68 slice3_1canr0 ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_1canr0_cover:Covers 6 6 8 9 0 (2351/256) (297/32):=
  cover_leaf slice3_1canr0 slice3_1canr0_ok68.1 slice3_1canr0_ok68.2
def slice3_1canr1:Plan:=⟨(297/32),(2401/256),2,10,6,6,8,9,0,103553653,9834487,953467182,1000000000,3444999999616,(477504732467/63986099445301248),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_1canr1_ok68 : Valid slice3_1canr1 ∧ Priced slice3_1canr1 :=
  tested68_sound slice3_1canr1 (by decide +kernel) (fastPoints68 slice3_1canr1 ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_1canr1_cover:Covers 6 6 8 9 0 (297/32) (2401/256):=
  cover_leaf slice3_1canr1 slice3_1canr1_ok68.1 slice3_1canr1_ok68.2
theorem slice3_1can_cover:Covers 6 6 8 9 0 (2351/256) (2401/256):=
  (join slice3_1canr0_cover slice3_1canr1_cover)
def slice3_2canr0:Plan:=⟨(2401/256),(19/2),2,10,6,6,8,9,0,103299701,9961463,949749958,1000000000,3444999999616,(476944768307/63736640765427712),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_2canr0_ok68 : Valid slice3_2canr0 ∧ Priced slice3_2canr0 :=
  tested68_sound slice3_2canr0 (by decide +kernel) (fastPoints68 slice3_2canr0 ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_2canr0_cover:Covers 6 6 8 9 0 (2401/256) (19/2):=
  cover_leaf slice3_2canr0 slice3_2canr0_ok68.1 slice3_2canr0_ok68.2
theorem slice3_2can_cover:Covers 6 6 8 9 0 (2401/256) (19/2):=
  slice3_2canr0_cover
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):= (join slice3_0can_cover (join slice3_1can_cover slice3_2can_cover))
def slice4_0canr0:Plan:=⟨(10485748/1048575),(5420083663/536870400),2,10,8,4,8,10,0,102050425,10586101,942401790,1000000000,3524571430400,(2838665640959/379461081350799360),⟨300843254,42534722,43154762,0,436140780,0,3173144,62004⟩⟩
private theorem slice4_0canr0_ok68 : Valid slice4_0canr0 ∧ Priced slice4_0canr0 :=
  tested68_sound slice4_0canr0 (by decide +kernel) (fastPoints68 slice4_0canr0 ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,3173144,3173144⟩ (by decide +kernel))
theorem slice4_0canr0_cover:Covers 8 4 8 10 0 (10485748/1048575) (5420083663/536870400):=
  cover_leaf slice4_0canr0 slice4_0canr0_ok68.1 slice4_0canr0_ok68.2
def slice4_0canr1:Plan:=⟨(5420083663/536870400),(2609/256),2,10,8,4,8,10,0,101849719,10686454,942401790,1000000000,3524571430400,(709016649653/94865270337699840),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_0canr1_ok68 : Valid slice4_0canr1 ∧ Priced slice4_0canr1 :=
  tested68_sound slice4_0canr1 (by decide +kernel) (fastPoints68 slice4_0canr1 ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_0canr1_cover:Covers 8 4 8 10 0 (5420083663/536870400) (2609/256):=
  cover_leaf slice4_0canr1 slice4_0canr1_ok68.1 slice4_0canr1_ok68.2
theorem slice4_0can_cover:Covers 8 4 8 10 0 (10485748/1048575) (2609/256):=
  (join slice4_0canr0_cover slice4_0canr1_cover)
def slice4_1canr0:Plan:=⟨(2609/256),(10535/1024),2,10,8,4,8,10,0,101646967,10787830,938770181,1000000000,3524571430400,(561491753/75079211286528),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_1canr0_ok68 : Valid slice4_1canr0 ∧ Priced slice4_1canr0 :=
  tested68_sound slice4_1canr0 (by decide +kernel) (fastPoints68 slice4_1canr0 ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_1canr0_cover:Covers 8 4 8 10 0 (2609/256) (10535/1024):=
  cover_leaf slice4_1canr0 slice4_1canr0_ok68.1 slice4_1canr0_ok68.2
def slice4_1canr1:Plan:=⟨(10535/1024),(5317/512),2,10,8,4,8,10,0,101444215,10889206,938770181,1000000000,3524571430400,(33097866739/4429673465905152),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_1canr1_ok68 : Valid slice4_1canr1 ∧ Priced slice4_1canr1 :=
  tested68_sound slice4_1canr1 (by decide +kernel) (fastPoints68 slice4_1canr1 ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_1canr1_cover:Covers 8 4 8 10 0 (10535/1024) (5317/512):=
  cover_leaf slice4_1canr1 slice4_1canr1_ok68.1 slice4_1canr1_ok68.2
theorem slice4_1can_cover:Covers 8 4 8 10 0 (2609/256) (5317/512):=
  (join slice4_1canr0_cover slice4_1canr1_cover)
def slice4_2canr0:Plan:=⟨(5317/512),(21/2),2,10,8,4,8,10,0,101202551,11010038,935166453,1000000000,3524571430400,(33061934323/4412668943794176),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_2canr0_ok68 : Valid slice4_2canr0 ∧ Priced slice4_2canr0 :=
  tested68_sound slice4_2canr0 (by decide +kernel) (fastPoints68 slice4_2canr0 ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_2canr0_cover:Covers 8 4 8 10 0 (5317/512) (21/2):=
  cover_leaf slice4_2canr0 slice4_2canr0_ok68.1 slice4_2canr0_ok68.2
theorem slice4_2can_cover:Covers 8 4 8 10 0 (5317/512) (21/2):=
  slice4_2canr0_cover
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):= (join slice4_0can_cover (join slice4_1can_cover slice4_2can_cover))
