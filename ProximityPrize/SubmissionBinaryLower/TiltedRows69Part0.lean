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
def slice0_0can:Plan:=⟨(8388598/1048575),(2083/256),2,10,6,6,7,8,0,106158707,8531960,972498479,1000000000,3439285725696,(8764319186933/1174738827013521408),⟨237475198,42534722,67336310,0,427636558,427636558,0,3100198⟩⟩
private theorem slice0_0can_ok68 : Valid slice0_0can ∧ Priced slice0_0can :=
  tested68_sound slice0_0can (by decide +kernel) (fastPoints68 slice0_0can ⟨0,0,427636558,0,402834974⟩ ⟨67336310,0,427636554,0,427636558⟩ (by decide +kernel))
theorem slice0_0can_cover:Covers 6 6 7 8 0 (8388598/1048575) (2083/256):=
  cover_leaf slice0_0can slice0_0can_ok68.1 slice0_0can_ok68.2
def slice0_1can:Plan:=⟨(2083/256),(4237/512),2,10,6,6,7,8,0,105867891,8677368,968631683,1000000000,3439285727424,(242521604141/32501885940269056),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_1can_ok68 : Valid slice0_1can ∧ Priced slice0_1can :=
  tested68_sound slice0_1can (by decide +kernel) (fastPoints68 slice0_1can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_1can_cover:Covers 6 6 7 8 0 (2083/256) (4237/512):=
  cover_leaf slice0_1can slice0_1can_ok68.1 slice0_1can_ok68.2
def slice0_2can:Plan:=⟨(4237/512),(4313/512),2,10,6,6,7,8,0,105556595,8833016,968631683,1000000000,3439285727424,(2179476414869/292516973462421504),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_2can_ok68 : Valid slice0_2can ∧ Priced slice0_2can :=
  tested68_sound slice0_2can (by decide +kernel) (fastPoints68 slice0_2can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_2can_cover:Covers 6 6 7 8 0 (4237/512) (4313/512):=
  cover_leaf slice0_2can slice0_2can_ok68.1 slice0_2can_ok68.2
def slice0_3can:Plan:=⟨(4313/512),(549/64),2,10,6,6,7,8,0,105233011,8994808,964795514,1000000000,3439285727424,(2176131365269/291358489215762432),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_3can_ok68 : Valid slice0_3can ∧ Priced slice0_3can :=
  tested68_sound slice0_3can (by decide +kernel) (fastPoints68 slice0_3can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_3can_cover:Covers 6 6 7 8 0 (4313/512) (549/64):=
  cover_leaf slice0_3can slice0_3can_ok68.1 slice0_3can_ok68.2
def slice0_4can:Plan:=⟨(549/64),(2239/256),2,10,6,6,7,8,0,104880755,9170936,960989612,1000000000,3439285725696,(2172489918869/290209145297043456),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_4can_ok68 : Valid slice0_4can ∧ Priced slice0_4can :=
  tested68_sound slice0_4can (by decide +kernel) (fastPoints68 slice0_4can ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_4can_cover:Covers 6 6 7 8 0 (549/64) (2239/256):=
  cover_leaf slice0_4can slice0_4can_ok68.1 slice0_4can_ok68.2
def slice0_5can:Plan:=⟨(2239/256),(89/10),2,10,6,6,7,8,0,104557991,9332318,960989612,1000000000,3439285727424,(8655994578067/1160836581188173824),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_5can_ok68 : Valid slice0_5can ∧ Priced slice0_5can :=
  tested68_sound slice0_5can (by decide +kernel) (fastPoints68 slice0_5can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_5can_cover:Covers 6 6 7 8 0 (2239/256) (89/10):=
  cover_leaf slice0_5can slice0_5can_ok68.1 slice0_5can_ok68.2
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):= (join (join slice0_0can_cover (join slice0_1can_cover slice0_2can_cover)) (join slice0_3can_cover (join slice0_4can_cover slice0_5can_cover)))
def slice1_0can:Plan:=⟨(11534323/1048575),(1433/128),2,10,8,4,10,11,0,99744377,11739125,928041370,1000000000,3525033455552,(1048740191497/140129554692833280),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_0can_ok68 : Valid slice1_0can ∧ Priced slice1_0can :=
  tested68_sound slice1_0can (by decide +kernel) (fastPoints68 slice1_0can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_0can_cover:Covers 8 4 10 11 0 (11534323/1048575) (1433/128):=
  cover_leaf slice1_0can slice1_0can_ok68.1 slice1_0can_ok68.2
def slice1_1can:Plan:=⟨(1433/128),(2919/256),2,10,8,4,10,11,0,99310201,11956213,924519388,1000000000,3525033455552,(1044401353439/139597753217974272),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_1can_ok68 : Valid slice1_1can ∧ Priced slice1_1can :=
  tested68_sound slice1_1can (by decide +kernel) (fastPoints68 slice1_1can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_1can_cover:Covers 8 4 10 11 0 (1433/128) (2919/256):=
  cover_leaf slice1_1can slice1_1can_ok68.1 slice1_1can_ok68.2
def slice1_2can:Plan:=⟨(2919/256),(2877/250),2,10,8,4,10,11,0,99088623,12067002,921024038,1000000000,3525033455552,(347797059779/46356657680154624),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_2can_ok68 : Valid slice1_2can ∧ Priced slice1_2can :=
  tested68_sound slice1_2can (by decide +kernel) (fastPoints68 slice1_2can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_2can_cover:Covers 8 4 10 11 0 (2919/256) (2877/250):=
  cover_leaf slice1_2can slice1_2can_ok68.1 slice1_2can_ok68.2
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):= (join slice1_0can_cover (join slice1_1can_cover slice1_2can_cover))
def slice2_0can:Plan:=⟨(10485748/1048575),(2635/256),1,10,8,8,9,10,1,86269723,10792950,1061485340,10000000000,25313333333056,(491332451905/128223135576096768),⟨5358796296,570023148,1938657407,0,2180705376,1477580376,0,66550926⟩⟩
private theorem slice2_0can_ok68 : Valid slice2_0can ∧ Priced slice2_0can :=
  tested68_sound slice2_0can (by decide +kernel) (fastPoints68 slice2_0can ⟨0,0,1477580376,0,812071116⟩ ⟨1938657407,0,1477580376,0,2180705375⟩ (by decide +kernel))
theorem slice2_0can_cover:Covers 8 8 9 10 1 (10485748/1048575) (2635/256):=
  cover_leaf slice2_0can slice2_0can_ok68.1 slice2_0can_ok68.2
def slice2_1can:Plan:=⟨(2635/256),(2679/256),2,8,8,8,9,10,1,89459159,10973174,1025730018,1000000000,2809857156096,(6504179419855/1239040373016231936),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_1can_ok68 : Valid slice2_1can ∧ Priced slice2_1can :=
  tested68_sound slice2_1can (by decide +kernel) (fastPoints68 slice2_1can ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_1can_cover:Covers 8 8 9 10 1 (2635/256) (2679/256):=
  cover_leaf slice2_1can slice2_1can_ok68.1 slice2_1can_ok68.2
def slice2_2can:Plan:=⟨(2679/256),(85/8),2,8,8,8,9,10,1,89123287,11141110,1025730018,1000000000,2809857156096,(1619824041467/309760093254057984),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_2can_ok68 : Valid slice2_2can ∧ Priced slice2_2can :=
  tested68_sound slice2_2can (by decide +kernel) (fastPoints68 slice2_2can ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_2can_cover:Covers 8 8 9 10 1 (2679/256) (85/8):=
  cover_leaf slice2_2can slice2_2can_ok68.1 slice2_2can_ok68.2
def slice2_3can:Plan:=⟨(85/8),(5525/512),2,10,8,8,9,10,1,100592247,11315190,931590288,10000000000,35203827160320,(350895675449/46888474455834624),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_3can_ok68 : Valid slice2_3can ∧ Priced slice2_3can :=
  tested68_sound slice2_3can (by decide +kernel) (fastPoints68 slice2_3can ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_3can_cover:Covers 8 8 9 10 1 (85/8) (5525/512):=
  cover_leaf slice2_3can slice2_3can_ok68.1 slice2_3can_ok68.2
def slice2_4can:Plan:=⟨(5525/512),(5617/512),2,10,8,8,9,10,1,100215415,11503606,931590288,10000000000,35203827160320,(1050932873387/140665423367503872),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_4can_ok68 : Valid slice2_4can ∧ Priced slice2_4can :=
  tested68_sound slice2_4can (by decide +kernel) (fastPoints68 slice2_4can ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_4can_cover:Covers 8 8 9 10 1 (5525/512) (5617/512):=
  cover_leaf slice2_4can slice2_4can_ok68.1 slice2_4can_ok68.2
def slice2_5can:Plan:=⟨(5617/512),(5715/512),2,10,8,8,9,10,1,99814009,11704309,928041370,10000000000,35203827160320,(1049064328457/140129554692833280),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_5can_ok68 : Valid slice2_5can ∧ Priced slice2_5can :=
  tested68_sound slice2_5can (by decide +kernel) (fastPoints68 slice2_5can ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_5can_cover:Covers 8 8 9 10 1 (5617/512) (5715/512):=
  cover_leaf slice2_5can slice2_5can_ok68.1 slice2_5can_ok68.2
def slice2_6can:Plan:=⟨(5715/512),(1459/128),1,8,8,8,9,10,1,79201996,11952117,1080314362,1000000000,2251333335040,(1380016618721/434992017580228608),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_6can_ok68 : Valid slice2_6can ∧ Priced slice2_6can :=
  tested68_sound slice2_6can (by decide +kernel) (fastPoints68 slice2_6can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_6can_cover:Covers 8 8 9 10 1 (5715/512) (1459/128):=
  cover_leaf slice2_6can slice2_6can_ok68.1 slice2_6can_ok68.2
def slice2_7can:Plan:=⟨(1459/128),(5997/512),1,8,8,8,9,10,1,78872268,12281845,1070817086,1000000000,2251333335040,(72499260859/22693047850500096),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_7can_ok68 : Valid slice2_7can ∧ Priced slice2_7can :=
  tested68_sound slice2_7can (by decide +kernel) (fastPoints68 slice2_7can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_7can_cover:Covers 8 8 9 10 1 (1459/128) (5997/512):=
  cover_leaf slice2_7can slice2_7can_ok68.1 slice2_7can_ok68.2
def slice2_8can:Plan:=⟨(5997/512),(6207/512),1,8,8,8,9,10,1,78442189,12711924,1061485340,1000000000,2251333335040,(411118827221/128223135576096768),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_8can_ok68 : Valid slice2_8can ∧ Priced slice2_8can :=
  tested68_sound slice2_8can (by decide +kernel) (fastPoints68 slice2_8can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_8can_cover:Covers 8 8 9 10 1 (5997/512) (6207/512):=
  cover_leaf slice2_8can slice2_8can_ok68.1 slice2_8can_ok68.2
def slice2_9can:Plan:=⟨(6207/512),(6481/512),1,14,8,8,9,10,1,95606717,13273076,914112031,1000000000,3139333333504,(6482475837743/1104210359444570112),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_9can_ok68 : Valid slice2_9can ∧ Priced slice2_9can :=
  tested68_sound slice2_9can (by decide +kernel) (fastPoints68 slice2_9can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_9can_cover:Covers 8 8 9 10 1 (6207/512) (6481/512):=
  cover_leaf slice2_9can slice2_9can_ok68.1 slice2_9can_ok68.2
def slice2_10can:Plan:=⟨(6481/512),(6835/512),1,14,8,8,9,10,1,94881726,13998067,900594651,1000000000,3139333333504,(357830873887/60437883953086464),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_10can_ok68 : Valid slice2_10can ∧ Priced slice2_10can :=
  tested68_sound slice2_10can (by decide +kernel) (fastPoints68 slice2_10can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_10can_cover:Covers 8 8 9 10 1 (6481/512) (6835/512):=
  cover_leaf slice2_10can slice2_10can_ok68.1 slice2_10can_ok68.2
def slice2_11can:Plan:=⟨(6835/512),(7275/512),1,14,8,8,9,10,1,93980607,14899186,884249907,1000000000,3139333333504,(3197191245019/534069060757880832),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_11can_ok68 : Valid slice2_11can ∧ Priced slice2_11can :=
  tested68_sound slice2_11can (by decide +kernel) (fastPoints68 slice2_11can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_11can_cover:Covers 8 8 9 10 1 (6835/512) (7275/512):=
  cover_leaf slice2_11can slice2_11can_ok68.1 slice2_11can_ok68.2
def slice2_12can:Plan:=⟨(7275/512),(7795/512),1,14,8,8,9,10,1,92915648,15964145,862339270,1000000000,3139333333504,(792941949617/130208869782650880),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_12can_ok68 : Valid slice2_12can ∧ Priced slice2_12can :=
  tested68_sound slice2_12can (by decide +kernel) (fastPoints68 slice2_12can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_12can_cover:Covers 8 8 9 10 1 (7275/512) (7795/512):=
  cover_leaf slice2_12can slice2_12can_ok68.1 slice2_12can_ok68.2
def slice2_13can:Plan:=⟨(7795/512),(4187/256),1,14,8,8,9,10,1,91729857,17149936,844404988,1000000000,3139333333504,(349449853793/56667059500613632),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_13can_ok68 : Valid slice2_13can ∧ Priced slice2_13can :=
  tested68_sound slice2_13can (by decide +kernel) (fastPoints68 slice2_13can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_13can_cover:Covers 8 8 9 10 1 (7795/512) (4187/256):=
  cover_leaf slice2_13can slice2_13can_ok68.1 slice2_13can_ok68.2
def slice2_14can:Plan:=⟨(4187/256),(9011/512),1,10,8,8,9,10,1,78608162,18454511,890716091,1000000000,2609111110656,(2310099810127/537974505121775616),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem slice2_14can_ok68 : Valid slice2_14can ∧ Priced slice2_14can :=
  tested68_sound slice2_14can (by decide +kernel) (fastPoints68 slice2_14can ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem slice2_14can_cover:Covers 8 8 9 10 1 (4187/256) (9011/512):=
  cover_leaf slice2_14can slice2_14can_ok68.1 slice2_14can_ok68.2
def slice2_15can:Plan:=⟨(9011/512),(74448821/4194300),1,8,8,8,9,10,1,72541907,18612206,924519388,1000000000,2251333335040,(1311693004735/372260675247931392),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_15can_ok68 : Valid slice2_15can ∧ Priced slice2_15can :=
  tested68_sound slice2_15can (by decide +kernel) (fastPoints68 slice2_15can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_15can_cover:Covers 8 8 9 10 1 (9011/512) (74448821/4194300):=
  cover_leaf slice2_15can slice2_15can_ok68.1 slice2_15can_ok68.2
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):= (join (join (join (join slice2_0can_cover slice2_1can_cover) (join slice2_2can_cover slice2_3can_cover)) (join (join slice2_4can_cover slice2_5can_cover) (join slice2_6can_cover slice2_7can_cover))) (join (join (join slice2_8can_cover slice2_9can_cover) (join slice2_10can_cover slice2_11can_cover)) (join (join slice2_12can_cover slice2_13can_cover) (join slice2_14can_cover slice2_15can_cover))))
def slice3_0can:Plan:=⟨(9437173/1048575),(1175/128),2,10,6,6,8,9,0,103971445,9625591,957213618,1000000000,3444999999616,(8632244743981/1156275333167579136),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_0can_ok68 : Valid slice3_0can ∧ Priced slice3_0can :=
  tested68_sound slice3_0can (by decide +kernel) (fastPoints68 slice3_0can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_0can_cover:Covers 6 6 8 9 0 (9437173/1048575) (1175/128):=
  cover_leaf slice3_0can slice3_0can_ok68.1 slice3_0can_ok68.2
def slice3_1can:Plan:=⟨(1175/128),(2399/256),2,10,6,6,8,9,0,103570037,9826295,953467182,1000000000,3444999999616,(477540859187/63986099445301248),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_1can_ok68 : Valid slice3_1can ∧ Priced slice3_1can :=
  tested68_sound slice3_1can (by decide +kernel) (fastPoints68 slice3_1can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_1can_cover:Covers 6 6 8 9 0 (1175/128) (2399/256):=
  cover_leaf slice3_1can slice3_1can_ok68.1 slice3_1can_ok68.2
def slice3_2can:Plan:=⟨(2399/256),(19/2),2,10,6,6,8,9,0,103299701,9961463,949749958,1000000000,3444999999616,(476944768307/63736640765427712),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_2can_ok68 : Valid slice3_2can ∧ Priced slice3_2can :=
  tested68_sound slice3_2can (by decide +kernel) (fastPoints68 slice3_2can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_2can_cover:Covers 6 6 8 9 0 (2399/256) (19/2):=
  cover_leaf slice3_2can slice3_2can_ok68.1 slice3_2can_ok68.2
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):= (join slice3_0can_cover (join slice3_1can_cover slice3_2can_cover))
def slice4_0can:Plan:=⟨(10485748/1048575),(163/16),2,10,8,4,8,10,0,101857911,10682358,942401790,1000000000,3524571430400,(709043170229/94865270337699840),⟨300843254,42534722,43154762,0,436140780,0,3173144,62004⟩⟩
private theorem slice4_0can_ok68 : Valid slice4_0can ∧ Priced slice4_0can :=
  tested68_sound slice4_0can (by decide +kernel) (fastPoints68 slice4_0can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,3173144,3173144⟩ (by decide +kernel))
theorem slice4_0can_cover:Covers 8 4 8 10 0 (10485748/1048575) (163/16):=
  cover_leaf slice4_0can slice4_0can_ok68.1 slice4_0can_ok68.2
def slice4_1can:Plan:=⟨(163/16),(5313/512),2,10,8,4,8,10,0,101460599,10881014,938770181,1000000000,3524571430400,(33100302835/4429673465905152),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_1can_ok68 : Valid slice4_1can ∧ Priced slice4_1can :=
  tested68_sound slice4_1can (by decide +kernel) (fastPoints68 slice4_1can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_1can_cover:Covers 8 4 8 10 0 (163/16) (5313/512):=
  cover_leaf slice4_1can slice4_1can_ok68.1 slice4_1can_ok68.2
def slice4_2can:Plan:=⟨(5313/512),(21/2),2,10,8,4,8,10,0,101202551,11010038,935166453,1000000000,3524571430400,(33061934323/4412668943794176),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_2can_ok68 : Valid slice4_2can ∧ Priced slice4_2can :=
  tested68_sound slice4_2can (by decide +kernel) (fastPoints68 slice4_2can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_2can_cover:Covers 8 4 8 10 0 (5313/512) (21/2):=
  cover_leaf slice4_2can slice4_2can_ok68.1 slice4_2can_ok68.2
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):= (join slice4_0can_cover (join slice4_1can_cover slice4_2can_cover))
