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
def slice0_0can:Plan:=⟨(8388598/1048575),(1041/128),2,10,6,6,7,8,0,106160339,8527864,972316943,1000000000,3439285725696,(8764388004293/1174519538868289536),⟨237475198,42534722,67336310,0,427636558,427636558,0,3100198⟩⟩
private theorem slice0_0can_ok68 : Valid slice0_0can ∧ Priced slice0_0can :=
  tested68_sound slice0_0can (by decide +kernel) (fastPoints68 slice0_0can ⟨0,0,427636558,0,402834974⟩ ⟨67336310,0,427636554,0,427636558⟩ (by decide +kernel))
theorem slice0_0can_cover:Covers 6 6 7 8 0 (8388598/1048575) (1041/128):=
  cover_leaf slice0_0can slice0_0can_ok68.1 slice0_0can_ok68.2
def slice0_1can:Plan:=⟨(1041/128),(2117/256),2,10,6,6,7,8,0,105873619,8671224,968450869,1000000000,3439285727424,(2182753650469/292462369462812672),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_1can_ok68 : Valid slice0_1can ∧ Priced slice0_1can :=
  tested68_sound slice0_1can (by decide +kernel) (fastPoints68 slice0_1can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_1can_cover:Covers 6 6 7 8 0 (1041/128) (2117/256):=
  cover_leaf slice0_1can slice0_1can_ok68.1 slice0_1can_ok68.2
def slice0_2can:Plan:=⟨(2117/256),(1077/128),2,10,6,6,7,8,0,105570515,8822776,968450869,1000000000,3439285727424,(2179620312869/292462369462812672),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_2can_ok68 : Valid slice0_2can ∧ Priced slice0_2can :=
  tested68_sound slice0_2can (by decide +kernel) (fastPoints68 slice0_2can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_2can_cover:Covers 6 6 7 8 0 (2117/256) (1077/128):=
  cover_leaf slice0_2can slice0_2can_ok68.1 slice0_2can_ok68.2
def slice0_3can:Plan:=⟨(1077/128),(4385/512),2,10,6,6,7,8,0,105255123,8980472,964615416,1000000000,3439285727424,(725453316023/97101367146971136),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem slice0_3can_ok68 : Valid slice0_3can ∧ Priced slice0_3can :=
  tested68_sound slice0_3can (by decide +kernel) (fastPoints68 slice0_3can ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem slice0_3can_cover:Covers 6 6 7 8 0 (1077/128) (4385/512):=
  cover_leaf slice0_3can slice0_3can_ok68.1 slice0_3can_ok68.2
def slice0_4can:Plan:=⟨(4385/512),(4469/512),2,10,6,6,7,8,0,104911059,9152504,964615416,1000000000,3439285725696,(724267728823/97101367146971136),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_4can_ok68 : Valid slice0_4can ∧ Priced slice0_4can :=
  tested68_sound slice0_4can (by decide +kernel) (fastPoints68 slice0_4can ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_4can_cover:Covers 6 6 7 8 0 (4385/512) (4469/512):=
  cover_leaf slice0_4can slice0_4can_ok68.1 slice0_4can_ok68.2
def slice0_5can:Plan:=⟨(4469/512),(89/10),2,10,6,6,7,8,0,104551431,9332318,960810224,1000000000,3439285725696,(8655728957107/1160619887740059648),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem slice0_5can_ok68 : Valid slice0_5can ∧ Priced slice0_5can :=
  tested68_sound slice0_5can (by decide +kernel) (fastPoints68 slice0_5can ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem slice0_5can_cover:Covers 6 6 7 8 0 (4469/512) (89/10):=
  cover_leaf slice0_5can slice0_5can_ok68.1 slice0_5can_ok68.2
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):= (join (join slice0_0can_cover (join slice0_1can_cover slice0_2can_cover)) (join slice0_3can_cover (join slice0_4can_cover slice0_5can_cover)))
def slice1_0can:Plan:=⟨(11534323/1048575),(2865/256),2,10,8,4,10,11,0,99746009,11735029,927868132,1000000000,3525033455552,(1048747788457/140103396630724608),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_0can_ok68 : Valid slice1_0can ∧ Priced slice1_0can :=
  tested68_sound slice1_0can (by decide +kernel) (fastPoints68 slice1_0can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_0can_cover:Covers 8 4 10 11 0 (11534323/1048575) (2865/256):=
  cover_leaf slice1_0can slice1_0can_ok68.1 slice1_0can_ok68.2
def slice1_1can:Plan:=⟨(2865/256),(2917/256),2,10,8,4,10,11,0,99320025,11948021,924346808,1000000000,3525033455552,(348148713685/46523898170179584),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_1can_ok68 : Valid slice1_1can ∧ Priced slice1_1can :=
  tested68_sound slice1_1can (by decide +kernel) (fastPoints68 slice1_1can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_1can_cover:Covers 8 4 10 11 0 (2865/256) (2917/256):=
  cover_leaf slice1_1can slice1_1can_ok68.1 slice1_1can_ok68.2
def slice1_2can:Plan:=⟨(2917/256),(2877/250),2,10,8,4,10,11,0,99082063,12067002,920852110,1000000000,3525033455552,(1043361272297/139044012781731840),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem slice1_2can_ok68 : Valid slice1_2can ∧ Priced slice1_2can :=
  tested68_sound slice1_2can (by decide +kernel) (fastPoints68 slice1_2can ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem slice1_2can_cover:Covers 8 4 10 11 0 (2917/256) (2877/250):=
  cover_leaf slice1_2can slice1_2can_ok68.1 slice1_2can_ok68.2
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):= (join slice1_0can_cover (join slice1_1can_cover slice1_2can_cover))
def slice2_0can:Plan:=⟨(10485748/1048575),(1317/128),1,10,8,8,9,10,1,86268619,10788854,1061287193,10000000000,25313333333056,(2456647005557/640996001099808768),⟨5358796296,570023148,1938657407,0,2180705376,1477580376,0,66550926⟩⟩
private theorem slice2_0can_ok68 : Valid slice2_0can ∧ Priced slice2_0can :=
  tested68_sound slice2_0can (by decide +kernel) (fastPoints68 slice2_0can ⟨0,0,1477580376,0,812071116⟩ ⟨1938657407,0,1477580376,0,2180705375⟩ (by decide +kernel))
theorem slice2_0can_cover:Covers 8 8 9 10 1 (10485748/1048575) (1317/128):=
  cover_leaf slice2_0can slice2_0can_ok68.1 slice2_0can_ok68.2
def slice2_1can:Plan:=⟨(1317/128),(5355/512),2,8,8,8,9,10,1,89465527,10967030,1025538545,1000000000,2809857156096,(1300873719443/247761816275386368),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_1can_ok68 : Valid slice2_1can ∧ Priced slice2_1can :=
  tested68_sound slice2_1can (by decide +kernel) (fastPoints68 slice2_1can ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_1can_cover:Covers 8 8 9 10 1 (1317/128) (5355/512):=
  cover_leaf slice2_1can slice2_1can_ok68.1 slice2_1can_ok68.2
def slice2_2can:Plan:=⟨(5355/512),(1359/128),2,8,8,8,9,10,1,89133751,11132918,1025538545,1000000000,2809857156096,(1298902472339/247761816275386368),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem slice2_2can_ok68 : Valid slice2_2can ∧ Priced slice2_2can :=
  tested68_sound slice2_2can (by decide +kernel) (fastPoints68 slice2_2can ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem slice2_2can_cover:Covers 8 8 9 10 1 (5355/512) (1359/128):=
  cover_leaf slice2_2can slice2_2can_ok68.1 slice2_2can_ok68.2
def slice2_3can:Plan:=⟨(1359/128),(5519/512),2,10,8,8,9,10,1,100610263,11302902,931416388,10000000000,35203827160320,(1052770890827/140639165346742272),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_3can_ok68 : Valid slice2_3can ∧ Priced slice2_3can :=
  tested68_sound slice2_3can (by decide +kernel) (fastPoints68 slice2_3can ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_3can_cover:Covers 8 8 9 10 1 (1359/128) (5519/512):=
  cover_leaf slice2_3can slice2_3can_ok68.1 slice2_3can_ok68.2
def slice2_4can:Plan:=⟨(5519/512),(5609/512),2,10,8,8,9,10,1,100241623,11487222,931416388,10000000000,35203827160320,(1051054871627/140639165346742272),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_4can_ok68 : Valid slice2_4can ∧ Priced slice2_4can :=
  tested68_sound slice2_4can (by decide +kernel) (fastPoints68 slice2_4can ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_4can_cover:Covers 8 8 9 10 1 (5519/512) (5609/512):=
  cover_leaf slice2_4can slice2_4can_ok68.1 slice2_4can_ok68.2
def slice2_5can:Plan:=⟨(5609/512),(5705/512),2,10,8,8,9,10,1,99848409,11683829,927868132,10000000000,35203827160320,(349741486819/46701132210241536),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem slice2_5can_ok68 : Valid slice2_5can ∧ Priced slice2_5can :=
  tested68_sound slice2_5can (by decide +kernel) (fastPoints68 slice2_5can ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem slice2_5can_cover:Covers 8 8 9 10 1 (5609/512) (5705/512):=
  cover_leaf slice2_5can slice2_5can_ok68.1 slice2_5can_ok68.2
def slice2_6can:Plan:=⟨(5705/512),(1455/128),1,8,8,8,9,10,1,79229884,11919349,1080112700,1000000000,2251333335040,(1380230659121/434910817733836800),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_6can_ok68 : Valid slice2_6can ∧ Priced slice2_6can :=
  tested68_sound slice2_6can (by decide +kernel) (fastPoints68 slice2_6can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_6can_cover:Covers 8 8 9 10 1 (5705/512) (1455/128):=
  cover_leaf slice2_6can slice2_6can_ok68.1 slice2_6can_ok68.2
def slice2_7can:Plan:=⟨(1455/128),(5973/512),1,8,8,8,9,10,1,78916540,12232693,1075343987,1000000000,2251333335040,(1377825743921/432990680260804608),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_7can_ok68 : Valid slice2_7can ∧ Priced slice2_7can :=
  tested68_sound slice2_7can (by decide +kernel) (fastPoints68 slice2_7can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_7can_cover:Covers 8 8 9 10 1 (1455/128) (5973/512):=
  cover_leaf slice2_7can slice2_7can_ok68.1 slice2_7can_ok68.2
def slice2_8can:Plan:=⟨(5973/512),(3087/256),1,8,8,8,9,10,1,78504893,12644340,1061287193,1000000000,2251333335040,(2056297110649/640996001099808768),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_8can_ok68 : Valid slice2_8can ∧ Priced slice2_8can :=
  tested68_sound slice2_8can (by decide +kernel) (fastPoints68 slice2_8can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_8can_cover:Covers 8 8 9 10 1 (5973/512) (3087/256):=
  cover_leaf slice2_8can slice2_8can_ok68.1 slice2_8can_ok68.2
def slice2_9can:Plan:=⟨(3087/256),(6435/512),1,14,8,8,9,10,1,95695085,13178868,913941394,1000000000,3139333333504,(6485491395743/1104004236850495488),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_9can_ok68 : Valid slice2_9can ∧ Priced slice2_9can :=
  tested68_sound slice2_9can (by decide +kernel) (fastPoints68 slice2_9can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_9can_cover:Covers 8 8 9 10 1 (3087/256) (6435/512):=
  cover_leaf slice2_9can slice2_9can_ok68.1 slice2_9can_ok68.2
def slice2_10can:Plan:=⟨(6435/512),(3387/256),1,14,8,8,9,10,1,95000814,13873139,900426538,1000000000,3139333333504,(358051782127/60426602080632832),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_10can_ok68 : Valid slice2_10can ∧ Priced slice2_10can :=
  tested68_sound slice2_10can (by decide +kernel) (fastPoints68 slice2_10can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_10can_cover:Covers 8 8 9 10 1 (6435/512) (3387/256):=
  cover_leaf slice2_10can slice2_10can_ok68.1 slice2_10can_ok68.2
def slice2_11can:Plan:=⟨(3387/256),(7197/512),1,14,8,8,9,10,1,94134511,14739442,884084844,1000000000,3139333333504,(1066567101277/177989788681371648),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_11can_ok68 : Valid slice2_11can ∧ Priced slice2_11can :=
  tested68_sound slice2_11can (by decide +kernel) (fastPoints68 slice2_11can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_11can_cover:Covers 8 8 9 10 1 (3387/256) (7197/512):=
  cover_leaf slice2_11can slice2_11can_ok68.1 slice2_11can_ok68.2
def slice2_12can:Plan:=⟨(7197/512),(7701/512),1,14,8,8,9,10,1,93102320,15771633,868325742,1000000000,3139333333504,(793686304217/131112796787048448),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_12can_ok68 : Valid slice2_12can ∧ Priced slice2_12can :=
  tested68_sound slice2_12can (by decide +kernel) (fastPoints68 slice2_12can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_12can_cover:Covers 8 8 9 10 1 (7197/512) (7701/512):=
  cover_leaf slice2_12can slice2_12can_ok68.1 slice2_12can_ok68.2
def slice2_13can:Plan:=⟨(7701/512),(8269/512),1,14,8,8,9,10,1,91939057,16934896,847183879,1000000000,3139333333504,(1049435518579/170560643156410368),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem slice2_13can_ok68 : Valid slice2_13can ∧ Priced slice2_13can :=
  tested68_sound slice2_13can (by decide +kernel) (fastPoints68 slice2_13can ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem slice2_13can_cover:Covers 8 8 9 10 1 (7701/512) (8269/512):=
  cover_leaf slice2_13can slice2_13can_ok68.1 slice2_13can_ok68.2
def slice2_14can:Plan:=⟨(8269/512),(8895/512),1,10,8,8,9,10,1,78840530,18216943,893817897,1000000000,2609111110656,(4637017001545/1079695866429702144),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem slice2_14can_ok68 : Valid slice2_14can ∧ Priced slice2_14can :=
  tested68_sound slice2_14can (by decide +kernel) (fastPoints68 slice2_14can ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem slice2_14can_cover:Covers 8 8 9 10 1 (8269/512) (8895/512):=
  cover_leaf slice2_14can slice2_14can_ok68.1 slice2_14can_ok68.2
def slice2_15can:Plan:=⟨(8895/512),(74448821/4194300),1,8,8,8,9,10,1,72537027,18612206,924346808,1000000000,2251333335040,(437220469725/124063728453812224),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem slice2_15can_ok68 : Valid slice2_15can ∧ Priced slice2_15can :=
  tested68_sound slice2_15can (by decide +kernel) (fastPoints68 slice2_15can ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem slice2_15can_cover:Covers 8 8 9 10 1 (8895/512) (74448821/4194300):=
  cover_leaf slice2_15can slice2_15can_ok68.1 slice2_15can_ok68.2
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):= (join (join (join (join slice2_0can_cover slice2_1can_cover) (join slice2_2can_cover slice2_3can_cover)) (join (join slice2_4can_cover slice2_5can_cover) (join slice2_6can_cover slice2_7can_cover))) (join (join (join slice2_8can_cover slice2_9can_cover) (join slice2_10can_cover slice2_11can_cover)) (join (join slice2_12can_cover slice2_13can_cover) (join slice2_14can_cover slice2_15can_cover))))
def slice3_0can:Plan:=⟨(9437173/1048575),(2349/256),2,10,6,6,8,9,0,103973077,9621495,957034935,1000000000,3444999999616,(8632310825293/1156059491330949120),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_0can_ok68 : Valid slice3_0can ∧ Priced slice3_0can :=
  tested68_sound slice3_0can (by decide +kernel) (fastPoints68 slice3_0can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_0can_cover:Covers 6 6 8 9 0 (9437173/1048575) (2349/256):=
  cover_leaf slice3_0can slice3_0can_ok68.1 slice3_0can_ok68.2
def slice3_1can:Plan:=⟨(2349/256),(2397/256),2,10,6,6,8,9,0,103579861,9818103,953289199,1000000000,3444999999616,(477562521107/63974155208359936),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_1can_ok68 : Valid slice3_1can ∧ Priced slice3_1can :=
  tested68_sound slice3_1can (by decide +kernel) (fastPoints68 slice3_1can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_1can_cover:Covers 6 6 8 9 0 (2349/256) (2397/256):=
  cover_leaf slice3_1can slice3_1can_ok68.1 slice3_1can_ok68.2
def slice3_2can:Plan:=⟨(2397/256),(19/2),2,10,6,6,8,9,0,103293141,9961463,949572669,1000000000,3444999999616,(11632446427/1554262026878976),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem slice3_2can_ok68 : Valid slice3_2can ∧ Priced slice3_2can :=
  tested68_sound slice3_2can (by decide +kernel) (fastPoints68 slice3_2can ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem slice3_2can_cover:Covers 6 6 8 9 0 (2397/256) (19/2):=
  cover_leaf slice3_2can slice3_2can_ok68.1 slice3_2can_ok68.2
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):= (join slice3_0can_cover (join slice3_1can_cover slice3_2can_cover))
def slice4_0can:Plan:=⟨(10485748/1048575),(5215/512),2,10,8,4,8,10,0,101855447,10680310,942225872,1000000000,3524571430400,(709035193337/94847561851994112),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_0can_ok68 : Valid slice4_0can ∧ Priced slice4_0can :=
  tested68_sound slice4_0can (by decide +kernel) (fastPoints68 slice4_0can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_0can_cover:Covers 8 4 8 10 0 (10485748/1048575) (5215/512):=
  cover_leaf slice4_0can slice4_0can_ok68.1 slice4_0can_ok68.2
def slice4_1can:Plan:=⟨(5215/512),(5311/512),2,10,8,4,8,10,0,101462231,10876918,938594941,1000000000,3524571430400,(33100545493/4428846579843072),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_1can_ok68 : Valid slice4_1can ∧ Priced slice4_1can :=
  tested68_sound slice4_1can (by decide +kernel) (fastPoints68 slice4_1can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_1can_cover:Covers 8 4 8 10 0 (5215/512) (5311/512):=
  cover_leaf slice4_1can slice4_1can_ok68.1 slice4_1can_ok68.2
def slice4_2can:Plan:=⟨(5311/512),(21/2),2,10,8,4,8,10,0,101195991,11010038,934991886,1000000000,3524571430400,(33060958933/4411845233344512),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem slice4_2can_ok68 : Valid slice4_2can ∧ Priced slice4_2can :=
  tested68_sound slice4_2can (by decide +kernel) (fastPoints68 slice4_2can ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem slice4_2can_cover:Covers 8 4 8 10 0 (5311/512) (21/2):=
  cover_leaf slice4_2can slice4_2can_ok68.1 slice4_2can_ok68.2
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):= (join slice4_0can_cover (join slice4_1can_cover slice4_2can_cover))
