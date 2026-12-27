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
def slice40_0can:Plan:=⟨(13631473/1048575),(3387/256),2,10,10,6,12,13,0,95476349,13873139,900594651,1000000000,3526000000000,(2722095606181/362627303718518784),⟨7812500,868056,868056,0,3752241,426280805,0,0⟩⟩
private theorem slice40_0can_ok68 : Valid slice40_0can ∧ Priced slice40_0can :=
  tested68_sound slice40_0can (by decide +kernel) (fastPoints68 slice40_0can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_0can_cover:Covers 10 6 12 13 0 (13631473/1048575) (3387/256):=
  cover_leaf slice40_0can slice40_0can_ok68.1 slice40_0can_ok68.2
def slice40_1can:Plan:=⟨(3387/256),(861/64),2,10,10,6,12,13,0,95009405,14106611,897277541,1000000000,3526000000000,(4066739359253/541937488223010816),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_1can_ok68 : Valid slice40_1can ∧ Priced slice40_1can :=
  tested68_sound slice40_1can (by decide +kernel) (fastPoints68 slice40_1can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_1can_cover:Covers 10 6 12 13 0 (3387/256) (861/64):=
  cover_leaf slice40_1can slice40_1can_ok68.1 slice40_1can_ok68.2
def slice40_2can:Plan:=⟨(861/64),(6995/512),2,10,10,6,12,13,0,94571133,14325747,893984777,1000000000,3526000000000,(4059422408213/539948725359869952),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_2can_ok68 : Valid slice40_2can ∧ Priced slice40_2can :=
  tested68_sound slice40_2can (by decide +kernel) (fastPoints68 slice40_2can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_2can_cover:Covers 10 6 12 13 0 (861/64) (6995/512):=
  cover_leaf slice40_2can slice40_2can_ok68.1 slice40_2can_ok68.2
def slice40_3can:Plan:=⟨(6995/512),(7095/512),2,10,10,6,12,13,0,94161533,14530547,890716091,1000000000,3526000000000,(8088543813569/1075949010243551232),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_3can_ok68 : Valid slice40_3can ∧ Priced slice40_3can :=
  tested68_sound slice40_3can (by decide +kernel) (fastPoints68 slice40_3can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_3can_cover:Covers 10 6 12 13 0 (6995/512) (7095/512):=
  cover_leaf slice40_3can slice40_3can_ok68.1 slice40_3can_ok68.2
def slice40_4can:Plan:=⟨(7095/512),(7195/512),2,12,10,6,12,13,0,105569055,14735346,821621696,1000000000,4278000000000,(2572530764567/248121443953410048),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_4can_ok68 : Valid slice40_4can ∧ Priced slice40_4can :=
  tested68_sound slice40_4can (by decide +kernel) (fastPoints68 slice40_4can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_4can_cover:Covers 10 6 12 13 0 (7095/512) (7195/512):=
  cover_leaf slice40_4can slice40_4can_ok68.1 slice40_4can_ok68.2
def slice40_5can:Plan:=⟨(7195/512),(7293/512),2,12,10,6,12,13,0,105167647,14936050,818859939,1000000000,4278000000000,(856127069789/82429140422098944),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_5can_ok68 : Valid slice40_5can ∧ Priced slice40_5can :=
  tested68_sound slice40_5can (by decide +kernel) (fastPoints68 slice40_5can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_5can_cover:Covers 10 6 12 13 0 (7195/512) (7293/512):=
  cover_leaf slice40_5can slice40_5can_ok68.1 slice40_5can_ok68.2
def slice40_6can:Plan:=⟨(7293/512),(1847/128),2,12,10,6,12,13,0,104778527,15130610,816116687,1000000000,4278000000000,(1137402942115/109537327512027136),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_6can_ok68 : Valid slice40_6can ∧ Priced slice40_6can :=
  tested68_sound slice40_6can (by decide +kernel) (fastPoints68 slice40_6can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_6can_cover:Covers 10 6 12 13 0 (7293/512) (1847/128):=
  cover_leaf slice40_6can slice40_6can_ok68.1 slice40_6can_ok68.2
def slice40_7can:Plan:=⟨(1847/128),(935/64),2,12,10,6,12,13,0,104401695,15319026,813391754,1000000000,4278000000000,(1135707574947/109171593195814912),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_7can_ok68 : Valid slice40_7can ∧ Priced slice40_7can :=
  tested68_sound slice40_7can (by decide +kernel) (fastPoints68 slice40_7can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_7can_cover:Covers 10 6 12 13 0 (1847/128) (935/64):=
  cover_leaf slice40_7can slice40_7can_ok68.1 slice40_7can_ok68.2
def slice40_8can:Plan:=⟨(935/64),(473/32),2,12,10,6,12,13,0,104041247,15499250,813391754,1000000000,4278000000000,(1134085919395/109171593195814912),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_8can_ok68 : Valid slice40_8can ∧ Priced slice40_8can :=
  tested68_sound slice40_8can (by decide +kernel) (fastPoints68 slice40_8can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_8can_cover:Covers 10 6 12 13 0 (935/64) (473/32):=
  cover_leaf slice40_8can slice40_8can_ok68.1 slice40_8can_ok68.2
def slice40_9can:Plan:=⟨(473/32),(1913/128),2,12,10,6,12,13,0,103697183,15671282,810684957,1000000000,4278000000000,(5086242033949/489637318735429632),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_9can_ok68 : Valid slice40_9can ∧ Priced slice40_9can :=
  tested68_sound slice40_9can (by decide +kernel) (fastPoints68 slice40_9can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_9can_cover:Covers 10 6 12 13 0 (473/32) (1913/128):=
  cover_leaf slice40_9can slice40_9can_ok68.1 slice40_9can_ok68.2
def slice40_10can:Plan:=⟨(1913/128),(1933/128),2,12,10,6,12,13,0,103369505,15835121,810684957,1000000000,4278000000000,(5079739264039/489637318735429632),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_10can_ok68 : Valid slice40_10can ∧ Priced slice40_10can :=
  tested68_sound slice40_10can (by decide +kernel) (fastPoints68 slice40_10can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_10can_cover:Covers 10 6 12 13 0 (1913/128) (1933/128):=
  cover_leaf slice40_10can slice40_10can_ok68.1 slice40_10can_ok68.2
def slice40_11can:Plan:=⟨(1933/128),(3903/256),2,12,10,6,12,13,0,103066401,15986673,807996115,1000000000,4278000000000,(5073724165159/488013312546570240),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_11can_ok68 : Valid slice40_11can ∧ Priced slice40_11can :=
  tested68_sound slice40_11can (by decide +kernel) (fastPoints68 slice40_11can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_11can_cover:Covers 10 6 12 13 0 (1933/128) (3903/256):=
  cover_leaf slice40_11can slice40_11can_ok68.1 slice40_11can_ok68.2
def slice40_12can:Plan:=⟨(3903/256),(3937/256),2,12,10,6,12,13,0,102787873,16125937,805325051,1000000000,4278000000000,(5068196776999/486400043910168576),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_12can_ok68 : Valid slice40_12can ∧ Priced slice40_12can :=
  tested68_sound slice40_12can (by decide +kernel) (fastPoints68 slice40_12can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_12can_cover:Covers 10 6 12 13 0 (3903/256) (3937/256):=
  cover_leaf slice40_12can slice40_12can_ok68.1 slice40_12can_ok68.2
def slice40_13can:Plan:=⟨(3937/256),(3969/256),2,12,10,6,12,13,0,102525729,16257009,805325051,1000000000,4278000000000,(10106163948113/972800087820337152),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_13can_ok68 : Valid slice40_13can ∧ Priced slice40_13can :=
  tested68_sound slice40_13can (by decide +kernel) (fastPoints68 slice40_13can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_13can_cover:Covers 10 6 12 13 0 (3937/256) (3969/256):=
  cover_leaf slice40_13can slice40_13can_ok68.1 slice40_13can_ok68.2
def slice40_14can:Plan:=⟨(3969/256),(7997/512),2,12,10,6,12,13,0,102284065,16377841,802671589,1000000000,4278000000000,(10096775664209/969594813051568128),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_14can_ok68 : Valid slice40_14can ∧ Priced slice40_14can :=
  tested68_sound slice40_14can (by decide +kernel) (fastPoints68 slice40_14can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_14can_cover:Covers 10 6 12 13 0 (3969/256) (7997/512):=
  cover_leaf slice40_14can slice40_14can_ok68.1 slice40_14can_ok68.2
def slice40_15can:Plan:=⟨(7997/512),(4027/256),1,10,10,6,12,13,0,80568096,16494577,928041370,1000000000,2797947365632,(97691106113/23354925782138880),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_15can_ok68 : Valid slice40_15can ∧ Priced slice40_15can :=
  tested68_sound slice40_15can (by decide +kernel) (fastPoints68 slice40_15can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_15can_cover:Covers 10 6 12 13 0 (7997/512) (4027/256):=
  cover_leaf slice40_15can slice40_15can_ok68.1 slice40_15can_ok68.2
def slice40_16can:Plan:=⟨(4027/256),(1015/64),1,10,10,6,12,13,0,80432928,16629745,924519388,1000000000,2797947365632,(32541480043/7755430734331904),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_16can_ok68 : Valid slice40_16can ∧ Priced slice40_16can :=
  tested68_sound slice40_16can (by decide +kernel) (fastPoints68 slice40_16can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_16can_cover:Covers 10 6 12 13 0 (4027/256) (1015/64):=
  cover_leaf slice40_16can slice40_16can_ok68.1 slice40_16can_ok68.2
def slice40_17can:Plan:=⟨(1015/64),(2049/128),1,10,10,6,12,13,0,80277281,16785392,921024038,1000000000,2797947365632,(146321510551/34767493260115968),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_17can_ok68 : Valid slice40_17can ∧ Priced slice40_17can :=
  tested68_sound slice40_17can (by decide +kernel) (fastPoints68 slice40_17can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_17can_cover:Covers 10 6 12 13 0 (1015/64) (2049/128):=
  cover_leaf slice40_17can slice40_17can_ok68.1 slice40_17can_ok68.2
def slice40_18can:Plan:=⟨(2049/128),(4141/256),1,10,10,6,12,13,0,80101153,16961520,917555018,1000000000,2797947365632,(146191208855/34636542139957248),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_18can_ok68 : Valid slice40_18can ∧ Priced slice40_18can :=
  tested68_sound slice40_18can (by decide +kernel) (fastPoints68 slice40_18can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_18can_cover:Covers 10 6 12 13 0 (2049/128) (4141/256):=
  cover_leaf slice40_18can slice40_18can_ok68.1 slice40_18can_ok68.2
def slice40_19can:Plan:=⟨(4141/256),(4189/256),1,10,10,6,12,13,0,79904545,17158128,914112031,1000000000,2797947365632,(146045755799/34506573732642816),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_19can_ok68 : Valid slice40_19can ∧ Priced slice40_19can :=
  tested68_sound slice40_19can (by decide +kernel) (fastPoints68 slice40_19can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_19can_cover:Covers 10 6 12 13 0 (4141/256) (4189/256):=
  cover_leaf slice40_19can slice40_19can_ok68.1 slice40_19can_ok68.2
def slice40_20can:Plan:=⟨(4189/256),(8483/512),1,10,10,6,12,13,0,79689505,17373168,910694787,1000000000,2797947365632,(4656564649495/1100082466913255424),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_20can_ok68 : Valid slice40_20can ∧ Priced slice40_20can :=
  tested68_sound slice40_20can (by decide +kernel) (fastPoints68 slice40_20can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_20can_cover:Covers 10 6 12 13 0 (4189/256) (8483/512):=
  cover_leaf slice40_20can slice40_20can_ok68.1 slice40_20can_ok68.2
def slice40_21can:Plan:=⟨(8483/512),(8603/512),1,10,10,6,12,13,0,79443745,17618928,907302997,1000000000,2797947365632,(4650906025495/1095985321784377344),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem slice40_21can_ok68 : Valid slice40_21can ∧ Priced slice40_21can :=
  tested68_sound slice40_21can (by decide +kernel) (fastPoints68 slice40_21can ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_21can_cover:Covers 10 6 12 13 0 (8483/512) (8603/512):=
  cover_leaf slice40_21can slice40_21can_ok68.1 slice40_21can_ok68.2
def slice40_22can:Plan:=⟨(8603/512),(8747/512),1,10,10,6,12,13,0,79148834,17913839,900594651,1000000000,2797947365632,(4644115701145/1087881911155556352),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem slice40_22can_ok68 : Valid slice40_22can ∧ Priced slice40_22can :=
  tested68_sound slice40_22can (by decide +kernel) (fastPoints68 slice40_22can ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_22can_cover:Covers 10 6 12 13 0 (8603/512) (8747/512):=
  cover_leaf slice40_22can slice40_22can_ok68.1 slice40_22can_ok68.2
def slice40_23can:Plan:=⟨(8747/512),(80740271/4194300),0,6,10,6,12,13,0,70902719,20185068,893984777,1000000000,2036421049600,(271124052699/119988605635526656),⟨0,0,0,0,0,0,126507676,9731360⟩⟩
private theorem slice40_23can_ok68 : Valid slice40_23can ∧ Priced slice40_23can :=
  tested68_sound slice40_23can (by decide +kernel) (fastPoints68 slice40_23can ⟨0,0,0,126507676,0⟩ ⟨0,0,0,126507676,0⟩ (by decide +kernel))
theorem slice40_23can_cover:Covers 10 6 12 13 0 (8747/512) (80740271/4194300):=
  cover_leaf slice40_23can slice40_23can_ok68.1 slice40_23can_ok68.2
theorem coverX40_cover:Covers 10 6 12 13 0 (13631473/1048575) (80740271/4194300):= (join (join (join (join slice40_0can_cover (join slice40_1can_cover slice40_2can_cover)) (join slice40_3can_cover (join slice40_4can_cover slice40_5can_cover))) (join (join slice40_6can_cover (join slice40_7can_cover slice40_8can_cover)) (join slice40_9can_cover (join slice40_10can_cover slice40_11can_cover)))) (join (join (join slice40_12can_cover (join slice40_13can_cover slice40_14can_cover)) (join slice40_15can_cover (join slice40_16can_cover slice40_17can_cover))) (join (join slice40_18can_cover (join slice40_19can_cover slice40_20can_cover)) (join slice40_21can_cover (join slice40_22can_cover slice40_23can_cover)))))
def slice41_0can:Plan:=⟨(661/50),(6883/512),2,10,10,8,12,13,0,95029885,14096371,897277541,1000000000,3526000000000,(4067081272853/541937488223010816),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_0can_ok68 : Valid slice41_0can ∧ Priced slice41_0can :=
  tested68_sound slice41_0can (by decide +kernel) (fastPoints68 slice41_0can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_0can_cover:Covers 10 8 12 13 0 (661/50) (6883/512):=
  cover_leaf slice41_0can slice41_0can_ok68.1 slice41_0can_ok68.2
def slice41_1can:Plan:=⟨(6883/512),(3495/256),2,10,10,8,12,13,0,94591613,14315507,893984777,1000000000,3526000000000,(4059764321813/539948725359869952),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_1can_ok68 : Valid slice41_1can ∧ Priced slice41_1can :=
  tested68_sound slice41_1can (by decide +kernel) (fastPoints68 slice41_1can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_1can_cover:Covers 10 8 12 13 0 (6883/512) (3495/256):=
  cover_leaf slice41_1can slice41_1can_ok68.1 slice41_1can_ok68.2
def slice41_2can:Plan:=⟨(3495/256),(3545/256),2,10,10,8,12,13,0,94182013,14520307,890716091,1000000000,3526000000000,(8089211840449/1075949010243551232),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_2can_ok68 : Valid slice41_2can ∧ Priced slice41_2can :=
  tested68_sound slice41_2can (by decide +kernel) (fastPoints68 slice41_2can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_2can_cover:Covers 10 8 12 13 0 (3495/256) (3545/256):=
  cover_leaf slice41_2can slice41_2can_ok68.1 slice41_2can_ok68.2
def slice41_3can:Plan:=⟨(3545/256),(3595/256),2,12,10,8,12,13,0,105589535,14725106,821621696,1000000000,4278000000000,(2572742476567/248121443953410048),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_3can_ok68 : Valid slice41_3can ∧ Priced slice41_3can :=
  tested68_sound slice41_3can (by decide +kernel) (fastPoints68 slice41_3can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_3can_cover:Covers 10 8 12 13 0 (3545/256) (3595/256):=
  cover_leaf slice41_3can slice41_3can_ok68.1 slice41_3can_ok68.2
def slice41_4can:Plan:=⟨(3595/256),(911/64),2,12,10,8,12,13,0,105188127,14925810,818859939,1000000000,4278000000000,(2568592921367/247287421266296832),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_4can_ok68 : Valid slice41_4can ∧ Priced slice41_4can :=
  tested68_sound slice41_4can (by decide +kernel) (fastPoints68 slice41_4can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_4can_cover:Covers 10 8 12 13 0 (3595/256) (911/64):=
  cover_leaf slice41_4can slice41_4can_ok68.1 slice41_4can_ok68.2
def slice41_5can:Plan:=⟨(911/64),(7383/512),2,12,10,8,12,13,0,104799007,15120370,816116687,1000000000,4278000000000,(1137495081635/109537327512027136),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_5can_ok68 : Valid slice41_5can ∧ Priced slice41_5can :=
  tested68_sound slice41_5can (by decide +kernel) (fastPoints68 slice41_5can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_5can_cover:Covers 10 8 12 13 0 (911/64) (7383/512):=
  cover_leaf slice41_5can slice41_5can_ok68.1 slice41_5can_ok68.2
def slice41_6can:Plan:=⟨(7383/512),(7475/512),2,12,10,8,12,13,0,104422175,15308786,816116687,1000000000,4278000000000,(1135799714467/109537327512027136),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_6can_ok68 : Valid slice41_6can ∧ Priced slice41_6can :=
  tested68_sound slice41_6can (by decide +kernel) (fastPoints68 slice41_6can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_6can_cover:Covers 10 8 12 13 0 (7383/512) (7475/512):=
  cover_leaf slice41_6can slice41_6can_ok68.1 slice41_6can_ok68.2
def slice41_7can:Plan:=⟨(7475/512),(1891/128),2,12,10,8,12,13,0,104057631,15491058,813391754,1000000000,4278000000000,(1134159631011/109171593195814912),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_7can_ok68 : Valid slice41_7can ∧ Priced slice41_7can :=
  tested68_sound slice41_7can (by decide +kernel) (fastPoints68 slice41_7can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_7can_cover:Covers 10 8 12 13 0 (7475/512) (1891/128):=
  cover_leaf slice41_7can slice41_7can_ok68.1 slice41_7can_ok68.2
def slice41_8can:Plan:=⟨(1891/128),(3835/256),1,10,10,8,12,13,0,81354527,15708146,942401790,1000000000,2705571427584,(4720308323033/1138383244052398080),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_8can_ok68 : Valid slice41_8can ∧ Priced slice41_8can :=
  tested68_sound slice41_8can (by decide +kernel) (fastPoints68 slice41_8can ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_8can_cover:Covers 10 8 12 13 0 (1891/128) (3835/256):=
  cover_leaf slice41_8can slice41_8can_ok68.1 slice41_8can_ok68.2
def slice41_9can:Plan:=⟨(3835/256),(7799/512),1,10,10,8,12,13,0,81090336,15972337,938770181,1000000000,2705571427584,(392824183373/94499700605976576),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_9can_ok68 : Valid slice41_9can ∧ Priced slice41_9can :=
  tested68_sound slice41_9can (by decide +kernel) (fastPoints68 slice41_9can ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_9can_cover:Covers 10 8 12 13 0 (3835/256) (7799/512):=
  cover_leaf slice41_9can slice41_9can_ok68.1 slice41_9can_ok68.2
def slice41_10can:Plan:=⟨(7799/512),(7951/512),1,10,10,8,12,13,0,80779040,16283633,931590288,1000000000,2705571427584,(1176581932775/281330846735007744),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_10can_ok68 : Valid slice41_10can ∧ Priced slice41_10can :=
  tested68_sound slice41_10can (by decide +kernel) (fastPoints68 slice41_10can ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_10can_cover:Covers 10 8 12 13 0 (7799/512) (7951/512):=
  cover_leaf slice41_10can slice41_10can_ok68.1 slice41_10can_ok68.2
def slice41_11can:Plan:=⟨(7951/512),(45088721/2796200),0,6,10,8,12,13,0,70902719,16908271,984286349,1000000000,1923428570112,(271124052699/132108677464195072),⟨0,0,0,0,0,0,121445106,9341932⟩⟩
private theorem slice41_11can_ok68 : Valid slice41_11can ∧ Priced slice41_11can :=
  tested68_sound slice41_11can (by decide +kernel) (fastPoints68 slice41_11can ⟨0,0,0,121445106,0⟩ ⟨0,0,0,121445106,0⟩ (by decide +kernel))
theorem slice41_11can_cover:Covers 10 8 12 13 0 (7951/512) (45088721/2796200):=
  cover_leaf slice41_11can slice41_11can_ok68.1 slice41_11can_ok68.2
theorem coverX41_cover:Covers 10 8 12 13 0 (661/50) (45088721/2796200):= (join (join (join slice41_0can_cover (join slice41_1can_cover slice41_2can_cover)) (join slice41_3can_cover (join slice41_4can_cover slice41_5can_cover))) (join (join slice41_6can_cover (join slice41_7can_cover slice41_8can_cover)) (join slice41_9can_cover (join slice41_10can_cover slice41_11can_cover))))
def slice42_0can:Plan:=⟨(701/50),(141/10),2,10,12,12,13,14,0,93652811,14784908,887471221,1000000000,3526000000000,(2017987516253/268007334633013248),⟨0,0,0,0,3877315,3877315,0,0⟩⟩
private theorem slice42_0can_ok68 : Valid slice42_0can ∧ Priced slice42_0can :=
  tested68_sound slice42_0can (by decide +kernel) (fastPoints68 slice42_0can ⟨0,0,3877315,0,3877315⟩ ⟨0,0,3877315,0,3877315⟩ (by decide +kernel))
theorem slice42_0can_cover:Covers 12 12 13 14 0 (701/50) (141/10):=
  cover_leaf slice42_0can slice42_0can_ok68.1 slice42_0can_ok68.2
theorem coverX42_cover:Covers 12 12 13 14 0 (701/50) (141/10):= slice42_0can_cover
def slice43_0can:Plan:=⟨(141/10),(1829/128),2,12,12,12,13,14,0,105073439,14983154,818859939,1000000000,4278000000000,(2567407334167/247287421266296832),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_0can_ok68 : Valid slice43_0can ∧ Priced slice43_0can :=
  tested68_sound slice43_0can (by decide +kernel) (fastPoints68 slice43_0can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_0can_cover:Covers 12 12 13 14 0 (141/10) (1829/128):=
  cover_leaf slice43_0can slice43_0can_ok68.1 slice43_0can_ok68.2
def slice43_1can:Plan:=⟨(1829/128),(3705/256),2,12,12,12,13,14,0,104688415,15175666,816116687,1000000000,4278000000000,(1136997528227/109537327512027136),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_1can_ok68 : Valid slice43_1can ∧ Priced slice43_1can :=
  tested68_sound slice43_1can (by decide +kernel) (fastPoints68 slice43_1can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_1can_cover:Covers 12 12 13 14 0 (1829/128) (3705/256):=
  cover_leaf slice43_1can slice43_1can_ok68.1 slice43_1can_ok68.2
def slice43_2can:Plan:=⟨(3705/256),(7501/512),2,12,12,12,13,14,0,104315679,15362034,813391754,1000000000,4278000000000,(1135320588963/109171593195814912),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_2can_ok68 : Valid slice43_2can ∧ Priced slice43_2can :=
  tested68_sound slice43_2can (by decide +kernel) (fastPoints68 slice43_2can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_2can_cover:Covers 12 12 13 14 0 (3705/256) (7501/512):=
  cover_leaf slice43_2can slice43_2can_ok68.1 slice43_2can_ok68.2
def slice43_3can:Plan:=⟨(7501/512),(1897/128),2,12,12,12,13,14,0,103959327,15540210,813391754,1000000000,4278000000000,(161959623045/15595941885116416),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_3can_ok68 : Valid slice43_3can ∧ Priced slice43_3can :=
  tested68_sound slice43_3can (by decide +kernel) (fastPoints68 slice43_3can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_3can_cover:Covers 12 12 13 14 0 (7501/512) (1897/128):=
  cover_leaf slice43_3can slice43_3can_ok68.1 slice43_3can_ok68.2
def slice43_4can:Plan:=⟨(1897/128),(7677/512),1,10,12,12,13,14,0,81340191,15722482,942401790,1000000000,2772576918912,(524440005713/126487027116933120),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_4can_ok68 : Valid slice43_4can ∧ Priced slice43_4can :=
  tested68_sound slice43_4can (by decide +kernel) (fastPoints68 slice43_4can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_4can_cover:Covers 12 12 13 14 0 (1897/128) (7677/512):=
  cover_leaf slice43_4can slice43_4can_ok68.1 slice43_4can_ok68.2
def slice43_5can:Plan:=⟨(7677/512),(7785/512),1,10,12,12,13,14,0,81119008,15943665,938770181,1000000000,2772576918912,(1178646685927/283499101817929728),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_5can_ok68 : Valid slice43_5can ∧ Priced slice43_5can :=
  tested68_sound slice43_5can (by decide +kernel) (fastPoints68 slice43_5can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_5can_cover:Covers 12 12 13 14 0 (7677/512) (7785/512):=
  cover_leaf slice43_5can slice43_5can_ok68.1 slice43_5can_ok68.2
def slice43_6can:Plan:=⟨(7785/512),(7913/512),1,10,12,12,13,14,0,80856864,16205809,935166453,1000000000,2772576918912,(30180886849/7241302882123776),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_6can_ok68 : Valid slice43_6can ∧ Priced slice43_6can :=
  tested68_sound slice43_6can (by decide +kernel) (fastPoints68 slice43_6can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_6can_cover:Covers 12 12 13 14 0 (7785/512) (7913/512):=
  cover_leaf slice43_6can slice43_6can_ok68.1 slice43_6can_ok68.2
def slice43_7can:Plan:=⟨(7913/512),(63/4),1,10,12,12,13,14,0,80547616,16515057,928041370,1000000000,2772576918912,(293043015619/70064777346416640),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_7can_ok68 : Valid slice43_7can ∧ Priced slice43_7can :=
  tested68_sound slice43_7can (by decide +kernel) (fastPoints68 slice43_7can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_7can_cover:Covers 12 12 13 14 0 (7913/512) (63/4):=
  cover_leaf slice43_7can slice43_7can_ok68.1 slice43_7can_ok68.2
def slice43_8can:Plan:=⟨(63/4),(47185871/2796200),0,6,12,12,13,14,0,70902719,17694702,960989612,1000000000,1964846152960,(271124052699/128981842354241536),⟨124131945,11284723,11284723,0,0,99559295,0,7111379⟩⟩
private theorem slice43_8can_ok68 : Valid slice43_8can ∧ Priced slice43_8can :=
  tested68_sound slice43_8can (by decide +kernel) (fastPoints68 slice43_8can ⟨0,0,99559295,0,0⟩ ⟨11284723,0,99559295,0,0⟩ (by decide +kernel))
theorem slice43_8can_cover:Covers 12 12 13 14 0 (63/4) (47185871/2796200):=
  cover_leaf slice43_8can slice43_8can_ok68.1 slice43_8can_ok68.2
theorem coverX43_cover:Covers 12 12 13 14 0 (141/10) (47185871/2796200):= (join (join (join slice43_0can_cover slice43_1can_cover) (join slice43_2can_cover slice43_3can_cover)) (join (join slice43_4can_cover slice43_5can_cover) (join slice43_6can_cover (join slice43_7can_cover slice43_8can_cover))))
