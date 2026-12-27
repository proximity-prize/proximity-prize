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
def slice40_0can:Plan:=⟨(13631473/1048575),(6773/512),2,10,10,6,12,13,0,95473885,13871091,900426538,1000000000,3526000000000,(2722067578181/362559612483796992),⟨7812500,868056,868056,0,3752241,426280805,0,0⟩⟩
private theorem slice40_0can_ok68 : Valid slice40_0can ∧ Priced slice40_0can :=
  tested68_sound slice40_0can (by decide +kernel) (fastPoints68 slice40_0can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_0can_cover:Covers 10 6 12 13 0 (13631473/1048575) (6773/512):=
  cover_leaf slice40_0can slice40_0can_ok68.1 slice40_0can_ok68.2
def slice40_1can:Plan:=⟨(6773/512),(6885/512),2,10,10,6,12,13,0,95015133,14100467,897110047,1000000000,3526000000000,(4066834988213/541836325234409472),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_1can_ok68 : Valid slice40_1can ∧ Priced slice40_1can :=
  tested68_sound slice40_1can (by decide +kernel) (fastPoints68 slice40_1can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_1can_cover:Covers 10 6 12 13 0 (6773/512) (6885/512):=
  cover_leaf slice40_1can slice40_1can_ok68.1 slice40_1can_ok68.2
def slice40_2can:Plan:=⟨(6885/512),(6991/512),2,10,10,6,12,13,0,94580957,14317555,893817897,1000000000,3526000000000,(4059586419893/539847933214851072),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_2can_ok68 : Valid slice40_2can ∧ Priced slice40_2can :=
  tested68_sound slice40_2can (by decide +kernel) (fastPoints68 slice40_2can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_2can_cover:Covers 10 6 12 13 0 (6885/512) (6991/512):=
  cover_leaf slice40_2can slice40_2can_ok68.1 slice40_2can_ok68.2
def slice40_3can:Plan:=⟨(6991/512),(3545/256),2,10,10,6,12,13,0,94175453,14520307,890549821,1000000000,3526000000000,(8088997863089/1075748162808840192),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_3can_ok68 : Valid slice40_3can ∧ Priced slice40_3can :=
  tested68_sound slice40_3can (by decide +kernel) (fastPoints68 slice40_3can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_3can_cover:Covers 10 6 12 13 0 (6991/512) (3545/256):=
  cover_leaf slice40_3can slice40_3can_ok68.1 slice40_3can_ok68.2
def slice40_4can:Plan:=⟨(3545/256),(1797/128),2,12,10,6,12,13,0,105590527,14721010,821468324,1000000000,4278000000000,(857584243789/82691709053435904),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_4can_ok68 : Valid slice40_4can ∧ Priced slice40_4can :=
  tested68_sound slice40_4can (by decide +kernel) (fastPoints68 slice40_4can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_4can_cover:Covers 10 6 12 13 0 (3545/256) (1797/128):=
  cover_leaf slice40_4can slice40_4can_ok68.1 slice40_4can_ok68.2
def slice40_5can:Plan:=⟨(1797/128),(1821/128),2,12,10,6,12,13,0,105197311,14917618,818707083,1000000000,4278000000000,(856229286989/82413753433325568),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_5can_ok68 : Valid slice40_5can ∧ Priced slice40_5can :=
  tested68_sound slice40_5can (by decide +kernel) (fastPoints68 slice40_5can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_5can_cover:Covers 10 6 12 13 0 (1797/128) (1821/128):=
  cover_leaf slice40_5can slice40_5can_ok68.1 slice40_5can_ok68.2
def slice40_6can:Plan:=⟨(1821/128),(7377/512),2,12,10,6,12,13,0,104816383,15108082,815964343,1000000000,4278000000000,(1137573256259/109516880246472704),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_6can_ok68 : Valid slice40_6can ∧ Priced slice40_6can :=
  tested68_sound slice40_6can (by decide +kernel) (fastPoints68 slice40_6can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_6can_cover:Covers 10 6 12 13 0 (1821/128) (7377/512):=
  cover_leaf slice40_6can slice40_6can_ok68.1 slice40_6can_ok68.2
def slice40_7can:Plan:=⟨(7377/512),(1867/128),2,12,10,6,12,13,0,104443647,15294450,815964343,1000000000,4278000000000,(1135896316995/109516880246472704),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_7can_ok68 : Valid slice40_7can ∧ Priced slice40_7can :=
  tested68_sound slice40_7can (by decide +kernel) (fastPoints68 slice40_7can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_7can_cover:Covers 10 6 12 13 0 (7377/512) (1867/128):=
  cover_leaf slice40_7can slice40_7can_ok68.1 slice40_7can_ok68.2
def slice40_8can:Plan:=⟨(1867/128),(7555/512),2,12,10,6,12,13,0,104087295,15472626,813239919,1000000000,4278000000000,(14003618387/1347545854902272),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_8can_ok68 : Valid slice40_8can ∧ Priced slice40_8can :=
  tested68_sound slice40_8can (by decide +kernel) (fastPoints68 slice40_8can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_8can_cover:Covers 10 6 12 13 0 (1867/128) (7555/512):=
  cover_leaf slice40_8can slice40_8can_ok68.1 slice40_8can_ok68.2
def slice40_9can:Plan:=⟨(7555/512),(7637/512),2,12,10,6,12,13,0,103751423,15640562,810533627,1000000000,4278000000000,(5087318426749/489545918475927552),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_9can_ok68 : Valid slice40_9can ∧ Priced slice40_9can :=
  tested68_sound slice40_9can (by decide +kernel) (fastPoints68 slice40_9can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_9can_cover:Covers 10 6 12 13 0 (7555/512) (7637/512):=
  cover_leaf slice40_9can slice40_9can_ok68.1 slice40_9can_ok68.2
def slice40_10can:Plan:=⟨(7637/512),(1929/128),2,12,10,6,12,13,0,103427841,15802353,810533627,1000000000,4278000000000,(5080896941959/489545918475927552),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_10can_ok68 : Valid slice40_10can ∧ Priced slice40_10can :=
  tested68_sound slice40_10can (by decide +kernel) (fastPoints68 slice40_10can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_10can_cover:Covers 10 6 12 13 0 (7637/512) (1929/128):=
  cover_leaf slice40_10can slice40_10can_ok68.1 slice40_10can_ok68.2
def slice40_11can:Plan:=⟨(1929/128),(3895/256),2,12,10,6,12,13,0,103124737,15953905,807845287,1000000000,4278000000000,(5074881843079/487922215484915712),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_11can_ok68 : Valid slice40_11can ∧ Priced slice40_11can :=
  tested68_sound slice40_11can (by decide +kernel) (fastPoints68 slice40_11can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_11can_cover:Covers 10 6 12 13 0 (1929/128) (3895/256):=
  cover_leaf slice40_11can slice40_11can_ok68.1 slice40_11can_ok68.2
def slice40_12can:Plan:=⟨(3895/256),(3929/256),2,12,10,6,12,13,0,102846209,16093169,807845287,1000000000,4278000000000,(5069354454919/487922215484915712),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_12can_ok68 : Valid slice40_12can ∧ Priced slice40_12can :=
  tested68_sound slice40_12can (by decide +kernel) (fastPoints68 slice40_12can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_12can_cover:Covers 10 6 12 13 0 (3895/256) (3929/256):=
  cover_leaf slice40_12can slice40_12can_ok68.1 slice40_12can_ok68.2
def slice40_13can:Plan:=⟨(3929/256),(7921/512),2,12,10,6,12,13,0,102588161,16222193,805174722,1000000000,4278000000000,(10108589337665/972618496468844544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_13can_ok68 : Valid slice40_13can ∧ Priced slice40_13can :=
  tested68_sound slice40_13can (by decide +kernel) (fastPoints68 slice40_13can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_13can_cover:Covers 10 6 12 13 0 (3929/256) (7921/512):=
  cover_leaf slice40_13can slice40_13can_ok68.1 slice40_13can_ok68.2
def slice40_14can:Plan:=⟨(7921/512),(1995/128),2,12,10,6,12,13,0,102346497,16343025,805174722,1000000000,4278000000000,(10099201053761/972618496468844544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_14can_ok68 : Valid slice40_14can ∧ Priced slice40_14can :=
  tested68_sound slice40_14can (by decide +kernel) (fastPoints68 slice40_14can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_14can_cover:Covers 10 6 12 13 0 (7921/512) (1995/128):=
  cover_leaf slice40_14can slice40_14can_ok68.1 slice40_14can_ok68.2
def slice40_15can:Plan:=⟨(1995/128),(4017/256),2,12,10,6,12,13,0,102125313,16453617,802521754,1000000000,4278000000000,(10090608387137/969413818432094208),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_15can_ok68 : Valid slice40_15can ∧ Priced slice40_15can :=
  tested68_sound slice40_15can (by decide +kernel) (fastPoints68 slice40_15can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_15can_cover:Covers 10 6 12 13 0 (1995/128) (4017/256):=
  cover_leaf slice40_15can slice40_15can_ok68.1 slice40_15can_ok68.2
def slice40_16can:Plan:=⟨(4017/256),(8095/512),1,10,10,6,12,13,0,80478928,16578545,927868132,1000000000,2797947365632,(292941383137/70051698315362304),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_16can_ok68 : Valid slice40_16can ∧ Priced slice40_16can :=
  tested68_sound slice40_16can (by decide +kernel) (fastPoints68 slice40_16can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_16can_cover:Covers 10 6 12 13 0 (4017/256) (8095/512):=
  cover_leaf slice40_16can slice40_16can_ok68.1 slice40_16can_ok68.2
def slice40_17can:Plan:=⟨(8095/512),(8165/512),1,10,10,6,12,13,0,80335568,16721905,924346808,1000000000,2797947365632,(292729264097/69785847255269376),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_17can_ok68 : Valid slice40_17can ∧ Priced slice40_17can :=
  tested68_sound slice40_17can (by decide +kernel) (fastPoints68 slice40_17can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_17can_cover:Covers 10 6 12 13 0 (8095/512) (8165/512):=
  cover_leaf slice40_17can slice40_17can_ok68.1 slice40_17can_ok68.2
def slice40_18can:Plan:=⟨(8165/512),(8245/512),1,10,10,6,12,13,0,80171729,16885744,920852110,1000000000,2797947365632,(73121710931/17380501597716480),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_18can_ok68 : Valid slice40_18can ∧ Priced slice40_18can :=
  tested68_sound slice40_18can (by decide +kernel) (fastPoints68 slice40_18can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_18can_cover:Covers 10 6 12 13 0 (8165/512) (8245/512):=
  cover_leaf slice40_18can slice40_18can_ok68.1 slice40_18can_ok68.2
def slice40_19can:Plan:=⟨(8245/512),(4167/256),1,10,10,6,12,13,0,79989457,17068016,917383738,1000000000,2797947365632,(73054287379/17315038268227584),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_19can_ok68 : Valid slice40_19can ∧ Priced slice40_19can :=
  tested68_sound slice40_19can (by decide +kernel) (fastPoints68 slice40_19can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_19can_cover:Covers 10 6 12 13 0 (8245/512) (4167/256):=
  cover_leaf slice40_19can slice40_19can_ok68.1 slice40_19can_ok68.2
def slice40_20can:Plan:=⟨(4167/256),(527/32),1,10,10,6,12,13,0,79788753,17268720,913941394,1000000000,2797947365632,(24326681905/5750022066929664),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_20can_ok68 : Valid slice40_20can ∧ Priced slice40_20can :=
  tested68_sound slice40_20can (by decide +kernel) (fastPoints68 slice40_20can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_20can_cover:Covers 10 6 12 13 0 (4167/256) (527/32):=
  cover_leaf slice40_20can slice40_20can_ok68.1 slice40_20can_ok68.2
def slice40_21can:Plan:=⟨(527/32),(2135/128),1,10,10,6,12,13,0,79567569,17489904,907133631,1000000000,2797947365632,(4653757073095/1095780734506893312),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_21can_ok68 : Valid slice40_21can ∧ Priced slice40_21can :=
  tested68_sound slice40_21can (by decide +kernel) (fastPoints68 slice40_21can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_21can_cover:Covers 10 6 12 13 0 (527/32) (2135/128):=
  cover_leaf slice40_21can slice40_21can_ok68.1 slice40_21can_ok68.2
def slice40_22can:Plan:=⟨(2135/128),(8669/512),1,10,10,6,12,13,0,79303377,17754096,903767641,1000000000,2797947365632,(4647674052295/1091714754734456832),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem slice40_22can_ok68 : Valid slice40_22can ∧ Priced slice40_22can :=
  tested68_sound slice40_22can (by decide +kernel) (fastPoints68 slice40_22can ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_22can_cover:Covers 10 6 12 13 0 (2135/128) (8669/512):=
  cover_leaf slice40_22can slice40_22can_ok68.1 slice40_22can_ok68.2
def slice40_23can:Plan:=⟨(8669/512),(8821/512),1,10,10,6,12,13,0,78992082,18065391,897110047,1000000000,2797947365632,(4640506486345/1083672650468818944),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem slice40_23can_ok68 : Valid slice40_23can ∧ Priced slice40_23can :=
  tested68_sound slice40_23can (by decide +kernel) (fastPoints68 slice40_23can ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_23can_cover:Covers 10 6 12 13 0 (8669/512) (8821/512):=
  cover_leaf slice40_23can slice40_23can_ok68.1 slice40_23can_ok68.2
def slice40_24can:Plan:=⟨(8821/512),(80740271/4194300),0,6,10,6,12,13,0,70898879,20185068,893817897,1000000000,2036421049600,(271116248539/119966207381078016),⟨0,0,0,0,0,0,126507676,9731360⟩⟩
private theorem slice40_24can_ok68 : Valid slice40_24can ∧ Priced slice40_24can :=
  tested68_sound slice40_24can (by decide +kernel) (fastPoints68 slice40_24can ⟨0,0,0,126507676,0⟩ ⟨0,0,0,126507676,0⟩ (by decide +kernel))
theorem slice40_24can_cover:Covers 10 6 12 13 0 (8821/512) (80740271/4194300):=
  cover_leaf slice40_24can slice40_24can_ok68.1 slice40_24can_ok68.2
theorem coverX40_cover:Covers 10 6 12 13 0 (13631473/1048575) (80740271/4194300):= (join (join (join (join slice40_0can_cover (join slice40_1can_cover slice40_2can_cover)) (join slice40_3can_cover (join slice40_4can_cover slice40_5can_cover))) (join (join slice40_6can_cover (join slice40_7can_cover slice40_8can_cover)) (join slice40_9can_cover (join slice40_10can_cover slice40_11can_cover)))) (join (join (join slice40_12can_cover (join slice40_13can_cover slice40_14can_cover)) (join slice40_15can_cover (join slice40_16can_cover slice40_17can_cover))) (join (join slice40_18can_cover (join slice40_19can_cover slice40_20can_cover)) (join (join slice40_21can_cover slice40_22can_cover) (join slice40_23can_cover slice40_24can_cover)))))
def slice41_0can:Plan:=⟨(661/50),(6881/512),2,10,10,8,12,13,0,95031517,14092275,897110047,1000000000,3526000000000,(4067108519093/541836325234409472),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_0can_ok68 : Valid slice41_0can ∧ Priced slice41_0can :=
  tested68_sound slice41_0can (by decide +kernel) (fastPoints68 slice41_0can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_0can_cover:Covers 10 8 12 13 0 (661/50) (6881/512):=
  cover_leaf slice41_0can slice41_0can_ok68.1 slice41_0can_ok68.2
def slice41_1can:Plan:=⟨(6881/512),(6987/512),2,10,10,8,12,13,0,94597341,14309363,893817897,1000000000,3526000000000,(4059859950773/539847933214851072),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_1can_ok68 : Valid slice41_1can ∧ Priced slice41_1can :=
  tested68_sound slice41_1can (by decide +kernel) (fastPoints68 slice41_1can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_1can_cover:Covers 10 8 12 13 0 (6881/512) (6987/512):=
  cover_leaf slice41_1can slice41_1can_ok68.1 slice41_1can_ok68.2
def slice41_2can:Plan:=⟨(6987/512),(3543/256),2,10,10,8,12,13,0,94191837,14512115,890549821,1000000000,3526000000000,(2696510761531/358582720936280064),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_2can_ok68 : Valid slice41_2can ∧ Priced slice41_2can :=
  tested68_sound slice41_2can (by decide +kernel) (fastPoints68 slice41_2can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_2can_cover:Covers 10 8 12 13 0 (6987/512) (3543/256):=
  cover_leaf slice41_2can slice41_2can_ok68.1 slice41_2can_ok68.2
def slice41_3can:Plan:=⟨(3543/256),(449/32),2,12,10,8,12,13,0,105606911,14712818,821468324,1000000000,4278000000000,(2572922100967/248075127160307712),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_3can_ok68 : Valid slice41_3can ∧ Priced slice41_3can :=
  tested68_sound slice41_3can (by decide +kernel) (fastPoints68 slice41_3can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_3can_cover:Covers 10 8 12 13 0 (3543/256) (449/32):=
  cover_leaf slice41_3can slice41_3can_ok68.1 slice41_3can_ok68.2
def slice41_4can:Plan:=⟨(449/32),(455/32),2,12,10,8,12,13,0,105213695,14909426,818707083,1000000000,4278000000000,(2568857230567/247241260299976704),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_4can_ok68 : Valid slice41_4can ∧ Priced slice41_4can :=
  tested68_sound slice41_4can (by decide +kernel) (fastPoints68 slice41_4can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_4can_cover:Covers 10 8 12 13 0 (449/32) (455/32):=
  cover_leaf slice41_4can slice41_4can_ok68.1 slice41_4can_ok68.2
def slice41_5can:Plan:=⟨(455/32),(7373/512),2,12,10,8,12,13,0,104832767,15099890,815964343,1000000000,4278000000000,(1137646967875/109516880246472704),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_5can_ok68 : Valid slice41_5can ∧ Priced slice41_5can :=
  tested68_sound slice41_5can (by decide +kernel) (fastPoints68 slice41_5can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_5can_cover:Covers 10 8 12 13 0 (455/32) (7373/512):=
  cover_leaf slice41_5can slice41_5can_ok68.1 slice41_5can_ok68.2
def slice41_6can:Plan:=⟨(7373/512),(933/64),2,12,10,8,12,13,0,104460031,15286258,815964343,1000000000,4278000000000,(1135970028611/109516880246472704),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_6can_ok68 : Valid slice41_6can ∧ Priced slice41_6can :=
  tested68_sound slice41_6can (by decide +kernel) (fastPoints68 slice41_6can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_6can_cover:Covers 10 8 12 13 0 (7373/512) (933/64):=
  cover_leaf slice41_6can slice41_6can_ok68.1 slice41_6can_ok68.2
def slice41_7can:Plan:=⟨(933/64),(7551/512),2,12,10,8,12,13,0,104103679,15464434,813239919,1000000000,4278000000000,(1134366800963/109151214247084032),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_7can_ok68 : Valid slice41_7can ∧ Priced slice41_7can :=
  tested68_sound slice41_7can (by decide +kernel) (fastPoints68 slice41_7can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_7can_cover:Covers 10 8 12 13 0 (933/64) (7551/512):=
  cover_leaf slice41_7can slice41_7can_ok68.1 slice41_7can_ok68.2
def slice41_8can:Plan:=⟨(7551/512),(1913/128),1,10,10,8,12,13,0,81386191,15671282,945885005,1000000000,2705571427584,(4721077552417/1142590826883317760),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_8can_ok68 : Valid slice41_8can ∧ Priced slice41_8can :=
  tested68_sound slice41_8can (by decide +kernel) (fastPoints68 slice41_8can ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_8can_cover:Covers 10 8 12 13 0 (7551/512) (1913/128):=
  cover_leaf slice41_8can slice41_8can_ok68.1 slice41_8can_ok68.2
def slice41_9can:Plan:=⟨(1913/128),(3887/256),1,10,10,8,12,13,0,81136336,15921137,938594941,1000000000,2705571427584,(1178751925369/283446181109956608),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_9can_ok68 : Valid slice41_9can ∧ Priced slice41_9can :=
  tested68_sound slice41_9can (by decide +kernel) (fastPoints68 slice41_9can ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_9can_cover:Covers 10 8 12 13 0 (1913/128) (3887/256):=
  cover_leaf slice41_9can slice41_9can_ok68.1 slice41_9can_ok68.2
def slice41_10can:Plan:=⟨(3887/256),(7919/512),1,10,10,8,12,13,0,80839376,16218097,934991886,1000000000,2705571427584,(1176948375929/282358094934048768),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_10can_ok68 : Valid slice41_10can ∧ Priced slice41_10can :=
  tested68_sound slice41_10can (by decide +kernel) (fastPoints68 slice41_10can ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_10can_cover:Covers 10 8 12 13 0 (3887/256) (7919/512):=
  cover_leaf slice41_10can slice41_10can_ok68.1 slice41_10can_ok68.2
def slice41_11can:Plan:=⟨(7919/512),(45088721/2796200),0,6,10,8,12,13,0,70898879,16908271,984102612,1000000000,1923428570112,(271116248539/132084016701505536),⟨0,0,0,0,0,0,121445106,9341932⟩⟩
private theorem slice41_11can_ok68 : Valid slice41_11can ∧ Priced slice41_11can :=
  tested68_sound slice41_11can (by decide +kernel) (fastPoints68 slice41_11can ⟨0,0,0,121445106,0⟩ ⟨0,0,0,121445106,0⟩ (by decide +kernel))
theorem slice41_11can_cover:Covers 10 8 12 13 0 (7919/512) (45088721/2796200):=
  cover_leaf slice41_11can slice41_11can_ok68.1 slice41_11can_ok68.2
theorem coverX41_cover:Covers 10 8 12 13 0 (661/50) (45088721/2796200):= (join (join (join slice41_0can_cover (join slice41_1can_cover slice41_2can_cover)) (join slice41_3can_cover (join slice41_4can_cover slice41_5can_cover))) (join (join slice41_6can_cover (join slice41_7can_cover slice41_8can_cover)) (join slice41_9can_cover (join slice41_10can_cover slice41_11can_cover))))
def slice42_0can:Plan:=⟨(701/50),(141/10),2,10,12,12,13,14,0,93646251,14784908,887305557,1000000000,3526000000000,(672644673971/89319101926735872),⟨0,0,0,0,3877315,3877315,0,0⟩⟩
private theorem slice42_0can_ok68 : Valid slice42_0can ∧ Priced slice42_0can :=
  tested68_sound slice42_0can (by decide +kernel) (fastPoints68 slice42_0can ⟨0,0,3877315,0,3877315⟩ ⟨0,0,3877315,0,3877315⟩ (by decide +kernel))
theorem slice42_0can_cover:Covers 12 12 13 14 0 (701/50) (141/10):=
  cover_leaf slice42_0can slice42_0can_ok68.1 slice42_0can_ok68.2
theorem coverX42_cover:Covers 12 12 13 14 0 (701/50) (141/10):= slice42_0can_cover
def slice43_0can:Plan:=⟨(141/10),(3657/256),2,12,12,12,13,14,0,105074431,14979058,818707083,1000000000,4278000000000,(855805862989/82413753433325568),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_0can_ok68 : Valid slice43_0can ∧ Priced slice43_0can :=
  tested68_sound slice43_0can (by decide +kernel) (fastPoints68 slice43_0can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_0can_cover:Covers 12 12 13 14 0 (141/10) (3657/256):=
  cover_leaf slice43_0can slice43_0can_ok68.1 slice43_0can_ok68.2
def slice43_1can:Plan:=⟨(3657/256),(7407/512),2,12,12,12,13,14,0,104693503,15169522,815964343,1000000000,4278000000000,(1137020419139/109516880246472704),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_1can_ok68 : Valid slice43_1can ∧ Priced slice43_1can :=
  tested68_sound slice43_1can (by decide +kernel) (fastPoints68 slice43_1can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_1can_cover:Covers 12 12 13 14 0 (3657/256) (7407/512):=
  cover_leaf slice43_1can slice43_1can_ok68.1 slice43_1can_ok68.2
def slice43_2can:Plan:=⟨(7407/512),(7497/512),2,12,12,12,13,14,0,104324863,15353842,813239919,1000000000,4278000000000,(1135361907779/109151214247084032),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_2can_ok68 : Valid slice43_2can ∧ Priced slice43_2can :=
  tested68_sound slice43_2can (by decide +kernel) (fastPoints68 slice43_2can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_2can_cover:Covers 12 12 13 14 0 (7407/512) (7497/512):=
  cover_leaf slice43_2can slice43_2can_ok68.1 slice43_2can_ok68.2
def slice43_3can:Plan:=⟨(7497/512),(7583/512),2,12,12,12,13,14,0,103972607,15529970,813239919,1000000000,4278000000000,(1133777108035/109151214247084032),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_3can_ok68 : Valid slice43_3can ∧ Priced slice43_3can :=
  tested68_sound slice43_3can (by decide +kernel) (fastPoints68 slice43_3can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_3can_cover:Covers 12 12 13 14 0 (7497/512) (7583/512):=
  cover_leaf slice43_3can slice43_3can_ok68.1 slice43_3can_ok68.2
def slice43_4can:Plan:=⟨(7583/512),(1917/128),1,10,12,12,13,14,0,81353423,15704050,945885005,1000000000,2772576918912,(4720281503009/1142590826883317760),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_4can_ok68 : Valid slice43_4can ∧ Priced slice43_4can :=
  tested68_sound slice43_4can (by decide +kernel) (fastPoints68 slice43_4can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_4can_cover:Covers 12 12 13 14 0 (7583/512) (1917/128):=
  cover_leaf slice43_4can slice43_4can_ok68.1 slice43_4can_ok68.2
def slice43_5can:Plan:=⟨(1917/128),(1943/128),1,10,12,12,13,14,0,81140432,15917041,938594941,1000000000,2772576918912,(1178776801913/283446181109956608),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_5can_ok68 : Valid slice43_5can ∧ Priced slice43_5can :=
  tested68_sound slice43_5can (by decide +kernel) (fastPoints68 slice43_5can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_5can_cover:Covers 12 12 13 14 0 (1917/128) (1943/128):=
  cover_leaf slice43_5can slice43_5can_ok68.1 slice43_5can_ok68.2
def slice43_6can:Plan:=⟨(1943/128),(7895/512),1,10,12,12,13,14,0,80888528,16168945,934991886,1000000000,2772576918912,(5140816133/1233004781371392),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_6can_ok68 : Valid slice43_6can ∧ Priced slice43_6can :=
  tested68_sound slice43_6can (by decide +kernel) (fastPoints68 slice43_6can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_6can_cover:Covers 12 12 13 14 0 (1943/128) (7895/512):=
  cover_leaf slice43_6can slice43_6can_ok68.1 slice43_6can_ok68.2
def slice43_7can:Plan:=⟨(7895/512),(1005/64),1,10,12,12,13,14,0,80591568,16465905,927868132,1000000000,2772576918912,(97702682699/23350566105120768),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_7can_ok68 : Valid slice43_7can ∧ Priced slice43_7can :=
  tested68_sound slice43_7can (by decide +kernel) (fastPoints68 slice43_7can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_7can_cover:Covers 12 12 13 14 0 (7895/512) (1005/64):=
  cover_leaf slice43_7can slice43_7can_ok68.1 slice43_7can_ok68.2
def slice43_8can:Plan:=⟨(1005/64),(47185871/2796200),0,6,12,12,13,14,0,70898879,17694702,960810224,1000000000,1964846152960,(271116248539/128957765304451072),⟨124131945,11284723,11284723,0,0,99559295,0,7111379⟩⟩
private theorem slice43_8can_ok68 : Valid slice43_8can ∧ Priced slice43_8can :=
  tested68_sound slice43_8can (by decide +kernel) (fastPoints68 slice43_8can ⟨0,0,99559295,0,0⟩ ⟨11284723,0,99559295,0,0⟩ (by decide +kernel))
theorem slice43_8can_cover:Covers 12 12 13 14 0 (1005/64) (47185871/2796200):=
  cover_leaf slice43_8can slice43_8can_ok68.1 slice43_8can_ok68.2
theorem coverX43_cover:Covers 12 12 13 14 0 (141/10) (47185871/2796200):= (join (join (join slice43_0can_cover slice43_1can_cover) (join slice43_2can_cover slice43_3can_cover)) (join (join slice43_4can_cover slice43_5can_cover) (join slice43_6can_cover (join slice43_7can_cover slice43_8can_cover))))
