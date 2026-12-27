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
def slice46_0can:Plan:=⟨(14680048/1048575),(7265/512),2,12,12,10,13,14,0,105275135,14878706,818707083,1000000000,4278000000000,(2569492366567/247241260299976704),⟨0,0,0,0,0,474435379,0,0⟩⟩
private theorem slice46_0can_ok68 : Valid slice46_0can ∧ Priced slice46_0can :=
  tested68_sound slice46_0can (by decide +kernel) (fastPoints68 slice46_0can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_0can_cover:Covers 12 10 13 14 0 (14680048/1048575) (7265/512):=
  cover_leaf slice46_0can slice46_0can_ok68.1 slice46_0can_ok68.2
def slice46_1can:Plan:=⟨(7265/512),(7359/512),2,12,12,10,13,14,0,104890111,15071218,815964343,1000000000,4278000000000,(855170726989/82137660184854528),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_1can_ok68 : Valid slice46_1can ∧ Priced slice46_1can :=
  tested68_sound slice46_1can (by decide +kernel) (fastPoints68 slice46_1can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_1can_cover:Covers 12 10 13 14 0 (7265/512) (7359/512):=
  cover_leaf slice46_1can slice46_1can_ok68.1 slice46_1can_ok68.2
def slice46_2can:Plan:=⟨(7359/512),(3725/256),2,12,12,10,13,14,0,104517375,15257586,815964343,1000000000,4278000000000,(1136228019267/109516880246472704),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_2can_ok68 : Valid slice46_2can ∧ Priced slice46_2can :=
  tested68_sound slice46_2can (by decide +kernel) (fastPoints68 slice46_2can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_2can_cover:Covers 12 10 13 14 0 (7359/512) (3725/256):=
  cover_leaf slice46_2can slice46_2can_ok68.1 slice46_2can_ok68.2
def slice46_3can:Plan:=⟨(3725/256),(3769/256),2,12,12,10,13,14,0,104156927,15437810,813239919,1000000000,4278000000000,(1134606363715/109151214247084032),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_3can_ok68 : Valid slice46_3can ∧ Priced slice46_3can :=
  tested68_sound slice46_3can (by decide +kernel) (fastPoints68 slice46_3can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_3can_cover:Covers 12 10 13 14 0 (3725/256) (3769/256):=
  cover_leaf slice46_3can slice46_3can_ok68.1 slice46_3can_ok68.2
def slice46_4can:Plan:=⟨(3769/256),(7621/512),2,12,12,10,13,14,0,103816959,15607794,810533627,1000000000,4278000000000,(1133076847683/108787981883539456),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_4can_ok68 : Valid slice46_4can ∧ Priced slice46_4can :=
  tested68_sound slice46_4can (by decide +kernel) (fastPoints68 slice46_4can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_4can_cover:Covers 12 10 13 14 0 (3769/256) (7621/512):=
  cover_leaf slice46_4can slice46_4can_ok68.1 slice46_4can_ok68.2
def slice46_5can:Plan:=⟨(7621/512),(1925/128),2,12,12,10,13,14,0,103493377,15769585,810533627,1000000000,4278000000000,(5082197503879/489545918475927552),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_5can_ok68 : Valid slice46_5can ∧ Priced slice46_5can :=
  tested68_sound slice46_5can (by decide +kernel) (fastPoints68 slice46_5can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_5can_cover:Covers 12 10 13 14 0 (7621/512) (1925/128):=
  cover_leaf slice46_5can slice46_5can_ok68.1 slice46_5can_ok68.2
def slice46_6can:Plan:=⟨(1925/128),(7775/512),2,12,12,10,13,14,0,103186177,15923185,807845287,1000000000,4278000000000,(5076101119879/487922215484915712),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_6can_ok68 : Valid slice46_6can ∧ Priced slice46_6can :=
  tested68_sound slice46_6can (by decide +kernel) (fastPoints68 slice46_6can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_6can_cover:Covers 12 10 13 14 0 (1925/128) (7775/512):=
  cover_leaf slice46_6can slice46_6can_ok68.1 slice46_6can_ok68.2
def slice46_7can:Plan:=⟨(7775/512),(1961/128),2,12,12,10,13,14,0,102903553,16064497,807845287,1000000000,4278000000000,(5070492446599/487922215484915712),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_7can_ok68 : Valid slice46_7can ∧ Priced slice46_7can :=
  tested68_sound slice46_7can (by decide +kernel) (fastPoints68 slice46_7can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_7can_cover:Covers 12 10 13 14 0 (7775/512) (1961/128):=
  cover_leaf slice46_7can slice46_7can_ok68.1 slice46_7can_ok68.2
def slice46_8can:Plan:=⟨(1961/128),(1977/128),2,12,12,10,13,14,0,102641409,16195569,805174722,1000000000,4278000000000,(10110657942593/972618496468844544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_8can_ok68 : Valid slice46_8can ∧ Priced slice46_8can :=
  tested68_sound slice46_8can (by decide +kernel) (fastPoints68 slice46_8can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_8can_cover:Covers 12 10 13 14 0 (1961/128) (1977/128):=
  cover_leaf slice46_8can slice46_8can_ok68.1 slice46_8can_ok68.2
def slice46_9can:Plan:=⟨(1977/128),(249/16),2,12,12,10,13,14,0,102395649,16318449,805174722,1000000000,4278000000000,(10101110535233/972618496468844544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_9can_ok68 : Valid slice46_9can ∧ Priced slice46_9can :=
  tested68_sound slice46_9can (by decide +kernel) (fastPoints68 slice46_9can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_9can_cover:Covers 12 10 13 14 0 (1977/128) (249/16):=
  cover_leaf slice46_9can slice46_9can_ok68.1 slice46_9can_ok68.2
def slice46_10can:Plan:=⟨(249/16),(1003/64),1,10,12,10,13,14,0,80624336,16433137,927868132,1000000000,2796291663744,(293156532449/70051698315362304),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_10can_ok68 : Valid slice46_10can ∧ Priced slice46_10can :=
  tested68_sound slice46_10can (by decide +kernel) (fastPoints68 slice46_10can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_10can_cover:Covers 12 10 13 14 0 (249/16) (1003/64):=
  cover_leaf slice46_10can slice46_10can_ok68.1 slice46_10can_ok68.2
def slice46_11can:Plan:=⟨(1003/64),(4045/256),1,10,12,10,13,14,0,80489168,16568305,927868132,1000000000,2796291663744,(292956534497/70051698315362304),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_11can_ok68 : Valid slice46_11can ∧ Priced slice46_11can :=
  tested68_sound slice46_11can (by decide +kernel) (fastPoints68 slice46_11can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_11can_cover:Covers 12 10 13 14 0 (1003/64) (4045/256):=
  cover_leaf slice46_11can slice46_11can_ok68.1 slice46_11can_ok68.2
def slice46_12can:Plan:=⟨(4045/256),(4083/256),1,10,12,10,13,14,0,80333520,16723953,924346808,1000000000,2796291663744,(97575411275/23261949085089792),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_12can_ok68 : Valid slice46_12can ∧ Priced slice46_12can :=
  tested68_sound slice46_12can (by decide +kernel) (fastPoints68 slice46_12can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_12can_cover:Covers 12 10 13 14 0 (4045/256) (4083/256):=
  cover_leaf slice46_12can slice46_12can_ok68.1 slice46_12can_ok68.2
def slice46_13can:Plan:=⟨(4083/256),(8253/512),1,10,12,10,13,14,0,80155345,16902128,920852110,1000000000,2796291663744,(73115650387/17380501597716480),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_13can_ok68 : Valid slice46_13can ∧ Priced slice46_13can :=
  tested68_sound slice46_13can (by decide +kernel) (fastPoints68 slice46_13can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_13can_cover:Covers 12 10 13 14 0 (4083/256) (8253/512):=
  cover_leaf slice46_13can slice46_13can_ok68.1 slice46_13can_ok68.2
def slice46_14can:Plan:=⟨(8253/512),(4175/256),1,10,12,10,13,14,0,79956689,17100784,917383738,1000000000,2796291663744,(73042166291/17315038268227584),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_14can_ok68 : Valid slice46_14can ∧ Priced slice46_14can :=
  tested68_sound slice46_14can (by decide +kernel) (fastPoints68 slice46_14can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_14can_cover:Covers 12 10 13 14 0 (8253/512) (4175/256):=
  cover_leaf slice46_14can slice46_14can_ok68.1 slice46_14can_ok68.2
def slice46_15can:Plan:=⟨(4175/256),(1057/64),1,10,12,10,13,14,0,79739601,17317872,910524788,1000000000,2796291663744,(8106873787/1909508880203776),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_15can_ok68 : Valid slice46_15can ∧ Priced slice46_15can :=
  tested68_sound slice46_15can (by decide +kernel) (fastPoints68 slice46_15can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_15can_cover:Covers 12 10 13 14 0 (4175/256) (1057/64):=
  cover_leaf slice46_15can slice46_15can_ok68.1 slice46_15can_ok68.2
def slice46_16can:Plan:=⟨(1057/64),(8575/512),1,10,12,10,13,14,0,79495889,17561584,907133631,1000000000,2796291660544,(4652106641095/1095780734506893312),⟨0,0,0,0,0,38230614,0,2730759⟩⟩
private theorem slice46_16can_ok68 : Valid slice46_16can ∧ Priced slice46_16can :=
  tested68_sound slice46_16can (by decide +kernel) (fastPoints68 slice46_16can ⟨0,0,38230614,0,0⟩ ⟨0,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_16can_cover:Covers 12 10 13 14 0 (1057/64) (8575/512):=
  cover_leaf slice46_16can slice46_16can_ok68.1 slice46_16can_ok68.2
def slice46_17can:Plan:=⟨(8575/512),(4359/256),1,10,12,10,13,14,0,79203026,17854447,900426538,1000000000,2796291660544,(4645363471945/1087678837451390976),⟨0,0,0,0,0,38230614,0,2730759⟩⟩
private theorem slice46_17can_ok68 : Valid slice46_17can ∧ Priced slice46_17can :=
  tested68_sound slice46_17can (by decide +kernel) (fastPoints68 slice46_17can ⟨0,0,38230614,0,0⟩ ⟨0,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_17can_cover:Covers 12 10 13 14 0 (8575/512) (4359/256):=
  cover_leaf slice46_17can slice46_17can_ok68.1 slice46_17can_ok68.2
def slice46_18can:Plan:=⟨(4359/256),(82837421/4194300),0,6,12,10,13,14,0,70898879,20709356,880887428,1000000000,2031749998720,(271116248539/118230709209923584),⟨0,0,0,0,0,107855903,0,7703994⟩⟩
private theorem slice46_18can_ok68 : Valid slice46_18can ∧ Priced slice46_18can :=
  tested68_sound slice46_18can (by decide +kernel) (fastPoints68 slice46_18can ⟨0,0,107855903,0,0⟩ ⟨0,0,107855903,0,0⟩ (by decide +kernel))
theorem slice46_18can_cover:Covers 12 10 13 14 0 (4359/256) (82837421/4194300):=
  cover_leaf slice46_18can slice46_18can_ok68.1 slice46_18can_ok68.2
theorem coverX46_cover:Covers 12 10 13 14 0 (14680048/1048575) (82837421/4194300):= (join (join (join (join slice46_0can_cover slice46_1can_cover) (join slice46_2can_cover slice46_3can_cover)) (join (join slice46_4can_cover slice46_5can_cover) (join slice46_6can_cover (join slice46_7can_cover slice46_8can_cover)))) (join (join (join slice46_9can_cover slice46_10can_cover) (join slice46_11can_cover (join slice46_12can_cover slice46_13can_cover))) (join (join slice46_14can_cover slice46_15can_cover) (join slice46_16can_cover (join slice46_17can_cover slice46_18can_cover)))))
