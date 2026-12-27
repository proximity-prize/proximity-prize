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
def slice50_0can:Plan:=⟨(13631473/1048575),(1693/128),2,10,10,10,12,13,1,95477981,13869043,900426538,15084748800,53188824268800,(2722114170181/362559612483796992),⟨117849600,13094400,13094400,0,56601600,6430936273,0,0⟩⟩
private theorem slice50_0can_ok68 : Valid slice50_0can ∧ Priced slice50_0can :=
  tested68_sound slice50_0can (by decide +kernel) (fastPoints68 slice50_0can ⟨0,0,56601600,0,56601600⟩ ⟨13094400,0,56601600,0,56601600⟩ (by decide +kernel))
theorem slice50_0can_cover:Covers 10 10 12 13 1 (13631473/1048575) (1693/128):=
  cover_leaf slice50_0can slice50_0can_ok68.1 slice50_0can_ok68.2
def slice50_1can:Plan:=⟨(1693/128),(1721/128),2,10,10,10,12,13,1,95019229,14098419,897110047,35712,125920512,(4066903370933/541836325234409472),⟨279,31,31,0,134,134,0,0⟩⟩
private theorem slice50_1can_ok68 : Valid slice50_1can ∧ Priced slice50_1can :=
  tested68_sound slice50_1can (by decide +kernel) (fastPoints68 slice50_1can ⟨0,0,134,0,134⟩ ⟨31,0,134,0,134⟩ (by decide +kernel))
theorem slice50_1can_cover:Covers 10 10 12 13 1 (1693/128) (1721/128):=
  cover_leaf slice50_1can slice50_1can_ok68.1 slice50_1can_ok68.2
def slice50_2can:Plan:=⟨(1721/128),(1747/128),2,10,10,10,12,13,1,94593245,14311411,893817897,678528,2391168384,(4059791568053/539847933214851072),⟨0,0,0,0,1764,1764,403,31⟩⟩
private theorem slice50_2can_ok68 : Valid slice50_2can ∧ Priced slice50_2can :=
  tested68_sound slice50_2can (by decide +kernel) (fastPoints68 slice50_2can ⟨0,0,1764,403,1764⟩ ⟨0,0,1764,403,1764⟩ (by decide +kernel))
theorem slice50_2can_cover:Covers 10 10 12 13 1 (1721/128) (1747/128):=
  cover_leaf slice50_2can slice50_2can_ok68.1 slice50_2can_ok68.2
def slice50_3can:Plan:=⟨(1747/128),(1771/128),2,10,10,10,12,13,1,94200029,14508019,890549821,678528,2391168384,(8089799495345/1075748162808840192),⟨0,0,0,0,1764,1764,403,31⟩⟩
private theorem slice50_3can_ok68 : Valid slice50_3can ∧ Priced slice50_3can :=
  tested68_sound slice50_3can (by decide +kernel) (fastPoints68 slice50_3can ⟨0,0,1764,403,1764⟩ ⟨0,0,1764,403,1764⟩ (by decide +kernel))
theorem slice50_3can_cover:Covers 10 10 12 13 1 (1747/128) (1771/128):=
  cover_leaf slice50_3can slice50_3can_ok68.1 slice50_3can_ok68.2
def slice50_4can:Plan:=⟨(1771/128),(901/64),1,10,10,10,12,13,1,82295503,14761970,964615416,26496,70805376,(37156040375/9103253170028544),⟨0,0,0,0,0,0,1339,103⟩⟩
private theorem slice50_4can_ok68 : Valid slice50_4can ∧ Priced slice50_4can :=
  tested68_sound slice50_4can (by decide +kernel) (fastPoints68 slice50_4can ⟨0,0,0,1339,0⟩ ⟨0,0,0,1339,0⟩ (by decide +kernel))
theorem slice50_4can_cover:Covers 10 10 12 13 1 (1771/128) (901/64):=
  cover_leaf slice50_4can slice50_4can_ok68.1 slice50_4can_ok68.2
def slice50_5can:Plan:=⟨(901/64),(45088721/2796200),0,6,10,10,12,13,1,70898879,16908271,984102612,13248,24514560,(271116248539/132084016701505536),⟨0,0,0,0,0,0,1469,113⟩⟩
private theorem slice50_5can_ok68 : Valid slice50_5can ∧ Priced slice50_5can :=
  tested68_sound slice50_5can (by decide +kernel) (fastPoints68 slice50_5can ⟨0,0,0,1469,0⟩ ⟨0,0,0,1469,0⟩ (by decide +kernel))
theorem slice50_5can_cover:Covers 10 10 12 13 1 (901/64) (45088721/2796200):=
  cover_leaf slice50_5can slice50_5can_ok68.1 slice50_5can_ok68.2
theorem coverX50_cover:Covers 10 10 12 13 1 (13631473/1048575) (45088721/2796200):= (join (join slice50_0can_cover (join slice50_1can_cover slice50_2can_cover)) (join slice50_3can_cover (join slice50_4can_cover slice50_5can_cover)))
