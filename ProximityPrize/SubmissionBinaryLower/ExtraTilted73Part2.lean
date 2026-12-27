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
def slice49_0can:Plan:=⟨(1203/100),(1569/128),2,10,10,6,9,12,0,97509595,12853236,910524788,18432,64991232,(229279481249/30552142083260416),⟨144,16,16,0,67,0,67,0⟩⟩
private theorem slice49_0can_ok68 : Valid slice49_0can ∧ Priced slice49_0can :=
  tested68_sound slice49_0can (by decide +kernel) (fastPoints68 slice49_0can ⟨0,0,0,67,67⟩ ⟨16,0,0,67,67⟩ (by decide +kernel))
theorem slice49_0can_cover:Covers 10 6 9 12 0 (1203/100) (1569/128):=
  cover_leaf slice49_0can slice49_0can_ok68.1 slice49_0can_ok68.2
def slice49_1can:Plan:=⟨(1569/128),(1599/128),2,10,10,6,9,12,0,97018075,13098996,910524788,18432,64991232,(228802788769/30552142083260416),⟨144,16,16,0,67,0,67,0⟩⟩
private theorem slice49_1can_ok68 : Valid slice49_1can ∧ Priced slice49_1can :=
  tested68_sound slice49_1can (by decide +kernel) (fastPoints68 slice49_1can ⟨0,0,0,67,67⟩ ⟨16,0,0,67,67⟩ (by decide +kernel))
theorem slice49_1can_cover:Covers 10 6 9 12 0 (1569/128) (1599/128):=
  cover_leaf slice49_1can slice49_1can_ok68.1 slice49_1can_ok68.2
def slice49_2can:Plan:=⟨(1599/128),(407/32),2,10,10,6,9,12,0,96542939,13336564,907133631,82944,292322304,(685025958115/91315061208907776),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem slice49_2can_ok68 : Valid slice49_2can ∧ Priced slice49_2can :=
  tested68_sound slice49_2can (by decide +kernel) (fastPoints68 slice49_2can ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem slice49_2can_cover:Covers 10 6 9 12 0 (1599/128) (407/32):=
  cover_leaf slice49_2can slice49_2can_ok68.1 slice49_2can_ok68.2
def slice49_3can:Plan:=⟨(407/32),(1657/128),2,10,10,6,9,12,0,96067803,13574132,903767641,82944,292322304,(129943971211/17328805630705664),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem slice49_3can_ok68 : Valid slice49_3can ∧ Priced slice49_3can :=
  tested68_sound slice49_3can (by decide +kernel) (fastPoints68 slice49_3can ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem slice49_3can_cover:Covers 10 6 9 12 0 (407/32) (1657/128):=
  cover_leaf slice49_3can slice49_3can_ok68.1 slice49_3can_ok68.2
def slice49_4can:Plan:=⟨(1657/128),(1685/128),2,10,10,6,9,12,0,95609053,13803507,900426538,82944,292322304,(2723605114181/362559612483796992),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem slice49_4can_ok68 : Valid slice49_4can ∧ Priced slice49_4can :=
  tested68_sound slice49_4can (by decide +kernel) (fastPoints68 slice49_4can ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem slice49_4can_cover:Covers 10 6 9 12 0 (1657/128) (1685/128):=
  cover_leaf slice49_4can slice49_4can_ok68.1 slice49_4can_ok68.2
def slice49_5can:Plan:=⟨(1685/128),(107/8),2,10,10,6,9,12,0,95166685,14024691,897110047,82944,292322304,(4069365148853/541836325234409472),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem slice49_5can_ok68 : Valid slice49_5can ∧ Priced slice49_5can :=
  tested68_sound slice49_5can (by decide +kernel) (fastPoints68 slice49_5can ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem slice49_5can_cover:Covers 10 6 9 12 0 (1685/128) (107/8):=
  cover_leaf slice49_5can slice49_5can_ok68.1 slice49_5can_ok68.2
def slice49_6can:Plan:=⟨(107/8),(869/64),2,10,10,6,9,12,0,94740701,14237683,893817897,82944,292322304,(4062253345973/539847933214851072),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem slice49_6can_ok68 : Valid slice49_6can ∧ Priced slice49_6can :=
  tested68_sound slice49_6can (by decide +kernel) (fastPoints68 slice49_6can ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem slice49_6can_cover:Covers 10 6 9 12 0 (107/8) (869/64):=
  cover_leaf slice49_6can slice49_6can_ok68.1 slice49_6can_ok68.2
def slice49_7can:Plan:=⟨(869/64),(1767/128),1,10,10,6,9,12,0,82582222,14475251,972316943,20736,55289088,(595391209475/146814942358536192),⟨5670,630,630,0,0,1236,0,103⟩⟩
private theorem slice49_7can_ok68 : Valid slice49_7can ∧ Priced slice49_7can :=
  tested68_sound slice49_7can (by decide +kernel) (fastPoints68 slice49_7can ⟨0,0,1236,0,0⟩ ⟨630,0,1236,0,0⟩ (by decide +kernel))
theorem slice49_7can_cover:Covers 10 6 9 12 0 (869/64) (1767/128):=
  cover_leaf slice49_7can slice49_7can_ok68.1 slice49_7can_ok68.2
def slice49_8can:Plan:=⟨(1767/128),(1979/100),0,6,10,6,9,12,0,70898879,20751300,880887428,10368,19049472,(271116248539/118230709209923584),⟨0,0,0,0,0,1356,0,113⟩⟩
private theorem slice49_8can_ok68 : Valid slice49_8can ∧ Priced slice49_8can :=
  tested68_sound slice49_8can (by decide +kernel) (fastPoints68 slice49_8can ⟨0,0,1356,0,0⟩ ⟨0,0,1356,0,0⟩ (by decide +kernel))
theorem slice49_8can_cover:Covers 10 6 9 12 0 (1767/128) (1979/100):=
  cover_leaf slice49_8can slice49_8can_ok68.1 slice49_8can_ok68.2
theorem coverX49_cover:Covers 10 6 9 12 0 (1203/100) (1979/100):= (join (join (join slice49_0can_cover slice49_1can_cover) (join slice49_2can_cover slice49_3can_cover)) (join (join slice49_4can_cover slice49_5can_cover) (join slice49_6can_cover (join slice49_7can_cover slice49_8can_cover))))
