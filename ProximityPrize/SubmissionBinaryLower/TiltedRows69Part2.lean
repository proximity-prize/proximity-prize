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
def slice12_0canr0:Plan:=⟨(12582898/1048575),(13013863301/1073740800),2,10,10,8,11,12,1,97804925,12708851,914112031,1000000000,3526000000000,(591611093387/78872168531755008),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_0canr0_ok68 : Valid slice12_0canr0 ∧ Priced slice12_0canr0 :=
  tested68_sound slice12_0canr0 (by decide +kernel) (fastPoints68 slice12_0canr0 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_0canr0_cover:Covers 10 8 11 12 1 (12582898/1048575) (13013863301/1073740800):=
  cover_leaf slice12_0canr0 slice12_0canr0_ok68.1 slice12_0canr0_ok68.2
def slice12_0canr1:Plan:=⟨(13013863301/1073740800),(6267/512),2,10,10,8,11,12,1,97553019,12834804,914112031,1000000000,3526000000000,(8273570953975/1104210359444570112),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_0canr1_ok68 : Valid slice12_0canr1 ∧ Priced slice12_0canr1 :=
  tested68_sound slice12_0canr1 (by decide +kernel) (fastPoints68 slice12_0canr1 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_0canr1_cover:Covers 10 8 11 12 1 (13013863301/1073740800) (6267/512):=
  cover_leaf slice12_0canr1 slice12_0canr1_ok68.1 slice12_0canr1_ok68.2
theorem slice12_0can_cover:Covers 10 8 11 12 1 (12582898/1048575) (6267/512):=
  (join slice12_0canr0_cover slice12_0canr1_cover)
def slice12_1canr0:Plan:=⟨(6267/512),(6329/512),2,10,10,8,11,12,1,97299067,12961780,910694787,1000000000,3526000000000,(229075304177/30557846303145984),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_1canr0_ok68 : Valid slice12_1canr0 ∧ Priced slice12_1canr0 :=
  tested68_sound slice12_1canr0 (by decide +kernel) (fastPoints68 slice12_1canr0 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_1canr0_cover:Covers 10 8 11 12 1 (6267/512) (6329/512):=
  cover_leaf slice12_1canr0 slice12_1canr0_ok68.1 slice12_1canr0_ok68.2
def slice12_1canr1:Plan:=⟨(6329/512),(6391/512),2,10,10,8,11,12,1,97045115,13088756,910694787,1000000000,3526000000000,(686487039187/91673538909437952),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_1canr1_ok68 : Valid slice12_1canr1 ∧ Priced slice12_1canr1 :=
  tested68_sound slice12_1canr1 (by decide +kernel) (fastPoints68 slice12_1canr1 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_1canr1_cover:Covers 10 8 11 12 1 (6329/512) (6391/512):=
  cover_leaf slice12_1canr1 slice12_1canr1_ok68.1 slice12_1canr1_ok68.2
theorem slice12_1can_cover:Covers 10 8 11 12 1 (6267/512) (6391/512):=
  (join slice12_1canr0_cover slice12_1canr1_cover)
def slice12_2canr0:Plan:=⟨(6391/512),(25/2),2,10,10,8,11,12,1,97008251,13107188,907302997,1000000000,3526000000000,(686379783379/91332110148698112),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_2canr0_ok68 : Valid slice12_2canr0 ∧ Priced slice12_2canr0 :=
  tested68_sound slice12_2canr0 (by decide +kernel) (fastPoints68 slice12_2canr0 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_2canr0_cover:Covers 10 8 11 12 1 (6391/512) (25/2):=
  cover_leaf slice12_2canr0 slice12_2canr0_ok68.1 slice12_2canr0_ok68.2
theorem slice12_2can_cover:Covers 10 8 11 12 1 (6391/512) (25/2):=
  slice12_2canr0_cover
theorem cover12:Covers 10 8 11 12 1 (12582898/1048575) (25/2):= (join slice12_0can_cover (join slice12_1can_cover slice12_2can_cover))
def slice13_0canr0:Plan:=⟨(12582898/1048575),(13013863301/1073740800),2,10,10,10,11,12,1,97804925,12708851,914112031,1000000000,3524099995392,(591611093387/78872168531755008),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_0canr0_ok68 : Valid slice13_0canr0 ∧ Priced slice13_0canr0 :=
  tested68_sound slice13_0canr0 (by decide +kernel) (fastPoints68 slice13_0canr0 ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_0canr0_cover:Covers 10 10 11 12 1 (12582898/1048575) (13013863301/1073740800):=
  cover_leaf slice13_0canr0 slice13_0canr0_ok68.1 slice13_0canr0_ok68.2
def slice13_0canr1:Plan:=⟨(13013863301/1073740800),(6267/512),2,10,10,10,11,12,1,97553019,12834804,914112031,1000000000,3524099995392,(8273570953975/1104210359444570112),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_0canr1_ok68 : Valid slice13_0canr1 ∧ Priced slice13_0canr1 :=
  tested68_sound slice13_0canr1 (by decide +kernel) (fastPoints68 slice13_0canr1 ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_0canr1_cover:Covers 10 10 11 12 1 (13013863301/1073740800) (6267/512):=
  cover_leaf slice13_0canr1 slice13_0canr1_ok68.1 slice13_0canr1_ok68.2
theorem slice13_0can_cover:Covers 10 10 11 12 1 (12582898/1048575) (6267/512):=
  (join slice13_0canr0_cover slice13_0canr1_cover)
def slice13_1canr0:Plan:=⟨(6267/512),(6329/512),2,10,10,10,11,12,1,97299067,12961780,910694787,1000000000,3524099995392,(229075304177/30557846303145984),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_1canr0_ok68 : Valid slice13_1canr0 ∧ Priced slice13_1canr0 :=
  tested68_sound slice13_1canr0 (by decide +kernel) (fastPoints68 slice13_1canr0 ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_1canr0_cover:Covers 10 10 11 12 1 (6267/512) (6329/512):=
  cover_leaf slice13_1canr0 slice13_1canr0_ok68.1 slice13_1canr0_ok68.2
def slice13_1canr1:Plan:=⟨(6329/512),(6391/512),2,10,10,10,11,12,1,97045115,13088756,910694787,1000000000,3524099995392,(686487039187/91673538909437952),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_1canr1_ok68 : Valid slice13_1canr1 ∧ Priced slice13_1canr1 :=
  tested68_sound slice13_1canr1 (by decide +kernel) (fastPoints68 slice13_1canr1 ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_1canr1_cover:Covers 10 10 11 12 1 (6329/512) (6391/512):=
  cover_leaf slice13_1canr1 slice13_1canr1_ok68.1 slice13_1canr1_ok68.2
theorem slice13_1can_cover:Covers 10 10 11 12 1 (6267/512) (6391/512):=
  (join slice13_1canr0_cover slice13_1canr1_cover)
def slice13_2canr0:Plan:=⟨(6391/512),(25/2),2,10,10,10,11,12,1,97008251,13107188,907302997,1000000000,3524099995392,(686379783379/91332110148698112),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_2canr0_ok68 : Valid slice13_2canr0 ∧ Priced slice13_2canr0 :=
  tested68_sound slice13_2canr0 (by decide +kernel) (fastPoints68 slice13_2canr0 ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_2canr0_cover:Covers 10 10 11 12 1 (6391/512) (25/2):=
  cover_leaf slice13_2canr0 slice13_2canr0_ok68.1 slice13_2canr0_ok68.2
theorem slice13_2can_cover:Covers 10 10 11 12 1 (6391/512) (25/2):=
  slice13_2canr0_cover
theorem cover13:Covers 10 10 11 12 1 (12582898/1048575) (25/2):= (join slice13_0can_cover (join slice13_1can_cover slice13_2can_cover))
def slice14_0canr0:Plan:=⟨(10485748/1048575),(5420083663/536870400),2,10,8,6,8,10,1,102050425,10586101,942401790,1000000000,3523937577536,(2838665640959/379461081350799360),⟨299533420,42697483,42914497,0,435978020,325521,2770118,54253⟩⟩
private theorem slice14_0canr0_ok68 : Valid slice14_0canr0 ∧ Priced slice14_0canr0 :=
  tested68_sound slice14_0canr0 (by decide +kernel) (fastPoints68 slice14_0canr0 ⟨0,0,325521,2770118,2553109⟩ ⟨42914497,0,325521,2770118,2770123⟩ (by decide +kernel))
theorem slice14_0canr0_cover:Covers 8 6 8 10 1 (10485748/1048575) (5420083663/536870400):=
  cover_leaf slice14_0canr0 slice14_0canr0_ok68.1 slice14_0canr0_ok68.2
def slice14_0canr1:Plan:=⟨(5420083663/536870400),(2609/256),2,10,8,6,8,10,1,101849719,10686454,942401790,1000000000,3523937655872,(709016649653/94865270337699840),⟨299533420,42697483,42914497,0,2553105,325521,2770118,54253⟩⟩
private theorem slice14_0canr1_ok68 : Valid slice14_0canr1 ∧ Priced slice14_0canr1 :=
  tested68_sound slice14_0canr1 (by decide +kernel) (fastPoints68 slice14_0canr1 ⟨0,0,325521,2770114,2553105⟩ ⟨42914497,0,325521,2553100,2553105⟩ (by decide +kernel))
theorem slice14_0canr1_cover:Covers 8 6 8 10 1 (5420083663/536870400) (2609/256):=
  cover_leaf slice14_0canr1 slice14_0canr1_ok68.1 slice14_0canr1_ok68.2
theorem slice14_0can_cover:Covers 8 6 8 10 1 (10485748/1048575) (2609/256):=
  (join slice14_0canr0_cover slice14_0canr1_cover)
def slice14_1canr0:Plan:=⟨(2609/256),(10535/1024),2,10,8,6,8,10,1,101646967,10787830,938770181,1000000000,3523937655872,(561491753/75079211286528),⟨299533420,42697483,42914497,0,2553105,325521,2770118,54253⟩⟩
private theorem slice14_1canr0_ok68 : Valid slice14_1canr0 ∧ Priced slice14_1canr0 :=
  tested68_sound slice14_1canr0 (by decide +kernel) (fastPoints68 slice14_1canr0 ⟨0,0,325521,2770114,2553105⟩ ⟨42914497,0,325521,2553100,2553105⟩ (by decide +kernel))
theorem slice14_1canr0_cover:Covers 8 6 8 10 1 (2609/256) (10535/1024):=
  cover_leaf slice14_1canr0 slice14_1canr0_ok68.1 slice14_1canr0_ok68.2
def slice14_1canr1:Plan:=⟨(10535/1024),(5317/512),2,10,8,6,8,10,1,101444215,10889206,938770181,1000000000,3523937655872,(33097866739/4429673465905152),⟨299533420,42697483,42914497,0,2553105,325521,2770118,54253⟩⟩
private theorem slice14_1canr1_ok68 : Valid slice14_1canr1 ∧ Priced slice14_1canr1 :=
  tested68_sound slice14_1canr1 (by decide +kernel) (fastPoints68 slice14_1canr1 ⟨0,0,325521,2770114,2553105⟩ ⟨42914497,0,325521,2553100,2553105⟩ (by decide +kernel))
theorem slice14_1canr1_cover:Covers 8 6 8 10 1 (10535/1024) (5317/512):=
  cover_leaf slice14_1canr1 slice14_1canr1_ok68.1 slice14_1canr1_ok68.2
theorem slice14_1can_cover:Covers 8 6 8 10 1 (2609/256) (5317/512):=
  (join slice14_1canr0_cover slice14_1canr1_cover)
def slice14_2canr0:Plan:=⟨(5317/512),(21/2),2,10,8,6,8,10,1,101202551,11010038,935166453,1000000000,3523937655872,(33061934323/4412668943794176),⟨299533420,42697483,42914497,0,2553105,325521,2770118,54253⟩⟩
private theorem slice14_2canr0_ok68 : Valid slice14_2canr0 ∧ Priced slice14_2canr0 :=
  tested68_sound slice14_2canr0 (by decide +kernel) (fastPoints68 slice14_2canr0 ⟨0,0,325521,2770114,2553105⟩ ⟨42914497,0,325521,2553100,2553105⟩ (by decide +kernel))
theorem slice14_2canr0_cover:Covers 8 6 8 10 1 (5317/512) (21/2):=
  cover_leaf slice14_2canr0 slice14_2canr0_ok68.1 slice14_2canr0_ok68.2
theorem slice14_2can_cover:Covers 8 6 8 10 1 (5317/512) (21/2):=
  slice14_2canr0_cover
theorem cover14:Covers 8 6 8 10 1 (10485748/1048575) (21/2):= (join slice14_0can_cover (join slice14_1can_cover slice14_2can_cover))
def slice15_0canr0:Plan:=⟨(10485748/1048575),(5420083663/536870400),2,10,8,6,9,10,1,102050425,10586101,942401790,1000000000,3524125016320,(2838665640959/379461081350799360),⟨299370660,42534722,43077257,0,436105520,436105520,0,54253⟩⟩
private theorem slice15_0canr0_ok68 : Valid slice15_0canr0 ∧ Priced slice15_0canr0 :=
  tested68_sound slice15_0canr0 (by decide +kernel) (fastPoints68 slice15_0canr0 ⟨0,0,436105520,0,435562990⟩ ⟨43077257,0,436105515,0,436105520⟩ (by decide +kernel))
theorem slice15_0canr0_cover:Covers 8 6 9 10 1 (10485748/1048575) (5420083663/536870400):=
  cover_leaf slice15_0canr0 slice15_0canr0_ok68.1 slice15_0canr0_ok68.2
def slice15_0canr1:Plan:=⟨(5420083663/536870400),(2609/256),2,10,8,6,9,10,1,101849719,10686454,942401790,1000000000,3524124993472,(709016649653/94865270337699840),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem slice15_0canr1_ok68 : Valid slice15_0canr1 ∧ Priced slice15_0canr1 :=
  tested68_sound slice15_0canr1 (by decide +kernel) (fastPoints68 slice15_0canr1 ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem slice15_0canr1_cover:Covers 8 6 9 10 1 (5420083663/536870400) (2609/256):=
  cover_leaf slice15_0canr1 slice15_0canr1_ok68.1 slice15_0canr1_ok68.2
theorem slice15_0can_cover:Covers 8 6 9 10 1 (10485748/1048575) (2609/256):=
  (join slice15_0canr0_cover slice15_0canr1_cover)
def slice15_1canr0:Plan:=⟨(2609/256),(10535/1024),2,10,8,6,9,10,1,101646967,10787830,938770181,1000000000,3524125155968,(561491753/75079211286528),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice15_1canr0_ok68 : Valid slice15_1canr0 ∧ Priced slice15_1canr0 :=
  tested68_sound slice15_1canr0 (by decide +kernel) (fastPoints68 slice15_1canr0 ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice15_1canr0_cover:Covers 8 6 9 10 1 (2609/256) (10535/1024):=
  cover_leaf slice15_1canr0 slice15_1canr0_ok68.1 slice15_1canr0_ok68.2
def slice15_1canr1:Plan:=⟨(10535/1024),(5317/512),2,10,8,6,9,10,1,101444215,10889206,938770181,1000000000,3524125155968,(33097866739/4429673465905152),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice15_1canr1_ok68 : Valid slice15_1canr1 ∧ Priced slice15_1canr1 :=
  tested68_sound slice15_1canr1 (by decide +kernel) (fastPoints68 slice15_1canr1 ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice15_1canr1_cover:Covers 8 6 9 10 1 (10535/1024) (5317/512):=
  cover_leaf slice15_1canr1 slice15_1canr1_ok68.1 slice15_1canr1_ok68.2
theorem slice15_1can_cover:Covers 8 6 9 10 1 (2609/256) (5317/512):=
  (join slice15_1canr0_cover slice15_1canr1_cover)
def slice15_2canr0:Plan:=⟨(5317/512),(1051/100),2,10,8,6,9,10,1,101181579,11020524,935166453,1000000000,3524125155968,(132235264195/17650675775176704),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice15_2canr0_ok68 : Valid slice15_2canr0 ∧ Priced slice15_2canr0 :=
  tested68_sound slice15_2canr0 (by decide +kernel) (fastPoints68 slice15_2canr0 ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice15_2canr0_cover:Covers 8 6 9 10 1 (5317/512) (1051/100):=
  cover_leaf slice15_2canr0 slice15_2canr0_ok68.1 slice15_2canr0_ok68.2
theorem slice15_2can_cover:Covers 8 6 9 10 1 (5317/512) (1051/100):=
  slice15_2canr0_cover
theorem cover15:Covers 8 6 9 10 1 (10485748/1048575) (1051/100):= (join slice15_0can_cover (join slice15_1can_cover slice15_2can_cover))
def slice16_0canr0:Plan:=⟨(6291448/1048575),(1632631019/268435200),2,5,4,4,5,6,0,80924897,6377465,1306224769,1000000000,1916200028288,(370989606107/131488890564378624),⟨25520833,0,25520833,0,61439043,86959877,0,4253472⟩⟩
private theorem slice16_0canr0_ok68 : Valid slice16_0canr0 ∧ Priced slice16_0canr0 :=
  tested68_sound slice16_0canr0 (by decide +kernel) (fastPoints68 slice16_0canr0 ⟨0,0,86959875,0,61439043⟩ ⟨25520833,0,61439042,0,61439043⟩ (by decide +kernel))
theorem slice16_0canr0_cover:Covers 4 4 5 6 0 (6291448/1048575) (1632631019/268435200):=
  cover_leaf slice16_0canr0 slice16_0canr0_ok68.1 slice16_0canr0_ok68.2
def slice16_0canr1:Plan:=⟨(1632631019/268435200),(789/128),2,5,4,4,5,6,0,80752863,6463482,1306224769,1000000000,1916200028288,(4447695965305/1577866686772543488),⟨25520833,0,25520833,0,61439043,86959877,0,4253472⟩⟩
private theorem slice16_0canr1_ok68 : Valid slice16_0canr1 ∧ Priced slice16_0canr1 :=
  tested68_sound slice16_0canr1 (by decide +kernel) (fastPoints68 slice16_0canr1 ⟨0,0,86959875,0,61439043⟩ ⟨25520833,0,61439042,0,61439043⟩ (by decide +kernel))
theorem slice16_0canr1_cover:Covers 4 4 5 6 0 (1632631019/268435200) (789/128):=
  cover_leaf slice16_0canr1 slice16_0canr1_ok68.1 slice16_0canr1_ok68.2
theorem slice16_0can_cover:Covers 4 4 5 6 0 (6291448/1048575) (789/128):=
  (join slice16_0canr0_cover slice16_0canr1_cover)
def slice16_1canr0:Plan:=⟨(789/128),(3191/512),2,5,4,4,5,6,0,80609503,6535162,1306224769,1000000000,1916200028288,(1108039381979/394466671693135872),⟨25520833,0,25520833,0,61439043,86959877,0,4253472⟩⟩
private theorem slice16_1canr0_ok68 : Valid slice16_1canr0 ∧ Priced slice16_1canr0 :=
  tested68_sound slice16_1canr0 (by decide +kernel) (fastPoints68 slice16_1canr0 ⟨0,0,86959875,0,61439043⟩ ⟨25520833,0,61439042,0,61439043⟩ (by decide +kernel))
theorem slice16_1canr0_cover:Covers 4 4 5 6 0 (789/128) (3191/512):=
  cover_leaf slice16_1canr0 slice16_1canr0_ok68.1 slice16_1canr0_ok68.2
def slice16_1canr1:Plan:=⟨(3191/512),(1613/256),2,5,4,4,5,6,0,80466143,6606842,1306224769,1000000000,1916200028288,(369063635273/131488890564378624),⟨25520833,0,25520833,0,61439043,86959877,0,4253472⟩⟩
private theorem slice16_1canr1_ok68 : Valid slice16_1canr1 ∧ Priced slice16_1canr1 :=
  tested68_sound slice16_1canr1 (by decide +kernel) (fastPoints68 slice16_1canr1 ⟨0,0,86959875,0,61439043⟩ ⟨25520833,0,61439042,0,61439043⟩ (by decide +kernel))
theorem slice16_1canr1_cover:Covers 4 4 5 6 0 (3191/512) (1613/256):=
  cover_leaf slice16_1canr1 slice16_1canr1_ok68.1 slice16_1canr1_ok68.2
theorem slice16_1can_cover:Covers 4 4 5 6 0 (789/128) (1613/256):=
  (join slice16_1canr0_cover slice16_1canr1_cover)
def slice16_2canr0:Plan:=⟨(1613/256),(6527/1024),2,10,4,4,5,6,0,109855343,6683642,1000455337,10000000000,33562000000000,(187324512857/25177282930802688),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_2canr0_ok68 : Valid slice16_2canr0 ∧ Priced slice16_2canr0 :=
  tested68_sound slice16_2canr0 (by decide +kernel) (fastPoints68 slice16_2canr0 ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_2canr0_cover:Covers 4 4 5 6 0 (1613/256) (6527/1024):=
  cover_leaf slice16_2canr0 slice16_2canr0_ok68.1 slice16_2canr0_ok68.2
def slice16_2canr1:Plan:=⟨(6527/1024),(3301/512),2,10,4,4,5,6,0,109701743,6760442,1000455337,10000000000,33562000000000,(187181242457/25177282930802688),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_2canr1_ok68 : Valid slice16_2canr1 ∧ Priced slice16_2canr1 :=
  tested68_sound slice16_2canr1 (by decide +kernel) (fastPoints68 slice16_2canr1 ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_2canr1_cover:Covers 4 4 5 6 0 (6527/1024) (3301/512):=
  cover_leaf slice16_2canr1 slice16_2canr1_ok68.1 slice16_2canr1_ok68.2
theorem slice16_2can_cover:Covers 4 4 5 6 0 (1613/256) (3301/512):=
  (join slice16_2canr0_cover slice16_2canr1_cover)
def slice16_3canr0:Plan:=⟨(3301/512),(1671/256),2,10,4,4,5,6,0,109533807,6844410,996363492,10000000000,33562000000000,(187024600153/25074308279697408),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_3canr0_ok68 : Valid slice16_3canr0 ∧ Priced slice16_3canr0 :=
  tested68_sound slice16_3canr0 (by decide +kernel) (fastPoints68 slice16_3canr0 ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_3canr0_cover:Covers 4 4 5 6 0 (3301/512) (1671/256):=
  cover_leaf slice16_3canr0 slice16_3canr0_ok68.1 slice16_3canr0_ok68.2
def slice16_3canr1:Plan:=⟨(1671/256),(3383/512),2,10,4,4,5,6,0,109365871,6928378,996363492,10000000000,33562000000000,(62289319283/8358102759899136),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_3canr1_ok68 : Valid slice16_3canr1 ∧ Priced slice16_3canr1 :=
  tested68_sound slice16_3canr1 (by decide +kernel) (fastPoints68 slice16_3canr1 ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_3canr1_cover:Covers 4 4 5 6 0 (1671/256) (3383/512):=
  cover_leaf slice16_3canr1 slice16_3canr1_ok68.1 slice16_3canr1_ok68.2
theorem slice16_3can_cover:Covers 4 4 5 6 0 (3301/512) (3383/512):=
  (join slice16_3canr0_cover slice16_3canr1_cover)
def slice16_4canr0:Plan:=⟨(3383/512),(6855/1024),2,10,4,4,5,6,0,109183599,7019514,996363492,10000000000,33562000000000,(186697943641/25074308279697408),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_4canr0_ok68 : Valid slice16_4canr0 ∧ Priced slice16_4canr0 :=
  tested68_sound slice16_4canr0 (by decide +kernel) (fastPoints68 slice16_4canr0 ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_4canr0_cover:Covers 4 4 5 6 0 (3383/512) (6855/1024):=
  cover_leaf slice16_4canr0 slice16_4canr0_ok68.1 slice16_4canr0_ok68.2
def slice16_4canr1:Plan:=⟨(6855/1024),(217/32),2,10,4,4,5,6,0,109001327,7110650,992304981,10000000000,33562000000000,(496152727433/66592460016451584),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_4canr1_ok68 : Valid slice16_4canr1 ∧ Priced slice16_4canr1 :=
  tested68_sound slice16_4canr1 (by decide +kernel) (fastPoints68 slice16_4canr1 ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_4canr1_cover:Covers 4 4 5 6 0 (6855/1024) (217/32):=
  cover_leaf slice16_4canr1 slice16_4canr1_ok68.1 slice16_4canr1_ok68.2
theorem slice16_4can_cover:Covers 4 4 5 6 0 (3383/512) (217/32):=
  (join slice16_4canr0_cover slice16_4canr1_cover)
def slice16_5canr0:Plan:=⟨(217/32),(3533/512),1,10,4,4,5,6,0,89827095,7235578,1162820531,1000000000,2277400000768,(1686292995685/468213389227720704),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_5canr0_ok68 : Valid slice16_5canr0 ∧ Priced slice16_5canr0 :=
  tested68_sound slice16_5canr0 (by decide +kernel) (fastPoints68 slice16_5canr0 ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_5canr0_cover:Covers 4 4 5 6 0 (217/32) (3533/512):=
  cover_leaf slice16_5canr0 slice16_5canr0_ok68.1 slice16_5canr0_ok68.2
def slice16_5canr1:Plan:=⟨(3533/512),(1797/256),1,10,4,4,5,6,0,89702168,7360505,1157296439,1000000000,2277400000768,(2527583860015/698983643992817664),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_5canr1_ok68 : Valid slice16_5canr1 ∧ Priced slice16_5canr1 :=
  tested68_sound slice16_5canr1 (by decide +kernel) (fastPoints68 slice16_5canr1 ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_5canr1_cover:Covers 4 4 5 6 0 (3533/512) (1797/256):=
  cover_leaf slice16_5canr1 slice16_5canr1_ok68.1 slice16_5canr1_ok68.2
theorem slice16_5can_cover:Covers 4 4 5 6 0 (217/32) (1797/256):=
  (join slice16_5canr0_cover slice16_5canr1_cover)
def slice16_6canr0:Plan:=⟨(1797/256),(7361/1024),1,10,4,4,5,6,0,89525016,7537657,1151824585,1000000000,2277400000768,(504990497699/139135750967918592),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_6canr0_ok68 : Valid slice16_6canr0 ∧ Priced slice16_6canr0 :=
  tested68_sound slice16_6canr0 (by decide +kernel) (fastPoints68 slice16_6canr0 ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_6canr0_cover:Covers 4 4 5 6 0 (1797/256) (7361/1024):=
  cover_leaf slice16_6canr0 slice16_6canr0_ok68.1 slice16_6canr0_ok68.2
def slice16_6canr1:Plan:=⟨(7361/1024),(3767/512),1,10,4,4,5,6,0,89347864,7714809,1146404230,1000000000,2277400000768,(504464223395/138480994008170496),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_6canr1_ok68 : Valid slice16_6canr1 ∧ Priced slice16_6canr1 :=
  tested68_sound slice16_6canr1 (by decide +kernel) (fastPoints68 slice16_6canr1 ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_6canr1_cover:Covers 4 4 5 6 0 (7361/1024) (3767/512):=
  cover_leaf slice16_6canr1 slice16_6canr1_ok68.1 slice16_6canr1_ok68.2
theorem slice16_6can_cover:Covers 4 4 5 6 0 (1797/256) (3767/512):=
  (join slice16_6canr0_cover slice16_6canr1_cover)
def slice16_7canr0:Plan:=⟨(3767/512),(3887/512),1,10,4,4,5,6,0,89102104,7960569,1141034652,1000000000,2277400000768,(627806312891/172290463380799488),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_7canr0_ok68 : Valid slice16_7canr0 ∧ Priced slice16_7canr0 :=
  tested68_sound slice16_7canr0 (by decide +kernel) (fastPoints68 slice16_7canr0 ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_7canr0_cover:Covers 4 4 5 6 0 (3767/512) (3887/512):=
  cover_leaf slice16_7canr0 slice16_7canr0_ok68.1 slice16_7canr0_ok68.2
def slice16_7canr1:Plan:=⟨(3887/512),(4007/512),1,10,4,4,5,6,0,88856344,8206329,1130444995,1000000000,2277400000768,(32995513529/8983762037637120),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_7canr1_ok68 : Valid slice16_7canr1 ∧ Priced slice16_7canr1 :=
  tested68_sound slice16_7canr1 (by decide +kernel) (fastPoints68 slice16_7canr1 ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_7canr1_cover:Covers 4 4 5 6 0 (3887/512) (4007/512):=
  cover_leaf slice16_7canr1 slice16_7canr1_ok68.1 slice16_7canr1_ok68.2
theorem slice16_7can_cover:Covers 4 4 5 6 0 (3767/512) (4007/512):=
  (join slice16_7canr0_cover slice16_7canr1_cover)
def slice16_8canr0:Plan:=⟨(4007/512),(8337/1024),1,10,4,4,5,6,0,88525593,8537080,1125223537,1000000000,2277400000768,(625714874885/169903064956796928),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_8canr0_ok68 : Valid slice16_8canr0 ∧ Priced slice16_8canr0 :=
  tested68_sound slice16_8canr0 (by decide +kernel) (fastPoints68 slice16_8canr0 ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_8canr0_cover:Covers 4 4 5 6 0 (4007/512) (8337/1024):=
  cover_leaf slice16_8canr0 slice16_8canr0_ok68.1 slice16_8canr0_ok68.2
def slice16_8canr1:Plan:=⟨(8337/1024),(2165/256),1,10,4,4,5,6,0,88194841,8867832,1114924001,1000000000,2277400000768,(624514989317/168347887095250944),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_8canr1_ok68 : Valid slice16_8canr1 ∧ Priced slice16_8canr1 :=
  tested68_sound slice16_8canr1 (by decide +kernel) (fastPoints68 slice16_8canr1 ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_8canr1_cover:Covers 4 4 5 6 0 (8337/1024) (2165/256):=
  cover_leaf slice16_8canr1 slice16_8canr1_ok68.1 slice16_8canr1_ok68.2
theorem slice16_8can_cover:Covers 4 4 5 6 0 (4007/512) (2165/256):=
  (join slice16_8canr0_cover slice16_8canr1_cover)
def slice16_9canr0:Plan:=⟨(2165/256),(9085/1024),1,10,4,4,5,6,0,87759641,9303032,1099823439,1000000000,2319400002816,(451743019015/120776566241230848),⟨0,0,0,0,0,90104167,0,15017361⟩⟩
private theorem slice16_9canr0_ok68 : Valid slice16_9canr0 ∧ Priced slice16_9canr0 :=
  tested68_sound slice16_9canr0 (by decide +kernel) (fastPoints68 slice16_9canr0 ⟨0,0,90104166,0,0⟩ ⟨0,0,90104166,0,0⟩ (by decide +kernel))
theorem slice16_9canr0_cover:Covers 4 4 5 6 0 (2165/256) (9085/1024):=
  cover_leaf slice16_9canr0 slice16_9canr0_ok68.1 slice16_9canr0_ok68.2
def slice16_9canr1:Plan:=⟨(9085/1024),(4755/512),1,10,4,4,5,6,0,87324442,9738231,1089981612,1000000000,2319400002816,(4956855773611/1316653699719757824),⟨0,0,0,0,0,90104167,0,15017361⟩⟩
private theorem slice16_9canr1_ok68 : Valid slice16_9canr1 ∧ Priced slice16_9canr1 :=
  tested68_sound slice16_9canr1 (by decide +kernel) (fastPoints68 slice16_9canr1 ⟨0,0,90104166,0,0⟩ ⟨0,0,90104166,0,0⟩ (by decide +kernel))
theorem slice16_9canr1_cover:Covers 4 4 5 6 0 (9085/1024) (4755/512):=
  cover_leaf slice16_9canr1 slice16_9canr1_ok68.1 slice16_9canr1_ok68.2
theorem slice16_9can_cover:Covers 4 4 5 6 0 (2165/256) (4755/512):=
  (join slice16_9canr0_cover slice16_9canr1_cover)
def slice16_10canr0:Plan:=⟨(4755/512),(151/16),1,5,4,4,5,6,0,72395346,9895927,1239750186,1000000000,1651399998976,(1084308303047/499189359757492224),⟨0,0,0,0,2459491,87355324,0,14149306⟩⟩
private theorem slice16_10canr0_ok68 : Valid slice16_10canr0 ∧ Priced slice16_10canr0 :=
  tested68_sound slice16_10canr0 (by decide +kernel) (fastPoints68 slice16_10canr0 ⟨0,0,87355324,0,2459488⟩ ⟨0,0,87355324,0,2459488⟩ (by decide +kernel))
theorem slice16_10canr0_cover:Covers 4 4 5 6 0 (4755/512) (151/16):=
  cover_leaf slice16_10canr0 slice16_10canr0_ok68.1 slice16_10canr0_ok68.2
theorem slice16_10can_cover:Covers 4 4 5 6 0 (4755/512) (151/16):=
  slice16_10canr0_cover
theorem cover16:Covers 4 4 5 6 0 (6291448/1048575) (151/16):= (join (join (join slice16_0can_cover slice16_1can_cover) (join slice16_2can_cover (join slice16_3can_cover slice16_4can_cover))) (join (join slice16_5can_cover (join slice16_6can_cover slice16_7can_cover)) (join slice16_8can_cover (join slice16_9can_cover slice16_10can_cover))))
def slice17_0canr0:Plan:=⟨(12582898/1048575),(13013863301/1073740800),2,10,10,4,10,12,0,97804925,12708851,914112031,1000000000,3526000000000,(591611093387/78872168531755008),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_0canr0_ok68 : Valid slice17_0canr0 ∧ Priced slice17_0canr0 :=
  tested68_sound slice17_0canr0 (by decide +kernel) (fastPoints68 slice17_0canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_0canr0_cover:Covers 10 4 10 12 0 (12582898/1048575) (13013863301/1073740800):=
  cover_leaf slice17_0canr0 slice17_0canr0_ok68.1 slice17_0canr0_ok68.2
def slice17_0canr1:Plan:=⟨(13013863301/1073740800),(6267/512),2,10,10,4,10,12,0,97553019,12834804,914112031,1000000000,3526000000000,(8273570953975/1104210359444570112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_0canr1_ok68 : Valid slice17_0canr1 ∧ Priced slice17_0canr1 :=
  tested68_sound slice17_0canr1 (by decide +kernel) (fastPoints68 slice17_0canr1 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_0canr1_cover:Covers 10 4 10 12 0 (13013863301/1073740800) (6267/512):=
  cover_leaf slice17_0canr1 slice17_0canr1_ok68.1 slice17_0canr1_ok68.2
theorem slice17_0can_cover:Covers 10 4 10 12 0 (12582898/1048575) (6267/512):=
  (join slice17_0canr0_cover slice17_0canr1_cover)
def slice17_1canr0:Plan:=⟨(6267/512),(6329/512),2,10,10,4,10,12,0,97299067,12961780,910694787,1000000000,3526000000000,(229075304177/30557846303145984),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_1canr0_ok68 : Valid slice17_1canr0 ∧ Priced slice17_1canr0 :=
  tested68_sound slice17_1canr0 (by decide +kernel) (fastPoints68 slice17_1canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_1canr0_cover:Covers 10 4 10 12 0 (6267/512) (6329/512):=
  cover_leaf slice17_1canr0 slice17_1canr0_ok68.1 slice17_1canr0_ok68.2
def slice17_1canr1:Plan:=⟨(6329/512),(6391/512),2,10,10,4,10,12,0,97045115,13088756,910694787,1000000000,3526000000000,(686487039187/91673538909437952),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_1canr1_ok68 : Valid slice17_1canr1 ∧ Priced slice17_1canr1 :=
  tested68_sound slice17_1canr1 (by decide +kernel) (fastPoints68 slice17_1canr1 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_1canr1_cover:Covers 10 4 10 12 0 (6329/512) (6391/512):=
  cover_leaf slice17_1canr1 slice17_1canr1_ok68.1 slice17_1canr1_ok68.2
theorem slice17_1can_cover:Covers 10 4 10 12 0 (6267/512) (6391/512):=
  (join slice17_1canr0_cover slice17_1canr1_cover)
def slice17_2canr0:Plan:=⟨(6391/512),(25/2),2,10,10,4,10,12,0,97008251,13107188,907302997,1000000000,3526000000000,(686379783379/91332110148698112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_2canr0_ok68 : Valid slice17_2canr0 ∧ Priced slice17_2canr0 :=
  tested68_sound slice17_2canr0 (by decide +kernel) (fastPoints68 slice17_2canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_2canr0_cover:Covers 10 4 10 12 0 (6391/512) (25/2):=
  cover_leaf slice17_2canr0 slice17_2canr0_ok68.1 slice17_2canr0_ok68.2
theorem slice17_2can_cover:Covers 10 4 10 12 0 (6391/512) (25/2):=
  slice17_2canr0_cover
theorem cover17:Covers 10 4 10 12 0 (12582898/1048575) (25/2):= (join slice17_0can_cover (join slice17_1can_cover slice17_2can_cover))
def slice18_0canr0:Plan:=⟨(12582898/1048575),(13013863301/1073740800),2,10,10,4,11,12,0,97804925,12708851,914112031,1000000000,3526000000000,(591611093387/78872168531755008),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_0canr0_ok68 : Valid slice18_0canr0 ∧ Priced slice18_0canr0 :=
  tested68_sound slice18_0canr0 (by decide +kernel) (fastPoints68 slice18_0canr0 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_0canr0_cover:Covers 10 4 11 12 0 (12582898/1048575) (13013863301/1073740800):=
  cover_leaf slice18_0canr0 slice18_0canr0_ok68.1 slice18_0canr0_ok68.2
def slice18_0canr1:Plan:=⟨(13013863301/1073740800),(6267/512),2,10,10,4,11,12,0,97553019,12834804,914112031,1000000000,3526000000000,(8273570953975/1104210359444570112),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_0canr1_ok68 : Valid slice18_0canr1 ∧ Priced slice18_0canr1 :=
  tested68_sound slice18_0canr1 (by decide +kernel) (fastPoints68 slice18_0canr1 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_0canr1_cover:Covers 10 4 11 12 0 (13013863301/1073740800) (6267/512):=
  cover_leaf slice18_0canr1 slice18_0canr1_ok68.1 slice18_0canr1_ok68.2
theorem slice18_0can_cover:Covers 10 4 11 12 0 (12582898/1048575) (6267/512):=
  (join slice18_0canr0_cover slice18_0canr1_cover)
def slice18_1canr0:Plan:=⟨(6267/512),(6329/512),2,10,10,4,11,12,0,97299067,12961780,910694787,1000000000,3526000000000,(229075304177/30557846303145984),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_1canr0_ok68 : Valid slice18_1canr0 ∧ Priced slice18_1canr0 :=
  tested68_sound slice18_1canr0 (by decide +kernel) (fastPoints68 slice18_1canr0 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_1canr0_cover:Covers 10 4 11 12 0 (6267/512) (6329/512):=
  cover_leaf slice18_1canr0 slice18_1canr0_ok68.1 slice18_1canr0_ok68.2
def slice18_1canr1:Plan:=⟨(6329/512),(6391/512),2,10,10,4,11,12,0,97045115,13088756,910694787,1000000000,3526000000000,(686487039187/91673538909437952),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_1canr1_ok68 : Valid slice18_1canr1 ∧ Priced slice18_1canr1 :=
  tested68_sound slice18_1canr1 (by decide +kernel) (fastPoints68 slice18_1canr1 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_1canr1_cover:Covers 10 4 11 12 0 (6329/512) (6391/512):=
  cover_leaf slice18_1canr1 slice18_1canr1_ok68.1 slice18_1canr1_ok68.2
theorem slice18_1can_cover:Covers 10 4 11 12 0 (6267/512) (6391/512):=
  (join slice18_1canr0_cover slice18_1canr1_cover)
def slice18_2canr0:Plan:=⟨(6391/512),(25/2),2,10,10,4,11,12,0,97008251,13107188,907302997,1000000000,3526000000000,(686379783379/91332110148698112),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_2canr0_ok68 : Valid slice18_2canr0 ∧ Priced slice18_2canr0 :=
  tested68_sound slice18_2canr0 (by decide +kernel) (fastPoints68 slice18_2canr0 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_2canr0_cover:Covers 10 4 11 12 0 (6391/512) (25/2):=
  cover_leaf slice18_2canr0 slice18_2canr0_ok68.1 slice18_2canr0_ok68.2
theorem slice18_2can_cover:Covers 10 4 11 12 0 (6391/512) (25/2):=
  slice18_2canr0_cover
theorem cover18:Covers 10 4 11 12 0 (12582898/1048575) (25/2):= (join slice18_0can_cover (join slice18_1can_cover slice18_2can_cover))
def slice19_0canr0:Plan:=⟨(12582898/1048575),(13013863301/1073740800),2,10,10,4,9,12,0,97804925,12708851,914112031,1000000000,3526000000000,(591611093387/78872168531755008),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_0canr0_ok68 : Valid slice19_0canr0 ∧ Priced slice19_0canr0 :=
  tested68_sound slice19_0canr0 (by decide +kernel) (fastPoints68 slice19_0canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_0canr0_cover:Covers 10 4 9 12 0 (12582898/1048575) (13013863301/1073740800):=
  cover_leaf slice19_0canr0 slice19_0canr0_ok68.1 slice19_0canr0_ok68.2
def slice19_0canr1:Plan:=⟨(13013863301/1073740800),(6267/512),2,10,10,4,9,12,0,97553019,12834804,914112031,1000000000,3526000000000,(8273570953975/1104210359444570112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_0canr1_ok68 : Valid slice19_0canr1 ∧ Priced slice19_0canr1 :=
  tested68_sound slice19_0canr1 (by decide +kernel) (fastPoints68 slice19_0canr1 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_0canr1_cover:Covers 10 4 9 12 0 (13013863301/1073740800) (6267/512):=
  cover_leaf slice19_0canr1 slice19_0canr1_ok68.1 slice19_0canr1_ok68.2
theorem slice19_0can_cover:Covers 10 4 9 12 0 (12582898/1048575) (6267/512):=
  (join slice19_0canr0_cover slice19_0canr1_cover)
def slice19_1canr0:Plan:=⟨(6267/512),(6329/512),2,10,10,4,9,12,0,97299067,12961780,910694787,1000000000,3526000000000,(229075304177/30557846303145984),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_1canr0_ok68 : Valid slice19_1canr0 ∧ Priced slice19_1canr0 :=
  tested68_sound slice19_1canr0 (by decide +kernel) (fastPoints68 slice19_1canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_1canr0_cover:Covers 10 4 9 12 0 (6267/512) (6329/512):=
  cover_leaf slice19_1canr0 slice19_1canr0_ok68.1 slice19_1canr0_ok68.2
def slice19_1canr1:Plan:=⟨(6329/512),(6391/512),2,10,10,4,9,12,0,97045115,13088756,910694787,1000000000,3526000000000,(686487039187/91673538909437952),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_1canr1_ok68 : Valid slice19_1canr1 ∧ Priced slice19_1canr1 :=
  tested68_sound slice19_1canr1 (by decide +kernel) (fastPoints68 slice19_1canr1 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_1canr1_cover:Covers 10 4 9 12 0 (6329/512) (6391/512):=
  cover_leaf slice19_1canr1 slice19_1canr1_ok68.1 slice19_1canr1_ok68.2
theorem slice19_1can_cover:Covers 10 4 9 12 0 (6267/512) (6391/512):=
  (join slice19_1canr0_cover slice19_1canr1_cover)
def slice19_2canr0:Plan:=⟨(6391/512),(25/2),2,10,10,4,9,12,0,97008251,13107188,907302997,1000000000,3526000000000,(686379783379/91332110148698112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_2canr0_ok68 : Valid slice19_2canr0 ∧ Priced slice19_2canr0 :=
  tested68_sound slice19_2canr0 (by decide +kernel) (fastPoints68 slice19_2canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_2canr0_cover:Covers 10 4 9 12 0 (6391/512) (25/2):=
  cover_leaf slice19_2canr0 slice19_2canr0_ok68.1 slice19_2canr0_ok68.2
theorem slice19_2can_cover:Covers 10 4 9 12 0 (6391/512) (25/2):=
  slice19_2canr0_cover
theorem cover19:Covers 10 4 9 12 0 (12582898/1048575) (25/2):= (join slice19_0can_cover (join slice19_1can_cover slice19_2can_cover))
def slice20_0canr0:Plan:=⟨(7340023/1048575),(71/10),2,10,4,4,6,7,0,108332861,7444883,988279400,1000000000,3367000000000,(494523230147/66322307848601600),⟨0,0,0,0,0,444739937,54687500,7812500⟩⟩
private theorem slice20_0canr0_ok68 : Valid slice20_0canr0 ∧ Priced slice20_0canr0 :=
  tested68_sound slice20_0canr0 (by decide +kernel) (fastPoints68 slice20_0canr0 ⟨0,0,0,54687500,0⟩ ⟨0,0,0,54687500,0⟩ (by decide +kernel))
theorem slice20_0canr0_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=
  cover_leaf slice20_0canr0 slice20_0canr0_ok68.1 slice20_0canr0_ok68.2
theorem slice20_0can_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=
  slice20_0canr0_cover
theorem coverX20_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):= slice20_0can_cover
def slice21_0canr0:Plan:=⟨(11534323/1048575),(11917053851/1073740800),2,10,8,6,10,11,0,99947131,11637748,928041370,1000000000,3524558863808,(1049684011367/140129554692833280),⟨2246732,0,561683,0,2630471,461607357,0,51062⟩⟩
private theorem slice21_0canr0_ok68 : Valid slice21_0canr0 ∧ Priced slice21_0canr0 :=
  tested68_sound slice21_0canr0 (by decide +kernel) (fastPoints68 slice21_0canr0 ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_0canr0_cover:Covers 8 6 10 11 0 (11534323/1048575) (11917053851/1073740800):=
  cover_leaf slice21_0canr0 slice21_0canr0_ok68.1 slice21_0canr0_ok68.2
def slice21_0canr1:Plan:=⟨(11917053851/1073740800),(5733/512),2,10,8,6,10,11,0,99740281,11741173,928041370,1000000000,3524558863808,(1048721124617/140129554692833280),⟨2246732,0,561683,0,2630471,3192154,0,51062⟩⟩
private theorem slice21_0canr1_ok68 : Valid slice21_0canr1 ∧ Priced slice21_0canr1 :=
  tested68_sound slice21_0canr1 (by decide +kernel) (fastPoints68 slice21_0canr1 ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_0canr1_cover:Covers 8 6 10 11 0 (11917053851/1073740800) (5733/512):=
  cover_leaf slice21_0canr1 slice21_0canr1_ok68.1 slice21_0canr1_ok68.2
theorem slice21_0can_cover:Covers 8 6 10 11 0 (11534323/1048575) (5733/512):=
  (join slice21_0canr0_cover slice21_0canr1_cover)
def slice21_1canr0:Plan:=⟨(5733/512),(11573/1024),2,10,8,6,10,11,0,99521145,11850741,924519388,1000000000,3524558863808,(348454349045/46532584405991424),⟨2246732,0,561683,0,2630471,3192154,0,51062⟩⟩
private theorem slice21_1canr0_ok68 : Valid slice21_1canr0 ∧ Priced slice21_1canr0 :=
  tested68_sound slice21_1canr0 (by decide +kernel) (fastPoints68 slice21_1canr0 ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_1canr0_cover:Covers 8 6 10 11 0 (5733/512) (11573/1024):=
  cover_leaf slice21_1canr0 slice21_1canr0_ok68.1 slice21_1canr0_ok68.2
def slice21_1canr1:Plan:=⟨(11573/1024),(365/32),2,10,8,6,10,11,0,99302009,11960309,924519388,1000000000,3524558863808,(1044364006111/139597753217974272),⟨2246732,0,561683,0,2630471,3192154,0,51062⟩⟩
private theorem slice21_1canr1_ok68 : Valid slice21_1canr1 ∧ Priced slice21_1canr1 :=
  tested68_sound slice21_1canr1 (by decide +kernel) (fastPoints68 slice21_1canr1 ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_1canr1_cover:Covers 8 6 10 11 0 (11573/1024) (365/32):=
  cover_leaf slice21_1canr1 slice21_1canr1_ok68.1 slice21_1canr1_ok68.2
theorem slice21_1can_cover:Covers 8 6 10 11 0 (5733/512) (365/32):=
  (join slice21_1canr0_cover slice21_1canr1_cover)
def slice21_2canr0:Plan:=⟨(365/32),(577/50),2,10,8,6,10,11,0,99021515,12100556,921024038,1000000000,3524558863808,(1043085233965/139069973040463872),⟨2246732,0,561683,0,2630471,3192154,0,51062⟩⟩
private theorem slice21_2canr0_ok68 : Valid slice21_2canr0 ∧ Priced slice21_2canr0 :=
  tested68_sound slice21_2canr0 (by decide +kernel) (fastPoints68 slice21_2canr0 ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_2canr0_cover:Covers 8 6 10 11 0 (365/32) (577/50):=
  cover_leaf slice21_2canr0 slice21_2canr0_ok68.1 slice21_2canr0_ok68.2
theorem slice21_2can_cover:Covers 8 6 10 11 0 (365/32) (577/50):=
  slice21_2canr0_cover
theorem coverX21_cover:Covers 8 6 10 11 0 (11534323/1048575) (577/50):= (join slice21_0can_cover (join slice21_1can_cover slice21_2can_cover))
def slice22_0canr0:Plan:=⟨(13631473/1048575),(66/5),2,10,10,8,12,13,0,95540247,13841190,900594651,1000000000,3526000002560,(907607481977/120875767906172928),⟨7812500,868056,868056,0,3752240,426836296,0,0⟩⟩
private theorem slice22_0canr0_ok68 : Valid slice22_0canr0 ∧ Priced slice22_0canr0 :=
  tested68_sound slice22_0canr0 (by decide +kernel) (fastPoints68 slice22_0canr0 ⟨0,0,3752240,0,3752240⟩ ⟨868056,0,3752240,0,3752240⟩ (by decide +kernel))
theorem slice22_0canr0_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=
  cover_leaf slice22_0canr0 slice22_0canr0_ok68.1 slice22_0canr0_ok68.2
theorem slice22_0can_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=
  slice22_0canr0_cover
theorem coverX22_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):= slice22_0can_cover
def slice23_0canr0:Plan:=⟨(25/2),(1261/100),2,10,10,10,11,12,1,96777565,13222531,907302997,1000000000,3524099995392,(114284767077/15222018358116352),⟨0,0,0,0,2620443,3141276,0,43403⟩⟩
private theorem slice23_0canr0_ok68 : Valid slice23_0canr0 ∧ Priced slice23_0canr0 :=
  tested68_sound slice23_0canr0 (by decide +kernel) (fastPoints68 slice23_0canr0 ⟨0,0,3141276,0,2620440⟩ ⟨0,0,3141276,0,2620440⟩ (by decide +kernel))
theorem slice23_0canr0_cover:Covers 10 10 11 12 1 (25/2) (1261/100):=
  cover_leaf slice23_0canr0 slice23_0canr0_ok68.1 slice23_0canr0_ok68.2
theorem slice23_0can_cover:Covers 10 10 11 12 1 (25/2) (1261/100):=
  slice23_0canr0_cover
theorem coverX23_cover:Covers 10 10 11 12 1 (25/2) (1261/100):= slice23_0can_cover
def slice24_0canr0:Plan:=⟨(12582898/1048575),(601/50),2,10,10,6,9,12,0,98014883,12603872,914112031,1000000000,3526000000000,(1184291937781/157744337063510016),⟨7812500,868056,868056,0,446302437,0,3634983,0⟩⟩
private theorem slice24_0canr0_ok68 : Valid slice24_0canr0 ∧ Priced slice24_0canr0 :=
  tested68_sound slice24_0canr0 (by decide +kernel) (fastPoints68 slice24_0canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice24_0canr0_cover:Covers 10 6 9 12 0 (12582898/1048575) (601/50):=
  cover_leaf slice24_0canr0 slice24_0canr0_ok68.1 slice24_0canr0_ok68.2
theorem slice24_0can_cover:Covers 10 6 9 12 0 (12582898/1048575) (601/50):=
  slice24_0canr0_cover
theorem coverX24_cover:Covers 10 6 9 12 0 (12582898/1048575) (601/50):= slice24_0can_cover
def slice25_0canr0:Plan:=⟨(8388598/1048575),(202/25),2,10,6,2,7,8,0,106277655,8472486,972498479,1000000000,3475000004032,(2923111642241/391579609004507136),⟨353732639,31684028,75086806,0,0,428094977,0,5425347⟩⟩
private theorem slice25_0canr0_ok68 : Valid slice25_0canr0 ∧ Priced slice25_0canr0 :=
  tested68_sound slice25_0canr0 (by decide +kernel) (fastPoints68 slice25_0canr0 ⟨0,0,43402776,0,0⟩ ⟨75086804,0,0,0,0⟩ (by decide +kernel))
theorem slice25_0canr0_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):=
  cover_leaf slice25_0canr0 slice25_0canr0_ok68.1 slice25_0canr0_ok68.2
theorem slice25_0can_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):=
  slice25_0canr0_cover
theorem coverX25_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):= slice25_0can_cover
def slice26_0canr0:Plan:=⟨(1051/100),(263/25),2,10,8,6,9,10,1,101160609,11031009,935166453,1000000000,3524125155968,(264445584575/35301351550353408),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice26_0canr0_ok68 : Valid slice26_0canr0 ∧ Priced slice26_0canr0 :=
  tested68_sound slice26_0canr0 (by decide +kernel) (fastPoints68 slice26_0canr0 ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice26_0canr0_cover:Covers 8 6 9 10 1 (1051/100) (263/25):=
  cover_leaf slice26_0canr0 slice26_0canr0_ok68.1 slice26_0canr0_ok68.2
theorem slice26_0can_cover:Covers 8 6 9 10 1 (10510/1000) (263/25):=
  by rw [show (10510:ℚ)/1000=1051/100 by norm_num]; exact slice26_0canr0_cover
theorem coverX26_cover:Covers 8 6 9 10 1 (10510/1000) (263/25):= slice26_0can_cover
def slice27_0canr0:Plan:=⟨(66/5),(1321/100),2,10,10,8,12,13,0,95519275,13851676,900594651,1000000000,3526000002560,(2722583889431/362627303718518784),⟨7812500,868056,868056,0,3752240,3752240,0,0⟩⟩
private theorem slice27_0canr0_ok68 : Valid slice27_0canr0 ∧ Priced slice27_0canr0 :=
  tested68_sound slice27_0canr0 (by decide +kernel) (fastPoints68 slice27_0canr0 ⟨0,0,3752240,0,3752240⟩ ⟨868056,0,3752240,0,3752240⟩ (by decide +kernel))
theorem slice27_0canr0_cover:Covers 10 8 12 13 0 (66/5) (1321/100):=
  cover_leaf slice27_0canr0 slice27_0canr0_ok68.1 slice27_0canr0_ok68.2
theorem slice27_0can_cover:Covers 10 8 12 13 0 (13200/1000) (1321/100):=
  by rw [show (13200:ℚ)/1000=66/5 by norm_num]; exact slice27_0canr0_cover
theorem coverX27_cover:Covers 10 8 12 13 0 (13200/1000) (1321/100):= slice27_0can_cover
def slice28_0canr0:Plan:=⟨(8388598/1048575),(403/50),2,10,6,2,6,8,0,106319597,8451515,972498479,1000000000,3475000004032,(1096387939501/146842353376690176),⟨353732639,31684028,75086806,0,0,0,428377089,5425347⟩⟩
private theorem slice28_0canr0_ok68 : Valid slice28_0canr0 ∧ Priced slice28_0canr0 :=
  tested68_sound slice28_0canr0 (by decide +kernel) (fastPoints68 slice28_0canr0 ⟨0,0,0,43402776,0⟩ ⟨75086804,0,0,0,0⟩ (by decide +kernel))
theorem slice28_0canr0_cover:Covers 6 2 6 8 0 (8388598/1048575) (403/50):=
  cover_leaf slice28_0canr0 slice28_0canr0_ok68.1 slice28_0canr0_ok68.2
theorem slice28_0can_cover:Covers 6 2 6 8 0 (8388598/1048575) (403/50):=
  slice28_0canr0_cover
theorem coverX28_cover:Covers 6 2 6 8 0 (8388598/1048575) (403/50):= slice28_0can_cover
def slice29_0canr0:Plan:=⟨(202/25),(809/100),2,10,6,2,7,8,0,106256683,8482972,972498479,1000000000,3475000004608,(8768450589913/1174738827013521408),⟨195312500,0,43402778,0,0,43402778,0,5425347⟩⟩
private theorem slice29_0canr0_ok68 : Valid slice29_0canr0 ∧ Priced slice29_0canr0 :=
  tested68_sound slice29_0canr0 (by decide +kernel) (fastPoints68 slice29_0canr0 ⟨0,0,43402776,0,0⟩ ⟨43402776,0,0,0,0⟩ (by decide +kernel))
theorem slice29_0canr0_cover:Covers 6 2 7 8 0 (202/25) (809/100):=
  cover_leaf slice29_0canr0 slice29_0canr0_ok68.1 slice29_0canr0_ok68.2
theorem slice29_0can_cover:Covers 6 2 7 8 0 (202/25) (809/100):=
  slice29_0canr0_cover
theorem coverX29_cover:Covers 6 2 7 8 0 (202/25) (809/100):= slice29_0can_cover
def slice30_0canr0:Plan:=⟨(14680048/1048575),(701/50),2,10,12,12,13,14,0,93820583,14701022,887471221,10000000000,35260000000000,(576958752571/76573524180860928),⟨0,0,0,0,4132810262,4132810262,0,0⟩⟩
private theorem slice30_0canr0_ok68 : Valid slice30_0canr0 ∧ Priced slice30_0canr0 :=
  tested68_sound slice30_0canr0 (by decide +kernel) (fastPoints68 slice30_0canr0 ⟨0,0,4132810262,0,4132810262⟩ ⟨0,0,4132810262,0,4132810262⟩ (by decide +kernel))
theorem slice30_0canr0_cover:Covers 12 12 13 14 0 (14680048/1048575) (701/50):=
  cover_leaf slice30_0canr0 slice30_0canr0_ok68.1 slice30_0canr0_ok68.2
theorem slice30_0can_cover:Covers 12 12 13 14 0 (14680048/1048575) (701/50):=
  slice30_0canr0_cover
theorem coverX30_cover:Covers 12 12 13 14 0 (14680048/1048575) (701/50):= slice30_0can_cover
def slice31_0canr0:Plan:=⟨(263/25),(527/50),2,10,8,6,9,10,1,101118665,11051981,935166453,10000000000,35241249998080,(264395692187/35301351550353408),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem slice31_0canr0_ok68 : Valid slice31_0canr0 ∧ Priced slice31_0canr0 :=
  tested68_sound slice31_0canr0 (by decide +kernel) (fastPoints68 slice31_0canr0 ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem slice31_0canr0_cover:Covers 8 6 9 10 1 (263/25) (527/50):=
  cover_leaf slice31_0canr0 slice31_0canr0_ok68.1 slice31_0canr0_ok68.2
theorem slice31_0can_cover:Covers 8 6 9 10 1 (263/25) (527/50):=
  slice31_0canr0_cover
theorem coverX31_cover:Covers 8 6 9 10 1 (263/25) (527/50):= slice31_0can_cover
def slice32_0canr0:Plan:=⟨(809/100),(81/10),2,10,6,2,7,8,0,106235711,8493458,972498479,10000000000,34750000004608,(8767566253103/1174738827013521408),⟨1953125000,0,434027778,0,0,434027778,0,54253472⟩⟩
private theorem slice32_0canr0_ok68 : Valid slice32_0canr0 ∧ Priced slice32_0canr0 :=
  tested68_sound slice32_0canr0 (by decide +kernel) (fastPoints68 slice32_0canr0 ⟨0,0,434027776,0,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem slice32_0canr0_cover:Covers 6 2 7 8 0 (809/100) (81/10):=
  cover_leaf slice32_0canr0 slice32_0canr0_ok68.1 slice32_0canr0_ok68.2
theorem slice32_0can_cover:Covers 6 2 7 8 0 (809/100) (81/10):=
  slice32_0canr0_cover
theorem coverX32_cover:Covers 6 2 7 8 0 (809/100) (81/10):= slice32_0can_cover
def slice33_0canr0:Plan:=⟨(601/50),(1203/100),2,10,10,6,9,12,0,97993911,12614358,914112031,10000000000,35260000007168,(1184185083943/157744337063510016),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem slice33_0canr0_ok68 : Valid slice33_0canr0 ∧ Priced slice33_0canr0 :=
  tested68_sound slice33_0canr0 (by decide +kernel) (fastPoints68 slice33_0canr0 ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem slice33_0canr0_cover:Covers 10 6 9 12 0 (601/50) (1203/100):=
  cover_leaf slice33_0canr0 slice33_0canr0_ok68.1 slice33_0canr0_ok68.2
theorem slice33_0can_cover:Covers 10 6 9 12 0 (601/50) (1203/100):=
  slice33_0canr0_cover
theorem coverX33_cover:Covers 10 6 9 12 0 (601/50) (1203/100):= slice33_0can_cover
def slice34_0canr0:Plan:=⟨(1321/100),(661/50),2,10,10,8,12,13,0,95498303,13862162,900594651,10000000000,35260000007744,(2722345332931/362627303718518784),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem slice34_0canr0_ok68 : Valid slice34_0canr0 ∧ Priced slice34_0canr0 :=
  tested68_sound slice34_0canr0 (by decide +kernel) (fastPoints68 slice34_0canr0 ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem slice34_0canr0_cover:Covers 10 8 12 13 0 (1321/100) (661/50):=
  cover_leaf slice34_0canr0 slice34_0canr0_ok68.1 slice34_0canr0_ok68.2
theorem slice34_0can_cover:Covers 10 8 12 13 0 (1321/100) (661/50):=
  slice34_0canr0_cover
theorem coverX34_cover:Covers 10 8 12 13 0 (1321/100) (661/50):= slice34_0can_cover
def slice35_0canr0:Plan:=⟨(1261/100),(1263/100),2,10,10,10,11,12,1,96735621,13243503,907302997,10000000000,35240999995392,(342793283197/45666055074349056),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem slice35_0canr0_ok68 : Valid slice35_0canr0 ∧ Priced slice35_0canr0 :=
  tested68_sound slice35_0canr0 (by decide +kernel) (fastPoints68 slice35_0canr0 ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem slice35_0canr0_cover:Covers 10 10 11 12 1 (1261/100) (1263/100):=
  cover_leaf slice35_0canr0 slice35_0canr0_ok68.1 slice35_0canr0_ok68.2
theorem slice35_0can_cover:Covers 10 10 11 12 1 (1261/100) (1263/100):=
  slice35_0canr0_cover
theorem coverX35_cover:Covers 10 10 11 12 1 (1261/100) (1263/100):= slice35_0can_cover
structure T2Profile {E:Type*} [Fintype E] (k:E→ℕ) (S:Finset E) (c:ℚ):Prop where
 many:A≤S.card
 f1Fit:(∑ i∈S,((2*k i-1:ℕ):ℚ))≤(c-1)*wY+1
 lc1Lead:(∑ i,((2*k i-1-1:ℕ):ℚ))≤(c-2)*wY+1
