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
def slice12_0can:Plan:=⟨(12582898/1048575),(6265/512),2,10,10,8,11,12,1,97561211,12830708,914112031,1000000000,3526000000000,(8273863125751/1104210359444570112),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_0can_ok68 : Valid slice12_0can ∧ Priced slice12_0can :=
  tested68_sound slice12_0can (by decide +kernel) (fastPoints68 slice12_0can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_0can_cover:Covers 10 8 11 12 1 (12582898/1048575) (6265/512):=
  cover_leaf slice12_0can slice12_0can_ok68.1 slice12_0can_ok68.2
def slice12_1can:Plan:=⟨(6265/512),(1597/128),2,10,10,8,11,12,1,97057403,13082612,910694787,1000000000,3526000000000,(686522791123/91673538909437952),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_1can_ok68 : Valid slice12_1can ∧ Priced slice12_1can :=
  tested68_sound slice12_1can (by decide +kernel) (fastPoints68 slice12_1can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_1can_cover:Covers 10 8 11 12 1 (6265/512) (1597/128):=
  cover_leaf slice12_1can slice12_1can_ok68.1 slice12_1can_ok68.2
def slice12_2can:Plan:=⟨(1597/128),(25/2),2,10,10,8,11,12,1,97008251,13107188,907302997,1000000000,3526000000000,(686379783379/91332110148698112),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_2can_ok68 : Valid slice12_2can ∧ Priced slice12_2can :=
  tested68_sound slice12_2can (by decide +kernel) (fastPoints68 slice12_2can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_2can_cover:Covers 10 8 11 12 1 (1597/128) (25/2):=
  cover_leaf slice12_2can slice12_2can_ok68.1 slice12_2can_ok68.2
theorem cover12:Covers 10 8 11 12 1 (12582898/1048575) (25/2):= (join slice12_0can_cover (join slice12_1can_cover slice12_2can_cover))
def slice13_0can:Plan:=⟨(12582898/1048575),(6265/512),2,10,10,10,11,12,1,97561211,12830708,914112031,1000000000,3524099995392,(8273863125751/1104210359444570112),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_0can_ok68 : Valid slice13_0can ∧ Priced slice13_0can :=
  tested68_sound slice13_0can (by decide +kernel) (fastPoints68 slice13_0can ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_0can_cover:Covers 10 10 11 12 1 (12582898/1048575) (6265/512):=
  cover_leaf slice13_0can slice13_0can_ok68.1 slice13_0can_ok68.2
def slice13_1can:Plan:=⟨(6265/512),(1597/128),2,10,10,10,11,12,1,97057403,13082612,910694787,1000000000,3524099995392,(686522791123/91673538909437952),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_1can_ok68 : Valid slice13_1can ∧ Priced slice13_1can :=
  tested68_sound slice13_1can (by decide +kernel) (fastPoints68 slice13_1can ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_1can_cover:Covers 10 10 11 12 1 (6265/512) (1597/128):=
  cover_leaf slice13_1can slice13_1can_ok68.1 slice13_1can_ok68.2
def slice13_2can:Plan:=⟨(1597/128),(25/2),2,10,10,10,11,12,1,97008251,13107188,907302997,1000000000,3524099995392,(686379783379/91332110148698112),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_2can_ok68 : Valid slice13_2can ∧ Priced slice13_2can :=
  tested68_sound slice13_2can (by decide +kernel) (fastPoints68 slice13_2can ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_2can_cover:Covers 10 10 11 12 1 (1597/128) (25/2):=
  cover_leaf slice13_2can slice13_2can_ok68.1 slice13_2can_ok68.2
theorem cover13:Covers 10 10 11 12 1 (12582898/1048575) (25/2):= (join slice13_0can_cover (join slice13_1can_cover slice13_2can_cover))
def slice14_0can:Plan:=⟨(10485748/1048575),(5217/512),2,10,8,6,8,10,1,101853815,10684406,942401790,1000000000,3523937655872,(709029909941/94865270337699840),⟨299533420,42697483,42914497,0,2553105,325521,2770118,54253⟩⟩
private theorem slice14_0can_ok68 : Valid slice14_0can ∧ Priced slice14_0can :=
  tested68_sound slice14_0can (by decide +kernel) (fastPoints68 slice14_0can ⟨0,0,325521,2770114,2553105⟩ ⟨42914497,0,325521,2553100,2553105⟩ (by decide +kernel))
theorem slice14_0can_cover:Covers 8 6 8 10 1 (10485748/1048575) (5217/512):=
  cover_leaf slice14_0can slice14_0can_ok68.1 slice14_0can_ok68.2
def slice14_1can:Plan:=⟨(5217/512),(5315/512),2,10,8,6,8,10,1,101452407,10885110,938770181,1000000000,3523937655872,(33099084787/4429673465905152),⟨299533420,42697483,42914497,0,2553105,325521,2770118,54253⟩⟩
private theorem slice14_1can_ok68 : Valid slice14_1can ∧ Priced slice14_1can :=
  tested68_sound slice14_1can (by decide +kernel) (fastPoints68 slice14_1can ⟨0,0,325521,2770114,2553105⟩ ⟨42914497,0,325521,2553100,2553105⟩ (by decide +kernel))
theorem slice14_1can_cover:Covers 8 6 8 10 1 (5217/512) (5315/512):=
  cover_leaf slice14_1can slice14_1can_ok68.1 slice14_1can_ok68.2
def slice14_2can:Plan:=⟨(5315/512),(21/2),2,10,8,6,8,10,1,101202551,11010038,935166453,1000000000,3523937655872,(33061934323/4412668943794176),⟨299533420,42697483,42914497,0,2553105,325521,2770118,54253⟩⟩
private theorem slice14_2can_ok68 : Valid slice14_2can ∧ Priced slice14_2can :=
  tested68_sound slice14_2can (by decide +kernel) (fastPoints68 slice14_2can ⟨0,0,325521,2770114,2553105⟩ ⟨42914497,0,325521,2553100,2553105⟩ (by decide +kernel))
theorem slice14_2can_cover:Covers 8 6 8 10 1 (5315/512) (21/2):=
  cover_leaf slice14_2can slice14_2can_ok68.1 slice14_2can_ok68.2
theorem cover14:Covers 8 6 8 10 1 (10485748/1048575) (21/2):= (join slice14_0can_cover (join slice14_1can_cover slice14_2can_cover))
def slice15_0can:Plan:=⟨(10485748/1048575),(163/16),2,10,8,6,9,10,1,101857911,10682358,942401790,1000000000,3524125016320,(709043170229/94865270337699840),⟨299370660,42534722,43077257,0,436105520,436105520,0,54253⟩⟩
private theorem slice15_0can_ok68 : Valid slice15_0can ∧ Priced slice15_0can :=
  tested68_sound slice15_0can (by decide +kernel) (fastPoints68 slice15_0can ⟨0,0,436105520,0,435562990⟩ ⟨43077257,0,436105515,0,436105520⟩ (by decide +kernel))
theorem slice15_0can_cover:Covers 8 6 9 10 1 (10485748/1048575) (163/16):=
  cover_leaf slice15_0can slice15_0can_ok68.1 slice15_0can_ok68.2
def slice15_1can:Plan:=⟨(163/16),(5313/512),2,10,8,6,9,10,1,101460599,10881014,938770181,1000000000,3524125155968,(33100302835/4429673465905152),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice15_1can_ok68 : Valid slice15_1can ∧ Priced slice15_1can :=
  tested68_sound slice15_1can (by decide +kernel) (fastPoints68 slice15_1can ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice15_1can_cover:Covers 8 6 9 10 1 (163/16) (5313/512):=
  cover_leaf slice15_1can slice15_1can_ok68.1 slice15_1can_ok68.2
def slice15_2can:Plan:=⟨(5313/512),(1051/100),2,10,8,6,9,10,1,101181579,11020524,935166453,1000000000,3524125155968,(132235264195/17650675775176704),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice15_2can_ok68 : Valid slice15_2can ∧ Priced slice15_2can :=
  tested68_sound slice15_2can (by decide +kernel) (fastPoints68 slice15_2can ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice15_2can_cover:Covers 8 6 9 10 1 (5313/512) (1051/100):=
  cover_leaf slice15_2can slice15_2can_ok68.1 slice15_2can_ok68.2
theorem cover15:Covers 8 6 9 10 1 (10485748/1048575) (1051/100):= (join slice15_0can_cover (join slice15_1can_cover slice15_2can_cover))
def slice16_0can:Plan:=⟨(6291448/1048575),(3155/512),2,5,4,4,5,6,0,80756959,6461434,1306224769,1000000000,1916200028288,(4447795471481/1577866686772543488),⟨25520833,0,25520833,0,61439043,86959877,0,4253472⟩⟩
private theorem slice16_0can_ok68 : Valid slice16_0can ∧ Priced slice16_0can :=
  tested68_sound slice16_0can (by decide +kernel) (fastPoints68 slice16_0can ⟨0,0,86959875,0,61439043⟩ ⟨25520833,0,61439042,0,61439043⟩ (by decide +kernel))
theorem slice16_0can_cover:Covers 4 4 5 6 0 (6291448/1048575) (3155/512):=
  cover_leaf slice16_0can slice16_0can_ok68.1 slice16_0can_ok68.2
def slice16_1can:Plan:=⟨(3155/512),(403/64),2,5,4,4,5,6,0,80474335,6602746,1306224769,1000000000,1916200028288,(1107239390171/394466671693135872),⟨25520833,0,25520833,0,61439043,86959877,0,4253472⟩⟩
private theorem slice16_1can_ok68 : Valid slice16_1can ∧ Priced slice16_1can :=
  tested68_sound slice16_1can (by decide +kernel) (fastPoints68 slice16_1can ⟨0,0,86959875,0,61439043⟩ ⟨25520833,0,61439042,0,61439043⟩ (by decide +kernel))
theorem slice16_1can_cover:Covers 4 4 5 6 0 (3155/512) (403/64):=
  cover_leaf slice16_1can slice16_1can_ok68.1 slice16_1can_ok68.2
def slice16_2can:Plan:=⟨(403/64),(3297/512),2,10,4,4,5,6,0,109718127,6752250,1000455337,10000000000,33562000000000,(187196524633/25177282930802688),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_2can_ok68 : Valid slice16_2can ∧ Priced slice16_2can :=
  tested68_sound slice16_2can (by decide +kernel) (fastPoints68 slice16_2can ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_2can_cover:Covers 4 4 5 6 0 (403/64) (3297/512):=
  cover_leaf slice16_2can slice16_2can_ok68.1 slice16_2can_ok68.2
def slice16_3can:Plan:=⟨(3297/512),(3377/512),2,10,4,4,5,6,0,109390447,6916090,996363492,10000000000,33562000000000,(20765653457/2786034253299712),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_3can_ok68 : Valid slice16_3can ∧ Priced slice16_3can :=
  tested68_sound slice16_3can (by decide +kernel) (fastPoints68 slice16_3can ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_3can_cover:Covers 4 4 5 6 0 (3297/512) (3377/512):=
  cover_leaf slice16_3can slice16_3can_ok68.1 slice16_3can_ok68.2
def slice16_4can:Plan:=⟨(3377/512),(433/64),2,10,4,4,5,6,0,109034095,7094266,992304981,10000000000,33562000000000,(1488697814683/199777380049354752),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_4can_ok68 : Valid slice16_4can ∧ Priced slice16_4can :=
  tested68_sound slice16_4can (by decide +kernel) (fastPoints68 slice16_4can ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_4can_cover:Covers 4 4 5 6 0 (3377/512) (433/64):=
  cover_leaf slice16_4can slice16_4can_ok68.1 slice16_4can_ok68.2
def slice16_5can:Plan:=⟨(433/64),(895/128),1,10,4,4,5,6,0,89730839,7331834,1157296439,1000000000,2277400000768,(43213841555/11948438358851584),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_5can_ok68 : Valid slice16_5can ∧ Priced slice16_5can :=
  tested68_sound slice16_5can (by decide +kernel) (fastPoints68 slice16_5can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_5can_cover:Covers 4 4 5 6 0 (433/64) (895/128):=
  cover_leaf slice16_5can slice16_5can_ok68.1 slice16_5can_ok68.2
def slice16_6can:Plan:=⟨(895/128),(117/16),1,10,4,4,5,6,0,89394968,7667705,1146404230,1000000000,2277400000768,(504604157603/138480994008170496),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_6can_ok68 : Valid slice16_6can ∧ Priced slice16_6can :=
  tested68_sound slice16_6can (by decide +kernel) (fastPoints68 slice16_6can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_6can_cover:Covers 4 4 5 6 0 (895/128) (117/16):=
  cover_leaf slice16_6can slice16_6can_ok68.1 slice16_6can_ok68.2
def slice16_7can:Plan:=⟨(117/16),(3973/512),1,10,4,4,5,6,0,88925976,8136697,1135715139,1000000000,2277400000768,(627167364539/171487243813257216),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_7can_ok68 : Valid slice16_7can ∧ Priced slice16_7can :=
  tested68_sound slice16_7can (by decide +kernel) (fastPoints68 slice16_7can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_7can_cover:Covers 4 4 5 6 0 (117/16) (3973/512):=
  cover_leaf slice16_7can slice16_7can_ok68.1 slice16_7can_ok68.2
def slice16_8can:Plan:=⟨(3973/512),(4283/512),1,10,4,4,5,6,0,88291097,8771576,1114924001,1000000000,2277400000768,(624864182021/168347887095250944),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_8can_ok68 : Valid slice16_8can ∧ Priced slice16_8can :=
  tested68_sound slice16_8can (by decide +kernel) (fastPoints68 slice16_8can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_8can_cover:Covers 4 4 5 6 0 (3973/512) (4283/512):=
  cover_leaf slice16_8can slice16_8can_ok68.1 slice16_8can_ok68.2
def slice16_9can:Plan:=⟨(4283/512),(293/32),1,10,4,4,5,6,0,87461658,9601015,1089981612,1000000000,2277400000768,(183731088817/48764951841472512),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_9can_ok68 : Valid slice16_9can ∧ Priced slice16_9can :=
  tested68_sound slice16_9can (by decide +kernel) (fastPoints68 slice16_9can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_9can_cover:Covers 4 4 5 6 0 (4283/512) (293/32):=
  cover_leaf slice16_9can slice16_9can_ok68.1 slice16_9can_ok68.2
def slice16_10can:Plan:=⟨(293/32),(151/16),1,10,4,4,5,6,0,87166746,9895927,1085126456,1000000000,2277400000768,(550265833747/145643207517011968),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_10can_ok68 : Valid slice16_10can ∧ Priced slice16_10can :=
  tested68_sound slice16_10can (by decide +kernel) (fastPoints68 slice16_10can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_10can_cover:Covers 4 4 5 6 0 (293/32) (151/16):=
  cover_leaf slice16_10can slice16_10can_ok68.1 slice16_10can_ok68.2
theorem cover16:Covers 4 4 5 6 0 (6291448/1048575) (151/16):= (join (join (join slice16_0can_cover slice16_1can_cover) (join slice16_2can_cover (join slice16_3can_cover slice16_4can_cover))) (join (join slice16_5can_cover (join slice16_6can_cover slice16_7can_cover)) (join slice16_8can_cover (join slice16_9can_cover slice16_10can_cover))))
def slice17_0can:Plan:=⟨(12582898/1048575),(6265/512),2,10,10,4,10,12,0,97561211,12830708,914112031,1000000000,3526000000000,(8273863125751/1104210359444570112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_0can_ok68 : Valid slice17_0can ∧ Priced slice17_0can :=
  tested68_sound slice17_0can (by decide +kernel) (fastPoints68 slice17_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_0can_cover:Covers 10 4 10 12 0 (12582898/1048575) (6265/512):=
  cover_leaf slice17_0can slice17_0can_ok68.1 slice17_0can_ok68.2
def slice17_1can:Plan:=⟨(6265/512),(1597/128),2,10,10,4,10,12,0,97057403,13082612,910694787,1000000000,3526000000000,(686522791123/91673538909437952),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_1can_ok68 : Valid slice17_1can ∧ Priced slice17_1can :=
  tested68_sound slice17_1can (by decide +kernel) (fastPoints68 slice17_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_1can_cover:Covers 10 4 10 12 0 (6265/512) (1597/128):=
  cover_leaf slice17_1can slice17_1can_ok68.1 slice17_1can_ok68.2
def slice17_2can:Plan:=⟨(1597/128),(25/2),2,10,10,4,10,12,0,97008251,13107188,907302997,1000000000,3526000000000,(686379783379/91332110148698112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_2can_ok68 : Valid slice17_2can ∧ Priced slice17_2can :=
  tested68_sound slice17_2can (by decide +kernel) (fastPoints68 slice17_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_2can_cover:Covers 10 4 10 12 0 (1597/128) (25/2):=
  cover_leaf slice17_2can slice17_2can_ok68.1 slice17_2can_ok68.2
theorem cover17:Covers 10 4 10 12 0 (12582898/1048575) (25/2):= (join slice17_0can_cover (join slice17_1can_cover slice17_2can_cover))
def slice18_0can:Plan:=⟨(12582898/1048575),(6265/512),2,10,10,4,11,12,0,97561211,12830708,914112031,1000000000,3526000000000,(8273863125751/1104210359444570112),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_0can_ok68 : Valid slice18_0can ∧ Priced slice18_0can :=
  tested68_sound slice18_0can (by decide +kernel) (fastPoints68 slice18_0can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_0can_cover:Covers 10 4 11 12 0 (12582898/1048575) (6265/512):=
  cover_leaf slice18_0can slice18_0can_ok68.1 slice18_0can_ok68.2
def slice18_1can:Plan:=⟨(6265/512),(1597/128),2,10,10,4,11,12,0,97057403,13082612,910694787,1000000000,3526000000000,(686522791123/91673538909437952),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_1can_ok68 : Valid slice18_1can ∧ Priced slice18_1can :=
  tested68_sound slice18_1can (by decide +kernel) (fastPoints68 slice18_1can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_1can_cover:Covers 10 4 11 12 0 (6265/512) (1597/128):=
  cover_leaf slice18_1can slice18_1can_ok68.1 slice18_1can_ok68.2
def slice18_2can:Plan:=⟨(1597/128),(25/2),2,10,10,4,11,12,0,97008251,13107188,907302997,1000000000,3526000000000,(686379783379/91332110148698112),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_2can_ok68 : Valid slice18_2can ∧ Priced slice18_2can :=
  tested68_sound slice18_2can (by decide +kernel) (fastPoints68 slice18_2can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_2can_cover:Covers 10 4 11 12 0 (1597/128) (25/2):=
  cover_leaf slice18_2can slice18_2can_ok68.1 slice18_2can_ok68.2
theorem cover18:Covers 10 4 11 12 0 (12582898/1048575) (25/2):= (join slice18_0can_cover (join slice18_1can_cover slice18_2can_cover))
def slice19_0can:Plan:=⟨(12582898/1048575),(6265/512),2,10,10,4,9,12,0,97561211,12830708,914112031,1000000000,3526000000000,(8273863125751/1104210359444570112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_0can_ok68 : Valid slice19_0can ∧ Priced slice19_0can :=
  tested68_sound slice19_0can (by decide +kernel) (fastPoints68 slice19_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_0can_cover:Covers 10 4 9 12 0 (12582898/1048575) (6265/512):=
  cover_leaf slice19_0can slice19_0can_ok68.1 slice19_0can_ok68.2
def slice19_1can:Plan:=⟨(6265/512),(1597/128),2,10,10,4,9,12,0,97057403,13082612,910694787,1000000000,3526000000000,(686522791123/91673538909437952),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_1can_ok68 : Valid slice19_1can ∧ Priced slice19_1can :=
  tested68_sound slice19_1can (by decide +kernel) (fastPoints68 slice19_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_1can_cover:Covers 10 4 9 12 0 (6265/512) (1597/128):=
  cover_leaf slice19_1can slice19_1can_ok68.1 slice19_1can_ok68.2
def slice19_2can:Plan:=⟨(1597/128),(25/2),2,10,10,4,9,12,0,97008251,13107188,907302997,1000000000,3526000000000,(686379783379/91332110148698112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_2can_ok68 : Valid slice19_2can ∧ Priced slice19_2can :=
  tested68_sound slice19_2can (by decide +kernel) (fastPoints68 slice19_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_2can_cover:Covers 10 4 9 12 0 (1597/128) (25/2):=
  cover_leaf slice19_2can slice19_2can_ok68.1 slice19_2can_ok68.2
theorem cover19:Covers 10 4 9 12 0 (12582898/1048575) (25/2):= (join slice19_0can_cover (join slice19_1can_cover slice19_2can_cover))
def slice20_0can:Plan:=⟨(7340023/1048575),(71/10),2,10,4,4,6,7,0,108332861,7444883,988279400,1000000000,3367000000000,(494523230147/66322307848601600),⟨0,0,0,0,0,444739937,54687500,7812500⟩⟩
private theorem slice20_0can_ok68 : Valid slice20_0can ∧ Priced slice20_0can :=
  tested68_sound slice20_0can (by decide +kernel) (fastPoints68 slice20_0can ⟨0,0,0,54687500,0⟩ ⟨0,0,0,54687500,0⟩ (by decide +kernel))
theorem slice20_0can_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=
  cover_leaf slice20_0can slice20_0can_ok68.1 slice20_0can_ok68.2
theorem coverX20_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):= slice20_0can_cover
def slice21_0can:Plan:=⟨(11534323/1048575),(1433/128),2,10,8,6,10,11,0,99744377,11739125,928041370,1000000000,3524558863808,(1048740191497/140129554692833280),⟨2246732,0,561683,0,2630471,461607357,0,51062⟩⟩
private theorem slice21_0can_ok68 : Valid slice21_0can ∧ Priced slice21_0can :=
  tested68_sound slice21_0can (by decide +kernel) (fastPoints68 slice21_0can ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_0can_cover:Covers 8 6 10 11 0 (11534323/1048575) (1433/128):=
  cover_leaf slice21_0can slice21_0can_ok68.1 slice21_0can_ok68.2
def slice21_1can:Plan:=⟨(1433/128),(2919/256),2,10,8,6,10,11,0,99310201,11956213,924519388,1000000000,3524558863808,(1044401353439/139597753217974272),⟨2246732,0,561683,0,2630471,3192154,0,51062⟩⟩
private theorem slice21_1can_ok68 : Valid slice21_1can ∧ Priced slice21_1can :=
  tested68_sound slice21_1can (by decide +kernel) (fastPoints68 slice21_1can ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_1can_cover:Covers 8 6 10 11 0 (1433/128) (2919/256):=
  cover_leaf slice21_1can slice21_1can_ok68.1 slice21_1can_ok68.2
def slice21_2can:Plan:=⟨(2919/256),(577/50),2,10,8,6,10,11,0,99021515,12100556,921024038,1000000000,3524558863808,(1043085233965/139069973040463872),⟨2246732,0,561683,0,2630471,3192154,0,51062⟩⟩
private theorem slice21_2can_ok68 : Valid slice21_2can ∧ Priced slice21_2can :=
  tested68_sound slice21_2can (by decide +kernel) (fastPoints68 slice21_2can ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_2can_cover:Covers 8 6 10 11 0 (2919/256) (577/50):=
  cover_leaf slice21_2can slice21_2can_ok68.1 slice21_2can_ok68.2
theorem coverX21_cover:Covers 8 6 10 11 0 (11534323/1048575) (577/50):= (join slice21_0can_cover (join slice21_1can_cover slice21_2can_cover))
def slice22_0can:Plan:=⟨(13631473/1048575),(66/5),2,10,10,8,12,13,0,95540247,13841190,900594651,1000000000,3526000002560,(907607481977/120875767906172928),⟨7812500,868056,868056,0,3752240,426836296,0,0⟩⟩
private theorem slice22_0can_ok68 : Valid slice22_0can ∧ Priced slice22_0can :=
  tested68_sound slice22_0can (by decide +kernel) (fastPoints68 slice22_0can ⟨0,0,3752240,0,3752240⟩ ⟨868056,0,3752240,0,3752240⟩ (by decide +kernel))
theorem slice22_0can_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=
  cover_leaf slice22_0can slice22_0can_ok68.1 slice22_0can_ok68.2
theorem coverX22_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):= slice22_0can_cover
def slice23_0can:Plan:=⟨(25/2),(1261/100),2,10,10,10,11,12,1,96777565,13222531,907302997,1000000000,3524099995392,(114284767077/15222018358116352),⟨0,0,0,0,2620443,3141276,0,43403⟩⟩
private theorem slice23_0can_ok68 : Valid slice23_0can ∧ Priced slice23_0can :=
  tested68_sound slice23_0can (by decide +kernel) (fastPoints68 slice23_0can ⟨0,0,3141276,0,2620440⟩ ⟨0,0,3141276,0,2620440⟩ (by decide +kernel))
theorem slice23_0can_cover:Covers 10 10 11 12 1 (25/2) (1261/100):=
  cover_leaf slice23_0can slice23_0can_ok68.1 slice23_0can_ok68.2
theorem coverX23_cover:Covers 10 10 11 12 1 (25/2) (1261/100):= slice23_0can_cover
def slice24_0can:Plan:=⟨(12582898/1048575),(601/50),2,10,10,6,9,12,0,98014883,12603872,914112031,1000000000,3526000000000,(1184291937781/157744337063510016),⟨7812500,868056,868056,0,446302437,0,3634983,0⟩⟩
private theorem slice24_0can_ok68 : Valid slice24_0can ∧ Priced slice24_0can :=
  tested68_sound slice24_0can (by decide +kernel) (fastPoints68 slice24_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice24_0can_cover:Covers 10 6 9 12 0 (12582898/1048575) (601/50):=
  cover_leaf slice24_0can slice24_0can_ok68.1 slice24_0can_ok68.2
theorem coverX24_cover:Covers 10 6 9 12 0 (12582898/1048575) (601/50):= slice24_0can_cover
def slice25_0can:Plan:=⟨(8388598/1048575),(202/25),2,10,6,2,7,8,0,106277655,8472486,972498479,1000000000,3475000004032,(2923111642241/391579609004507136),⟨353732639,31684028,75086806,0,0,428094977,0,5425347⟩⟩
private theorem slice25_0can_ok68 : Valid slice25_0can ∧ Priced slice25_0can :=
  tested68_sound slice25_0can (by decide +kernel) (fastPoints68 slice25_0can ⟨0,0,43402776,0,0⟩ ⟨75086804,0,0,0,0⟩ (by decide +kernel))
theorem slice25_0can_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):=
  cover_leaf slice25_0can slice25_0can_ok68.1 slice25_0can_ok68.2
theorem coverX25_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):= slice25_0can_cover
def slice26_0can:Plan:=⟨(10510/1000),(263/25),2,10,8,6,9,10,1,101160609,11031009,935166453,1000000000,3524125155968,(264445584575/35301351550353408),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice26_0can_ok68 : Valid slice26_0can ∧ Priced slice26_0can :=
  tested68_sound slice26_0can (by decide +kernel) (fastPoints68 slice26_0can ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice26_0can_cover:Covers 8 6 9 10 1 (10510/1000) (263/25):=
  cover_leaf slice26_0can slice26_0can_ok68.1 slice26_0can_ok68.2
theorem coverX26_cover:Covers 8 6 9 10 1 (10510/1000) (263/25):= slice26_0can_cover
def slice27_0can:Plan:=⟨(13200/1000),(1321/100),2,10,10,8,12,13,0,95519275,13851676,900594651,1000000000,3526000002560,(2722583889431/362627303718518784),⟨7812500,868056,868056,0,3752240,3752240,0,0⟩⟩
private theorem slice27_0can_ok68 : Valid slice27_0can ∧ Priced slice27_0can :=
  tested68_sound slice27_0can (by decide +kernel) (fastPoints68 slice27_0can ⟨0,0,3752240,0,3752240⟩ ⟨868056,0,3752240,0,3752240⟩ (by decide +kernel))
theorem slice27_0can_cover:Covers 10 8 12 13 0 (13200/1000) (1321/100):=
  cover_leaf slice27_0can slice27_0can_ok68.1 slice27_0can_ok68.2
theorem coverX27_cover:Covers 10 8 12 13 0 (13200/1000) (1321/100):= slice27_0can_cover
def slice28_0can:Plan:=⟨(8388598/1048575),(403/50),2,10,6,2,6,8,0,106319597,8451515,972498479,1000000000,3475000004032,(1096387939501/146842353376690176),⟨353732639,31684028,75086806,0,0,0,428377089,5425347⟩⟩
private theorem slice28_0can_ok68 : Valid slice28_0can ∧ Priced slice28_0can :=
  tested68_sound slice28_0can (by decide +kernel) (fastPoints68 slice28_0can ⟨0,0,0,43402776,0⟩ ⟨75086804,0,0,0,0⟩ (by decide +kernel))
theorem slice28_0can_cover:Covers 6 2 6 8 0 (8388598/1048575) (403/50):=
  cover_leaf slice28_0can slice28_0can_ok68.1 slice28_0can_ok68.2
theorem coverX28_cover:Covers 6 2 6 8 0 (8388598/1048575) (403/50):= slice28_0can_cover
def slice29_0can:Plan:=⟨(202/25),(809/100),2,10,6,2,7,8,0,106256683,8482972,972498479,1000000000,3475000004608,(8768450589913/1174738827013521408),⟨195312500,0,43402778,0,0,43402778,0,5425347⟩⟩
private theorem slice29_0can_ok68 : Valid slice29_0can ∧ Priced slice29_0can :=
  tested68_sound slice29_0can (by decide +kernel) (fastPoints68 slice29_0can ⟨0,0,43402776,0,0⟩ ⟨43402776,0,0,0,0⟩ (by decide +kernel))
theorem slice29_0can_cover:Covers 6 2 7 8 0 (202/25) (809/100):=
  cover_leaf slice29_0can slice29_0can_ok68.1 slice29_0can_ok68.2
theorem coverX29_cover:Covers 6 2 7 8 0 (202/25) (809/100):= slice29_0can_cover
def slice30_0can:Plan:=⟨(14680048/1048575),(701/50),2,10,12,12,13,14,0,93820583,14701022,887471221,10000000000,35260000000000,(576958752571/76573524180860928),⟨0,0,0,0,4132810262,4132810262,0,0⟩⟩
private theorem slice30_0can_ok68 : Valid slice30_0can ∧ Priced slice30_0can :=
  tested68_sound slice30_0can (by decide +kernel) (fastPoints68 slice30_0can ⟨0,0,4132810262,0,4132810262⟩ ⟨0,0,4132810262,0,4132810262⟩ (by decide +kernel))
theorem slice30_0can_cover:Covers 12 12 13 14 0 (14680048/1048575) (701/50):=
  cover_leaf slice30_0can slice30_0can_ok68.1 slice30_0can_ok68.2
theorem coverX30_cover:Covers 12 12 13 14 0 (14680048/1048575) (701/50):= slice30_0can_cover
def slice31_0can:Plan:=⟨(263/25),(527/50),2,10,8,6,9,10,1,101118665,11051981,935166453,10000000000,35241249998080,(264395692187/35301351550353408),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem slice31_0can_ok68 : Valid slice31_0can ∧ Priced slice31_0can :=
  tested68_sound slice31_0can (by decide +kernel) (fastPoints68 slice31_0can ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem slice31_0can_cover:Covers 8 6 9 10 1 (263/25) (527/50):=
  cover_leaf slice31_0can slice31_0can_ok68.1 slice31_0can_ok68.2
theorem coverX31_cover:Covers 8 6 9 10 1 (263/25) (527/50):= slice31_0can_cover
def slice32_0can:Plan:=⟨(809/100),(81/10),2,10,6,2,7,8,0,106235711,8493458,972498479,10000000000,34750000004608,(8767566253103/1174738827013521408),⟨1953125000,0,434027778,0,0,434027778,0,54253472⟩⟩
private theorem slice32_0can_ok68 : Valid slice32_0can ∧ Priced slice32_0can :=
  tested68_sound slice32_0can (by decide +kernel) (fastPoints68 slice32_0can ⟨0,0,434027776,0,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem slice32_0can_cover:Covers 6 2 7 8 0 (809/100) (81/10):=
  cover_leaf slice32_0can slice32_0can_ok68.1 slice32_0can_ok68.2
theorem coverX32_cover:Covers 6 2 7 8 0 (809/100) (81/10):= slice32_0can_cover
def slice33_0can:Plan:=⟨(601/50),(1203/100),2,10,10,6,9,12,0,97993911,12614358,914112031,10000000000,35260000007168,(1184185083943/157744337063510016),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem slice33_0can_ok68 : Valid slice33_0can ∧ Priced slice33_0can :=
  tested68_sound slice33_0can (by decide +kernel) (fastPoints68 slice33_0can ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem slice33_0can_cover:Covers 10 6 9 12 0 (601/50) (1203/100):=
  cover_leaf slice33_0can slice33_0can_ok68.1 slice33_0can_ok68.2
theorem coverX33_cover:Covers 10 6 9 12 0 (601/50) (1203/100):= slice33_0can_cover
def slice34_0can:Plan:=⟨(1321/100),(661/50),2,10,10,8,12,13,0,95498303,13862162,900594651,10000000000,35260000007744,(2722345332931/362627303718518784),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem slice34_0can_ok68 : Valid slice34_0can ∧ Priced slice34_0can :=
  tested68_sound slice34_0can (by decide +kernel) (fastPoints68 slice34_0can ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem slice34_0can_cover:Covers 10 8 12 13 0 (1321/100) (661/50):=
  cover_leaf slice34_0can slice34_0can_ok68.1 slice34_0can_ok68.2
theorem coverX34_cover:Covers 10 8 12 13 0 (1321/100) (661/50):= slice34_0can_cover
def slice35_0can:Plan:=⟨(1261/100),(631/50),2,10,10,10,11,12,1,96756593,13233017,907302997,10000000000,35240999995392,(171411896107/22833027537174528),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem slice35_0can_ok68 : Valid slice35_0can ∧ Priced slice35_0can :=
  tested68_sound slice35_0can (by decide +kernel) (fastPoints68 slice35_0can ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem slice35_0can_cover:Covers 10 10 11 12 1 (1261/100) (631/50):=
  cover_leaf slice35_0can slice35_0can_ok68.1 slice35_0can_ok68.2
theorem coverX35_cover:Covers 10 10 11 12 1 (1261/100) (631/50):= slice35_0can_cover
structure T2Profile {E:Type*} [Fintype E] (k:E→ℕ) (S:Finset E) (c:ℚ):Prop where
 many:A≤S.card
 f1Fit:(∑ i∈S,((2*k i-1:ℕ):ℚ))≤(c-1)*wY+1
 lc1Lead:(∑ i,((2*k i-1-1:ℕ):ℚ))≤(c-2)*wY+1
