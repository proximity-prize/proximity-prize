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
def slice12_0can:Plan:=⟨(12582898/1048575),(6267/512),2,10,10,8,11,12,1,97559579,12834804,910864786,1000000000,3526000000000,(8273804919655/1100287818829135872),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_0can_ok68 : Valid slice12_0can ∧ Priced slice12_0can :=
  tested68_sound slice12_0can (by decide +kernel) (fastPoints68 slice12_0can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_0can_cover:Covers 10 8 11 12 1 (12582898/1048575) (6267/512):=
  cover_leaf slice12_0can slice12_0can_ok68.1 slice12_0can_ok68.2
def slice12_1can:Plan:=⟨(6267/512),(6391/512),2,10,10,8,11,12,1,97051675,13088756,910864786,1000000000,3526000000000,(228835375169/30563550523031552),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_1can_ok68 : Valid slice12_1can ∧ Priced slice12_1can :=
  tested68_sound slice12_1can (by decide +kernel) (fastPoints68 slice12_1can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_1can_cover:Covers 10 8 11 12 1 (6267/512) (6391/512):=
  cover_leaf slice12_1can slice12_1can_ok68.1 slice12_1can_ok68.2
def slice12_2can:Plan:=⟨(6391/512),(25/2),2,10,10,8,11,12,1,97014811,13107188,907472363,1000000000,3526000000000,(228799623233/30449719696162816),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_2can_ok68 : Valid slice12_2can ∧ Priced slice12_2can :=
  tested68_sound slice12_2can (by decide +kernel) (fastPoints68 slice12_2can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_2can_cover:Covers 10 8 11 12 1 (6391/512) (25/2):=
  cover_leaf slice12_2can slice12_2can_ok68.1 slice12_2can_ok68.2
theorem cover12:Covers 10 8 11 12 1 (12582898/1048575) (25/2):= (join slice12_0can_cover (join slice12_1can_cover slice12_2can_cover))
def slice13_0can:Plan:=⟨(12582898/1048575),(6267/512),2,10,10,10,11,12,1,97559579,12834804,910864786,1000000000,3524099995392,(8273804919655/1100287818829135872),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_0can_ok68 : Valid slice13_0can ∧ Priced slice13_0can :=
  tested68_sound slice13_0can (by decide +kernel) (fastPoints68 slice13_0can ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_0can_cover:Covers 10 10 11 12 1 (12582898/1048575) (6267/512):=
  cover_leaf slice13_0can slice13_0can_ok68.1 slice13_0can_ok68.2
def slice13_1can:Plan:=⟨(6267/512),(6391/512),2,10,10,10,11,12,1,97051675,13088756,910864786,1000000000,3524099995392,(228835375169/30563550523031552),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_1can_ok68 : Valid slice13_1can ∧ Priced slice13_1can :=
  tested68_sound slice13_1can (by decide +kernel) (fastPoints68 slice13_1can ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_1can_cover:Covers 10 10 11 12 1 (6267/512) (6391/512):=
  cover_leaf slice13_1can slice13_1can_ok68.1 slice13_1can_ok68.2
def slice13_2can:Plan:=⟨(6391/512),(25/2),2,10,10,10,11,12,1,97014811,13107188,907472363,1000000000,3524099995392,(228799623233/30449719696162816),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_2can_ok68 : Valid slice13_2can ∧ Priced slice13_2can :=
  tested68_sound slice13_2can (by decide +kernel) (fastPoints68 slice13_2can ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_2can_cover:Covers 10 10 11 12 1 (6391/512) (25/2):=
  cover_leaf slice13_2can slice13_2can_ok68.1 slice13_2can_ok68.2
theorem cover13:Covers 10 10 11 12 1 (12582898/1048575) (25/2):= (join slice13_0can_cover (join slice13_1can_cover slice13_2can_cover))
def slice14_0can:Plan:=⟨(10485748/1048575),(2609/256),2,10,8,6,8,10,1,101856279,10686454,942577708,1000000000,3523937577536,(709037886833/94882978823405568),⟨299533420,42697483,42914497,0,435978020,325521,2770118,54253⟩⟩
private theorem slice14_0can_ok68 : Valid slice14_0can ∧ Priced slice14_0can :=
  tested68_sound slice14_0can (by decide +kernel) (fastPoints68 slice14_0can ⟨0,0,325521,2770118,2553109⟩ ⟨42914497,0,325521,2770118,2770123⟩ (by decide +kernel))
theorem slice14_0can_cover:Covers 8 6 8 10 1 (10485748/1048575) (2609/256):=
  cover_leaf slice14_0can slice14_0can_ok68.1 slice14_0can_ok68.2
def slice14_1can:Plan:=⟨(2609/256),(5317/512),2,10,8,6,8,10,1,101450775,10889206,938945420,1000000000,3523937655872,(33098842129/4430500347248640),⟨299533420,42697483,42914497,0,2553105,325521,2770118,54253⟩⟩
private theorem slice14_1can_ok68 : Valid slice14_1can ∧ Priced slice14_1can :=
  tested68_sound slice14_1can (by decide +kernel) (fastPoints68 slice14_1can ⟨0,0,325521,2770114,2553105⟩ ⟨42914497,0,325521,2553100,2553105⟩ (by decide +kernel))
theorem slice14_1can_cover:Covers 8 6 8 10 1 (2609/256) (5317/512):=
  cover_leaf slice14_1can slice14_1can_ok68.1 slice14_1can_ok68.2
def slice14_2can:Plan:=⟨(5317/512),(21/2),2,10,8,6,8,10,1,101209111,11010038,935341020,1000000000,3523937655872,(33062909713/4413492654243840),⟨299533420,42697483,42914497,0,2553105,325521,2770118,54253⟩⟩
private theorem slice14_2can_ok68 : Valid slice14_2can ∧ Priced slice14_2can :=
  tested68_sound slice14_2can (by decide +kernel) (fastPoints68 slice14_2can ⟨0,0,325521,2770114,2553105⟩ ⟨42914497,0,325521,2553100,2553105⟩ (by decide +kernel))
theorem slice14_2can_cover:Covers 8 6 8 10 1 (5317/512) (21/2):=
  cover_leaf slice14_2can slice14_2can_ok68.1 slice14_2can_ok68.2
theorem cover14:Covers 8 6 8 10 1 (10485748/1048575) (21/2):= (join slice14_0can_cover (join slice14_1can_cover slice14_2can_cover))
def slice15_0can:Plan:=⟨(10485748/1048575),(2609/256),2,10,8,6,9,10,1,101856279,10686454,942577708,1000000000,3524125016320,(709037886833/94882978823405568),⟨299370660,42534722,43077257,0,436105520,436105520,0,54253⟩⟩
private theorem slice15_0can_ok68 : Valid slice15_0can ∧ Priced slice15_0can :=
  tested68_sound slice15_0can (by decide +kernel) (fastPoints68 slice15_0can ⟨0,0,436105520,0,435562990⟩ ⟨43077257,0,436105515,0,436105520⟩ (by decide +kernel))
theorem slice15_0can_cover:Covers 8 6 9 10 1 (10485748/1048575) (2609/256):=
  cover_leaf slice15_0can slice15_0can_ok68.1 slice15_0can_ok68.2
def slice15_1can:Plan:=⟨(2609/256),(5317/512),2,10,8,6,9,10,1,101450775,10889206,938945420,1000000000,3524125155968,(33098842129/4430500347248640),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice15_1can_ok68 : Valid slice15_1can ∧ Priced slice15_1can :=
  tested68_sound slice15_1can (by decide +kernel) (fastPoints68 slice15_1can ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice15_1can_cover:Covers 8 6 9 10 1 (2609/256) (5317/512):=
  cover_leaf slice15_1can slice15_1can_ok68.1 slice15_1can_ok68.2
def slice15_2can:Plan:=⟨(5317/512),(1051/100),2,10,8,6,9,10,1,101188139,11020524,935341020,1000000000,3524125155968,(26447833151/3530794123395072),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice15_2can_ok68 : Valid slice15_2can ∧ Priced slice15_2can :=
  tested68_sound slice15_2can (by decide +kernel) (fastPoints68 slice15_2can ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice15_2can_cover:Covers 8 6 9 10 1 (5317/512) (1051/100):=
  cover_leaf slice15_2can slice15_2can_ok68.1 slice15_2can_ok68.2
theorem cover15:Covers 8 6 9 10 1 (10485748/1048575) (1051/100):= (join slice15_0can_cover (join slice15_1can_cover slice15_2can_cover))
def slice16_0can:Plan:=⟨(6291448/1048575),(789/128),2,5,4,4,5,6,0,80757823,6463482,1306468601,1000000000,1916200028288,(4447816461065/1578161225966026752),⟨25520833,0,25520833,0,61439043,86959877,0,4253472⟩⟩
private theorem slice16_0can_ok68 : Valid slice16_0can ∧ Priced slice16_0can :=
  tested68_sound slice16_0can (by decide +kernel) (fastPoints68 slice16_0can ⟨0,0,86959875,0,61439043⟩ ⟨25520833,0,61439042,0,61439043⟩ (by decide +kernel))
theorem slice16_0can_cover:Covers 4 4 5 6 0 (6291448/1048575) (789/128):=
  cover_leaf slice16_0can slice16_0can_ok68.1 slice16_0can_ok68.2
def slice16_1can:Plan:=⟨(789/128),(1613/256),2,5,4,4,5,6,0,80471103,6606842,1306468601,1000000000,1916200028288,(1107220261579/394540306491506688),⟨25520833,0,25520833,0,61439043,86959877,0,4253472⟩⟩
private theorem slice16_1can_ok68 : Valid slice16_1can ∧ Priced slice16_1can :=
  tested68_sound slice16_1can (by decide +kernel) (fastPoints68 slice16_1can ⟨0,0,86959875,0,61439043⟩ ⟨25520833,0,61439042,0,61439043⟩ (by decide +kernel))
theorem slice16_1can_cover:Covers 4 4 5 6 0 (789/128) (1613/256):=
  cover_leaf slice16_1can slice16_1can_ok68.1 slice16_1can_ok68.2
def slice16_2can:Plan:=⟨(1613/256),(3301/512),2,10,4,4,5,6,0,109708303,6760442,1000642091,10000000000,33562000000000,(62395787099/8393994249699328),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_2can_ok68 : Valid slice16_2can ∧ Priced slice16_2can :=
  tested68_sound slice16_2can (by decide +kernel) (fastPoints68 slice16_2can ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_2can_cover:Covers 4 4 5 6 0 (1613/256) (3301/512):=
  cover_leaf slice16_2can slice16_2can_ok68.1 slice16_2can_ok68.2
def slice16_3can:Plan:=⟨(3301/512),(3383/512),2,10,4,4,5,6,0,109372431,6928378,996549482,10000000000,33562000000000,(186874076689/25078988871303168),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_3can_ok68 : Valid slice16_3can ∧ Priced slice16_3can :=
  tested68_sound slice16_3can (by decide +kernel) (fastPoints68 slice16_3can ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_3can_cover:Covers 4 4 5 6 0 (3301/512) (3383/512):=
  cover_leaf slice16_3can slice16_3can_ok68.1 slice16_3can_ok68.2
def slice16_4can:Plan:=⟨(3383/512),(217/32),2,10,4,4,5,6,0,109007887,7110650,992490214,10000000000,33562000000000,(1488506155579/199814672377970688),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_4can_ok68 : Valid slice16_4can ∧ Priced slice16_4can :=
  tested68_sound slice16_4can (by decide +kernel) (fastPoints68 slice16_4can ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_4can_cover:Covers 4 4 5 6 0 (3383/512) (217/32):=
  cover_leaf slice16_4can slice16_4can_ok68.1 slice16_4can_ok68.2
def slice16_5can:Plan:=⟨(217/32),(1797/256),1,10,4,4,5,6,0,89707368,7360505,1157512471,1000000000,2277400000768,(2527661099515/699114122951786496),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_5can_ok68 : Valid slice16_5can ∧ Priced slice16_5can :=
  tested68_sound slice16_5can (by decide +kernel) (fastPoints68 slice16_5can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_5can_cover:Covers 4 4 5 6 0 (217/32) (1797/256):=
  cover_leaf slice16_5can slice16_5can_ok68.1 slice16_5can_ok68.2
def slice16_6can:Plan:=⟨(1797/256),(3767/512),1,10,4,4,5,6,0,89353064,7714809,1146618229,1000000000,2277400000768,(2522398356475/692534221108936704),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_6can_ok68 : Valid slice16_6can ∧ Priced slice16_6can :=
  tested68_sound slice16_6can (by decide +kernel) (fastPoints68 slice16_6can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_6can_cover:Covers 4 4 5 6 0 (1797/256) (3767/512):=
  cover_leaf slice16_6can slice16_6can_ok68.1 slice16_6can_ok68.2
def slice16_7can:Plan:=⟨(3767/512),(4007/512),1,10,4,4,5,6,0,88861544,8206329,1130656015,1000000000,2277400000768,(626933621351/170723341668188160),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_7can_ok68 : Valid slice16_7can ∧ Priced slice16_7can :=
  tested68_sound slice16_7can (by decide +kernel) (fastPoints68 slice16_7can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_7can_cover:Covers 4 4 5 6 0 (3767/512) (4007/512):=
  cover_leaf slice16_7can slice16_7can_ok68.1 slice16_7can_ok68.2
def slice16_8can:Plan:=⟨(4007/512),(2165/256),1,10,4,4,5,6,0,88200041,8867832,1115132123,1000000000,2277400000768,(624533853617/168379312464986112),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_8can_ok68 : Valid slice16_8can ∧ Priced slice16_8can :=
  tested68_sound slice16_8can (by decide +kernel) (fastPoints68 slice16_8can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_8can_cover:Covers 4 4 5 6 0 (4007/512) (2165/256):=
  cover_leaf slice16_8can slice16_8can_ok68.1 slice16_8can_ok68.2
def slice16_9can:Plan:=⟨(2165/256),(4755/512),1,10,4,4,5,6,0,87329642,9738231,1090185078,1000000000,2319400002816,(4957002949211/1316899478417965056),⟨0,0,0,0,0,90104167,0,15017361⟩⟩
private theorem slice16_9can_ok68 : Valid slice16_9can ∧ Priced slice16_9can :=
  tested68_sound slice16_9can (by decide +kernel) (fastPoints68 slice16_9can ⟨0,0,90104166,0,0⟩ ⟨0,0,90104166,0,0⟩ (by decide +kernel))
theorem slice16_9can_cover:Covers 4 4 5 6 0 (2165/256) (4755/512):=
  cover_leaf slice16_9can slice16_9can_ok68.1 slice16_9can_ok68.2
def slice16_10can:Plan:=⟨(4755/512),(151/16),1,5,4,4,5,6,0,72399746,9895927,1239981609,1000000000,1651399998976,(361445596949/166427514321764352),⟨0,0,0,0,2459491,87355324,0,14149306⟩⟩
private theorem slice16_10can_ok68 : Valid slice16_10can ∧ Priced slice16_10can :=
  tested68_sound slice16_10can (by decide +kernel) (fastPoints68 slice16_10can ⟨0,0,87355324,0,2459488⟩ ⟨0,0,87355324,0,2459488⟩ (by decide +kernel))
theorem slice16_10can_cover:Covers 4 4 5 6 0 (4755/512) (151/16):=
  cover_leaf slice16_10can slice16_10can_ok68.1 slice16_10can_ok68.2
theorem cover16:Covers 4 4 5 6 0 (6291448/1048575) (151/16):= (join (join (join slice16_0can_cover slice16_1can_cover) (join slice16_2can_cover (join slice16_3can_cover slice16_4can_cover))) (join (join slice16_5can_cover (join slice16_6can_cover slice16_7can_cover)) (join slice16_8can_cover (join slice16_9can_cover slice16_10can_cover))))
def slice17_0can:Plan:=⟨(12582898/1048575),(6267/512),2,10,10,4,10,12,0,97559579,12834804,910864786,1000000000,3526000000000,(8273804919655/1100287818829135872),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_0can_ok68 : Valid slice17_0can ∧ Priced slice17_0can :=
  tested68_sound slice17_0can (by decide +kernel) (fastPoints68 slice17_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_0can_cover:Covers 10 4 10 12 0 (12582898/1048575) (6267/512):=
  cover_leaf slice17_0can slice17_0can_ok68.1 slice17_0can_ok68.2
def slice17_1can:Plan:=⟨(6267/512),(6391/512),2,10,10,4,10,12,0,97051675,13088756,910864786,1000000000,3526000000000,(228835375169/30563550523031552),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_1can_ok68 : Valid slice17_1can ∧ Priced slice17_1can :=
  tested68_sound slice17_1can (by decide +kernel) (fastPoints68 slice17_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_1can_cover:Covers 10 4 10 12 0 (6267/512) (6391/512):=
  cover_leaf slice17_1can slice17_1can_ok68.1 slice17_1can_ok68.2
def slice17_2can:Plan:=⟨(6391/512),(25/2),2,10,10,4,10,12,0,97014811,13107188,907472363,1000000000,3526000000000,(228799623233/30449719696162816),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_2can_ok68 : Valid slice17_2can ∧ Priced slice17_2can :=
  tested68_sound slice17_2can (by decide +kernel) (fastPoints68 slice17_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_2can_cover:Covers 10 4 10 12 0 (6391/512) (25/2):=
  cover_leaf slice17_2can slice17_2can_ok68.1 slice17_2can_ok68.2
theorem cover17:Covers 10 4 10 12 0 (12582898/1048575) (25/2):= (join slice17_0can_cover (join slice17_1can_cover slice17_2can_cover))
def slice18_0can:Plan:=⟨(12582898/1048575),(6267/512),2,10,10,4,11,12,0,97559579,12834804,910864786,1000000000,3526000000000,(8273804919655/1100287818829135872),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_0can_ok68 : Valid slice18_0can ∧ Priced slice18_0can :=
  tested68_sound slice18_0can (by decide +kernel) (fastPoints68 slice18_0can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_0can_cover:Covers 10 4 11 12 0 (12582898/1048575) (6267/512):=
  cover_leaf slice18_0can slice18_0can_ok68.1 slice18_0can_ok68.2
def slice18_1can:Plan:=⟨(6267/512),(6391/512),2,10,10,4,11,12,0,97051675,13088756,910864786,1000000000,3526000000000,(228835375169/30563550523031552),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_1can_ok68 : Valid slice18_1can ∧ Priced slice18_1can :=
  tested68_sound slice18_1can (by decide +kernel) (fastPoints68 slice18_1can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_1can_cover:Covers 10 4 11 12 0 (6267/512) (6391/512):=
  cover_leaf slice18_1can slice18_1can_ok68.1 slice18_1can_ok68.2
def slice18_2can:Plan:=⟨(6391/512),(25/2),2,10,10,4,11,12,0,97014811,13107188,907472363,1000000000,3526000000000,(228799623233/30449719696162816),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_2can_ok68 : Valid slice18_2can ∧ Priced slice18_2can :=
  tested68_sound slice18_2can (by decide +kernel) (fastPoints68 slice18_2can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_2can_cover:Covers 10 4 11 12 0 (6391/512) (25/2):=
  cover_leaf slice18_2can slice18_2can_ok68.1 slice18_2can_ok68.2
theorem cover18:Covers 10 4 11 12 0 (12582898/1048575) (25/2):= (join slice18_0can_cover (join slice18_1can_cover slice18_2can_cover))
def slice19_0can:Plan:=⟨(12582898/1048575),(6267/512),2,10,10,4,9,12,0,97559579,12834804,910864786,1000000000,3526000000000,(8273804919655/1100287818829135872),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_0can_ok68 : Valid slice19_0can ∧ Priced slice19_0can :=
  tested68_sound slice19_0can (by decide +kernel) (fastPoints68 slice19_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_0can_cover:Covers 10 4 9 12 0 (12582898/1048575) (6267/512):=
  cover_leaf slice19_0can slice19_0can_ok68.1 slice19_0can_ok68.2
def slice19_1can:Plan:=⟨(6267/512),(6391/512),2,10,10,4,9,12,0,97051675,13088756,910864786,1000000000,3526000000000,(228835375169/30563550523031552),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_1can_ok68 : Valid slice19_1can ∧ Priced slice19_1can :=
  tested68_sound slice19_1can (by decide +kernel) (fastPoints68 slice19_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_1can_cover:Covers 10 4 9 12 0 (6267/512) (6391/512):=
  cover_leaf slice19_1can slice19_1can_ok68.1 slice19_1can_ok68.2
def slice19_2can:Plan:=⟨(6391/512),(25/2),2,10,10,4,9,12,0,97014811,13107188,907472363,1000000000,3526000000000,(228799623233/30449719696162816),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_2can_ok68 : Valid slice19_2can ∧ Priced slice19_2can :=
  tested68_sound slice19_2can (by decide +kernel) (fastPoints68 slice19_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_2can_cover:Covers 10 4 9 12 0 (6391/512) (25/2):=
  cover_leaf slice19_2can slice19_2can_ok68.1 slice19_2can_ok68.2
theorem cover19:Covers 10 4 9 12 0 (12582898/1048575) (25/2):= (join slice19_0can_cover (join slice19_1can_cover slice19_2can_cover))
def slice20_0can:Plan:=⟨(7340023/1048575),(71/10),2,10,4,4,6,7,0,108339421,7444883,988463882,1000000000,3367000000000,(1483617663721/199004064678150144),⟨0,0,0,0,0,444739937,54687500,7812500⟩⟩
private theorem slice20_0can_ok68 : Valid slice20_0can ∧ Priced slice20_0can :=
  tested68_sound slice20_0can (by decide +kernel) (fastPoints68 slice20_0can ⟨0,0,0,54687500,0⟩ ⟨0,0,0,54687500,0⟩ (by decide +kernel))
theorem slice20_0can_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=
  cover_leaf slice20_0can slice20_0can_ok68.1 slice20_0can_ok68.2
theorem coverX20_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):= slice20_0can_cover
def slice21_0can:Plan:=⟨(11534323/1048575),(5733/512),2,10,8,6,10,11,0,99746841,11741173,928214607,1000000000,3524558863808,(349583887139/46718570867982336),⟨2246732,0,561683,0,2630471,461607357,0,51062⟩⟩
private theorem slice21_0can_ok68 : Valid slice21_0can ∧ Priced slice21_0can :=
  tested68_sound slice21_0can (by decide +kernel) (fastPoints68 slice21_0can ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_0can_cover:Covers 8 6 10 11 0 (11534323/1048575) (5733/512):=
  cover_leaf slice21_0can slice21_0can_ok68.1 slice21_0can_ok68.2
def slice21_1can:Plan:=⟨(5733/512),(365/32),2,10,8,6,10,11,0,99308569,11960309,924691968,1000000000,3524558863808,(1044393913151/139623811925409792),⟨2246732,0,561683,0,2630471,3192154,0,51062⟩⟩
private theorem slice21_1can_ok68 : Valid slice21_1can ∧ Priced slice21_1can :=
  tested68_sound slice21_1can (by decide +kernel) (fastPoints68 slice21_1can ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_1can_cover:Covers 8 6 10 11 0 (5733/512) (365/32):=
  cover_leaf slice21_1can slice21_1can_ok68.1 slice21_1can_ok68.2
def slice21_2can:Plan:=⟨(365/32),(577/50),2,10,8,6,10,11,0,99028075,12100556,921195965,1000000000,3524558863808,(208623028201/27819186629640192),⟨2246732,0,561683,0,2630471,3192154,0,51062⟩⟩
private theorem slice21_2can_ok68 : Valid slice21_2can ∧ Priced slice21_2can :=
  tested68_sound slice21_2can (by decide +kernel) (fastPoints68 slice21_2can ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_2can_cover:Covers 8 6 10 11 0 (365/32) (577/50):=
  cover_leaf slice21_2can slice21_2can_ok68.1 slice21_2can_ok68.2
theorem coverX21_cover:Covers 8 6 10 11 0 (11534323/1048575) (577/50):= (join slice21_0can_cover (join slice21_1can_cover slice21_2can_cover))
def slice22_0can:Plan:=⟨(13631473/1048575),(66/5),2,10,10,8,12,13,0,95546807,13841190,900762765,1000000000,3526000002560,(22881487949/3047857103831040),⟨7812500,868056,868056,0,3752240,426836296,0,0⟩⟩
private theorem slice22_0can_ok68 : Valid slice22_0can ∧ Priced slice22_0can :=
  tested68_sound slice22_0can (by decide +kernel) (fastPoints68 slice22_0can ⟨0,0,3752240,0,3752240⟩ ⟨868056,0,3752240,0,3752240⟩ (by decide +kernel))
theorem slice22_0can_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=
  cover_leaf slice22_0can slice22_0can_ok68.1 slice22_0can_ok68.2
theorem coverX22_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):= slice22_0can_cover
def slice23_0can:Plan:=⟨(25/2),(1261/100),2,10,10,10,11,12,1,96784125,13222531,907472363,1000000000,3524099995392,(342863844391/45674579544244224),⟨0,0,0,0,2620443,3141276,0,43403⟩⟩
private theorem slice23_0can_ok68 : Valid slice23_0can ∧ Priced slice23_0can :=
  tested68_sound slice23_0can (by decide +kernel) (fastPoints68 slice23_0can ⟨0,0,3141276,0,2620440⟩ ⟨0,0,3141276,0,2620440⟩ (by decide +kernel))
theorem slice23_0can_cover:Covers 10 10 11 12 1 (25/2) (1261/100):=
  cover_leaf slice23_0can slice23_0can_ok68.1 slice23_0can_ok68.2
theorem coverX23_cover:Covers 10 10 11 12 1 (25/2) (1261/100):= slice23_0can_cover
def slice24_0can:Plan:=⟨(12582898/1048575),(601/50),2,10,10,6,9,12,0,98021443,12603872,914282668,1000000000,3526000000000,(8290277530147/1104416482038644736),⟨7812500,868056,868056,0,446302437,0,3634983,0⟩⟩
private theorem slice24_0can_ok68 : Valid slice24_0can ∧ Priced slice24_0can :=
  tested68_sound slice24_0can (by decide +kernel) (fastPoints68 slice24_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice24_0can_cover:Covers 10 6 9 12 0 (12582898/1048575) (601/50):=
  cover_leaf slice24_0can slice24_0can_ok68.1 slice24_0can_ok68.2
theorem coverX24_cover:Covers 10 6 9 12 0 (12582898/1048575) (601/50):= slice24_0can_cover
def slice25_0can:Plan:=⟨(8388598/1048575),(202/25),2,10,6,2,7,8,0,106284215,8472486,972680015,1000000000,3475000004032,(8769611545523/1174958115158753280),⟨353732639,31684028,75086806,0,0,428094977,0,5425347⟩⟩
private theorem slice25_0can_ok68 : Valid slice25_0can ∧ Priced slice25_0can :=
  tested68_sound slice25_0can (by decide +kernel) (fastPoints68 slice25_0can ⟨0,0,43402776,0,0⟩ ⟨75086804,0,0,0,0⟩ (by decide +kernel))
theorem slice25_0can_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):=
  cover_leaf slice25_0can slice25_0can_ok68.1 slice25_0can_ok68.2
theorem coverX25_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):= slice25_0can_cover
def slice26_0can:Plan:=⟨(10510/1000),(263/25),2,10,8,6,9,10,1,101167169,11031009,935341020,1000000000,3524125155968,(52890677539/7061588246790144),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice26_0can_ok68 : Valid slice26_0can ∧ Priced slice26_0can :=
  tested68_sound slice26_0can (by decide +kernel) (fastPoints68 slice26_0can ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice26_0can_cover:Covers 8 6 9 10 1 (10510/1000) (263/25):=
  cover_leaf slice26_0can slice26_0can_ok68.1 slice26_0can_ok68.2
theorem coverX26_cover:Covers 8 6 9 10 1 (10510/1000) (263/25):= slice26_0can_cover
def slice27_0can:Plan:=⟨(13200/1000),(1321/100),2,10,10,8,12,13,0,95525835,13851676,900762765,1000000000,3526000002560,(43216801737/5757063418347520),⟨7812500,868056,868056,0,3752240,3752240,0,0⟩⟩
private theorem slice27_0can_ok68 : Valid slice27_0can ∧ Priced slice27_0can :=
  tested68_sound slice27_0can (by decide +kernel) (fastPoints68 slice27_0can ⟨0,0,3752240,0,3752240⟩ ⟨868056,0,3752240,0,3752240⟩ (by decide +kernel))
theorem slice27_0can_cover:Covers 10 8 12 13 0 (13200/1000) (1321/100):=
  cover_leaf slice27_0can slice27_0can_ok68.1 slice27_0can_ok68.2
theorem coverX27_cover:Covers 10 8 12 13 0 (13200/1000) (1321/100):= slice27_0can_cover
def slice28_0can:Plan:=⟨(8388598/1048575),(403/50),2,10,6,2,6,8,0,106326157,8451515,972680015,1000000000,3475000004032,(1096422516851/146869764394844160),⟨353732639,31684028,75086806,0,0,0,428377089,5425347⟩⟩
private theorem slice28_0can_ok68 : Valid slice28_0can ∧ Priced slice28_0can :=
  tested68_sound slice28_0can (by decide +kernel) (fastPoints68 slice28_0can ⟨0,0,0,43402776,0⟩ ⟨75086804,0,0,0,0⟩ (by decide +kernel))
theorem slice28_0can_cover:Covers 6 2 6 8 0 (8388598/1048575) (403/50):=
  cover_leaf slice28_0can slice28_0can_ok68.1 slice28_0can_ok68.2
theorem coverX28_cover:Covers 6 2 6 8 0 (8388598/1048575) (403/50):= slice28_0can_cover
def slice29_0can:Plan:=⟨(202/25),(809/100),2,10,6,2,7,8,0,106263243,8482972,972680015,1000000000,3475000004608,(2922909069571/391652705052917760),⟨195312500,0,43402778,0,0,43402778,0,5425347⟩⟩
private theorem slice29_0can_ok68 : Valid slice29_0can ∧ Priced slice29_0can :=
  tested68_sound slice29_0can (by decide +kernel) (fastPoints68 slice29_0can ⟨0,0,43402776,0,0⟩ ⟨43402776,0,0,0,0⟩ (by decide +kernel))
theorem slice29_0can_cover:Covers 6 2 7 8 0 (202/25) (809/100):=
  cover_leaf slice29_0can slice29_0can_ok68.1 slice29_0can_ok68.2
theorem coverX29_cover:Covers 6 2 7 8 0 (202/25) (809/100):= slice29_0can_cover
def slice30_0can:Plan:=⟨(14680048/1048575),(701/50),2,10,12,12,13,14,0,93827143,14701022,887636885,10000000000,35260000000000,(4038818256677/536114726971637760),⟨0,0,0,0,4132810262,4132810262,0,0⟩⟩
private theorem slice30_0can_ok68 : Valid slice30_0can ∧ Priced slice30_0can :=
  tested68_sound slice30_0can (by decide +kernel) (fastPoints68 slice30_0can ⟨0,0,4132810262,0,4132810262⟩ ⟨0,0,4132810262,0,4132810262⟩ (by decide +kernel))
theorem slice30_0can_cover:Covers 12 12 13 14 0 (14680048/1048575) (701/50):=
  cover_leaf slice30_0can slice30_0can_ok68.1 slice30_0can_ok68.2
theorem coverX30_cover:Covers 12 12 13 14 0 (14680048/1048575) (701/50):= slice30_0can_cover
def slice31_0can:Plan:=⟨(263/25),(527/50),2,10,8,6,9,10,1,101125225,11051981,935341020,10000000000,35241249998080,(264403495307/35307941233950720),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem slice31_0can_ok68 : Valid slice31_0can ∧ Priced slice31_0can :=
  tested68_sound slice31_0can (by decide +kernel) (fastPoints68 slice31_0can ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem slice31_0can_cover:Covers 8 6 9 10 1 (263/25) (527/50):=
  cover_leaf slice31_0can slice31_0can_ok68.1 slice31_0can_ok68.2
theorem coverX31_cover:Covers 8 6 9 10 1 (263/25) (527/50):= slice31_0can_cover
def slice32_0can:Plan:=⟨(809/100),(81/10),2,10,6,2,7,8,0,106242271,8493458,972680015,10000000000,34750000004608,(8767842871903/1174958115158753280),⟨1953125000,0,434027778,0,0,434027778,0,54253472⟩⟩
private theorem slice32_0can_ok68 : Valid slice32_0can ∧ Priced slice32_0can :=
  tested68_sound slice32_0can (by decide +kernel) (fastPoints68 slice32_0can ⟨0,0,434027776,0,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem slice32_0can_cover:Covers 6 2 7 8 0 (809/100) (81/10):=
  cover_leaf slice32_0can slice32_0can_ok68.1 slice32_0can_ok68.2
theorem coverX32_cover:Covers 6 2 7 8 0 (809/100) (81/10):= slice32_0can_cover
def slice33_0can:Plan:=⟨(601/50),(1203/100),2,10,10,6,9,12,0,98000471,12614358,914282668,10000000000,35260000007168,(8289529553281/1104416482038644736),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem slice33_0can_ok68 : Valid slice33_0can ∧ Priced slice33_0can :=
  tested68_sound slice33_0can (by decide +kernel) (fastPoints68 slice33_0can ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem slice33_0can_cover:Covers 10 6 9 12 0 (601/50) (1203/100):=
  cover_leaf slice33_0can slice33_0can_ok68.1 slice33_0can_ok68.2
theorem coverX33_cover:Covers 10 6 9 12 0 (601/50) (1203/100):= slice33_0can_cover
def slice34_0can:Plan:=⟨(1321/100),(661/50),2,10,10,8,12,13,0,95504863,13862162,900762765,10000000000,35260000007744,(388917136133/51813570765127680),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem slice34_0can_ok68 : Valid slice34_0can ∧ Priced slice34_0can :=
  tested68_sound slice34_0can (by decide +kernel) (fastPoints68 slice34_0can ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem slice34_0can_cover:Covers 10 8 12 13 0 (1321/100) (661/50):=
  cover_leaf slice34_0can slice34_0can_ok68.1 slice34_0can_ok68.2
theorem coverX34_cover:Covers 10 8 12 13 0 (1321/100) (661/50):= slice34_0can_cover
def slice35_0can:Plan:=⟨(1261/100),(631/50),2,10,10,10,11,12,1,96763153,13233017,907472363,10000000000,35240999995392,(57138889229/7612429924040704),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem slice35_0can_ok68 : Valid slice35_0can ∧ Priced slice35_0can :=
  tested68_sound slice35_0can (by decide +kernel) (fastPoints68 slice35_0can ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem slice35_0can_cover:Covers 10 10 11 12 1 (1261/100) (631/50):=
  cover_leaf slice35_0can slice35_0can_ok68.1 slice35_0can_ok68.2
theorem coverX35_cover:Covers 10 10 11 12 1 (1261/100) (631/50):= slice35_0can_cover
structure T2Profile {E:Type*} [Fintype E] (k:E→ℕ) (S:Finset E) (c:ℚ):Prop where
 many:A≤S.card
 f1Fit:(∑ i∈S,((2*k i-1:ℕ):ℚ))≤(c-1)*wY+1
 lc1Lead:(∑ i,((2*k i-1-1:ℕ):ℚ))≤(c-2)*wY+1
