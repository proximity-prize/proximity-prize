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
def slice12_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,10,10,8,11,12,1,97807805,12713971,914453305,1000000000,3526000000000,(4141329012029/552311302316359680),⟨7812500,868056,868056,0,444821336,444821336,0,0⟩⟩
private theorem slice12_0can_ok68 : Valid slice12_0can ∧ Priced slice12_0can :=
  tested68_sound slice12_0can (by decide +kernel) (fastPoints68 slice12_0can ⟨0,0,444821336,0,444821336⟩ ⟨868056,0,444821336,0,444821336⟩ (by decide +kernel))
theorem slice12_0can_cover:Covers 10 8 11 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice12_0can slice12_0can_ok68.1 slice12_0can_ok68.2
def slice12_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,10,10,8,11,12,1,97545661,12845043,911034785,1000000000,3526000000000,(4136654263613/550246585372508160),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice12_1can_ok68 : Valid slice12_1can ∧ Priced slice12_1can :=
  tested68_sound slice12_1can (by decide +kernel) (fastPoints68 slice12_1can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice12_1can_cover:Covers 10 8 11 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice12_1can slice12_1can_ok68.1 slice12_1can_ok68.2
def slice12_2can:Plan:=⟨(51380171/4194300),(103808921/8388600),2,10,10,8,11,12,1,97283515,12976116,911034785,1000000000,3524444572160,(229060221329/30569254742917120),⟨1446759,0,482253,0,2610195,3188899,0,48225⟩⟩
private theorem slice12_2can_ok68 : Valid slice12_2can ∧ Priced slice12_2can :=
  tested68_sound slice12_2can (by decide +kernel) (fastPoints68 slice12_2can ⟨0,0,3188895,0,2610195⟩ ⟨482253,0,2706642,0,2610195⟩ (by decide +kernel))
theorem slice12_2can_cover:Covers 10 8 11 12 1 (51380171/4194300) (103808921/8388600):=
  cover_leaf slice12_2can slice12_2can_ok68.1 slice12_2can_ok68.2
def slice12_3can:Plan:=⟨(103808921/8388600),(25/2),2,10,10,8,11,12,1,97021371,13107188,907641729,1000000000,3524444572160,(686417956019/91366208028278784),⟨1446759,0,482253,0,2610195,3188899,0,48225⟩⟩
private theorem slice12_3can_ok68 : Valid slice12_3can ∧ Priced slice12_3can :=
  tested68_sound slice12_3can (by decide +kernel) (fastPoints68 slice12_3can ⟨0,0,3188895,0,2610195⟩ ⟨482253,0,2706642,0,2610195⟩ (by decide +kernel))
theorem slice12_3can_cover:Covers 10 8 11 12 1 (103808921/8388600) (25/2):=
  cover_leaf slice12_3can slice12_3can_ok68.1 slice12_3can_ok68.2
theorem cover12:Covers 10 8 11 12 1 (12582898/1048575) (25/2):= (join (join slice12_0can_cover slice12_1can_cover) (join slice12_2can_cover slice12_3can_cover))
def slice13_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,10,10,10,11,12,1,97807805,12713971,914453305,1000000000,3524099995392,(4141329012029/552311302316359680),⟨347222,0,347222,0,444734530,444908141,0,43403⟩⟩
private theorem slice13_0can_ok68 : Valid slice13_0can ∧ Priced slice13_0can :=
  tested68_sound slice13_0can (by decide +kernel) (fastPoints68 slice13_0can ⟨0,0,444908141,0,444387305⟩ ⟨347222,0,444908141,0,444734527⟩ (by decide +kernel))
theorem slice13_0can_cover:Covers 10 10 11 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice13_0can slice13_0can_ok68.1 slice13_0can_ok68.2
def slice13_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,10,10,10,11,12,1,97545661,12845043,911034785,1000000000,3524099995392,(4136654263613/550246585372508160),⟨347222,0,347222,0,2620443,3141276,0,43403⟩⟩
private theorem slice13_1can_ok68 : Valid slice13_1can ∧ Priced slice13_1can :=
  tested68_sound slice13_1can (by decide +kernel) (fastPoints68 slice13_1can ⟨0,0,3141276,0,2620440⟩ ⟨347222,0,2794057,0,2620443⟩ (by decide +kernel))
theorem slice13_1can_cover:Covers 10 10 11 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice13_1can slice13_1can_ok68.1 slice13_1can_ok68.2
def slice13_2can:Plan:=⟨(51380171/4194300),(103808921/8388600),2,10,10,10,11,12,1,97283515,12976116,911034785,10000000000,35240999995392,(229060221329/30569254742917120),⟨3472222,0,3472222,0,26204427,31412760,0,434028⟩⟩
private theorem slice13_2can_ok68 : Valid slice13_2can ∧ Priced slice13_2can :=
  tested68_sound slice13_2can (by decide +kernel) (fastPoints68 slice13_2can ⟨0,0,31412760,0,26204424⟩ ⟨3472222,0,27940541,0,26204427⟩ (by decide +kernel))
theorem slice13_2can_cover:Covers 10 10 11 12 1 (51380171/4194300) (103808921/8388600):=
  cover_leaf slice13_2can slice13_2can_ok68.1 slice13_2can_ok68.2
def slice13_3can:Plan:=⟨(103808921/8388600),(25/2),2,10,10,10,11,12,1,97021371,13107188,907641729,10000000000,35240999995392,(686417956019/91366208028278784),⟨3472222,0,3472222,0,26204427,31412760,0,434028⟩⟩
private theorem slice13_3can_ok68 : Valid slice13_3can ∧ Priced slice13_3can :=
  tested68_sound slice13_3can (by decide +kernel) (fastPoints68 slice13_3can ⟨0,0,31412760,0,26204424⟩ ⟨3472222,0,27940541,0,26204427⟩ (by decide +kernel))
theorem slice13_3can_cover:Covers 10 10 11 12 1 (103808921/8388600) (25/2):=
  cover_leaf slice13_3can slice13_3can_ok68.1 slice13_3can_ok68.2
theorem cover13:Covers 10 10 11 12 1 (12582898/1048575) (25/2):= (join (join slice13_0can_cover slice13_1can_cover) (join slice13_2can_cover slice13_3can_cover))
def slice14_0can:Plan:=⟨(10485748/1048575),(28311521/2796200),2,10,8,6,8,10,1,102002105,10616821,942753625,1000000000,3523937577536,(2838039921119/379602748833792000),⟨299533420,42697483,42914497,0,435978020,325521,2770118,54253⟩⟩
private theorem slice14_0can_ok68 : Valid slice14_0can ∧ Priced slice14_0can :=
  tested68_sound slice14_0can (by decide +kernel) (fastPoints68 slice14_0can ⟨0,0,325521,2770118,2553109⟩ ⟨42914497,0,325521,2770118,2770123⟩ (by decide +kernel))
theorem slice14_0can_cover:Covers 8 6 8 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf slice14_0can slice14_0can_ok68.1 slice14_0can_ok68.2
def slice14_1can:Plan:=⟨(28311521/2796200),(42991571/4194300),2,10,8,6,8,10,1,101739961,10747893,939120660,1000000000,3523937655872,(2834645287391/378139923909181440),⟨299533420,42697483,42914497,0,2553105,325521,2770118,54253⟩⟩
private theorem slice14_1can_ok68 : Valid slice14_1can ∧ Priced slice14_1can :=
  tested68_sound slice14_1can (by decide +kernel) (fastPoints68 slice14_1can ⟨0,0,325521,2770114,2553105⟩ ⟨42914497,0,325521,2553100,2553105⟩ (by decide +kernel))
theorem slice14_1can_cover:Covers 8 6 8 10 1 (28311521/2796200) (42991571/4194300):=
  cover_leaf slice14_1can slice14_1can_ok68.1 slice14_1can_ok68.2
def slice14_2can:Plan:=⟨(42991571/4194300),(87031721/8388600),2,10,8,6,8,10,1,101477815,10878966,939120660,1000000000,3523812655808,(33102862639/4431327233310720),⟨298882378,42697483,42697483,0,2553105,542535,2553105,54253⟩⟩
private theorem slice14_2can_ok68 : Valid slice14_2can ∧ Priced slice14_2can :=
  tested68_sound slice14_2can (by decide +kernel) (fastPoints68 slice14_2can ⟨0,0,542535,2553100,2553105⟩ ⟨42697483,0,542535,2553100,2553105⟩ (by decide +kernel))
theorem slice14_2can_cover:Covers 8 6 8 10 1 (42991571/4194300) (87031721/8388600):=
  cover_leaf slice14_2can slice14_2can_ok68.1 slice14_2can_ok68.2
def slice14_3can:Plan:=⟨(87031721/8388600),(21/2),2,10,8,6,8,10,1,101215671,11010038,935515588,1000000000,3520513887040,(33063885103/4414316369412096),⟨285168306,40738329,40738329,0,0,2049576,0,204958⟩⟩
private theorem slice14_3can_ok68 : Valid slice14_3can ∧ Priced slice14_3can :=
  tested68_sound slice14_3can (by decide +kernel) (fastPoints68 slice14_3can ⟨0,0,2049576,0,0⟩ ⟨40738329,0,2049576,0,0⟩ (by decide +kernel))
theorem slice14_3can_cover:Covers 8 6 8 10 1 (87031721/8388600) (21/2):=
  cover_leaf slice14_3can slice14_3can_ok68.1 slice14_3can_ok68.2
theorem cover14:Covers 8 6 8 10 1 (10485748/1048575) (21/2):= (join (join slice14_0can_cover slice14_1can_cover) (join slice14_2can_cover slice14_3can_cover))
def slice15_0can:Plan:=⟨(10485748/1048575),(56637023/5592400),2,10,8,6,9,10,1,101996863,10619442,942753625,1000000000,3524125016320,(17737325249/2372517180211200),⟨299370660,42534722,43077257,0,436105520,436105520,0,54253⟩⟩
private theorem slice15_0can_ok68 : Valid slice15_0can ∧ Priced slice15_0can :=
  tested68_sound slice15_0can (by decide +kernel) (fastPoints68 slice15_0can ⟨0,0,436105520,0,435562990⟩ ⟨43077257,0,436105515,0,436105520⟩ (by decide +kernel))
theorem slice15_0can_cover:Covers 8 6 9 10 1 (10485748/1048575) (56637023/5592400):=
  cover_leaf slice15_0can slice15_0can_ok68.1 slice15_0can_ok68.2
def slice15_1can:Plan:=⟨(56637023/5592400),(17205017/1677720),2,10,8,6,9,10,1,101729475,10753136,939120660,1000000000,3524125155968,(1417254749467/189069961954590720),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice15_1can_ok68 : Valid slice15_1can ∧ Priced slice15_1can :=
  tested68_sound slice15_1can (by decide +kernel) (fastPoints68 slice15_1can ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice15_1can_cover:Covers 8 6 9 10 1 (56637023/5592400) (17205017/1677720):=
  cover_leaf slice15_1can slice15_1can_ok68.1 slice15_1can_ok68.2
def slice15_2can:Plan:=⟨(17205017/1677720),(174189271/16777200),2,10,8,6,9,10,1,101462087,10886830,939120660,1000000000,3524125155968,(16550262041/2215663616655360),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice15_2can_ok68 : Valid slice15_2can ∧ Priced slice15_2can :=
  tested68_sound slice15_2can (by decide +kernel) (fastPoints68 slice15_2can ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice15_2can_cover:Covers 8 6 9 10 1 (17205017/1677720) (174189271/16777200):=
  cover_leaf slice15_2can slice15_2can_ok68.1 slice15_2can_ok68.2
def slice15_3can:Plan:=⟨(174189271/16777200),(1051/100),2,10,8,6,9,10,1,101194699,11020524,935515588,1000000000,3524125155968,(132243067315/17657265477648384),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice15_3can_ok68 : Valid slice15_3can ∧ Priced slice15_3can :=
  tested68_sound slice15_3can (by decide +kernel) (fastPoints68 slice15_3can ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice15_3can_cover:Covers 8 6 9 10 1 (174189271/16777200) (1051/100):=
  cover_leaf slice15_3can slice15_3can_ok68.1 slice15_3can_ok68.2
theorem cover15:Covers 8 6 9 10 1 (10485748/1048575) (1051/100):= (join (join slice15_0can_cover slice15_1can_cover) (join slice15_2can_cover slice15_3can_cover))
def slice16_0can:Plan:=⟨(6291448/1048575),(105770743/17318400),2,3,4,4,5,6,0,69063171,6404088,1490531418,1000000000,1452200001536,(1577584455085/900250831964602368),⟨15104167,0,15104167,0,299733185,299733185,0,2517361⟩⟩
private theorem slice16_0can_ok68 : Valid slice16_0can ∧ Priced slice16_0can :=
  tested68_sound slice16_0can (by decide +kernel) (fastPoints68 slice16_0can ⟨0,0,299733185,0,284629019⟩ ⟨15104167,0,299733184,0,299733185⟩ (by decide +kernel))
theorem slice16_0can_cover:Covers 4 4 5 6 0 (6291448/1048575) (105770743/17318400):=
  cover_leaf slice16_0can slice16_0can_ok68.1 slice16_0can_ok68.2
def slice16_1can:Plan:=⟨(105770743/17318400),(111218823/17895680),2,4,4,4,5,6,0,74747091,6516728,1388614687,1000000000,1676199999232,(209017677729/93188354178285568),⟨20312500,0,20312500,0,99971065,120283565,0,3385417⟩⟩
private theorem slice16_1can_ok68 : Valid slice16_1can ∧ Priced slice16_1can :=
  tested68_sound slice16_1can (by decide +kernel) (fastPoints68 slice16_1can ⟨0,0,120283565,0,99971063⟩ ⟨20312500,0,99971067,0,99971065⟩ (by decide +kernel))
theorem slice16_1can_cover:Covers 4 4 5 6 0 (105770743/17318400) (111218823/17895680):=
  cover_leaf slice16_1can slice16_1can_ok68.1 slice16_1can_ok68.2
def slice16_2can:Plan:=⟨(111218823/17895680),(3394236347/536870400),2,5,4,4,5,6,0,80431011,6629368,1306712433,1000000000,1916200028288,(1106982977077/394613941289877504),⟨25520833,0,25520833,0,61439043,86959877,0,4253472⟩⟩
private theorem slice16_2can_ok68 : Valid slice16_2can ∧ Priced slice16_2can :=
  tested68_sound slice16_2can (by decide +kernel) (fastPoints68 slice16_2can ⟨0,0,86959875,0,61439043⟩ ⟨25520833,0,61439042,0,61439043⟩ (by decide +kernel))
theorem slice16_2can_cover:Covers 4 4 5 6 0 (111218823/17895680) (3394236347/536870400):=
  cover_leaf slice16_2can slice16_2can_ok68.1 slice16_2can_ok68.2
def slice16_3can:Plan:=⟨(3394236347/536870400),(862977001/134217600),2,5,4,4,5,6,0,80205731,6742008,1299743296,1000000000,1916200028288,(7226468349/2565420473122816),⟨25520833,0,25520833,0,61439043,86959877,0,4253472⟩⟩
private theorem slice16_3can_ok68 : Valid slice16_3can ∧ Priced slice16_3can :=
  tested68_sound slice16_3can (by decide +kernel) (fastPoints68 slice16_3can ⟨0,0,86959875,0,61439043⟩ ⟨25520833,0,61439042,0,61439043⟩ (by decide +kernel))
theorem slice16_3can_cover:Covers 4 4 5 6 0 (3394236347/536870400) (862977001/134217600):=
  cover_leaf slice16_3can slice16_3can_ok68.1 slice16_3can_ok68.2
def slice16_4can:Plan:=⟨(862977001/134217600),(1169859887/178956800),2,6,4,4,5,6,0,85889651,6854648,1221563201,1000000000,2172199999488,(286550690331/81977718723313664),⟨0,0,0,0,28882576,59611742,0,5121528⟩⟩
private theorem slice16_4can_ok68 : Valid slice16_4can ∧ Priced slice16_4can :=
  tested68_sound slice16_4can (by decide +kernel) (fastPoints68 slice16_4can ⟨0,0,59611742,0,28882574⟩ ⟨0,0,59611742,0,28882574⟩ (by decide +kernel))
theorem slice16_4can_cover:Covers 4 4 5 6 0 (862977001/134217600) (1169859887/178956800):=
  cover_leaf slice16_4can slice16_4can_ok68.1 slice16_4can_ok68.2
def slice16_5can:Plan:=⟨(1169859887/178956800),(1783625659/268435200),2,6,4,4,5,6,0,85664371,6967288,1221563201,1000000000,2172199999488,(286213615131/81977718723313664),⟨0,0,0,0,28882576,59611742,0,5121528⟩⟩
private theorem slice16_5can_ok68 : Valid slice16_5can ∧ Priced slice16_5can :=
  tested68_sound slice16_5can (by decide +kernel) (fastPoints68 slice16_5can ⟨0,0,59611742,0,28882574⟩ ⟨0,0,59611742,0,28882574⟩ (by decide +kernel))
theorem slice16_5can_cover:Covers 4 4 5 6 0 (1169859887/178956800) (1783625659/268435200):=
  cover_leaf slice16_5can slice16_5can_ok68.1 slice16_5can_ok68.2
def slice16_6can:Plan:=⟨(1783625659/268435200),(144996919/21474816),2,6,4,4,5,6,0,85439091,7079928,1221563201,1000000000,2172199999488,(285876539931/81977718723313664),⟨0,0,0,0,28882576,59611742,0,5121528⟩⟩
private theorem slice16_6can_ok68 : Valid slice16_6can ∧ Priced slice16_6can :=
  tested68_sound slice16_6can (by decide +kernel) (fastPoints68 slice16_6can ⟨0,0,59611742,0,28882574⟩ ⟨0,0,59611742,0,28882574⟩ (by decide +kernel))
theorem slice16_6can_cover:Covers 4 4 5 6 0 (1783625659/268435200) (144996919/21474816):=
  cover_leaf slice16_6can slice16_6can_ok68.1 slice16_6can_ok68.2
def slice16_7can:Plan:=⟨(144996919/21474816),(153441443/22369600),2,6,4,4,5,6,0,85213811,7192568,1215470613,1000000000,2172199999488,(95179821577/27189617354604544),⟨0,0,0,0,28882576,59611742,0,5121528⟩⟩
private theorem slice16_7can_ok68 : Valid slice16_7can ∧ Priced slice16_7can :=
  tested68_sound slice16_7can (by decide +kernel) (fastPoints68 slice16_7can ⟨0,0,59611742,0,28882574⟩ ⟨0,0,59611742,0,28882574⟩ (by decide +kernel))
theorem slice16_7can_cover:Covers 4 4 5 6 0 (144996919/21474816) (153441443/22369600):=
  cover_leaf slice16_7can slice16_7can_ok68.1 slice16_7can_ok68.2
def slice16_8can:Plan:=⟨(153441443/22369600),(172633543/24403200),1,5,4,4,5,6,0,74882225,7417848,1335352723,1000000000,1651399998976,(1661274553691/806526038518530048),⟨0,0,0,0,2459491,87355324,0,14149306⟩⟩
private theorem slice16_8can_ok68 : Valid slice16_8can ∧ Priced slice16_8can :=
  tested68_sound slice16_8can (by decide +kernel) (fastPoints68 slice16_8can ⟨0,0,87355324,0,2459488⟩ ⟨0,0,87355324,0,2459488⟩ (by decide +kernel))
theorem slice16_8can_cover:Covers 4 4 5 6 0 (153441443/22369600) (172633543/24403200):=
  cover_leaf slice16_8can slice16_8can_ok68.1 slice16_8can_ok68.2
def slice16_9can:Plan:=⟨(172633543/24403200),(195664063/26843520),2,10,4,4,5,6,0,107949491,7643128,984653821,10000000000,33562000000000,(130330169111/17491499830738944),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem slice16_9can_ok68 : Valid slice16_9can ∧ Priced slice16_9can :=
  tested68_sound slice16_9can (by decide +kernel) (fastPoints68 slice16_9can ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem slice16_9can_cover:Covers 4 4 5 6 0 (172633543/24403200) (195664063/26843520):=
  cover_leaf slice16_9can slice16_9can_ok68.1 slice16_9can_ok68.2
def slice16_10can:Plan:=⟨(195664063/26843520),(258997993/33554400),1,10,4,4,5,6,0,88979385,8093688,1136139146,1000000000,2277400000768,(627361118813/171551266726477824),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_10can_ok68 : Valid slice16_10can ∧ Priced slice16_10can :=
  tested68_sound slice16_10can (by decide +kernel) (fastPoints68 slice16_10can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_10can_cover:Covers 4 4 5 6 0 (195664063/26843520) (258997993/33554400):=
  cover_leaf slice16_10can slice16_10can_ok68.1 slice16_10can_ok68.2
def slice16_11can:Plan:=⟨(258997993/33554400),(364554543/44739200),1,10,4,4,5,6,0,88528825,8544248,1120468250,1000000000,2277400000768,(56884236343/15380458242048000),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_11can_ok68 : Valid slice16_11can ∧ Priced slice16_11can :=
  tested68_sound slice16_11can (by decide +kernel) (fastPoints68 slice16_11can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_11can_cover:Covers 4 4 5 6 0 (258997993/33554400) (364554543/44739200):=
  cover_leaf slice16_11can slice16_11can_ok68.1 slice16_11can_ok68.2
def slice16_12can:Plan:=⟨(364554543/44739200),(575667643/67108800),1,10,4,4,5,6,0,88078266,8994807,1110258965,1000000000,2277400000768,(553132361587/149016435773931520),⟨0,0,0,0,0,108333333,0,18055556⟩⟩
private theorem slice16_12can_ok68 : Valid slice16_12can ∧ Priced slice16_12can :=
  tested68_sound slice16_12can (by decide +kernel) (fastPoints68 slice16_12can ⟨0,0,108333333,0,0⟩ ⟨0,0,108333333,0,0⟩ (by decide +kernel))
theorem slice16_12can_cover:Covers 4 4 5 6 0 (364554543/44739200) (575667643/67108800):=
  cover_leaf slice16_12can slice16_12can_ok68.1 slice16_12can_ok68.2
def slice16_13can:Plan:=⟨(575667643/67108800),(151/16),1,10,4,4,5,6,0,87177146,9895927,1085531576,1000000000,2319400002816,(4952686854923/1311278236226813952),⟨0,0,0,0,0,90104167,0,15017361⟩⟩
private theorem slice16_13can_ok68 : Valid slice16_13can ∧ Priced slice16_13can :=
  tested68_sound slice16_13can (by decide +kernel) (fastPoints68 slice16_13can ⟨0,0,90104166,0,0⟩ ⟨0,0,90104166,0,0⟩ (by decide +kernel))
theorem slice16_13can_cover:Covers 4 4 5 6 0 (575667643/67108800) (151/16):=
  cover_leaf slice16_13can slice16_13can_ok68.1 slice16_13can_ok68.2
theorem cover16:Covers 4 4 5 6 0 (6291448/1048575) (151/16):= (join (join (join slice16_0can_cover (join slice16_1can_cover slice16_2can_cover)) (join (join slice16_3can_cover slice16_4can_cover) (join slice16_5can_cover slice16_6can_cover))) (join (join slice16_7can_cover (join slice16_8can_cover slice16_9can_cover)) (join (join slice16_10can_cover slice16_11can_cover) (join slice16_12can_cover slice16_13can_cover))))
def slice17_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,10,10,4,10,12,0,97807805,12713971,914453305,1000000000,3526000000000,(4141329012029/552311302316359680),⟨7812500,868056,868056,0,444821336,0,3634983,0⟩⟩
private theorem slice17_0can_ok68 : Valid slice17_0can ∧ Priced slice17_0can :=
  tested68_sound slice17_0can (by decide +kernel) (fastPoints68 slice17_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_0can_cover:Covers 10 4 10 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice17_0can slice17_0can_ok68.1 slice17_0can_ok68.2
def slice17_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,10,10,4,10,12,0,97545661,12845043,911034785,1000000000,3526000000000,(4136654263613/550246585372508160),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_1can_ok68 : Valid slice17_1can ∧ Priced slice17_1can :=
  tested68_sound slice17_1can (by decide +kernel) (fastPoints68 slice17_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_1can_cover:Covers 10 4 10 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice17_1can slice17_1can_ok68.1 slice17_1can_ok68.2
def slice17_2can:Plan:=⟨(51380171/4194300),(103808921/8388600),2,10,10,4,10,12,0,97283515,12976116,911034785,1000000000,3526000000000,(229060221329/30569254742917120),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_2can_ok68 : Valid slice17_2can ∧ Priced slice17_2can :=
  tested68_sound slice17_2can (by decide +kernel) (fastPoints68 slice17_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_2can_cover:Covers 10 4 10 12 0 (51380171/4194300) (103808921/8388600):=
  cover_leaf slice17_2can slice17_2can_ok68.1 slice17_2can_ok68.2
def slice17_3can:Plan:=⟨(103808921/8388600),(25/2),2,10,10,4,10,12,0,97021371,13107188,907641729,1000000000,3526000000000,(686417956019/91366208028278784),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice17_3can_ok68 : Valid slice17_3can ∧ Priced slice17_3can :=
  tested68_sound slice17_3can (by decide +kernel) (fastPoints68 slice17_3can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice17_3can_cover:Covers 10 4 10 12 0 (103808921/8388600) (25/2):=
  cover_leaf slice17_3can slice17_3can_ok68.1 slice17_3can_ok68.2
theorem cover17:Covers 10 4 10 12 0 (12582898/1048575) (25/2):= (join (join slice17_0can_cover slice17_1can_cover) (join slice17_2can_cover slice17_3can_cover))
def slice18_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,10,10,4,11,12,0,97807805,12713971,914453305,1000000000,3526000000000,(4141329012029/552311302316359680),⟨7812500,868056,868056,0,444821336,444821336,0,0⟩⟩
private theorem slice18_0can_ok68 : Valid slice18_0can ∧ Priced slice18_0can :=
  tested68_sound slice18_0can (by decide +kernel) (fastPoints68 slice18_0can ⟨0,0,444821336,0,444821336⟩ ⟨868056,0,444821336,0,444821336⟩ (by decide +kernel))
theorem slice18_0can_cover:Covers 10 4 11 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice18_0can slice18_0can_ok68.1 slice18_0can_ok68.2
def slice18_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,10,10,4,11,12,0,97545661,12845043,911034785,1000000000,3526000000000,(4136654263613/550246585372508160),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_1can_ok68 : Valid slice18_1can ∧ Priced slice18_1can :=
  tested68_sound slice18_1can (by decide +kernel) (fastPoints68 slice18_1can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_1can_cover:Covers 10 4 11 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice18_1can slice18_1can_ok68.1 slice18_1can_ok68.2
def slice18_2can:Plan:=⟨(51380171/4194300),(103808921/8388600),2,10,10,4,11,12,0,97283515,12976116,911034785,1000000000,3526000000000,(229060221329/30569254742917120),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_2can_ok68 : Valid slice18_2can ∧ Priced slice18_2can :=
  tested68_sound slice18_2can (by decide +kernel) (fastPoints68 slice18_2can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_2can_cover:Covers 10 4 11 12 0 (51380171/4194300) (103808921/8388600):=
  cover_leaf slice18_2can slice18_2can_ok68.1 slice18_2can_ok68.2
def slice18_3can:Plan:=⟨(103808921/8388600),(25/2),2,10,10,4,11,12,0,97021371,13107188,907641729,1000000000,3526000000000,(686417956019/91366208028278784),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice18_3can_ok68 : Valid slice18_3can ∧ Priced slice18_3can :=
  tested68_sound slice18_3can (by decide +kernel) (fastPoints68 slice18_3can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice18_3can_cover:Covers 10 4 11 12 0 (103808921/8388600) (25/2):=
  cover_leaf slice18_3can slice18_3can_ok68.1 slice18_3can_ok68.2
theorem cover18:Covers 10 4 11 12 0 (12582898/1048575) (25/2):= (join (join slice18_0can_cover slice18_1can_cover) (join slice18_2can_cover slice18_3can_cover))
def slice19_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,10,10,4,9,12,0,97807805,12713971,914453305,1000000000,3526000000000,(4141329012029/552311302316359680),⟨7812500,868056,868056,0,444821336,0,3634983,0⟩⟩
private theorem slice19_0can_ok68 : Valid slice19_0can ∧ Priced slice19_0can :=
  tested68_sound slice19_0can (by decide +kernel) (fastPoints68 slice19_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_0can_cover:Covers 10 4 9 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice19_0can slice19_0can_ok68.1 slice19_0can_ok68.2
def slice19_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,10,10,4,9,12,0,97545661,12845043,911034785,1000000000,3526000000000,(4136654263613/550246585372508160),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_1can_ok68 : Valid slice19_1can ∧ Priced slice19_1can :=
  tested68_sound slice19_1can (by decide +kernel) (fastPoints68 slice19_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_1can_cover:Covers 10 4 9 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice19_1can slice19_1can_ok68.1 slice19_1can_ok68.2
def slice19_2can:Plan:=⟨(51380171/4194300),(103808921/8388600),2,10,10,4,9,12,0,97283515,12976116,911034785,1000000000,3526000000000,(229060221329/30569254742917120),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_2can_ok68 : Valid slice19_2can ∧ Priced slice19_2can :=
  tested68_sound slice19_2can (by decide +kernel) (fastPoints68 slice19_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_2can_cover:Covers 10 4 9 12 0 (51380171/4194300) (103808921/8388600):=
  cover_leaf slice19_2can slice19_2can_ok68.1 slice19_2can_ok68.2
def slice19_3can:Plan:=⟨(103808921/8388600),(25/2),2,10,10,4,9,12,0,97021371,13107188,907641729,1000000000,3526000000000,(686417956019/91366208028278784),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice19_3can_ok68 : Valid slice19_3can ∧ Priced slice19_3can :=
  tested68_sound slice19_3can (by decide +kernel) (fastPoints68 slice19_3can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice19_3can_cover:Covers 10 4 9 12 0 (103808921/8388600) (25/2):=
  cover_leaf slice19_3can slice19_3can_ok68.1 slice19_3can_ok68.2
theorem cover19:Covers 10 4 9 12 0 (12582898/1048575) (25/2):= (join (join slice19_0can_cover slice19_1can_cover) (join slice19_2can_cover slice19_3can_cover))
def slice20_0can:Plan:=⟨(7340023/1048575),(71/10),2,10,4,4,6,7,0,108345981,7444883,988648363,1000000000,3367000000000,(1483665637001/199041205609168896),⟨0,0,0,0,0,444739937,54687500,7812500⟩⟩
private theorem slice20_0can_ok68 : Valid slice20_0can ∧ Priced slice20_0can :=
  tested68_sound slice20_0can (by decide +kernel) (fastPoints68 slice20_0can ⟨0,0,0,54687500,0⟩ ⟨0,0,0,54687500,0⟩ (by decide +kernel))
theorem slice20_0can_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=
  cover_leaf slice20_0can slice20_0can_ok68.1 slice20_0can_ok68.2
theorem coverX20_cover:Covers 4 4 6 7 0 (7340023/1048575) (71/10):= slice20_0can_cover
def slice21_0can:Plan:=⟨(11534323/1048575),(31135683/2796200),2,10,8,6,10,11,0,99883983,11675882,928387844,1000000000,3524558863808,(349796685809/46727290171686912),⟨2246732,0,561683,0,2630471,461607357,0,51062⟩⟩
private theorem slice21_0can_ok68 : Valid slice21_0can ∧ Priced slice21_0can :=
  tested68_sound slice21_0can (by decide +kernel) (fastPoints68 slice21_0can ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_0can_cover:Covers 8 6 10 11 0 (11534323/1048575) (31135683/2796200):=
  cover_leaf slice21_0can slice21_0can_ok68.1 slice21_0can_ok68.2
def slice21_1can:Plan:=⟨(31135683/2796200),(47269757/4194300),2,10,8,6,10,11,0,99600867,11817440,924864547,1000000000,3524558863808,(348575499911/46549956827283456),⟨2246732,0,561683,0,2630471,3192154,0,51062⟩⟩
private theorem slice21_1can_ok68 : Valid slice21_1can ∧ Priced slice21_1can :=
  tested68_sound slice21_1can (by decide +kernel) (fastPoints68 slice21_1can ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_1can_cover:Covers 8 6 10 11 0 (31135683/2796200) (47269757/4194300):=
  cover_leaf slice21_1can slice21_1can_ok68.1 slice21_1can_ok68.2
def slice21_2can:Plan:=⟨(47269757/4194300),(95671979/8388600),2,10,8,6,10,11,0,99317751,11958998,924864547,1000000000,3524558863808,(116048419321/15516652275761152),⟨2246732,0,561683,0,2630471,3192154,0,51062⟩⟩
private theorem slice21_2can_ok68 : Valid slice21_2can ∧ Priced slice21_2can :=
  tested68_sound slice21_2can (by decide +kernel) (fastPoints68 slice21_2can ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_2can_cover:Covers 8 6 10 11 0 (47269757/4194300) (95671979/8388600):=
  cover_leaf slice21_2can slice21_2can_ok68.1 slice21_2can_ok68.2
def slice21_3can:Plan:=⟨(95671979/8388600),(577/50),2,10,8,6,10,11,0,99034635,12100556,921367892,1000000000,3524558863808,(347715016015/46373964418646016),⟨2246732,0,561683,0,2630471,3192154,0,51062⟩⟩
private theorem slice21_3can_ok68 : Valid slice21_3can ∧ Priced slice21_3can :=
  tested68_sound slice21_3can (by decide +kernel) (fastPoints68 slice21_3can ⟨0,0,3192153,0,2630471⟩ ⟨561683,0,2630470,0,2630471⟩ (by decide +kernel))
theorem slice21_3can_cover:Covers 8 6 10 11 0 (95671979/8388600) (577/50):=
  cover_leaf slice21_3can slice21_3can_ok68.1 slice21_3can_ok68.2
theorem coverX21_cover:Covers 8 6 10 11 0 (11534323/1048575) (577/50):= (join (join slice21_0can_cover slice21_1can_cover) (join slice21_2can_cover slice21_3can_cover))
def slice22_0can:Plan:=⟨(13631473/1048575),(66/5),2,10,10,8,12,13,0,95553367,13841190,900930879,1000000000,3526000002560,(2722971685931/362762686993268736),⟨7812500,868056,868056,0,3752240,426836296,0,0⟩⟩
private theorem slice22_0can_ok68 : Valid slice22_0can ∧ Priced slice22_0can :=
  tested68_sound slice22_0can (by decide +kernel) (fastPoints68 slice22_0can ⟨0,0,3752240,0,3752240⟩ ⟨868056,0,3752240,0,3752240⟩ (by decide +kernel))
theorem slice22_0can_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=
  cover_leaf slice22_0can slice22_0can_ok68.1 slice22_0can_ok68.2
theorem coverX22_cover:Covers 10 8 12 13 0 (13631473/1048575) (66/5):= slice22_0can_cover
def slice23_0can:Plan:=⟨(25/2),(1261/100),2,10,10,10,11,12,1,96790685,13222531,907641729,1000000000,3524099995392,(342873387551/45683104014139392),⟨0,0,0,0,2620443,3141276,0,43403⟩⟩
private theorem slice23_0can_ok68 : Valid slice23_0can ∧ Priced slice23_0can :=
  tested68_sound slice23_0can (by decide +kernel) (fastPoints68 slice23_0can ⟨0,0,3141276,0,2620440⟩ ⟨0,0,3141276,0,2620440⟩ (by decide +kernel))
theorem slice23_0can_cover:Covers 10 10 11 12 1 (25/2) (1261/100):=
  cover_leaf slice23_0can slice23_0can_ok68.1 slice23_0can_ok68.2
theorem coverX23_cover:Covers 10 10 11 12 1 (25/2) (1261/100):= slice23_0can_cover
def slice24_0can:Plan:=⟨(12582898/1048575),(601/50),2,10,10,6,9,12,0,98028003,12603872,914453305,1000000000,3526000000000,(8290511495827/1104622604632719360),⟨7812500,868056,868056,0,446302437,0,3634983,0⟩⟩
private theorem slice24_0can_ok68 : Valid slice24_0can ∧ Priced slice24_0can :=
  tested68_sound slice24_0can (by decide +kernel) (fastPoints68 slice24_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice24_0can_cover:Covers 10 6 9 12 0 (12582898/1048575) (601/50):=
  cover_leaf slice24_0can slice24_0can_ok68.1 slice24_0can_ok68.2
theorem coverX24_cover:Covers 10 6 9 12 0 (12582898/1048575) (601/50):= slice24_0can_cover
def slice25_0can:Plan:=⟨(8388598/1048575),(202/25),2,10,6,2,7,8,0,106290775,8472486,972861551,1000000000,3475000004032,(8769888164323/1175177403303985152),⟨353732639,31684028,75086806,0,0,428094977,0,5425347⟩⟩
private theorem slice25_0can_ok68 : Valid slice25_0can ∧ Priced slice25_0can :=
  tested68_sound slice25_0can (by decide +kernel) (fastPoints68 slice25_0can ⟨0,0,43402776,0,0⟩ ⟨75086804,0,0,0,0⟩ (by decide +kernel))
theorem slice25_0can_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):=
  cover_leaf slice25_0can slice25_0can_ok68.1 slice25_0can_ok68.2
theorem coverX25_cover:Covers 6 2 7 8 0 (8388598/1048575) (202/25):= slice25_0can_cover
def slice26_0can:Plan:=⟨(10510/1000),(263/25),2,10,8,6,9,10,1,101173729,11031009,935515588,1000000000,3524125155968,(264461190815/35314530955296768),⟨299370660,42534722,43077257,0,2553105,3095639,0,54253⟩⟩
private theorem slice26_0can_ok68 : Valid slice26_0can ∧ Priced slice26_0can :=
  tested68_sound slice26_0can (by decide +kernel) (fastPoints68 slice26_0can ⟨0,0,3095635,0,2553105⟩ ⟨43077257,0,2553100,0,2553105⟩ (by decide +kernel))
theorem slice26_0can_cover:Covers 8 6 9 10 1 (10510/1000) (263/25):=
  cover_leaf slice26_0can slice26_0can_ok68.1 slice26_0can_ok68.2
theorem coverX26_cover:Covers 8 6 9 10 1 (10510/1000) (263/25):= slice26_0can_cover
def slice27_0can:Plan:=⟨(13200/1000),(1321/100),2,10,10,8,12,13,0,95532395,13851676,900930879,1000000000,3526000002560,(2722733129431/362762686993268736),⟨7812500,868056,868056,0,3752240,3752240,0,0⟩⟩
private theorem slice27_0can_ok68 : Valid slice27_0can ∧ Priced slice27_0can :=
  tested68_sound slice27_0can (by decide +kernel) (fastPoints68 slice27_0can ⟨0,0,3752240,0,3752240⟩ ⟨868056,0,3752240,0,3752240⟩ (by decide +kernel))
theorem slice27_0can_cover:Covers 10 8 12 13 0 (13200/1000) (1321/100):=
  cover_leaf slice27_0can slice27_0can_ok68.1 slice27_0can_ok68.2
theorem coverX27_cover:Covers 10 8 12 13 0 (13200/1000) (1321/100):= slice27_0can_cover
def slice28_0can:Plan:=⟨(8388598/1048575),(403/50),2,10,6,2,6,8,0,106332717,8451515,972861551,1000000000,3475000004032,(365485698067/48965725137666048),⟨353732639,31684028,75086806,0,0,0,428377089,5425347⟩⟩
private theorem slice28_0can_ok68 : Valid slice28_0can ∧ Priced slice28_0can :=
  tested68_sound slice28_0can (by decide +kernel) (fastPoints68 slice28_0can ⟨0,0,0,43402776,0⟩ ⟨75086804,0,0,0,0⟩ (by decide +kernel))
theorem slice28_0can_cover:Covers 6 2 6 8 0 (8388598/1048575) (403/50):=
  cover_leaf slice28_0can slice28_0can_ok68.1 slice28_0can_ok68.2
theorem coverX28_cover:Covers 6 2 6 8 0 (8388598/1048575) (403/50):= slice28_0can_cover
def slice29_0can:Plan:=⟨(202/25),(809/100),2,10,6,2,7,8,0,106269803,8482972,972861551,1000000000,3475000004608,(8769003827513/1175177403303985152),⟨195312500,0,43402778,0,0,43402778,0,5425347⟩⟩
private theorem slice29_0can_ok68 : Valid slice29_0can ∧ Priced slice29_0can :=
  tested68_sound slice29_0can (by decide +kernel) (fastPoints68 slice29_0can ⟨0,0,43402776,0,0⟩ ⟨43402776,0,0,0,0⟩ (by decide +kernel))
theorem slice29_0can_cover:Covers 6 2 7 8 0 (202/25) (809/100):=
  cover_leaf slice29_0can slice29_0can_ok68.1 slice29_0can_ok68.2
theorem coverX29_cover:Covers 6 2 7 8 0 (202/25) (809/100):= slice29_0can_cover
def slice30_0can:Plan:=⟨(14680048/1048575),(701/50),2,10,12,12,13,14,0,93833703,14701022,887802548,10000000000,35260000000000,(1346308415119/178738261357756416),⟨0,0,0,0,4132810262,4132810262,0,0⟩⟩
private theorem slice30_0can_ok68 : Valid slice30_0can ∧ Priced slice30_0can :=
  tested68_sound slice30_0can (by decide +kernel) (fastPoints68 slice30_0can ⟨0,0,4132810262,0,4132810262⟩ ⟨0,0,4132810262,0,4132810262⟩ (by decide +kernel))
theorem slice30_0can_cover:Covers 12 12 13 14 0 (14680048/1048575) (701/50):=
  cover_leaf slice30_0can slice30_0can_ok68.1 slice30_0can_ok68.2
theorem coverX30_cover:Covers 12 12 13 14 0 (14680048/1048575) (701/50):= slice30_0can_cover
def slice31_0can:Plan:=⟨(263/25),(527/50),2,10,8,6,9,10,1,101131785,11051981,935515588,10000000000,35241249998080,(264411298427/35314530955296768),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem slice31_0can_ok68 : Valid slice31_0can ∧ Priced slice31_0can :=
  tested68_sound slice31_0can (by decide +kernel) (fastPoints68 slice31_0can ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem slice31_0can_cover:Covers 8 6 9 10 1 (263/25) (527/50):=
  cover_leaf slice31_0can slice31_0can_ok68.1 slice31_0can_ok68.2
theorem coverX31_cover:Covers 8 6 9 10 1 (263/25) (527/50):= slice31_0can_cover
def slice32_0can:Plan:=⟨(809/100),(81/10),2,10,6,2,7,8,0,106248831,8493458,972861551,10000000000,34750000004608,(974235498967/130575267033776128),⟨1953125000,0,434027778,0,0,434027778,0,54253472⟩⟩
private theorem slice32_0can_ok68 : Valid slice32_0can ∧ Priced slice32_0can :=
  tested68_sound slice32_0can (by decide +kernel) (fastPoints68 slice32_0can ⟨0,0,434027776,0,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem slice32_0can_cover:Covers 6 2 7 8 0 (809/100) (81/10):=
  cover_leaf slice32_0can slice32_0can_ok68.1 slice32_0can_ok68.2
theorem coverX32_cover:Covers 6 2 7 8 0 (809/100) (81/10):= slice32_0can_cover
def slice33_0can:Plan:=⟨(601/50),(1203/100),2,10,10,6,9,12,0,98007031,12614358,914453305,10000000000,35260000007168,(8289763518961/1104622604632719360),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem slice33_0can_ok68 : Valid slice33_0can ∧ Priced slice33_0can :=
  tested68_sound slice33_0can (by decide +kernel) (fastPoints68 slice33_0can ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem slice33_0can_cover:Covers 10 6 9 12 0 (601/50) (1203/100):=
  cover_leaf slice33_0can slice33_0can_ok68.1 slice33_0can_ok68.2
theorem coverX33_cover:Covers 10 6 9 12 0 (601/50) (1203/100):= slice33_0can_cover
def slice34_0can:Plan:=⟨(1321/100),(661/50),2,10,10,8,12,13,0,95511423,13862162,900930879,10000000000,35260000007744,(907498190977/120920895664422912),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem slice34_0can_ok68 : Valid slice34_0can ∧ Priced slice34_0can :=
  tested68_sound slice34_0can (by decide +kernel) (fastPoints68 slice34_0can ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem slice34_0can_cover:Covers 10 8 12 13 0 (1321/100) (661/50):=
  cover_leaf slice34_0can slice34_0can_ok68.1 slice34_0can_ok68.2
theorem coverX34_cover:Covers 10 8 12 13 0 (1321/100) (661/50):= slice34_0can_cover
def slice35_0can:Plan:=⟨(1261/100),(631/50),2,10,10,10,11,12,1,96769713,13233017,907641729,10000000000,35240999995392,(171421439267/22841552007069696),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem slice35_0can_ok68 : Valid slice35_0can ∧ Priced slice35_0can :=
  tested68_sound slice35_0can (by decide +kernel) (fastPoints68 slice35_0can ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem slice35_0can_cover:Covers 10 10 11 12 1 (1261/100) (631/50):=
  cover_leaf slice35_0can slice35_0can_ok68.1 slice35_0can_ok68.2
theorem coverX35_cover:Covers 10 10 11 12 1 (1261/100) (631/50):= slice35_0can_cover
structure T2Profile {E:Type*} [Fintype E] (k:E→ℕ) (S:Finset E) (c:ℚ):Prop where
 many:A≤S.card
 f1Fit:(∑ i∈S,((2*k i-1:ℕ):ℚ))≤(c-1)*wY+1
 lc1Lead:(∑ i,((2*k i-1-1:ℕ):ℚ))≤(c-2)*wY+1
