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
def slice5_0can:Plan:=⟨(10485748/1048575),(28451331/2796200),2,10,8,4,9,10,0,101897247,10669250,942753625,1000000000,3524571428608,(177292628903/23725171802112000),⟨300843254,42534722,43154762,0,435435482,435435482,0,62004⟩⟩
private theorem slice5_0can_ok68 : Valid slice5_0can ∧ Priced slice5_0can :=
  tested68_sound slice5_0can (by decide +kernel) (fastPoints68 slice5_0can ⟨0,0,435435482,0,434815442⟩ ⟨43154762,0,435435482,0,435435482⟩ (by decide +kernel))
theorem slice5_0can_cover:Covers 8 4 9 10 0 (10485748/1048575) (28451331/2796200):=
  cover_leaf slice5_0can slice5_0can_ok68.1 slice5_0can_ok68.2
def slice5_1can:Plan:=⟨(28451331/2796200),(43411001/4194300),2,10,8,4,9,10,0,101530245,10852751,939120660,1000000000,3524571430400,(264885266597/35450617866485760),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_1can_ok68 : Valid slice5_1can ∧ Priced slice5_1can :=
  tested68_sound slice5_1can (by decide +kernel) (fastPoints68 slice5_1can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_1can_cover:Covers 8 4 9 10 0 (28451331/2796200) (43411001/4194300):=
  cover_leaf slice5_1can slice5_1can_ok68.1 slice5_1can_ok68.2
def slice5_2can:Plan:=⟨(43411001/4194300),(88290011/8388600),2,10,8,4,9,10,0,101163243,11036252,935515588,1000000000,3524571430400,(132224358859/17657265477648384),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_2can_ok68 : Valid slice5_2can ∧ Priced slice5_2can :=
  tested68_sound slice5_2can (by decide +kernel) (fastPoints68 slice5_2can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_2can_cover:Covers 8 4 9 10 0 (43411001/4194300) (88290011/8388600):=
  cover_leaf slice5_2can slice5_2can_ok68.1 slice5_2can_ok68.2
def slice5_3can:Plan:=⟨(88290011/8388600),(107/10),2,10,8,4,9,10,0,100796241,11219753,935515588,1000000000,3524571430400,(264012168839/35314530955296768),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_3can_ok68 : Valid slice5_3can ∧ Priced slice5_3can :=
  tested68_sound slice5_3can (by decide +kernel) (fastPoints68 slice5_3can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_3can_cover:Covers 8 4 9 10 0 (88290011/8388600) (107/10):=
  cover_leaf slice5_3can slice5_3can_ok68.1 slice5_3can_ok68.2
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):= (join (join slice5_0can_cover slice5_1can_cover) (join slice5_2can_cover slice5_3can_cover))
def slice6_0can:Plan:=⟨(9437173/1048575),(127604567/13981000),2,10,6,4,8,9,0,104095061,9570343,957570983,1000000000,3480769238208,(8637250079437/1156707015632879616),⟨120192308,0,30048077,0,0,453039653,0,3338675⟩⟩
private theorem slice6_0can_ok68 : Valid slice6_0can ∧ Priced slice6_0can :=
  tested68_sound slice6_0can (by decide +kernel) (fastPoints68 slice6_0can ⟨0,0,30048075,0,0⟩ ⟨30048075,0,0,0,0⟩ (by decide +kernel))
theorem slice6_0can_cover:Covers 6 4 8 9 0 (9437173/1048575) (127604567/13981000):=
  cover_leaf slice6_0can slice6_0can_ok68.1 slice6_0can_ok68.2
def slice6_1can:Plan:=⟨(127604567/13981000),(194070241/20971500),2,10,6,4,8,9,0,103828721,9703513,953823149,1000000000,3521658249920,(8626465706497/1152179783753269248),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_1can_ok68 : Valid slice6_1can ∧ Priced slice6_1can :=
  tested68_sound slice6_1can (by decide +kernel) (fastPoints68 slice6_1can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_1can_cover:Covers 6 4 8 9 0 (127604567/13981000) (194070241/20971500):=
  cover_leaf slice6_1can slice6_1can_ok68.1 slice6_1can_ok68.2
def slice6_2can:Plan:=⟨(194070241/20971500),(393467263/41943000),2,10,6,4,8,9,0,103562383,9836682,953823149,1000000000,3521658249920,(477523982117/64009987986292736),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_2can_ok68 : Valid slice6_2can ∧ Priced slice6_2can :=
  tested68_sound slice6_2can (by decide +kernel) (fastPoints68 slice6_2can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_2can_cover:Covers 6 4 8 9 0 (194070241/20971500) (393467263/41943000):=
  cover_leaf slice6_2can slice6_2can_ok68.1 slice6_2can_ok68.2
def slice6_3can:Plan:=⟨(393467263/41943000),(2377/250),2,10,6,4,8,9,0,103296043,9969852,950104537,1000000000,3521658249920,(476936702417/63760436159315968),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_3can_ok68 : Valid slice6_3can ∧ Priced slice6_3can :=
  tested68_sound slice6_3can (by decide +kernel) (fastPoints68 slice6_3can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_3can_cover:Covers 6 4 8 9 0 (393467263/41943000) (2377/250):=
  cover_leaf slice6_3can slice6_3can_ok68.1 slice6_3can_ok68.2
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):= (join (join slice6_0can_cover slice6_1can_cover) (join slice6_2can_cover slice6_3can_cover))
def slice7_0can:Plan:=⟨(8388598/1048575),(22719121/2796200),2,10,6,4,6,8,0,106196405,8519671,972861551,1000000000,3458333336896,(2191477204337/293794350825996288),⟨299479167,42534722,71469907,0,0,0,427460224,3616898⟩⟩
private theorem slice7_0can_ok68 : Valid slice7_0can ∧ Priced slice7_0can :=
  tested68_sound slice7_0can (by decide +kernel) (fastPoints68 slice7_0can ⟨0,0,0,28935184,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem slice7_0can_cover:Covers 6 4 6 8 0 (8388598/1048575) (22719121/2796200):=
  cover_leaf slice7_0can slice7_0can_ok68.1 slice7_0can_ok68.2
def slice7_1can:Plan:=⟨(22719121/2796200),(34602971/4194300),2,10,6,4,6,8,0,105934261,8650743,968993311,1000000000,3458333338368,(2188713715057/292626181461639168),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_1can_ok68 : Valid slice7_1can ∧ Priced slice7_1can :=
  tested68_sound slice7_1can (by decide +kernel) (fastPoints68 slice7_1can ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_1can_cover:Covers 6 4 6 8 0 (22719121/2796200) (34602971/4194300):=
  cover_leaf slice7_1can slice7_1can_ok68.1 slice7_1can_ok68.2
def slice7_2can:Plan:=⟨(34602971/4194300),(70254521/8388600),2,10,6,4,6,8,0,105672115,8781816,968993311,1000000000,3441666670080,(198242782079/26602380132876288),⟨0,0,0,0,0,28935185,0,3616898⟩⟩
private theorem slice7_2can_ok68 : Valid slice7_2can ∧ Priced slice7_2can :=
  tested68_sound slice7_2can (by decide +kernel) (fastPoints68 slice7_2can ⟨0,0,28935184,0,0⟩ ⟨0,0,28935184,0,0⟩ (by decide +kernel))
theorem slice7_2can_cover:Covers 6 4 6 8 0 (34602971/4194300) (70254521/8388600):=
  cover_leaf slice7_2can slice7_2can_ok68.1 slice7_2can_ok68.2
def slice7_3can:Plan:=⟨(70254521/8388600),(17/2),2,10,6,4,6,8,0,105409971,8912888,965155710,1000000000,3441666670080,(241995632141/32385251640606720),⟨0,0,0,0,0,28935185,0,3616898⟩⟩
private theorem slice7_3can_ok68 : Valid slice7_3can ∧ Priced slice7_3can :=
  tested68_sound slice7_3can (by decide +kernel) (fastPoints68 slice7_3can ⟨0,0,28935184,0,0⟩ ⟨0,0,28935184,0,0⟩ (by decide +kernel))
theorem slice7_3can_cover:Covers 6 4 6 8 0 (70254521/8388600) (17/2):=
  cover_leaf slice7_3can slice7_3can_ok68.1 slice7_3can_ok68.2
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):= (join (join slice7_0can_cover slice7_1can_cover) (join slice7_2can_cover slice7_3can_cover))
def slice8_0can:Plan:=⟨(8388598/1048575),(22719121/2796200),2,10,6,4,7,8,0,106196405,8519671,972861551,1000000000,3458333336896,(2191477204337/293794350825996288),⟨299479167,42534722,71469907,0,0,427460224,0,3616898⟩⟩
private theorem slice8_0can_ok68 : Valid slice8_0can ∧ Priced slice8_0can :=
  tested68_sound slice8_0can (by decide +kernel) (fastPoints68 slice8_0can ⟨0,0,28935184,0,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem slice8_0can_cover:Covers 6 4 7 8 0 (8388598/1048575) (22719121/2796200):=
  cover_leaf slice8_0can slice8_0can_ok68.1 slice8_0can_ok68.2
def slice8_1can:Plan:=⟨(22719121/2796200),(34602971/4194300),2,10,6,4,7,8,0,105934261,8650743,968993311,1000000000,3458333338368,(2188713715057/292626181461639168),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_1can_ok68 : Valid slice8_1can ∧ Priced slice8_1can :=
  tested68_sound slice8_1can (by decide +kernel) (fastPoints68 slice8_1can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_1can_cover:Covers 6 4 7 8 0 (22719121/2796200) (34602971/4194300):=
  cover_leaf slice8_1can slice8_1can_ok68.1 slice8_1can_ok68.2
def slice8_2can:Plan:=⟨(34602971/4194300),(70254521/8388600),2,10,6,4,7,8,0,105672115,8781816,968993311,1000000000,3458333338368,(198242782079/26602380132876288),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_2can_ok68 : Valid slice8_2can ∧ Priced slice8_2can :=
  tested68_sound slice8_2can (by decide +kernel) (fastPoints68 slice8_2can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_2can_cover:Covers 6 4 7 8 0 (34602971/4194300) (70254521/8388600):=
  cover_leaf slice8_2can slice8_2can_ok68.1 slice8_2can_ok68.2
def slice8_3can:Plan:=⟨(70254521/8388600),(17/2),2,10,6,4,7,8,0,105409971,8912888,965155710,1000000000,3458333338368,(241995632141/32385251640606720),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_3can_ok68 : Valid slice8_3can ∧ Priced slice8_3can :=
  tested68_sound slice8_3can (by decide +kernel) (fastPoints68 slice8_3can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_3can_cover:Covers 6 4 7 8 0 (70254521/8388600) (17/2):=
  cover_leaf slice8_3can slice8_3can_ok68.1 slice8_3can_ok68.2
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):= (join (join slice8_0can_cover slice8_1can_cover) (join slice8_2can_cover slice8_3can_cover))
def slice9_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,10,10,6,10,12,0,97807805,12713971,914453305,1000000000,3526000000000,(4141329012029/552311302316359680),⟨7812500,868056,868056,0,444821336,0,3634983,0⟩⟩
private theorem slice9_0can_ok68 : Valid slice9_0can ∧ Priced slice9_0can :=
  tested68_sound slice9_0can (by decide +kernel) (fastPoints68 slice9_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_0can_cover:Covers 10 6 10 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice9_0can slice9_0can_ok68.1 slice9_0can_ok68.2
def slice9_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,10,10,6,10,12,0,97545661,12845043,911034785,1000000000,3526000000000,(4136654263613/550246585372508160),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_1can_ok68 : Valid slice9_1can ∧ Priced slice9_1can :=
  tested68_sound slice9_1can (by decide +kernel) (fastPoints68 slice9_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_1can_cover:Covers 10 6 10 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice9_1can slice9_1can_ok68.1 slice9_1can_ok68.2
def slice9_2can:Plan:=⟨(51380171/4194300),(103808921/8388600),2,10,10,6,10,12,0,97283515,12976116,911034785,1000000000,3526000000000,(229060221329/30569254742917120),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_2can_ok68 : Valid slice9_2can ∧ Priced slice9_2can :=
  tested68_sound slice9_2can (by decide +kernel) (fastPoints68 slice9_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_2can_cover:Covers 10 6 10 12 0 (51380171/4194300) (103808921/8388600):=
  cover_leaf slice9_2can slice9_2can_ok68.1 slice9_2can_ok68.2
def slice9_3can:Plan:=⟨(103808921/8388600),(25/2),2,10,10,6,10,12,0,97021371,13107188,907641729,1000000000,3526000000000,(686417956019/91366208028278784),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_3can_ok68 : Valid slice9_3can ∧ Priced slice9_3can :=
  tested68_sound slice9_3can (by decide +kernel) (fastPoints68 slice9_3can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_3can_cover:Covers 10 6 10 12 0 (103808921/8388600) (25/2):=
  cover_leaf slice9_3can slice9_3can_ok68.1 slice9_3can_ok68.2
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):= (join (join slice9_0can_cover slice9_1can_cover) (join slice9_2can_cover slice9_3can_cover))
def slice10_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,10,10,6,11,12,0,97807805,12713971,914453305,1000000000,3526000000000,(4141329012029/552311302316359680),⟨7812500,868056,868056,0,444821336,444821336,0,0⟩⟩
private theorem slice10_0can_ok68 : Valid slice10_0can ∧ Priced slice10_0can :=
  tested68_sound slice10_0can (by decide +kernel) (fastPoints68 slice10_0can ⟨0,0,444821336,0,444821336⟩ ⟨868056,0,444821336,0,444821336⟩ (by decide +kernel))
theorem slice10_0can_cover:Covers 10 6 11 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice10_0can slice10_0can_ok68.1 slice10_0can_ok68.2
def slice10_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,10,10,6,11,12,0,97545661,12845043,911034785,1000000000,3526000000000,(4136654263613/550246585372508160),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_1can_ok68 : Valid slice10_1can ∧ Priced slice10_1can :=
  tested68_sound slice10_1can (by decide +kernel) (fastPoints68 slice10_1can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_1can_cover:Covers 10 6 11 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice10_1can slice10_1can_ok68.1 slice10_1can_ok68.2
def slice10_2can:Plan:=⟨(51380171/4194300),(103808921/8388600),2,10,10,6,11,12,0,97283515,12976116,911034785,1000000000,3526000000000,(229060221329/30569254742917120),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_2can_ok68 : Valid slice10_2can ∧ Priced slice10_2can :=
  tested68_sound slice10_2can (by decide +kernel) (fastPoints68 slice10_2can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_2can_cover:Covers 10 6 11 12 0 (51380171/4194300) (103808921/8388600):=
  cover_leaf slice10_2can slice10_2can_ok68.1 slice10_2can_ok68.2
def slice10_3can:Plan:=⟨(103808921/8388600),(25/2),2,10,10,6,11,12,0,97021371,13107188,907641729,1000000000,3526000000000,(686417956019/91366208028278784),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_3can_ok68 : Valid slice10_3can ∧ Priced slice10_3can :=
  tested68_sound slice10_3can (by decide +kernel) (fastPoints68 slice10_3can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_3can_cover:Covers 10 6 11 12 0 (103808921/8388600) (25/2):=
  cover_leaf slice10_3can slice10_3can_ok68.1 slice10_3can_ok68.2
theorem cover10:Covers 10 6 11 12 0 (12582898/1048575) (25/2):= (join (join slice10_0can_cover slice10_1can_cover) (join slice10_2can_cover slice10_3can_cover))
def slice11_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,10,10,8,10,12,1,97807805,12713971,914453305,1000000000,3526000000000,(4141329012029/552311302316359680),⟨7812500,868056,868056,0,444821336,0,3634983,0⟩⟩
private theorem slice11_0can_ok68 : Valid slice11_0can ∧ Priced slice11_0can :=
  tested68_sound slice11_0can (by decide +kernel) (fastPoints68 slice11_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_0can_cover:Covers 10 8 10 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice11_0can slice11_0can_ok68.1 slice11_0can_ok68.2
def slice11_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,10,10,8,10,12,1,97545661,12845043,911034785,1000000000,3526000000000,(4136654263613/550246585372508160),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_1can_ok68 : Valid slice11_1can ∧ Priced slice11_1can :=
  tested68_sound slice11_1can (by decide +kernel) (fastPoints68 slice11_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_1can_cover:Covers 10 8 10 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice11_1can slice11_1can_ok68.1 slice11_1can_ok68.2
def slice11_2can:Plan:=⟨(51380171/4194300),(103808921/8388600),2,10,10,8,10,12,1,97283515,12976116,911034785,1000000000,3524210583680,(229060221329/30569254742917120),⟨0,0,0,0,2664131,548246,2664131,45687⟩⟩
private theorem slice11_2can_ok68 : Valid slice11_2can ∧ Priced slice11_2can :=
  tested68_sound slice11_2can (by decide +kernel) (fastPoints68 slice11_2can ⟨0,0,548246,2664129,2664131⟩ ⟨0,0,548246,2664129,2664131⟩ (by decide +kernel))
theorem slice11_2can_cover:Covers 10 8 10 12 1 (51380171/4194300) (103808921/8388600):=
  cover_leaf slice11_2can slice11_2can_ok68.1 slice11_2can_ok68.2
def slice11_3can:Plan:=⟨(103808921/8388600),(25/2),2,10,10,8,10,12,1,97021371,13107188,907641729,1000000000,3524210583680,(686417956019/91366208028278784),⟨0,0,0,0,2664131,548246,2664131,45687⟩⟩
private theorem slice11_3can_ok68 : Valid slice11_3can ∧ Priced slice11_3can :=
  tested68_sound slice11_3can (by decide +kernel) (fastPoints68 slice11_3can ⟨0,0,548246,2664129,2664131⟩ ⟨0,0,548246,2664129,2664131⟩ (by decide +kernel))
theorem slice11_3can_cover:Covers 10 8 10 12 1 (103808921/8388600) (25/2):=
  cover_leaf slice11_3can slice11_3can_ok68.1 slice11_3can_ok68.2
theorem cover11:Covers 10 8 10 12 1 (12582898/1048575) (25/2):= (join (join slice11_0can_cover slice11_1can_cover) (join slice11_2can_cover slice11_3can_cover))
