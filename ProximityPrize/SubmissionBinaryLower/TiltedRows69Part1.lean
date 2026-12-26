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
def slice5_0can:Plan:=⟨(10485748/1048575),(28451331/2796200),2,10,8,4,9,10,0,101903807,10669250,942929543,1000000000,3524571428608,(88648969099/11864799461769216),⟨300843254,42534722,43154762,0,435435482,435435482,0,62004⟩⟩
private theorem slice5_0can_ok68 : Valid slice5_0can ∧ Priced slice5_0can :=
  tested68_sound slice5_0can (by decide +kernel) (fastPoints68 slice5_0can ⟨0,0,435435482,0,434815442⟩ ⟨43154762,0,435435482,0,435435482⟩ (by decide +kernel))
theorem slice5_0can_cover:Covers 8 4 9 10 0 (10485748/1048575) (28451331/2796200):=
  cover_leaf slice5_0can slice5_0can_ok68.1 slice5_0can_ok68.2
def slice5_1can:Plan:=⟨(28451331/2796200),(43411001/4194300),2,10,8,4,9,10,0,101536805,10852751,939295900,1000000000,3524571430400,(264893069717/35457232954982400),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_1can_ok68 : Valid slice5_1can ∧ Priced slice5_1can :=
  tested68_sound slice5_1can (by decide +kernel) (fastPoints68 slice5_1can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_1can_cover:Covers 8 4 9 10 0 (28451331/2796200) (43411001/4194300):=
  cover_leaf slice5_1can slice5_1can_ok68.1 slice5_1can_ok68.2
def slice5_2can:Plan:=⟨(43411001/4194300),(88290011/8388600),2,10,8,4,9,10,0,101169803,11036252,935690155,1000000000,3524571430400,(132228260419/17660560319447040),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_2can_ok68 : Valid slice5_2can ∧ Priced slice5_2can :=
  tested68_sound slice5_2can (by decide +kernel) (fastPoints68 slice5_2can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_2can_cover:Covers 8 4 9 10 0 (43411001/4194300) (88290011/8388600):=
  cover_leaf slice5_2can slice5_2can_ok68.1 slice5_2can_ok68.2
def slice5_3can:Plan:=⟨(88290011/8388600),(107/10),2,10,8,4,9,10,0,100802801,11219753,935690155,1000000000,3524571430400,(264019971959/35321120638894080),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_3can_ok68 : Valid slice5_3can ∧ Priced slice5_3can :=
  tested68_sound slice5_3can (by decide +kernel) (fastPoints68 slice5_3can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_3can_cover:Covers 8 4 9 10 0 (88290011/8388600) (107/10):=
  cover_leaf slice5_3can slice5_3can_ok68.1 slice5_3can_ok68.2
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):= (join (join slice5_0can_cover slice5_1can_cover) (join slice5_2can_cover slice5_3can_cover))
def slice6_0can:Plan:=⟨(9437173/1048575),(127604567/13981000),2,10,6,4,8,9,0,104101621,9570343,957749666,1000000000,3480769238208,(8637515700397/1156922857469509632),⟨120192308,0,30048077,0,0,453039653,0,3338675⟩⟩
private theorem slice6_0can_ok68 : Valid slice6_0can ∧ Priced slice6_0can :=
  tested68_sound slice6_0can (by decide +kernel) (fastPoints68 slice6_0can ⟨0,0,30048075,0,0⟩ ⟨30048075,0,0,0,0⟩ (by decide +kernel))
theorem slice6_0can_cover:Covers 6 4 8 9 0 (9437173/1048575) (127604567/13981000):=
  cover_leaf slice6_0can slice6_0can_ok68.1 slice6_0can_ok68.2
def slice6_1can:Plan:=⟨(127604567/13981000),(194070241/20971500),2,10,6,4,8,9,0,103835281,9703513,954001132,1000000000,3521658249920,(8626731327457/1152394780018212864),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_1can_ok68 : Valid slice6_1can ∧ Priced slice6_1can :=
  tested68_sound slice6_1can (by decide +kernel) (fastPoints68 slice6_1can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_1can_cover:Covers 6 4 8 9 0 (127604567/13981000) (194070241/20971500):=
  cover_leaf slice6_1can slice6_1can_ok68.1 slice6_1can_ok68.2
def slice6_2can:Plan:=⟨(194070241/20971500),(393467263/41943000),2,10,6,4,8,9,0,103568943,9836682,954001132,1000000000,3521658249920,(68219778131/9145990317604864),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_2can_ok68 : Valid slice6_2can ∧ Priced slice6_2can :=
  tested68_sound slice6_2can (by decide +kernel) (fastPoints68 slice6_2can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_2can_cover:Covers 6 4 8 9 0 (194070241/20971500) (393467263/41943000):=
  cover_leaf slice6_2can slice6_2can_ok68.1 slice6_2can_ok68.2
def slice6_3can:Plan:=⟨(393467263/41943000),(2377/250),2,10,6,4,8,9,0,103302603,9969852,950281826,1000000000,3521658249920,(476951167217/63772333822705664),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_3can_ok68 : Valid slice6_3can ∧ Priced slice6_3can :=
  tested68_sound slice6_3can (by decide +kernel) (fastPoints68 slice6_3can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_3can_cover:Covers 6 4 8 9 0 (393467263/41943000) (2377/250):=
  cover_leaf slice6_3can slice6_3can_ok68.1 slice6_3can_ok68.2
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):= (join (join slice6_0can_cover slice6_1can_cover) (join slice6_2can_cover slice6_3can_cover))
def slice7_0can:Plan:=⟨(8388598/1048575),(22719121/2796200),2,10,6,4,6,8,0,106202965,8519671,973043087,1000000000,3458333336896,(2191546359037/293849172862304256),⟨299479167,42534722,71469907,0,0,0,427460224,3616898⟩⟩
private theorem slice7_0can_ok68 : Valid slice7_0can ∧ Priced slice7_0can :=
  tested68_sound slice7_0can (by decide +kernel) (fastPoints68 slice7_0can ⟨0,0,0,28935184,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem slice7_0can_cover:Covers 6 4 6 8 0 (8388598/1048575) (22719121/2796200):=
  cover_leaf slice7_0can slice7_0can_ok68.1 slice7_0can_ok68.2
def slice7_1can:Plan:=⟨(22719121/2796200),(34602971/4194300),2,10,6,4,6,8,0,105940821,8650743,969174125,1000000000,3458333338368,(729594289919/97560261820416000),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_1can_ok68 : Valid slice7_1can ∧ Priced slice7_1can :=
  tested68_sound slice7_1can (by decide +kernel) (fastPoints68 slice7_1can ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_1can_cover:Covers 6 4 6 8 0 (22719121/2796200) (34602971/4194300):=
  cover_leaf slice7_1can slice7_1can_ok68.1 slice7_1can_ok68.2
def slice7_2can:Plan:=⟨(34602971/4194300),(70254521/8388600),2,10,6,4,6,8,0,105678675,8781816,969174125,1000000000,3441666670080,(242304268541/32520087273472000),⟨0,0,0,0,0,28935185,0,3616898⟩⟩
private theorem slice7_2can_ok68 : Valid slice7_2can ∧ Priced slice7_2can :=
  tested68_sound slice7_2can (by decide +kernel) (fastPoints68 slice7_2can ⟨0,0,28935184,0,0⟩ ⟨0,0,28935184,0,0⟩ (by decide +kernel))
theorem slice7_2can_cover:Covers 6 4 6 8 0 (34602971/4194300) (70254521/8388600):=
  cover_leaf slice7_2can slice7_2can_ok68.1 slice7_2can_ok68.2
def slice7_3can:Plan:=⟨(70254521/8388600),(17/2),2,10,6,4,6,8,0,105416531,8912888,965335808,1000000000,3441666670080,(2178028503269/291521652540309504),⟨0,0,0,0,0,28935185,0,3616898⟩⟩
private theorem slice7_3can_ok68 : Valid slice7_3can ∧ Priced slice7_3can :=
  tested68_sound slice7_3can (by decide +kernel) (fastPoints68 slice7_3can ⟨0,0,28935184,0,0⟩ ⟨0,0,28935184,0,0⟩ (by decide +kernel))
theorem slice7_3can_cover:Covers 6 4 6 8 0 (70254521/8388600) (17/2):=
  cover_leaf slice7_3can slice7_3can_ok68.1 slice7_3can_ok68.2
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):= (join (join slice7_0can_cover slice7_1can_cover) (join slice7_2can_cover slice7_3can_cover))
def slice8_0can:Plan:=⟨(8388598/1048575),(22719121/2796200),2,10,6,4,7,8,0,106202965,8519671,973043087,1000000000,3458333336896,(2191546359037/293849172862304256),⟨299479167,42534722,71469907,0,0,427460224,0,3616898⟩⟩
private theorem slice8_0can_ok68 : Valid slice8_0can ∧ Priced slice8_0can :=
  tested68_sound slice8_0can (by decide +kernel) (fastPoints68 slice8_0can ⟨0,0,28935184,0,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem slice8_0can_cover:Covers 6 4 7 8 0 (8388598/1048575) (22719121/2796200):=
  cover_leaf slice8_0can slice8_0can_ok68.1 slice8_0can_ok68.2
def slice8_1can:Plan:=⟨(22719121/2796200),(34602971/4194300),2,10,6,4,7,8,0,105940821,8650743,969174125,1000000000,3458333338368,(729594289919/97560261820416000),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_1can_ok68 : Valid slice8_1can ∧ Priced slice8_1can :=
  tested68_sound slice8_1can (by decide +kernel) (fastPoints68 slice8_1can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_1can_cover:Covers 6 4 7 8 0 (22719121/2796200) (34602971/4194300):=
  cover_leaf slice8_1can slice8_1can_ok68.1 slice8_1can_ok68.2
def slice8_2can:Plan:=⟨(34602971/4194300),(70254521/8388600),2,10,6,4,7,8,0,105678675,8781816,969174125,1000000000,3458333338368,(242304268541/32520087273472000),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_2can_ok68 : Valid slice8_2can ∧ Priced slice8_2can :=
  tested68_sound slice8_2can (by decide +kernel) (fastPoints68 slice8_2can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_2can_cover:Covers 6 4 7 8 0 (34602971/4194300) (70254521/8388600):=
  cover_leaf slice8_2can slice8_2can_ok68.1 slice8_2can_ok68.2
def slice8_3can:Plan:=⟨(70254521/8388600),(17/2),2,10,6,4,7,8,0,105416531,8912888,965335808,1000000000,3458333338368,(2178028503269/291521652540309504),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_3can_ok68 : Valid slice8_3can ∧ Priced slice8_3can :=
  tested68_sound slice8_3can (by decide +kernel) (fastPoints68 slice8_3can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_3can_cover:Covers 6 4 7 8 0 (70254521/8388600) (17/2):=
  cover_leaf slice8_3can slice8_3can_ok68.1 slice8_3can_ok68.2
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):= (join (join slice8_0can_cover slice8_1can_cover) (join slice8_2can_cover slice8_3can_cover))
def slice9_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,10,10,6,10,12,0,97814365,12713971,914623942,1000000000,3526000000000,(4141445994869/552414363613396992),⟨7812500,868056,868056,0,444821336,0,3634983,0⟩⟩
private theorem slice9_0can_ok68 : Valid slice9_0can ∧ Priced slice9_0can :=
  tested68_sound slice9_0can (by decide +kernel) (fastPoints68 slice9_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_0can_cover:Covers 10 6 10 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice9_0can slice9_0can_ok68.1 slice9_0can_ok68.2
def slice9_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,10,10,6,10,12,0,97552221,12845043,911204784,1000000000,3526000000000,(4136771246453/550349261330448384),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_1can_ok68 : Valid slice9_1can ∧ Priced slice9_1can :=
  tested68_sound slice9_1can (by decide +kernel) (fastPoints68 slice9_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_1can_cover:Covers 10 6 10 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice9_1can slice9_1can_ok68.1 slice9_1can_ok68.2
def slice9_2can:Plan:=⟨(51380171/4194300),(103808921/8388600),2,10,10,6,10,12,0,97290075,12976116,911204784,1000000000,3526000000000,(98171392901/13103553841201152),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_2can_ok68 : Valid slice9_2can ∧ Priced slice9_2can :=
  tested68_sound slice9_2can (by decide +kernel) (fastPoints68 slice9_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_2can_cover:Covers 10 6 10 12 0 (51380171/4194300) (103808921/8388600):=
  cover_leaf slice9_2can slice9_2can_ok68.1 slice9_2can_ok68.2
def slice9_3can:Plan:=⟨(103808921/8388600),(25/2),2,10,10,6,10,12,0,97027931,13107188,907811095,1000000000,3526000000000,(686437042339/91383256968069120),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_3can_ok68 : Valid slice9_3can ∧ Priced slice9_3can :=
  tested68_sound slice9_3can (by decide +kernel) (fastPoints68 slice9_3can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_3can_cover:Covers 10 6 10 12 0 (103808921/8388600) (25/2):=
  cover_leaf slice9_3can slice9_3can_ok68.1 slice9_3can_ok68.2
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):= (join (join slice9_0can_cover slice9_1can_cover) (join slice9_2can_cover slice9_3can_cover))
def slice10_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,10,10,6,11,12,0,97814365,12713971,914623942,1000000000,3526000000000,(4141445994869/552414363613396992),⟨7812500,868056,868056,0,444821336,444821336,0,0⟩⟩
private theorem slice10_0can_ok68 : Valid slice10_0can ∧ Priced slice10_0can :=
  tested68_sound slice10_0can (by decide +kernel) (fastPoints68 slice10_0can ⟨0,0,444821336,0,444821336⟩ ⟨868056,0,444821336,0,444821336⟩ (by decide +kernel))
theorem slice10_0can_cover:Covers 10 6 11 12 0 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice10_0can slice10_0can_ok68.1 slice10_0can_ok68.2
def slice10_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,10,10,6,11,12,0,97552221,12845043,911204784,1000000000,3526000000000,(4136771246453/550349261330448384),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_1can_ok68 : Valid slice10_1can ∧ Priced slice10_1can :=
  tested68_sound slice10_1can (by decide +kernel) (fastPoints68 slice10_1can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_1can_cover:Covers 10 6 11 12 0 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice10_1can slice10_1can_ok68.1 slice10_1can_ok68.2
def slice10_2can:Plan:=⟨(51380171/4194300),(103808921/8388600),2,10,10,6,11,12,0,97290075,12976116,911204784,1000000000,3526000000000,(98171392901/13103553841201152),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_2can_ok68 : Valid slice10_2can ∧ Priced slice10_2can :=
  tested68_sound slice10_2can (by decide +kernel) (fastPoints68 slice10_2can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_2can_cover:Covers 10 6 11 12 0 (51380171/4194300) (103808921/8388600):=
  cover_leaf slice10_2can slice10_2can_ok68.1 slice10_2can_ok68.2
def slice10_3can:Plan:=⟨(103808921/8388600),(25/2),2,10,10,6,11,12,0,97027931,13107188,907811095,1000000000,3526000000000,(686437042339/91383256968069120),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_3can_ok68 : Valid slice10_3can ∧ Priced slice10_3can :=
  tested68_sound slice10_3can (by decide +kernel) (fastPoints68 slice10_3can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_3can_cover:Covers 10 6 11 12 0 (103808921/8388600) (25/2):=
  cover_leaf slice10_3can slice10_3can_ok68.1 slice10_3can_ok68.2
theorem cover10:Covers 10 6 11 12 0 (12582898/1048575) (25/2):= (join (join slice10_0can_cover slice10_1can_cover) (join slice10_2can_cover slice10_3can_cover))
def slice11_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,10,10,8,10,12,1,97814365,12713971,914623942,1000000000,3526000000000,(4141445994869/552414363613396992),⟨7812500,868056,868056,0,444821336,0,3634983,0⟩⟩
private theorem slice11_0can_ok68 : Valid slice11_0can ∧ Priced slice11_0can :=
  tested68_sound slice11_0can (by decide +kernel) (fastPoints68 slice11_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_0can_cover:Covers 10 8 10 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice11_0can slice11_0can_ok68.1 slice11_0can_ok68.2
def slice11_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,10,10,8,10,12,1,97552221,12845043,911204784,1000000000,3526000000000,(4136771246453/550349261330448384),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_1can_ok68 : Valid slice11_1can ∧ Priced slice11_1can :=
  tested68_sound slice11_1can (by decide +kernel) (fastPoints68 slice11_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_1can_cover:Covers 10 8 10 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice11_1can slice11_1can_ok68.1 slice11_1can_ok68.2
def slice11_2can:Plan:=⟨(51380171/4194300),(103808921/8388600),2,10,10,8,10,12,1,97290075,12976116,911204784,1000000000,3524210583680,(98171392901/13103553841201152),⟨0,0,0,0,2664131,548246,2664131,45687⟩⟩
private theorem slice11_2can_ok68 : Valid slice11_2can ∧ Priced slice11_2can :=
  tested68_sound slice11_2can (by decide +kernel) (fastPoints68 slice11_2can ⟨0,0,548246,2664129,2664131⟩ ⟨0,0,548246,2664129,2664131⟩ (by decide +kernel))
theorem slice11_2can_cover:Covers 10 8 10 12 1 (51380171/4194300) (103808921/8388600):=
  cover_leaf slice11_2can slice11_2can_ok68.1 slice11_2can_ok68.2
def slice11_3can:Plan:=⟨(103808921/8388600),(25/2),2,10,10,8,10,12,1,97027931,13107188,907811095,1000000000,3524210583680,(686437042339/91383256968069120),⟨0,0,0,0,2664131,548246,2664131,45687⟩⟩
private theorem slice11_3can_ok68 : Valid slice11_3can ∧ Priced slice11_3can :=
  tested68_sound slice11_3can (by decide +kernel) (fastPoints68 slice11_3can ⟨0,0,548246,2664129,2664131⟩ ⟨0,0,548246,2664129,2664131⟩ (by decide +kernel))
theorem slice11_3can_cover:Covers 10 8 10 12 1 (103808921/8388600) (25/2):=
  cover_leaf slice11_3can slice11_3can_ok68.1 slice11_3can_ok68.2
theorem cover11:Covers 10 8 10 12 1 (12582898/1048575) (25/2):= (join (join slice11_0can_cover slice11_1can_cover) (join slice11_2can_cover slice11_3can_cover))
