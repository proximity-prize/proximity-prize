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
def slice5_0can:Plan:=⟨(10485748/1048575),(2609/256),2,10,8,4,9,10,0,101856279,10686454,942577708,1000000000,3524571428608,(709037886833/94882978823405568),⟨300843254,42534722,43154762,0,435435482,435435482,0,62004⟩⟩
private theorem slice5_0can_ok68 : Valid slice5_0can ∧ Priced slice5_0can :=
  tested68_sound slice5_0can (by decide +kernel) (fastPoints68 slice5_0can ⟨0,0,435435482,0,434815442⟩ ⟨43154762,0,435435482,0,435435482⟩ (by decide +kernel))
theorem slice5_0can_cover:Covers 8 4 9 10 0 (10485748/1048575) (2609/256):=
  cover_leaf slice5_0can slice5_0can_ok68.1 slice5_0can_ok68.2
def slice5_1can:Plan:=⟨(2609/256),(5317/512),2,10,8,4,9,10,0,101450775,10889206,938945420,1000000000,3524571430400,(33098842129/4430500347248640),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_1can_ok68 : Valid slice5_1can ∧ Priced slice5_1can :=
  tested68_sound slice5_1can (by decide +kernel) (fastPoints68 slice5_1can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_1can_cover:Covers 8 4 9 10 0 (2609/256) (5317/512):=
  cover_leaf slice5_1can slice5_1can_ok68.1 slice5_1can_ok68.2
def slice5_2can:Plan:=⟨(5317/512),(677/64),2,10,8,4,9,10,0,101045271,11091958,935341020,1000000000,3524571430400,(33038548753/4413492654243840),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_2can_ok68 : Valid slice5_2can ∧ Priced slice5_2can :=
  tested68_sound slice5_2can (by decide +kernel) (fastPoints68 slice5_2can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_2can_cover:Covers 8 4 9 10 0 (5317/512) (677/64):=
  cover_leaf slice5_2can slice5_2can_ok68.1 slice5_2can_ok68.2
def slice5_3can:Plan:=⟨(677/64),(107/10),2,10,8,4,9,10,0,100789681,11219753,935341020,1000000000,3524571430400,(264004365719/35307941233950720),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_3can_ok68 : Valid slice5_3can ∧ Priced slice5_3can :=
  tested68_sound slice5_3can (by decide +kernel) (fastPoints68 slice5_3can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_3can_cover:Covers 8 4 9 10 0 (677/64) (107/10):=
  cover_leaf slice5_3can slice5_3can_ok68.1 slice5_3can_ok68.2
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):= (join (join slice5_0can_cover slice5_1can_cover) (join slice5_2can_cover slice5_3can_cover))
def slice6_0can:Plan:=⟨(9437173/1048575),(2343/256),2,10,6,4,8,9,0,104035349,9596919,957392301,1000000000,3480769238208,(8634832280845/1156491175004209152),⟨120192308,0,30048077,0,0,453039653,0,3338675⟩⟩
private theorem slice6_0can_ok68 : Valid slice6_0can ∧ Priced slice6_0can :=
  tested68_sound slice6_0can (by decide +kernel) (fastPoints68 slice6_0can ⟨0,0,30048075,0,0⟩ ⟨30048075,0,0,0,0⟩ (by decide +kernel))
theorem slice6_0can_cover:Covers 6 4 8 9 0 (9437173/1048575) (2343/256):=
  cover_leaf slice6_0can slice6_0can_ok68.1 slice6_0can_ok68.2
def slice6_1can:Plan:=⟨(2343/256),(4767/512),2,10,6,4,8,9,0,103703573,9762807,953645165,1000000000,3521658249920,(477835306067/63998043682242560),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_1can_ok68 : Valid slice6_1can ∧ Priced slice6_1can :=
  tested68_sound slice6_1can (by decide +kernel) (fastPoints68 slice6_1can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_1can_cover:Covers 6 4 8 9 0 (2343/256) (4767/512):=
  cover_leaf slice6_1can slice6_1can_ok68.1 slice6_1can_ok68.2
def slice6_2can:Plan:=⟨(4767/512),(1213/128),2,10,6,4,8,9,0,103355413,9936887,953645165,1000000000,3521658249920,(477067613267/63998043682242560),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_2can_ok68 : Valid slice6_2can ∧ Priced slice6_2can :=
  tested68_sound slice6_2can (by decide +kernel) (fastPoints68 slice6_2can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_2can_cover:Covers 6 4 8 9 0 (4767/512) (1213/128):=
  cover_leaf slice6_2can slice6_2can_ok68.1 slice6_2can_ok68.2
def slice6_3can:Plan:=⟨(1213/128),(2377/250),2,10,6,4,8,9,0,103289483,9969852,949927247,1000000000,3521658249920,(476922237617/63748538428817408),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_3can_ok68 : Valid slice6_3can ∧ Priced slice6_3can :=
  tested68_sound slice6_3can (by decide +kernel) (fastPoints68 slice6_3can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_3can_cover:Covers 6 4 8 9 0 (1213/128) (2377/250):=
  cover_leaf slice6_3can slice6_3can_ok68.1 slice6_3can_ok68.2
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):= (join (join slice6_0can_cover slice6_1can_cover) (join slice6_2can_cover slice6_3can_cover))
def slice7_0can:Plan:=⟨(8388598/1048575),(2079/256),2,10,6,4,6,8,0,106198035,8515576,972680015,1000000000,3458333336896,(973997505597/130550901684305920),⟨299479167,42534722,71469907,0,0,0,427460224,3616898⟩⟩
private theorem slice7_0can_ok68 : Valid slice7_0can ∧ Priced slice7_0can :=
  tested68_sound slice7_0can (by decide +kernel) (fastPoints68 slice7_0can ⟨0,0,0,28935184,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem slice7_0can_cover:Covers 6 4 6 8 0 (8388598/1048575) (2079/256):=
  cover_leaf slice7_0can slice7_0can_ok68.1 slice7_0can_ok68.2
def slice7_1can:Plan:=⟨(2079/256),(1055/128),2,10,6,4,6,8,0,105944083,8642552,968812497,1000000000,3458333338368,(8755269029413/1170286309848121344),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_1can_ok68 : Valid slice7_1can ∧ Priced slice7_1can :=
  tested68_sound slice7_1can (by decide +kernel) (fastPoints68 slice7_1can ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_1can_cover:Covers 6 4 6 8 0 (2079/256) (1055/128):=
  cover_leaf slice7_1can slice7_1can_ok68.1 slice7_1can_ok68.2
def slice7_2can:Plan:=⟨(1055/128),(2143/256),2,10,6,4,6,8,0,105673747,8777720,968812497,1000000000,3458333338368,(2180687473669/292571577462030336),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_2can_ok68 : Valid slice7_2can ∧ Priced slice7_2can :=
  tested68_sound slice7_2can (by decide +kernel) (fastPoints68 slice7_2can ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_2can_cover:Covers 6 4 6 8 0 (1055/128) (2143/256):=
  cover_leaf slice7_2can slice7_2can_ok68.1 slice7_2can_ok68.2
def slice7_3can:Plan:=⟨(2143/256),(17/2),2,10,6,4,6,8,0,105403411,8912888,964975612,1000000000,3458333338368,(2177892875269/291412876990611456),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_3can_ok68 : Valid slice7_3can ∧ Priced slice7_3can :=
  tested68_sound slice7_3can (by decide +kernel) (fastPoints68 slice7_3can ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_3can_cover:Covers 6 4 6 8 0 (2143/256) (17/2):=
  cover_leaf slice7_3can slice7_3can_ok68.1 slice7_3can_ok68.2
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):= (join (join slice7_0can_cover slice7_1can_cover) (join slice7_2can_cover slice7_3can_cover))
def slice8_0can:Plan:=⟨(8388598/1048575),(2079/256),2,10,6,4,7,8,0,106198035,8515576,972680015,1000000000,3458333336896,(973997505597/130550901684305920),⟨299479167,42534722,71469907,0,0,427460224,0,3616898⟩⟩
private theorem slice8_0can_ok68 : Valid slice8_0can ∧ Priced slice8_0can :=
  tested68_sound slice8_0can (by decide +kernel) (fastPoints68 slice8_0can ⟨0,0,28935184,0,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem slice8_0can_cover:Covers 6 4 7 8 0 (8388598/1048575) (2079/256):=
  cover_leaf slice8_0can slice8_0can_ok68.1 slice8_0can_ok68.2
def slice8_1can:Plan:=⟨(2079/256),(1055/128),2,10,6,4,7,8,0,105944083,8642552,968812497,1000000000,3458333338368,(8755269029413/1170286309848121344),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_1can_ok68 : Valid slice8_1can ∧ Priced slice8_1can :=
  tested68_sound slice8_1can (by decide +kernel) (fastPoints68 slice8_1can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_1can_cover:Covers 6 4 7 8 0 (2079/256) (1055/128):=
  cover_leaf slice8_1can slice8_1can_ok68.1 slice8_1can_ok68.2
def slice8_2can:Plan:=⟨(1055/128),(2143/256),2,10,6,4,7,8,0,105673747,8777720,968812497,1000000000,3458333338368,(2180687473669/292571577462030336),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_2can_ok68 : Valid slice8_2can ∧ Priced slice8_2can :=
  tested68_sound slice8_2can (by decide +kernel) (fastPoints68 slice8_2can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_2can_cover:Covers 6 4 7 8 0 (1055/128) (2143/256):=
  cover_leaf slice8_2can slice8_2can_ok68.1 slice8_2can_ok68.2
def slice8_3can:Plan:=⟨(2143/256),(17/2),2,10,6,4,7,8,0,105403411,8912888,964975612,1000000000,3458333338368,(2177892875269/291412876990611456),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_3can_ok68 : Valid slice8_3can ∧ Priced slice8_3can :=
  tested68_sound slice8_3can (by decide +kernel) (fastPoints68 slice8_3can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_3can_cover:Covers 6 4 7 8 0 (2143/256) (17/2):=
  cover_leaf slice8_3can slice8_3can_ok68.1 slice8_3can_ok68.2
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):= (join (join slice8_0can_cover slice8_1can_cover) (join slice8_2can_cover slice8_3can_cover))
def slice9_0can:Plan:=⟨(12582898/1048575),(6267/512),2,10,10,6,10,12,0,97559579,12834804,910864786,1000000000,3526000000000,(8273804919655/1100287818829135872),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_0can_ok68 : Valid slice9_0can ∧ Priced slice9_0can :=
  tested68_sound slice9_0can (by decide +kernel) (fastPoints68 slice9_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_0can_cover:Covers 10 6 10 12 0 (12582898/1048575) (6267/512):=
  cover_leaf slice9_0can slice9_0can_ok68.1 slice9_0can_ok68.2
def slice9_1can:Plan:=⟨(6267/512),(6391/512),2,10,10,6,10,12,0,97051675,13088756,910864786,1000000000,3526000000000,(228835375169/30563550523031552),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_1can_ok68 : Valid slice9_1can ∧ Priced slice9_1can :=
  tested68_sound slice9_1can (by decide +kernel) (fastPoints68 slice9_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_1can_cover:Covers 10 6 10 12 0 (6267/512) (6391/512):=
  cover_leaf slice9_1can slice9_1can_ok68.1 slice9_1can_ok68.2
def slice9_2can:Plan:=⟨(6391/512),(25/2),2,10,10,6,10,12,0,97014811,13107188,907472363,1000000000,3526000000000,(228799623233/30449719696162816),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_2can_ok68 : Valid slice9_2can ∧ Priced slice9_2can :=
  tested68_sound slice9_2can (by decide +kernel) (fastPoints68 slice9_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_2can_cover:Covers 10 6 10 12 0 (6391/512) (25/2):=
  cover_leaf slice9_2can slice9_2can_ok68.1 slice9_2can_ok68.2
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):= (join slice9_0can_cover (join slice9_1can_cover slice9_2can_cover))
def slice10_0can:Plan:=⟨(12582898/1048575),(6267/512),2,10,10,6,11,12,0,97559579,12834804,910864786,1000000000,3526000000000,(8273804919655/1100287818829135872),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_0can_ok68 : Valid slice10_0can ∧ Priced slice10_0can :=
  tested68_sound slice10_0can (by decide +kernel) (fastPoints68 slice10_0can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_0can_cover:Covers 10 6 11 12 0 (12582898/1048575) (6267/512):=
  cover_leaf slice10_0can slice10_0can_ok68.1 slice10_0can_ok68.2
def slice10_1can:Plan:=⟨(6267/512),(6391/512),2,10,10,6,11,12,0,97051675,13088756,910864786,1000000000,3526000000000,(228835375169/30563550523031552),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_1can_ok68 : Valid slice10_1can ∧ Priced slice10_1can :=
  tested68_sound slice10_1can (by decide +kernel) (fastPoints68 slice10_1can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_1can_cover:Covers 10 6 11 12 0 (6267/512) (6391/512):=
  cover_leaf slice10_1can slice10_1can_ok68.1 slice10_1can_ok68.2
def slice10_2can:Plan:=⟨(6391/512),(25/2),2,10,10,6,11,12,0,97014811,13107188,907472363,1000000000,3526000000000,(228799623233/30449719696162816),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_2can_ok68 : Valid slice10_2can ∧ Priced slice10_2can :=
  tested68_sound slice10_2can (by decide +kernel) (fastPoints68 slice10_2can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_2can_cover:Covers 10 6 11 12 0 (6391/512) (25/2):=
  cover_leaf slice10_2can slice10_2can_ok68.1 slice10_2can_ok68.2
theorem cover10:Covers 10 6 11 12 0 (12582898/1048575) (25/2):= (join slice10_0can_cover (join slice10_1can_cover slice10_2can_cover))
def slice11_0can:Plan:=⟨(12582898/1048575),(6267/512),2,10,10,8,10,12,1,97559579,12834804,910864786,1000000000,3526000000000,(8273804919655/1100287818829135872),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_0can_ok68 : Valid slice11_0can ∧ Priced slice11_0can :=
  tested68_sound slice11_0can (by decide +kernel) (fastPoints68 slice11_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_0can_cover:Covers 10 8 10 12 1 (12582898/1048575) (6267/512):=
  cover_leaf slice11_0can slice11_0can_ok68.1 slice11_0can_ok68.2
def slice11_1can:Plan:=⟨(6267/512),(6391/512),2,10,10,8,10,12,1,97051675,13088756,910864786,1000000000,3526000000000,(228835375169/30563550523031552),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_1can_ok68 : Valid slice11_1can ∧ Priced slice11_1can :=
  tested68_sound slice11_1can (by decide +kernel) (fastPoints68 slice11_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_1can_cover:Covers 10 8 10 12 1 (6267/512) (6391/512):=
  cover_leaf slice11_1can slice11_1can_ok68.1 slice11_1can_ok68.2
def slice11_2can:Plan:=⟨(6391/512),(25/2),2,10,10,8,10,12,1,97014811,13107188,907472363,1000000000,3526000000000,(228799623233/30449719696162816),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_2can_ok68 : Valid slice11_2can ∧ Priced slice11_2can :=
  tested68_sound slice11_2can (by decide +kernel) (fastPoints68 slice11_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_2can_cover:Covers 10 8 10 12 1 (6391/512) (25/2):=
  cover_leaf slice11_2can slice11_2can_ok68.1 slice11_2can_ok68.2
theorem cover11:Covers 10 8 10 12 1 (12582898/1048575) (25/2):= (join slice11_0can_cover (join slice11_1can_cover slice11_2can_cover))
