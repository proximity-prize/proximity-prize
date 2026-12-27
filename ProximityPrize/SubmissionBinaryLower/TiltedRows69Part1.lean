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
def slice5_0can:Plan:=⟨(10485748/1048575),(5215/512),2,10,8,4,9,10,0,101855447,10680310,942225872,1000000000,3524571428608,(709035193337/94847561851994112),⟨300843254,42534722,43154762,0,435435482,435435482,0,62004⟩⟩
private theorem slice5_0can_ok68 : Valid slice5_0can ∧ Priced slice5_0can :=
  tested68_sound slice5_0can (by decide +kernel) (fastPoints68 slice5_0can ⟨0,0,435435482,0,434815442⟩ ⟨43154762,0,435435482,0,435435482⟩ (by decide +kernel))
theorem slice5_0can_cover:Covers 8 4 9 10 0 (10485748/1048575) (5215/512):=
  cover_leaf slice5_0can slice5_0can_ok68.1 slice5_0can_ok68.2
def slice5_1can:Plan:=⟨(5215/512),(5311/512),2,10,8,4,9,10,0,101462231,10876918,938594941,1000000000,3524571430400,(33100545493/4428846579843072),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_1can_ok68 : Valid slice5_1can ∧ Priced slice5_1can :=
  tested68_sound slice5_1can (by decide +kernel) (fastPoints68 slice5_1can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_1can_cover:Covers 8 4 9 10 0 (5215/512) (5311/512):=
  cover_leaf slice5_1can slice5_1can_ok68.1 slice5_1can_ok68.2
def slice5_2can:Plan:=⟨(5311/512),(2703/256),2,10,8,4,9,10,0,101073111,11071478,934991886,1000000000,3524571430400,(33042688213/4411845233344512),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_2can_ok68 : Valid slice5_2can ∧ Priced slice5_2can :=
  tested68_sound slice5_2can (by decide +kernel) (fastPoints68 slice5_2can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_2can_cover:Covers 8 4 9 10 0 (5311/512) (2703/256):=
  cover_leaf slice5_2can slice5_2can_ok68.1 slice5_2can_ok68.2
def slice5_3can:Plan:=⟨(2703/256),(107/10),2,10,8,4,9,10,0,100776561,11219753,934991886,1000000000,3524571430400,(263988759479/35294761866756096),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_3can_ok68 : Valid slice5_3can ∧ Priced slice5_3can :=
  tested68_sound slice5_3can (by decide +kernel) (fastPoints68 slice5_3can ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_3can_cover:Covers 8 4 9 10 0 (2703/256) (107/10):=
  cover_leaf slice5_3can slice5_3can_ok68.1 slice5_3can_ok68.2
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):= (join (join slice5_0can_cover slice5_1can_cover) (join slice5_2can_cover slice5_3can_cover))
def slice6_0can:Plan:=⟨(9437173/1048575),(4683/512),2,10,6,4,8,9,0,104034517,9590775,957034935,1000000000,3480769238208,(8634798592333/1156059491330949120),⟨120192308,0,30048077,0,0,453039653,0,3338675⟩⟩
private theorem slice6_0can_ok68 : Valid slice6_0can ∧ Priced slice6_0can :=
  tested68_sound slice6_0can (by decide +kernel) (fastPoints68 slice6_0can ⟨0,0,30048075,0,0⟩ ⟨30048075,0,0,0,0⟩ (by decide +kernel))
theorem slice6_0can_cover:Covers 6 4 8 9 0 (9437173/1048575) (4683/512):=
  cover_leaf slice6_0can slice6_0can_ok68.1 slice6_0can_ok68.2
def slice6_1can:Plan:=⟨(4683/512),(595/64),2,10,6,4,8,9,0,103719125,9748471,953289199,1000000000,3521658249920,(477869598227/63974155208359936),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_1can_ok68 : Valid slice6_1can ∧ Priced slice6_1can :=
  tested68_sound slice6_1can (by decide +kernel) (fastPoints68 slice6_1can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_1can_cover:Covers 6 4 8 9 0 (4683/512) (595/64):=
  cover_leaf slice6_1can slice6_1can_ok68.1 slice6_1can_ok68.2
def slice6_2can:Plan:=⟨(595/64),(2421/256),2,10,6,4,8,9,0,103383253,9916407,953289199,1000000000,3521658249920,(477129000467/63974155208359936),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_2can_ok68 : Valid slice6_2can ∧ Priced slice6_2can :=
  tested68_sound slice6_2can (by decide +kernel) (fastPoints68 slice6_2can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_2can_cover:Covers 6 4 8 9 0 (595/64) (2421/256):=
  cover_leaf slice6_2can slice6_2can_ok68.1 slice6_2can_ok68.2
def slice6_3can:Plan:=⟨(2421/256),(2377/250),2,10,6,4,8,9,0,103276363,9969852,949572669,1000000000,3521658249920,(476893308017/63724743102038016),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_3can_ok68 : Valid slice6_3can ∧ Priced slice6_3can :=
  tested68_sound slice6_3can (by decide +kernel) (fastPoints68 slice6_3can ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_3can_cover:Covers 6 4 8 9 0 (2421/256) (2377/250):=
  cover_leaf slice6_3can slice6_3can_ok68.1 slice6_3can_ok68.2
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):= (join (join slice6_0can_cover slice6_1can_cover) (join slice6_2can_cover slice6_3can_cover))
def slice7_0can:Plan:=⟨(8388598/1048575),(4155/512),2,10,6,4,6,8,0,106197203,8509432,972316943,1000000000,3458333336896,(8765942467013/1174519538868289536),⟨299479167,42534722,71469907,0,0,0,427460224,3616898⟩⟩
private theorem slice7_0can_ok68 : Valid slice7_0can ∧ Priced slice7_0can :=
  tested68_sound slice7_0can (by decide +kernel) (fastPoints68 slice7_0can ⟨0,0,0,28935184,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem slice7_0can_cover:Covers 6 4 6 8 0 (8388598/1048575) (4155/512):=
  cover_leaf slice7_0can slice7_0can_ok68.1 slice7_0can_ok68.2
def slice7_1can:Plan:=⟨(4155/512),(2107/256),2,10,6,4,6,8,0,105955539,8630264,972316943,1000000000,3458333338368,(972861344477/130502170985365504),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_1can_ok68 : Valid slice7_1can ∧ Priced slice7_1can :=
  tested68_sound slice7_1can (by decide +kernel) (fastPoints68 slice7_1can ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_1can_cover:Covers 6 4 6 8 0 (4155/512) (2107/256):=
  cover_leaf slice7_1can slice7_1can_ok68.1 slice7_1can_ok68.2
def slice7_2can:Plan:=⟨(2107/256),(1069/128),2,10,6,4,6,8,0,105701587,8757240,968450869,1000000000,3458333338368,(2180975269669/292462369462812672),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_2can_ok68 : Valid slice7_2can ∧ Priced slice7_2can :=
  tested68_sound slice7_2can (by decide +kernel) (fastPoints68 slice7_2can ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_2can_cover:Covers 6 4 6 8 0 (2107/256) (1069/128):=
  cover_leaf slice7_2can slice7_2can_ok68.1 slice7_2can_ok68.2
def slice7_3can:Plan:=⟨(1069/128),(4341/512),2,10,6,4,6,8,0,105435347,8890360,968450869,1000000000,3458333338368,(2178223013669/292462369462812672),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_3can_ok68 : Valid slice7_3can ∧ Priced slice7_3can :=
  tested68_sound slice7_3can (by decide +kernel) (fastPoints68 slice7_3can ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_3can_cover:Covers 6 4 6 8 0 (1069/128) (4341/512):=
  cover_leaf slice7_3can slice7_3can_ok68.1 slice7_3can_ok68.2
def slice7_4can:Plan:=⟨(4341/512),(17/2),2,10,6,4,6,8,0,105390291,8912888,964615416,1000000000,3458333338368,(725919082423/97101367146971136),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_4can_ok68 : Valid slice7_4can ∧ Priced slice7_4can :=
  tested68_sound slice7_4can (by decide +kernel) (fastPoints68 slice7_4can ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_4can_cover:Covers 6 4 6 8 0 (4341/512) (17/2):=
  cover_leaf slice7_4can slice7_4can_ok68.1 slice7_4can_ok68.2
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):= (join (join slice7_0can_cover slice7_1can_cover) (join slice7_2can_cover (join slice7_3can_cover slice7_4can_cover)))
def slice8_0can:Plan:=⟨(8388598/1048575),(4155/512),2,10,6,4,7,8,0,106197203,8509432,972316943,1000000000,3458333336896,(8765942467013/1174519538868289536),⟨299479167,42534722,71469907,0,0,427460224,0,3616898⟩⟩
private theorem slice8_0can_ok68 : Valid slice8_0can ∧ Priced slice8_0can :=
  tested68_sound slice8_0can (by decide +kernel) (fastPoints68 slice8_0can ⟨0,0,28935184,0,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem slice8_0can_cover:Covers 6 4 7 8 0 (8388598/1048575) (4155/512):=
  cover_leaf slice8_0can slice8_0can_ok68.1 slice8_0can_ok68.2
def slice8_1can:Plan:=⟨(4155/512),(2107/256),2,10,6,4,7,8,0,105955539,8630264,972316943,1000000000,3458333338368,(972861344477/130502170985365504),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_1can_ok68 : Valid slice8_1can ∧ Priced slice8_1can :=
  tested68_sound slice8_1can (by decide +kernel) (fastPoints68 slice8_1can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_1can_cover:Covers 6 4 7 8 0 (4155/512) (2107/256):=
  cover_leaf slice8_1can slice8_1can_ok68.1 slice8_1can_ok68.2
def slice8_2can:Plan:=⟨(2107/256),(1069/128),2,10,6,4,7,8,0,105701587,8757240,968450869,1000000000,3458333338368,(2180975269669/292462369462812672),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_2can_ok68 : Valid slice8_2can ∧ Priced slice8_2can :=
  tested68_sound slice8_2can (by decide +kernel) (fastPoints68 slice8_2can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_2can_cover:Covers 6 4 7 8 0 (2107/256) (1069/128):=
  cover_leaf slice8_2can slice8_2can_ok68.1 slice8_2can_ok68.2
def slice8_3can:Plan:=⟨(1069/128),(4341/512),2,10,6,4,7,8,0,105435347,8890360,968450869,1000000000,3458333338368,(2178223013669/292462369462812672),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_3can_ok68 : Valid slice8_3can ∧ Priced slice8_3can :=
  tested68_sound slice8_3can (by decide +kernel) (fastPoints68 slice8_3can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_3can_cover:Covers 6 4 7 8 0 (1069/128) (4341/512):=
  cover_leaf slice8_3can slice8_3can_ok68.1 slice8_3can_ok68.2
def slice8_4can:Plan:=⟨(4341/512),(17/2),2,10,6,4,7,8,0,105390291,8912888,964615416,1000000000,3458333338368,(725919082423/97101367146971136),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_4can_ok68 : Valid slice8_4can ∧ Priced slice8_4can :=
  tested68_sound slice8_4can (by decide +kernel) (fastPoints68 slice8_4can ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_4can_cover:Covers 6 4 7 8 0 (4341/512) (17/2):=
  cover_leaf slice8_4can slice8_4can_ok68.1 slice8_4can_ok68.2
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):= (join (join slice8_0can_cover slice8_1can_cover) (join slice8_2can_cover (join slice8_3can_cover slice8_4can_cover)))
def slice9_0can:Plan:=⟨(12582898/1048575),(783/64),2,10,10,6,10,12,0,97558747,12828660,913941394,1000000000,3526000000000,(8273775245959/1104004236850495488),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_0can_ok68 : Valid slice9_0can ∧ Priced slice9_0can :=
  tested68_sound slice9_0can (by decide +kernel) (fastPoints68 slice9_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_0can_cover:Covers 10 6 10 12 0 (12582898/1048575) (783/64):=
  cover_leaf slice9_0can slice9_0can_ok68.1 slice9_0can_ok68.2
def slice9_1can:Plan:=⟨(783/64),(6385/512),2,10,10,6,10,12,0,97063131,13076468,910524788,1000000000,3526000000000,(686539456739/91656426249781248),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_1can_ok68 : Valid slice9_1can ∧ Priced slice9_1can :=
  tested68_sound slice9_1can (by decide +kernel) (fastPoints68 slice9_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_1can_cover:Covers 10 6 10 12 0 (783/64) (6385/512):=
  cover_leaf slice9_1can slice9_1can_ok68.1 slice9_1can_ok68.2
def slice9_2can:Plan:=⟨(6385/512),(25/2),2,10,10,6,10,12,0,97001691,13107188,907133631,1000000000,3526000000000,(686360697059/91315061208907776),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_2can_ok68 : Valid slice9_2can ∧ Priced slice9_2can :=
  tested68_sound slice9_2can (by decide +kernel) (fastPoints68 slice9_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_2can_cover:Covers 10 6 10 12 0 (6385/512) (25/2):=
  cover_leaf slice9_2can slice9_2can_ok68.1 slice9_2can_ok68.2
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):= (join slice9_0can_cover (join slice9_1can_cover slice9_2can_cover))
def slice10_0can:Plan:=⟨(12582898/1048575),(783/64),2,10,10,6,11,12,0,97558747,12828660,913941394,1000000000,3526000000000,(8273775245959/1104004236850495488),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_0can_ok68 : Valid slice10_0can ∧ Priced slice10_0can :=
  tested68_sound slice10_0can (by decide +kernel) (fastPoints68 slice10_0can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_0can_cover:Covers 10 6 11 12 0 (12582898/1048575) (783/64):=
  cover_leaf slice10_0can slice10_0can_ok68.1 slice10_0can_ok68.2
def slice10_1can:Plan:=⟨(783/64),(6385/512),2,10,10,6,11,12,0,97063131,13076468,910524788,1000000000,3526000000000,(686539456739/91656426249781248),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_1can_ok68 : Valid slice10_1can ∧ Priced slice10_1can :=
  tested68_sound slice10_1can (by decide +kernel) (fastPoints68 slice10_1can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_1can_cover:Covers 10 6 11 12 0 (783/64) (6385/512):=
  cover_leaf slice10_1can slice10_1can_ok68.1 slice10_1can_ok68.2
def slice10_2can:Plan:=⟨(6385/512),(25/2),2,10,10,6,11,12,0,97001691,13107188,907133631,1000000000,3526000000000,(686360697059/91315061208907776),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_2can_ok68 : Valid slice10_2can ∧ Priced slice10_2can :=
  tested68_sound slice10_2can (by decide +kernel) (fastPoints68 slice10_2can ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_2can_cover:Covers 10 6 11 12 0 (6385/512) (25/2):=
  cover_leaf slice10_2can slice10_2can_ok68.1 slice10_2can_ok68.2
theorem cover10:Covers 10 6 11 12 0 (12582898/1048575) (25/2):= (join slice10_0can_cover (join slice10_1can_cover slice10_2can_cover))
def slice11_0can:Plan:=⟨(12582898/1048575),(783/64),2,10,10,8,10,12,1,97558747,12828660,913941394,1000000000,3526000000000,(8273775245959/1104004236850495488),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_0can_ok68 : Valid slice11_0can ∧ Priced slice11_0can :=
  tested68_sound slice11_0can (by decide +kernel) (fastPoints68 slice11_0can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_0can_cover:Covers 10 8 10 12 1 (12582898/1048575) (783/64):=
  cover_leaf slice11_0can slice11_0can_ok68.1 slice11_0can_ok68.2
def slice11_1can:Plan:=⟨(783/64),(6385/512),2,10,10,8,10,12,1,97063131,13076468,910524788,1000000000,3526000000000,(686539456739/91656426249781248),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_1can_ok68 : Valid slice11_1can ∧ Priced slice11_1can :=
  tested68_sound slice11_1can (by decide +kernel) (fastPoints68 slice11_1can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_1can_cover:Covers 10 8 10 12 1 (783/64) (6385/512):=
  cover_leaf slice11_1can slice11_1can_ok68.1 slice11_1can_ok68.2
def slice11_2can:Plan:=⟨(6385/512),(25/2),2,10,10,8,10,12,1,97001691,13107188,907133631,1000000000,3526000000000,(686360697059/91315061208907776),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_2can_ok68 : Valid slice11_2can ∧ Priced slice11_2can :=
  tested68_sound slice11_2can (by decide +kernel) (fastPoints68 slice11_2can ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_2can_cover:Covers 10 8 10 12 1 (6385/512) (25/2):=
  cover_leaf slice11_2can slice11_2can_ok68.1 slice11_2can_ok68.2
theorem cover11:Covers 10 8 10 12 1 (12582898/1048575) (25/2):= (join slice11_0can_cover (join slice11_1can_cover slice11_2can_cover))
