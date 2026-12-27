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
def slice48_0can:Plan:=⟨(21/2),(1367/128),2,10,8,4,8,10,0,100819159,11198454,934991886,274176,966352896,(33004928725/4411845233344512),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem slice48_0can_ok68 : Valid slice48_0can ∧ Priced slice48_0can :=
  tested68_sound slice48_0can (by decide +kernel) (fastPoints68 slice48_0can ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem slice48_0can_cover:Covers 8 4 8 10 0 (21/2) (1367/128):=
  cover_leaf slice48_0can slice48_0can_ok68.1 slice48_0can_ok68.2
def slice48_1can:Plan:=⟨(1367/128),(695/64),2,10,8,4,8,10,0,100442327,11386870,931416388,274176,966352896,(1051989148747/140639165346742272),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem slice48_1can_ok68 : Valid slice48_1can ∧ Priced slice48_1can :=
  tested68_sound slice48_1can (by decide +kernel) (fastPoints68 slice48_1can ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem slice48_1can_cover:Covers 8 4 8 10 0 (1367/128) (695/64):=
  cover_leaf slice48_1can slice48_1can_ok68.1 slice48_1can_ok68.2
def slice48_2can:Plan:=⟨(695/64),(353/32),2,10,8,4,8,10,0,100081881,11567093,927868132,274176,966352896,(116701252513/15567044070080512),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem slice48_2can_ok68 : Valid slice48_2can ∧ Priced slice48_2can :=
  tested68_sound slice48_2can (by decide +kernel) (fastPoints68 slice48_2can ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem slice48_2can_cover:Covers 8 4 8 10 0 (695/64) (353/32):=
  cover_leaf slice48_2can slice48_2can_ok68.1 slice48_2can_ok68.2
def slice48_3can:Plan:=⟨(353/32),(359/32),2,10,8,4,8,10,0,99688665,11763701,927868132,274176,966352896,(349493617379/46701132210241536),⟨850,0,170,0,700,0,870,17⟩⟩
private theorem slice48_3can_ok68 : Valid slice48_3can ∧ Priced slice48_3can :=
  tested68_sound slice48_3can (by decide +kernel) (fastPoints68 slice48_3can ⟨0,0,0,870,700⟩ ⟨170,0,0,700,700⟩ (by decide +kernel))
theorem slice48_3can_cover:Covers 8 4 8 10 0 (353/32) (359/32):=
  cover_leaf slice48_3can slice48_3can_ok68.1 slice48_3can_ok68.2
def slice48_4can:Plan:=⟨(359/32),(1461/128),2,10,8,4,8,10,0,99279065,11968501,924346808,274176,966254976,(54961021285/7345878658449408),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem slice48_4can_ok68 : Valid slice48_4can ∧ Priced slice48_4can :=
  tested68_sound slice48_4can (by decide +kernel) (fastPoints68 slice48_4can ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem slice48_4can_cover:Covers 8 4 8 10 0 (359/32) (1461/128):=
  cover_leaf slice48_4can slice48_4can_ok68.1 slice48_4can_ok68.2
def slice48_5can:Plan:=⟨(1461/128),(1487/128),2,10,8,4,8,10,0,98853081,12181493,920852110,274176,966254976,(115813038151/15449334753525760),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem slice48_5can_ok68 : Valid slice48_5can ∧ Priced slice48_5can :=
  tested68_sound slice48_5can (by decide +kernel) (fastPoints68 slice48_5can ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem slice48_5can_cover:Covers 8 4 8 10 0 (1461/128) (1487/128):=
  cover_leaf slice48_5can slice48_5can_ok68.1 slice48_5can_ok68.2
def slice48_6can:Plan:=⟨(1487/128),(757/64),2,10,8,4,8,10,0,98410713,12402677,917383738,274176,966254976,(2076040259833/277040612291641344),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem slice48_6can_ok68 : Valid slice48_6can ∧ Priced slice48_6can :=
  tested68_sound slice48_6can (by decide +kernel) (fastPoints68 slice48_6can ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem slice48_6can_cover:Covers 8 4 8 10 0 (1487/128) (757/64):=
  cover_leaf slice48_6can slice48_6can_ok68.1 slice48_6can_ok68.2
def slice48_7can:Plan:=⟨(757/64),(771/64),2,10,8,4,8,10,0,97951963,12632052,913941394,274176,966254976,(8287799491207/1104004236850495488),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem slice48_7can_ok68 : Valid slice48_7can ∧ Priced slice48_7can :=
  tested68_sound slice48_7can (by decide +kernel) (fastPoints68 slice48_7can ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem slice48_7can_cover:Covers 8 4 8 10 0 (757/64) (771/64):=
  cover_leaf slice48_7can slice48_7can_ok68.1 slice48_7can_ok68.2
def slice48_8can:Plan:=⟨(771/64),(785/64),2,10,8,4,8,10,0,97493211,12861428,910524788,274176,966254976,(687790774499/91656426249781248),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem slice48_8can_ok68 : Valid slice48_8can ∧ Priced slice48_8can :=
  tested68_sound slice48_8can (by decide +kernel) (fastPoints68 slice48_8can ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem slice48_8can_cover:Covers 8 4 8 10 0 (771/64) (785/64):=
  cover_leaf slice48_8can slice48_8can_ok68.1 slice48_8can_ok68.2
def slice48_9can:Plan:=⟨(785/64),(799/64),2,10,8,4,8,10,0,97034459,13090804,910524788,274176,966254976,(686456035555/91656426249781248),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem slice48_9can_ok68 : Valid slice48_9can ∧ Priced slice48_9can :=
  tested68_sound slice48_9can (by decide +kernel) (fastPoints68 slice48_9can ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem slice48_9can_cover:Covers 8 4 8 10 0 (785/64) (799/64):=
  cover_leaf slice48_9can slice48_9can_ok68.1 slice48_9can_ok68.2
def slice48_10can:Plan:=⟨(799/64),(813/64),2,10,8,4,8,10,0,96575707,13320180,907133631,274176,966254976,(228373765537/30438353736302592),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem slice48_10can_ok68 : Valid slice48_10can ∧ Priced slice48_10can :=
  tested68_sound slice48_10can (by decide +kernel) (fastPoints68 slice48_10can ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem slice48_10can_cover:Covers 8 4 8 10 0 (799/64) (813/64):=
  cover_leaf slice48_10can slice48_10can_ok68.1 slice48_10can_ok68.2
def slice48_11can:Plan:=⟨(813/64),(827/64),2,10,8,4,8,10,0,96116955,13549556,903767641,274176,966254976,(129970595211/17328805630705664),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem slice48_11can_ok68 : Valid slice48_11can ∧ Priced slice48_11can :=
  tested68_sound slice48_11can (by decide +kernel) (fastPoints68 slice48_11can ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem slice48_11can_cover:Covers 8 4 8 10 0 (813/64) (827/64):=
  cover_leaf slice48_11can slice48_11can_ok68.1 slice48_11can_ok68.2
def slice48_12can:Plan:=⟨(827/64),(841/64),1,8,8,4,8,10,0,77370302,13778931,1034248009,64512,149625216,(2038062781517/624664880804265984),⟨4410,490,490,0,0,4450,0,445⟩⟩
private theorem slice48_12can_ok68 : Valid slice48_12can ∧ Priced slice48_12can :=
  tested68_sound slice48_12can (by decide +kernel) (fastPoints68 slice48_12can ⟨0,0,4450,0,0⟩ ⟨490,0,4450,0,0⟩ (by decide +kernel))
theorem slice48_12can_cover:Covers 8 4 8 10 0 (827/64) (841/64):=
  cover_leaf slice48_12can slice48_12can_ok68.1 slice48_12can_ok68.2
def slice48_13can:Plan:=⟨(841/64),(1979/100),0,6,8,4,8,10,0,70898879,20751300,880887428,8064,14599296,(271116248539/118230709209923584),⟨819,91,91,0,0,1130,0,113⟩⟩
private theorem slice48_13can_ok68 : Valid slice48_13can ∧ Priced slice48_13can :=
  tested68_sound slice48_13can (by decide +kernel) (fastPoints68 slice48_13can ⟨0,0,1130,0,0⟩ ⟨91,0,1130,0,0⟩ (by decide +kernel))
theorem slice48_13can_cover:Covers 8 4 8 10 0 (841/64) (1979/100):=
  cover_leaf slice48_13can slice48_13can_ok68.1 slice48_13can_ok68.2
theorem coverX48_cover:Covers 8 4 8 10 0 (21/2) (1979/100):= (join (join (join slice48_0can_cover (join slice48_1can_cover slice48_2can_cover)) (join (join slice48_3can_cover slice48_4can_cover) (join slice48_5can_cover slice48_6can_cover))) (join (join slice48_7can_cover (join slice48_8can_cover slice48_9can_cover)) (join (join slice48_10can_cover slice48_11can_cover) (join slice48_12can_cover slice48_13can_cover))))
