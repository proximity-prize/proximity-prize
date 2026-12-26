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
def slice36_0can:Plan:=⟨(403/50),(81/10),2,10,6,2,6,8,0,106242271,8493458,972680015,1000000000,3475000000000,(8767842871903/1174958115158753280),⟨195312501,0,43402778,0,0,0,43402778,5425348⟩⟩
private theorem slice36_0can_ok68 : Valid slice36_0can ∧ Priced slice36_0can :=
  tested68_sound slice36_0can (by decide +kernel) (fastPoints68 slice36_0can ⟨0,0,0,43402778,0⟩ ⟨43402778,0,0,6,0⟩ (by decide +kernel))
theorem slice36_0can_cover:Covers 6 2 6 8 0 (403/50) (81/10):=
  cover_leaf slice36_0can slice36_0can_ok68.1 slice36_0can_ok68.2
theorem coverX36_cover:Covers 6 2 6 8 0 (403/50) (81/10):= slice36_0can_cover
def slice37_0can:Plan:=⟨(81/10),(263/32),2,8,6,2,7,8,0,94175475,8617976,1066329808,1000000000,2827000000000,(839337140795/161010409644490752),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_0can_ok68 : Valid slice37_0can ∧ Priced slice37_0can :=
  tested68_sound slice37_0can (by decide +kernel) (fastPoints68 slice37_0can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_0can_cover:Covers 6 2 7 8 0 (81/10) (263/32):=
  cover_leaf slice37_0can slice37_0can_ok68.1 slice37_0can_ok68.2
def slice37_1can:Plan:=⟨(263/32),(533/64),2,8,6,2,7,8,0,93946099,8732664,1066329808,1000000000,2827000000000,(838401903163/161010409644490752),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_1can_ok68 : Valid slice37_1can ∧ Priced slice37_1can :=
  tested68_sound slice37_1can (by decide +kernel) (fastPoints68 slice37_1can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_1can_cover:Covers 6 2 7 8 0 (263/32) (533/64):=
  cover_leaf slice37_1can slice37_1can_ok68.1 slice37_1can_ok68.2
def slice37_2can:Plan:=⟨(533/64),(135/16),2,8,6,2,7,8,0,93716723,8847352,1061683487,1000000000,2827000000000,(279155555177/53436279555096576),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_2can_ok68 : Valid slice37_2can ∧ Priced slice37_2can :=
  tested68_sound slice37_2can (by decide +kernel) (fastPoints68 slice37_2can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_2can_cover:Covers 6 2 7 8 0 (533/64) (135/16):=
  cover_leaf slice37_2can slice37_2can_ok68.1 slice37_2can_ok68.2
def slice37_3can:Plan:=⟨(135/16),(547/64),2,8,6,2,7,8,0,93487347,8962040,1061683487,1000000000,2827000000000,(836531427899/160308838665289728),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem slice37_3can_ok68 : Valid slice37_3can ∧ Priced slice37_3can :=
  tested68_sound slice37_3can (by decide +kernel) (fastPoints68 slice37_3can ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem slice37_3can_cover:Covers 6 2 7 8 0 (135/16) (547/64):=
  cover_leaf slice37_3can slice37_3can_ok68.1 slice37_3can_ok68.2
def slice37_4can:Plan:=⟨(547/64),(277/32),2,10,6,2,7,8,0,105075731,9076728,964975612,1000000000,3521977777536,(2174505483269/291412876990611456),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_4can_ok68 : Valid slice37_4can ∧ Priced slice37_4can :=
  tested68_sound slice37_4can (by decide +kernel) (fastPoints68 slice37_4can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_4can_cover:Covers 6 2 7 8 0 (547/64) (277/32):=
  cover_leaf slice37_4can slice37_4can_ok68.1 slice37_4can_ok68.2
def slice37_5can:Plan:=⟨(277/32),(561/64),2,10,6,2,7,8,0,104846355,9191416,961168999,1000000000,3521977777536,(8667670724791/1161053273428328448),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_5can_ok68 : Valid slice37_5can ∧ Priced slice37_5can :=
  tested68_sound slice37_5can (by decide +kernel) (fastPoints68 slice37_5can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_5can_cover:Covers 6 2 7 8 0 (277/32) (561/64):=
  cover_leaf slice37_5can slice37_5can_ok68.1 slice37_5can_ok68.2
def slice37_6can:Plan:=⟨(561/64),(569/64),2,10,6,2,7,8,0,104584211,9322488,961168999,1000000000,3521977777536,(8657056252087/1161053273428328448),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_6can_ok68 : Valid slice37_6can ∧ Priced slice37_6can :=
  tested68_sound slice37_6can (by decide +kernel) (fastPoints68 slice37_6can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_6can_cover:Covers 6 2 7 8 0 (561/64) (569/64):=
  cover_leaf slice37_6can slice37_6can_ok68.1 slice37_6can_ok68.2
def slice37_7can:Plan:=⟨(569/64),(577/64),2,10,6,2,7,8,0,104322069,9453559,957392301,1000000000,3521977777536,(8646441860365/1156491175004209152),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_7can_ok68 : Valid slice37_7can ∧ Priced slice37_7can :=
  tested68_sound slice37_7can (by decide +kernel) (fastPoints68 slice37_7can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_7can_cover:Covers 6 2 7 8 0 (569/64) (577/64):=
  cover_leaf slice37_7can slice37_7can_ok68.1 slice37_7can_ok68.2
def slice37_8can:Plan:=⟨(577/64),(293/32),2,10,6,2,7,8,0,104027157,9601015,957392301,1000000000,3521977777536,(8634500578573/1156491175004209152),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_8can_ok68 : Valid slice37_8can ∧ Priced slice37_8can :=
  tested68_sound slice37_8can (by decide +kernel) (fastPoints68 slice37_8can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_8can_cover:Covers 6 2 7 8 0 (577/64) (293/32):=
  cover_leaf slice37_8can slice37_8can_ok68.1 slice37_8can_ok68.2
def slice37_9can:Plan:=⟨(293/32),(595/64),2,10,6,2,7,8,0,103732245,9748471,953645165,1000000000,3521977777536,(477898527827/63998043682242560),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem slice37_9can_ok68 : Valid slice37_9can ∧ Priced slice37_9can :=
  tested68_sound slice37_9can (by decide +kernel) (fastPoints68 slice37_9can ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem slice37_9can_cover:Covers 6 2 7 8 0 (293/32) (595/64):=
  cover_leaf slice37_9can slice37_9can_ok68.1 slice37_9can_ok68.2
def slice37_10can:Plan:=⟨(595/64),(605/64),2,10,6,2,7,8,0,103404565,9912311,953645165,1000000000,3521977777536,(477175993427/63998043682242560),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_10can_ok68 : Valid slice37_10can ∧ Priced slice37_10can :=
  tested68_sound slice37_10can (by decide +kernel) (fastPoints68 slice37_10can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_10can_cover:Covers 6 2 7 8 0 (595/64) (605/64):=
  cover_leaf slice37_10can slice37_10can_ok68.1 slice37_10can_ok68.2
def slice37_11can:Plan:=⟨(605/64),(615/64),2,10,6,2,7,8,0,103076885,10076151,949927247,1000000000,3521977777536,(476453459027/63748538428817408),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_11can_ok68 : Valid slice37_11can ∧ Priced slice37_11can :=
  tested68_sound slice37_11can (by decide +kernel) (fastPoints68 slice37_11can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_11can_cover:Covers 6 2 7 8 0 (605/64) (615/64):=
  cover_leaf slice37_11can slice37_11can_ok68.1 slice37_11can_ok68.2
def slice37_12can:Plan:=⟨(615/64),(313/32),2,10,6,2,7,8,0,102716437,10256375,946238207,1000000000,3521977777536,(2847290163353/381005826871001088),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_12can_ok68 : Valid slice37_12can ∧ Priced slice37_12can :=
  tested68_sound slice37_12can (by decide +kernel) (fastPoints68 slice37_12can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_12can_cover:Covers 6 2 7 8 0 (615/64) (313/32):=
  cover_leaf slice37_12can slice37_12can_ok68.1 slice37_12can_ok68.2
def slice37_13can:Plan:=⟨(313/32),(637/64),2,10,6,2,7,8,0,102355989,10436599,946238207,1000000000,3521977777536,(2842622541977/381005826871001088),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_13can_ok68 : Valid slice37_13can ∧ Priced slice37_13can :=
  tested68_sound slice37_13can (by decide +kernel) (fastPoints68 slice37_13can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_13can_cover:Covers 6 2 7 8 0 (313/32) (637/64):=
  cover_leaf slice37_13can slice37_13can_ok68.1 slice37_13can_ok68.2
def slice37_14can:Plan:=⟨(637/64),(81/8),2,10,6,2,7,8,0,101995543,10616822,942577708,1000000000,3521977777536,(709488736625/94882978823405568),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem slice37_14can_ok68 : Valid slice37_14can ∧ Priced slice37_14can :=
  tested68_sound slice37_14can (by decide +kernel) (fastPoints68 slice37_14can ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem slice37_14can_cover:Covers 6 2 7 8 0 (637/64) (81/8):=
  cover_leaf slice37_14can slice37_14can_ok68.1 slice37_14can_ok68.2
def slice37_15can:Plan:=⟨(81/8),(659/64),2,10,6,2,7,8,0,101635095,10797046,938945420,1000000000,3521977777792,(33126248209/4430500347248640),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_15can_ok68 : Valid slice37_15can ∧ Priced slice37_15can :=
  tested68_sound slice37_15can (by decide +kernel) (fastPoints68 slice37_15can ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_15can_cover:Covers 6 2 7 8 0 (81/8) (659/64):=
  cover_leaf slice37_15can slice37_15can_ok68.1 slice37_15can_ok68.2
def slice37_16can:Plan:=⟨(659/64),(671/64),2,10,6,2,7,8,0,101241879,10993654,938945420,1000000000,3521977777792,(6613556381/886100069449728),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_16can_ok68 : Valid slice37_16can ∧ Priced slice37_16can :=
  tested68_sound slice37_16can (by decide +kernel) (fastPoints68 slice37_16can ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_16can_cover:Covers 6 2 7 8 0 (659/64) (671/64):=
  cover_leaf slice37_16can slice37_16can_ok68.1 slice37_16can_ok68.2
def slice37_17can:Plan:=⟨(671/64),(341/32),2,10,6,2,7,8,0,100881431,11173878,935341020,1000000000,3521977777792,(33014187793/4413492654243840),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_17can_ok68 : Valid slice37_17can ∧ Priced slice37_17can :=
  tested68_sound slice37_17can (by decide +kernel) (fastPoints68 slice37_17can ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_17can_cover:Covers 6 2 7 8 0 (671/64) (341/32):=
  cover_leaf slice37_17can slice37_17can_ok68.1 slice37_17can_ok68.2
def slice37_18can:Plan:=⟨(341/32),(693/64),2,10,6,2,7,8,0,100520983,11354102,931764188,1000000000,3521977777792,(1052355292427/140691681388265472),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_18can_ok68 : Valid slice37_18can ∧ Priced slice37_18can :=
  tested68_sound slice37_18can (by decide +kernel) (fastPoints68 slice37_18can ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_18can_cover:Covers 6 2 7 8 0 (341/32) (693/64):=
  cover_leaf slice37_18can slice37_18can_ok68.1 slice37_18can_ok68.2
def slice37_19can:Plan:=⟨(693/64),(11/1),2,10,6,2,7,8,0,100160537,11534325,928214607,1000000000,3521977777792,(1050677416297/140155712603947008),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem slice37_19can_ok68 : Valid slice37_19can ∧ Priced slice37_19can :=
  tested68_sound slice37_19can (by decide +kernel) (fastPoints68 slice37_19can ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_19can_cover:Covers 6 2 7 8 0 (693/64) (11/1):=
  cover_leaf slice37_19can slice37_19can_ok68.1 slice37_19can_ok68.2
def slice37_20can:Plan:=⟨(11/1),(179/16),2,10,6,2,7,8,0,99767321,11730933,928214607,1000000000,3521977777536,(1048846995817/140155712603947008),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_20can_ok68 : Valid slice37_20can ∧ Priced slice37_20can :=
  tested68_sound slice37_20can (by decide +kernel) (fastPoints68 slice37_20can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_20can_cover:Covers 6 2 7 8 0 (11/1) (179/16):=
  cover_leaf slice37_20can slice37_20can_ok68.1 slice37_20can_ok68.2
def slice37_21can:Plan:=⟨(179/16),(91/8),2,10,6,2,7,8,0,99374105,11927541,924691968,1000000000,3521977777536,(1044692691775/139623811925409792),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_21can_ok68 : Valid slice37_21can ∧ Priced slice37_21can :=
  tested68_sound slice37_21can (by decide +kernel) (fastPoints68 slice37_21can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_21can_cover:Covers 6 2 7 8 0 (179/16) (91/8):=
  cover_leaf slice37_21can slice37_21can_ok68.1 slice37_21can_ok68.2
def slice37_22can:Plan:=⟨(91/8),(741/64),2,10,6,2,7,8,0,98948121,12140533,921195965,1000000000,3521977777536,(115861181191/15455103683133440),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_22can_ok68 : Valid slice37_22can ∧ Priced slice37_22can :=
  tested68_sound slice37_22can (by decide +kernel) (fastPoints68 slice37_22can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_22can_cover:Covers 6 2 7 8 0 (91/8) (741/64):=
  cover_leaf slice37_22can slice37_22can_ok68.1 slice37_22can_ok68.2
def slice37_23can:Plan:=⟨(741/64),(377/32),2,10,6,2,7,8,0,98522137,12353525,917726297,1000000000,3521977777536,(2077033758001/277144061645684736),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_23can_ok68 : Valid slice37_23can ∧ Priced slice37_23can :=
  tested68_sound slice37_23can (by decide +kernel) (fastPoints68 slice37_23can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_23can_cover:Covers 6 2 7 8 0 (741/64) (377/32):=
  cover_leaf slice37_23can slice37_23can_ok68.1 slice37_23can_ok68.2
def slice37_24can:Plan:=⟨(377/32),(12/1),2,10,6,2,7,8,0,98063387,12582900,914282668,1000000000,3521977777536,(8291773483879/1104416482038644736),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_24can_ok68 : Valid slice37_24can ∧ Priced slice37_24can :=
  tested68_sound slice37_24can (by decide +kernel) (fastPoints68 slice37_24can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_24can_cover:Covers 6 2 7 8 0 (377/32) (12/1):=
  cover_leaf slice37_24can slice37_24can_ok68.1 slice37_24can_ok68.2
def slice37_25can:Plan:=⟨(12/1),(391/32),2,10,6,2,7,8,0,97604635,12812276,914282668,1000000000,3521977777536,(8275411864423/1104416482038644736),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_25can_ok68 : Valid slice37_25can ∧ Priced slice37_25can :=
  tested68_sound slice37_25can (by decide +kernel) (fastPoints68 slice37_25can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_25can_cover:Covers 6 2 7 8 0 (12/1) (391/32):=
  cover_leaf slice37_25can slice37_25can_ok68.1 slice37_25can_ok68.2
def slice37_26can:Plan:=⟨(391/32),(199/16),2,10,6,2,7,8,0,97145883,13041652,910864786,1000000000,3521977777536,(686780223683/91690651569094656),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_26can_ok68 : Valid slice37_26can ∧ Priced slice37_26can :=
  tested68_sound slice37_26can (by decide +kernel) (fastPoints68 slice37_26can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_26can_cover:Covers 6 2 7 8 0 (391/32) (199/16):=
  cover_leaf slice37_26can slice37_26can_ok68.1 slice37_26can_ok68.2
def slice37_27can:Plan:=⟨(199/16),(405/32),2,10,6,2,7,8,0,96687131,13271028,907472363,1000000000,3521977777536,(685445484739/91349159088488448),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_27can_ok68 : Valid slice37_27can ∧ Priced slice37_27can :=
  tested68_sound slice37_27can (by decide +kernel) (fastPoints68 slice37_27can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_27can_cover:Covers 6 2 7 8 0 (199/16) (405/32):=
  cover_leaf slice37_27can slice37_27can_ok68.1 slice37_27can_ok68.2
def slice37_28can:Plan:=⟨(405/32),(103/8),2,10,6,2,7,8,0,96228379,13500404,904105116,1000000000,3521977777536,(2730649947431/364040803628089344),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem slice37_28can_ok68 : Valid slice37_28can ∧ Priced slice37_28can :=
  tested68_sound slice37_28can (by decide +kernel) (fastPoints68 slice37_28can ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem slice37_28can_cover:Covers 6 2 7 8 0 (405/32) (103/8):=
  cover_leaf slice37_28can slice37_28can_ok68.1 slice37_28can_ok68.2
def slice37_29can:Plan:=⟨(103/8),(839/64),1,8,6,2,7,8,0,77412830,13746163,1034634206,1000000000,2317749996544,(2038526134709/624898135981817856),⟨68359375,7595487,7595487,0,0,77256945,0,9657119⟩⟩
private theorem slice37_29can_ok68 : Valid slice37_29can ∧ Priced slice37_29can :=
  tested68_sound slice37_29can (by decide +kernel) (fastPoints68 slice37_29can ⟨0,0,77256945,0,0⟩ ⟨7595487,0,77256945,0,0⟩ (by decide +kernel))
theorem slice37_29can_cover:Covers 6 2 7 8 0 (103/8) (839/64):=
  cover_leaf slice37_29can slice37_29can_ok68.1 slice37_29can_ok68.2
def slice37_30can:Plan:=⟨(839/64),(1979/100),0,6,6,2,7,8,0,70906559,20751300,881216359,1000000000,1807199997696,(271131856859/118274857581412352),⟨101562501,11284723,11284723,0,0,156944445,0,19618056⟩⟩
private theorem slice37_30can_ok68 : Valid slice37_30can ∧ Priced slice37_30can :=
  tested68_sound slice37_30can (by decide +kernel) (fastPoints68 slice37_30can ⟨0,0,156944445,0,0⟩ ⟨11284723,0,156944445,0,0⟩ (by decide +kernel))
theorem slice37_30can_cover:Covers 6 2 7 8 0 (839/64) (1979/100):=
  cover_leaf slice37_30can slice37_30can_ok68.1 slice37_30can_ok68.2
theorem coverX37_cover:Covers 6 2 7 8 0 (81/10) (1979/100):= (join (join (join (join slice37_0can_cover (join slice37_1can_cover slice37_2can_cover)) (join (join slice37_3can_cover slice37_4can_cover) (join slice37_5can_cover slice37_6can_cover))) (join (join (join slice37_7can_cover slice37_8can_cover) (join slice37_9can_cover slice37_10can_cover)) (join (join slice37_11can_cover slice37_12can_cover) (join slice37_13can_cover slice37_14can_cover)))) (join (join (join (join slice37_15can_cover slice37_16can_cover) (join slice37_17can_cover slice37_18can_cover)) (join (join slice37_19can_cover slice37_20can_cover) (join slice37_21can_cover slice37_22can_cover))) (join (join (join slice37_23can_cover slice37_24can_cover) (join slice37_25can_cover slice37_26can_cover)) (join (join slice37_27can_cover slice37_28can_cover) (join slice37_29can_cover slice37_30can_cover)))))
