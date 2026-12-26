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
def slice40_0can:Plan:=⟨(13631473/1048575),(847/64),2,10,10,6,12,13,0,95474717,13877235,900762765,1000000000,3526000000000,(388868148883/51813570765127680),⟨7812500,868056,868056,0,3752241,426280805,0,0⟩⟩
private theorem slice40_0can_ok68 : Valid slice40_0can ∧ Priced slice40_0can :=
  tested68_sound slice40_0can (by decide +kernel) (fastPoints68 slice40_0can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_0can_cover:Covers 10 6 12 13 0 (13631473/1048575) (847/64):=
  cover_leaf slice40_0can slice40_0can_ok68.1 slice40_0can_ok68.2
def slice40_1can:Plan:=⟨(847/64),(861/64),2,10,10,6,12,13,0,95015965,14106611,897445036,1000000000,3526000000000,(4066848878453/542038651815591936),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_1can_ok68 : Valid slice40_1can ∧ Priced slice40_1can :=
  tested68_sound slice40_1can (by decide +kernel) (fastPoints68 slice40_1can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_1can_cover:Covers 10 6 12 13 0 (847/64) (861/64):=
  cover_leaf slice40_1can slice40_1can_ok68.1 slice40_1can_ok68.2
def slice40_2can:Plan:=⟨(861/64),(437/32),2,10,10,6,12,13,0,94589981,14319603,894151656,1000000000,3526000000000,(4059737075573/540049516900909056),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_2can_ok68 : Valid slice40_2can ∧ Priced slice40_2can :=
  tested68_sound slice40_2can (by decide +kernel) (fastPoints68 slice40_2can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_2can_cover:Covers 10 6 12 13 0 (861/64) (437/32):=
  cover_leaf slice40_2can slice40_2can_ok68.1 slice40_2can_ok68.2
def slice40_3can:Plan:=⟨(437/32),(443/32),2,10,10,6,12,13,0,94196765,14516211,890882360,1000000000,3526000000000,(8089693028561/1076149856470302720),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_3can_ok68 : Valid slice40_3can ∧ Priced slice40_3can :=
  tested68_sound slice40_3can (by decide +kernel) (fastPoints68 slice40_3can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_3can_cover:Covers 10 6 12 13 0 (437/32) (443/32):=
  cover_leaf slice40_3can slice40_3can_ok68.1 slice40_3can_ok68.2
def slice40_4can:Plan:=⟨(443/32),(449/32),2,12,10,6,12,13,0,105621311,14712818,821775067,1000000000,4278000000000,(2573070960967/248167760444522496),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_4can_ok68 : Valid slice40_4can ∧ Priced slice40_4can :=
  tested68_sound slice40_4can (by decide +kernel) (fastPoints68 slice40_4can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_4can_cover:Covers 10 6 12 13 0 (443/32) (449/32):=
  cover_leaf slice40_4can slice40_4can_ok68.1 slice40_4can_ok68.2
def slice40_5can:Plan:=⟨(449/32),(455/32),2,12,10,6,12,13,0,105228095,14909426,819012796,1000000000,4278000000000,(367000870081/35333368933515264),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_5can_ok68 : Valid slice40_5can ∧ Priced slice40_5can :=
  tested68_sound slice40_5can (by decide +kernel) (fastPoints68 slice40_5can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_5can_cover:Covers 10 6 12 13 0 (449/32) (455/32):=
  cover_leaf slice40_5can slice40_5can_ok68.1 slice40_5can_ok68.2
def slice40_6can:Plan:=⟨(455/32),(461/32),2,12,10,6,12,13,0,104834879,15106034,816269031,1000000000,4278000000000,(1137656469763/109557774777581568),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_6can_ok68 : Valid slice40_6can ∧ Priced slice40_6can :=
  tested68_sound slice40_6can (by decide +kernel) (fastPoints68 slice40_6can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_6can_cover:Covers 10 6 12 13 0 (455/32) (461/32):=
  cover_leaf slice40_6can slice40_6can_ok68.1 slice40_6can_ok68.2
def slice40_7can:Plan:=⟨(461/32),(933/64),2,12,10,6,12,13,0,104474431,15286258,816269031,1000000000,4278000000000,(1136034814211/109557774777581568),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_7can_ok68 : Valid slice40_7can ∧ Priced slice40_7can :=
  tested68_sound slice40_7can (by decide +kernel) (fastPoints68 slice40_7can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_7can_cover:Covers 10 6 12 13 0 (461/32) (933/64):=
  cover_leaf slice40_7can slice40_7can_ok68.1 slice40_7can_ok68.2
def slice40_8can:Plan:=⟨(933/64),(59/4),2,12,10,6,12,13,0,104113983,15466482,813543590,1000000000,4278000000000,(1134413158659/109191972278763520),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_8can_ok68 : Valid slice40_8can ∧ Priced slice40_8can :=
  tested68_sound slice40_8can (by decide +kernel) (fastPoints68 slice40_8can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_8can_cover:Covers 10 6 12 13 0 (933/64) (59/4):=
  cover_leaf slice40_8can slice40_8can_ok68.1 slice40_8can_ok68.2
def slice40_9can:Plan:=⟨(59/4),(477/32),2,12,10,6,12,13,0,103786303,15630322,810836287,1000000000,4278000000000,(5088010620349/489728718994931712),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_9can_ok68 : Valid slice40_9can ∧ Priced slice40_9can :=
  tested68_sound slice40_9can (by decide +kernel) (fastPoints68 slice40_9can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_9can_cover:Covers 10 6 12 13 0 (59/4) (477/32):=
  cover_leaf slice40_9can slice40_9can_ok68.1 slice40_9can_ok68.2
def slice40_10can:Plan:=⟨(477/32),(241/16),2,12,10,6,12,13,0,103458625,15794161,810836287,1000000000,4278000000000,(5081507850439/489728718994931712),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_10can_ok68 : Valid slice40_10can ∧ Priced slice40_10can :=
  tested68_sound slice40_10can (by decide +kernel) (fastPoints68 slice40_10can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_10can_cover:Covers 10 6 12 13 0 (477/32) (241/16):=
  cover_leaf slice40_10can slice40_10can_ok68.1 slice40_10can_ok68.2
def slice40_11can:Plan:=⟨(241/16),(973/64),2,12,10,6,12,13,0,103163713,15941617,808146944,1000000000,4278000000000,(5075655321799/488104410212204544),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_11can_ok68 : Valid slice40_11can ∧ Priced slice40_11can :=
  tested68_sound slice40_11can (by decide +kernel) (fastPoints68 slice40_11can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_11can_cover:Covers 10 6 12 13 0 (241/16) (973/64):=
  cover_leaf slice40_11can slice40_11can_ok68.1 slice40_11can_ok68.2
def slice40_12can:Plan:=⟨(973/64),(491/32),2,12,10,6,12,13,0,102868801,16089073,808146944,1000000000,4278000000000,(174820785971/16831186559041536),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_12can_ok68 : Valid slice40_12can ∧ Priced slice40_12can :=
  tested68_sound slice40_12can (by decide +kernel) (fastPoints68 slice40_12can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_12can_cover:Covers 10 6 12 13 0 (973/64) (491/32):=
  cover_leaf slice40_12can slice40_12can_ok68.1 slice40_12can_ok68.2
def slice40_13can:Plan:=⟨(491/32),(495/32),2,12,10,6,12,13,0,102606657,16220145,805475381,1000000000,4278000000000,(10109307879521/972981680379789312),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_13can_ok68 : Valid slice40_13can ∧ Priced slice40_13can :=
  tested68_sound slice40_13can (by decide +kernel) (fastPoints68 slice40_13can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_13can_cover:Covers 10 6 12 13 0 (491/32) (495/32):=
  cover_leaf slice40_13can slice40_13can_ok68.1 slice40_13can_ok68.2
def slice40_14can:Plan:=⟨(495/32),(997/64),2,12,10,6,12,13,0,102377281,16334833,805475381,1000000000,4278000000000,(10100396965985/972981680379789312),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_14can_ok68 : Valid slice40_14can ∧ Priced slice40_14can :=
  tested68_sound slice40_14can (by decide +kernel) (fastPoints68 slice40_14can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_14can_cover:Covers 10 6 12 13 0 (495/32) (997/64):=
  cover_leaf slice40_14can slice40_14can_ok68.1 slice40_14can_ok68.2
def slice40_15can:Plan:=⟨(997/64),(251/16),2,12,10,6,12,13,0,102147905,16449521,802821423,1000000000,4278000000000,(10091486052449/969775806463082496),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_15can_ok68 : Valid slice40_15can ∧ Priced slice40_15can :=
  tested68_sound slice40_15can (by decide +kernel) (fastPoints68 slice40_15can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_15can_cover:Covers 10 6 12 13 0 (997/64) (251/16):=
  cover_leaf slice40_15can slice40_15can_ok68.1 slice40_15can_ok68.2
def slice40_16can:Plan:=⟨(251/16),(253/16),1,10,10,6,12,13,0,80487280,16580593,924691968,1000000000,2797947365632,(292953740965/69811905962704896),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_16can_ok68 : Valid slice40_16can ∧ Priced slice40_16can :=
  tested68_sound slice40_16can (by decide +kernel) (fastPoints68 slice40_16can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_16can_cover:Covers 10 6 12 13 0 (251/16) (253/16):=
  cover_leaf slice40_16can slice40_16can_ok68.1 slice40_16can_ok68.2
def slice40_17can:Plan:=⟨(253/16),(1021/64),1,10,10,6,12,13,0,80339824,16728049,924691968,1000000000,2797947365632,(292735561381/69811905962704896),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_17can_ok68 : Valid slice40_17can ∧ Priced slice40_17can :=
  tested68_sound slice40_17can (by decide +kernel) (fastPoints68 slice40_17can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_17can_cover:Covers 10 6 12 13 0 (253/16) (1021/64):=
  cover_leaf slice40_17can slice40_17can_ok68.1 slice40_17can_ok68.2
def slice40_18can:Plan:=⟨(1021/64),(1031/64),1,10,10,6,12,13,0,80175985,16891888,921195965,1000000000,2797947365632,(18280821313/4346747910881280),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_18can_ok68 : Valid slice40_18can ∧ Priced slice40_18can :=
  tested68_sound slice40_18can (by decide +kernel) (fastPoints68 slice40_18can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_18can_cover:Covers 10 6 12 13 0 (1021/64) (1031/64):=
  cover_leaf slice40_18can slice40_18can_ok68.1 slice40_18can_ok68.2
def slice40_19can:Plan:=⟨(1031/64),(521/32),1,10,10,6,12,13,0,79995761,17072112,917726297,1000000000,2797947365632,(18264154817/4330375963213824),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_19can_ok68 : Valid slice40_19can ∧ Priced slice40_19can :=
  tested68_sound slice40_19can (by decide +kernel) (fastPoints68 slice40_19can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_19can_cover:Covers 10 6 12 13 0 (1031/64) (521/32):=
  cover_leaf slice40_19can slice40_19can_ok68.1 slice40_19can_ok68.2
def slice40_20can:Plan:=⟨(521/32),(1055/64),1,10,10,6,12,13,0,79782769,17285104,910864786,1000000000,2797947365632,(18244458049/4297999292301312),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_20can_ok68 : Valid slice40_20can ∧ Priced slice40_20can :=
  tested68_sound slice40_20can (by decide +kernel) (fastPoints68 slice40_20can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_20can_cover:Covers 10 6 12 13 0 (521/32) (1055/64):=
  cover_leaf slice40_20can slice40_20can_ok68.1 slice40_20can_ok68.2
def slice40_21can:Plan:=⟨(1055/64),(1069/64),1,10,10,6,12,13,0,79553393,17514480,907472363,1000000000,2797947365632,(4653430670695/1096189909061861376),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_21can_ok68 : Valid slice40_21can ∧ Priced slice40_21can :=
  tested68_sound slice40_21can (by decide +kernel) (fastPoints68 slice40_21can ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_21can_cover:Covers 10 6 12 13 0 (1055/64) (1069/64):=
  cover_leaf slice40_21can slice40_21can_ok68.1 slice40_21can_ok68.2
def slice40_22can:Plan:=⟨(1069/64),(543/32),1,10,10,6,12,13,0,79274865,17793008,904105116,1000000000,2797947365632,(4647017563495/1092122410884268032),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem slice40_22can_ok68 : Valid slice40_22can ∧ Priced slice40_22can :=
  tested68_sound slice40_22can (by decide +kernel) (fastPoints68 slice40_22can ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_22can_cover:Covers 10 6 12 13 0 (1069/64) (543/32):=
  cover_leaf slice40_22can slice40_22can_ok68.1 slice40_22can_ok68.2
def slice40_23can:Plan:=⟨(543/32),(80740271/4194300),0,6,10,6,12,13,0,70906559,20185068,894151656,1000000000,2036421049600,(271131856859/120011003755757568),⟨0,0,0,0,0,0,126507676,9731360⟩⟩
private theorem slice40_23can_ok68 : Valid slice40_23can ∧ Priced slice40_23can :=
  tested68_sound slice40_23can (by decide +kernel) (fastPoints68 slice40_23can ⟨0,0,0,126507676,0⟩ ⟨0,0,0,126507676,0⟩ (by decide +kernel))
theorem slice40_23can_cover:Covers 10 6 12 13 0 (543/32) (80740271/4194300):=
  cover_leaf slice40_23can slice40_23can_ok68.1 slice40_23can_ok68.2
theorem coverX40_cover:Covers 10 6 12 13 0 (13631473/1048575) (80740271/4194300):= (join (join (join (join slice40_0can_cover (join slice40_1can_cover slice40_2can_cover)) (join slice40_3can_cover (join slice40_4can_cover slice40_5can_cover))) (join (join slice40_6can_cover (join slice40_7can_cover slice40_8can_cover)) (join slice40_9can_cover (join slice40_10can_cover slice40_11can_cover)))) (join (join (join slice40_12can_cover (join slice40_13can_cover slice40_14can_cover)) (join slice40_15can_cover (join slice40_16can_cover slice40_17can_cover))) (join (join slice40_18can_cover (join slice40_19can_cover slice40_20can_cover)) (join slice40_21can_cover (join slice40_22can_cover slice40_23can_cover)))))
def slice41_0can:Plan:=⟨(661/50),(215/16),2,10,10,8,12,13,0,95048733,14090227,897445036,1000000000,3526000000000,(4067395940213/542038651815591936),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_0can_ok68 : Valid slice41_0can ∧ Priced slice41_0can :=
  tested68_sound slice41_0can (by decide +kernel) (fastPoints68 slice41_0can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_0can_cover:Covers 10 8 12 13 0 (661/50) (215/16):=
  cover_leaf slice41_0can slice41_0can_ok68.1 slice41_0can_ok68.2
def slice41_1can:Plan:=⟨(215/16),(873/64),2,10,10,8,12,13,0,94622749,14303219,894151656,1000000000,3526000000000,(4060284137333/540049516900909056),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_1can_ok68 : Valid slice41_1can ∧ Priced slice41_1can :=
  tested68_sound slice41_1can (by decide +kernel) (fastPoints68 slice41_1can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_1can_cover:Covers 10 8 12 13 0 (215/16) (873/64):=
  cover_leaf slice41_1can slice41_1can_ok68.1 slice41_1can_ok68.2
def slice41_2can:Plan:=⟨(873/64),(885/64),2,10,10,8,12,13,0,94229533,14499827,890882360,1000000000,3526000000000,(8090761871569/1076149856470302720),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_2can_ok68 : Valid slice41_2can ∧ Priced slice41_2can :=
  tested68_sound slice41_2can (by decide +kernel) (fastPoints68 slice41_2can ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_2can_cover:Covers 10 8 12 13 0 (873/64) (885/64):=
  cover_leaf slice41_2can slice41_2can_ok68.1 slice41_2can_ok68.2
def slice41_3can:Plan:=⟨(885/64),(897/64),2,10,10,8,12,13,0,93836319,14696434,887636885,1000000000,3526000000000,(269264527357/35740981798109184),⟨0,0,0,0,3752241,3752241,0,0⟩⟩
private theorem slice41_3can_ok68 : Valid slice41_3can ∧ Priced slice41_3can :=
  tested68_sound slice41_3can (by decide +kernel) (fastPoints68 slice41_3can ⟨0,0,3752241,0,3752241⟩ ⟨0,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_3can_cover:Covers 10 8 12 13 0 (885/64) (897/64):=
  cover_leaf slice41_3can slice41_3can_ok68.1 slice41_3can_ok68.2
def slice41_4can:Plan:=⟨(897/64),(909/64),2,12,10,8,12,13,0,105260863,14893042,819012796,1000000000,4278000000000,(285482758863/27481509170511872),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_4can_ok68 : Valid slice41_4can ∧ Priced slice41_4can :=
  tested68_sound slice41_4can (by decide +kernel) (fastPoints68 slice41_4can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_4can_cover:Covers 10 8 12 13 0 (897/64) (909/64):=
  cover_leaf slice41_4can slice41_4can_ok68.1 slice41_4can_ok68.2
def slice41_5can:Plan:=⟨(909/64),(921/64),2,12,10,8,12,13,0,104867647,15089650,816269031,1000000000,4278000000000,(855093319789/82168331083186176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_5can_ok68 : Valid slice41_5can ∧ Priced slice41_5can :=
  tested68_sound slice41_5can (by decide +kernel) (fastPoints68 slice41_5can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_5can_cover:Covers 10 8 12 13 0 (909/64) (921/64):=
  cover_leaf slice41_5can slice41_5can_ok68.1 slice41_5can_ok68.2
def slice41_6can:Plan:=⟨(921/64),(233/16),2,12,10,8,12,13,0,104507199,15269874,816269031,1000000000,4278000000000,(126242470827/12173086086397952),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_6can_ok68 : Valid slice41_6can ∧ Priced slice41_6can :=
  tested68_sound slice41_6can (by decide +kernel) (fastPoints68 slice41_6can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_6can_cover:Covers 10 8 12 13 0 (921/64) (233/16):=
  cover_leaf slice41_6can slice41_6can_ok68.1 slice41_6can_ok68.2
def slice41_7can:Plan:=⟨(233/16),(943/64),2,12,10,8,12,13,0,104146751,15450098,813543590,1000000000,4278000000000,(1134560581891/109191972278763520),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_7can_ok68 : Valid slice41_7can ∧ Priced slice41_7can :=
  tested68_sound slice41_7can (by decide +kernel) (fastPoints68 slice41_7can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_7can_cover:Covers 10 8 12 13 0 (233/16) (943/64):=
  cover_leaf slice41_7can slice41_7can_ok68.1 slice41_7can_ok68.2
def slice41_8can:Plan:=⟨(943/64),(239/16),1,10,10,8,12,13,0,81404783,15663090,946238207,1000000000,2705571427584,(4721529217169/1143017480613003264),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_8can_ok68 : Valid slice41_8can ∧ Priced slice41_8can :=
  tested68_sound slice41_8can (by decide +kernel) (fastPoints68 slice41_8can ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_8can_cover:Covers 10 8 12 13 0 (943/64) (239/16):=
  cover_leaf slice41_8can slice41_8can_ok68.1 slice41_8can_ok68.2
def slice41_9can:Plan:=⟨(239/16),(971/64),1,10,10,8,12,13,0,81159024,15908849,938945420,1000000000,2705571427584,(392963239367/94517340741304320),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_9can_ok68 : Valid slice41_9can ∧ Priced slice41_9can :=
  tested68_sound slice41_9can (by decide +kernel) (fastPoints68 slice41_9can ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_9can_cover:Covers 10 8 12 13 0 (239/16) (971/64):=
  cover_leaf slice41_9can slice41_9can_ok68.1 slice41_9can_ok68.2
def slice41_10can:Plan:=⟨(971/64),(989/64),1,10,10,8,12,13,0,80864112,16203761,935341020,1000000000,2705571427584,(392366202311/94154509957201920),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_10can_ok68 : Valid slice41_10can ∧ Priced slice41_10can :=
  tested68_sound slice41_10can (by decide +kernel) (fastPoints68 slice41_10can ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_10can_cover:Covers 10 8 12 13 0 (971/64) (989/64):=
  cover_leaf slice41_10can slice41_10can_ok68.1 slice41_10can_ok68.2
def slice41_11can:Plan:=⟨(989/64),(45088721/2796200),0,6,10,8,12,13,0,70906559,16908271,984470085,1000000000,1923428570112,(271131856859/132133338092666880),⟨0,0,0,0,0,0,121445106,9341932⟩⟩
private theorem slice41_11can_ok68 : Valid slice41_11can ∧ Priced slice41_11can :=
  tested68_sound slice41_11can (by decide +kernel) (fastPoints68 slice41_11can ⟨0,0,0,121445106,0⟩ ⟨0,0,0,121445106,0⟩ (by decide +kernel))
theorem slice41_11can_cover:Covers 10 8 12 13 0 (989/64) (45088721/2796200):=
  cover_leaf slice41_11can slice41_11can_ok68.1 slice41_11can_ok68.2
theorem coverX41_cover:Covers 10 8 12 13 0 (661/50) (45088721/2796200):= (join (join (join slice41_0can_cover (join slice41_1can_cover slice41_2can_cover)) (join slice41_3can_cover (join slice41_4can_cover slice41_5can_cover))) (join (join slice41_6can_cover (join slice41_7can_cover slice41_8can_cover)) (join slice41_9can_cover (join slice41_10can_cover slice41_11can_cover))))
def slice42_0can:Plan:=⟨(701/50),(141/10),2,10,12,12,13,14,0,93659371,14784908,887636885,1000000000,3526000000000,(2018041010593/268057363485818880),⟨0,0,0,0,3877315,3877315,0,0⟩⟩
private theorem slice42_0can_ok68 : Valid slice42_0can ∧ Priced slice42_0can :=
  tested68_sound slice42_0can (by decide +kernel) (fastPoints68 slice42_0can ⟨0,0,3877315,0,3877315⟩ ⟨0,0,3877315,0,3877315⟩ (by decide +kernel))
theorem slice42_0can_cover:Covers 12 12 13 14 0 (701/50) (141/10):=
  cover_leaf slice42_0can slice42_0can_ok68.1 slice42_0can_ok68.2
theorem coverX42_cover:Covers 12 12 13 14 0 (701/50) (141/10):= slice42_0can_cover
def slice43_0can:Plan:=⟨(141/10),(457/32),2,12,12,12,13,14,0,105097023,14974962,819012796,1000000000,4278000000000,(2567651133767/247333582534606848),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_0can_ok68 : Valid slice43_0can ∧ Priced slice43_0can :=
  tested68_sound slice43_0can (by decide +kernel) (fastPoints68 slice43_0can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_0can_cover:Covers 12 12 13 14 0 (141/10) (457/32):=
  cover_leaf slice43_0can slice43_0can_ok68.1 slice43_0can_ok68.2
def slice43_1can:Plan:=⟨(457/32),(463/32),2,12,12,12,13,14,0,104703807,15171570,816269031,1000000000,4278000000000,(379022258945/36519258259193856),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_1can_ok68 : Valid slice43_1can ∧ Priced slice43_1can :=
  tested68_sound slice43_1can (by decide +kernel) (fastPoints68 slice43_1can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_1can_cover:Covers 12 12 13 14 0 (457/32) (463/32):=
  cover_leaf slice43_1can slice43_1can_ok68.1 slice43_1can_ok68.2
def slice43_2can:Plan:=⟨(463/32),(937/64),2,12,12,12,13,14,0,104343359,15351794,813543590,1000000000,4278000000000,(1135445121283/109191972278763520),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_2can_ok68 : Valid slice43_2can ∧ Priced slice43_2can :=
  tested68_sound slice43_2can (by decide +kernel) (fastPoints68 slice43_2can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_2can_cover:Covers 12 12 13 14 0 (463/32) (937/64):=
  cover_leaf slice43_2can slice43_2can_ok68.1 slice43_2can_ok68.2
def slice43_3can:Plan:=⟨(937/64),(237/16),2,12,12,12,13,14,0,103982911,15532018,813543590,1000000000,4278000000000,(1133823465731/109191972278763520),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_3can_ok68 : Valid slice43_3can ∧ Priced slice43_3can :=
  tested68_sound slice43_3can (by decide +kernel) (fastPoints68 slice43_3can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_3can_cover:Covers 12 12 13 14 0 (937/64) (237/16):=
  cover_leaf slice43_3can slice43_3can_ok68.1 slice43_3can_ok68.2
def slice43_4can:Plan:=⟨(237/16),(959/64),1,10,12,12,13,14,0,81355631,15712242,942577708,1000000000,2772576918912,(4720335143057/1138595745880866816),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_4can_ok68 : Valid slice43_4can ∧ Priced slice43_4can :=
  tested68_sound slice43_4can (by decide +kernel) (fastPoints68 slice43_4can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_4can_cover:Covers 12 12 13 14 0 (237/16) (959/64):=
  cover_leaf slice43_4can slice43_4can_ok68.1 slice43_4can_ok68.2
def slice43_5can:Plan:=⟨(959/64),(243/16),1,10,12,12,13,14,0,81142640,15925233,938945420,1000000000,2772576918912,(235758042385/56710404444782592),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_5can_ok68 : Valid slice43_5can ∧ Priced slice43_5can :=
  tested68_sound slice43_5can (by decide +kernel) (fastPoints68 slice43_5can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_5can_cover:Covers 12 12 13 14 0 (959/64) (243/16):=
  cover_leaf slice43_5can slice43_5can_ok68.1 slice43_5can_ok68.2
def slice43_6can:Plan:=⟨(243/16),(247/16),1,10,12,12,13,14,0,80880496,16187377,935341020,1000000000,2772576918912,(1177198113109/282463529871605760),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_6can_ok68 : Valid slice43_6can ∧ Priced slice43_6can :=
  tested68_sound slice43_6can (by decide +kernel) (fastPoints68 slice43_6can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_6can_cover:Covers 12 12 13 14 0 (243/16) (247/16):=
  cover_leaf slice43_6can slice43_6can_ok68.1 slice43_6can_ok68.2
def slice43_7can:Plan:=⟨(247/16),(1007/64),1,10,12,12,13,14,0,80569200,16498673,928214607,1000000000,2772576918912,(97691650615/23359285433991168),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_7can_ok68 : Valid slice43_7can ∧ Priced slice43_7can :=
  tested68_sound slice43_7can (by decide +kernel) (fastPoints68 slice43_7can ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_7can_cover:Covers 12 12 13 14 0 (247/16) (1007/64):=
  cover_leaf slice43_7can slice43_7can_ok68.1 slice43_7can_ok68.2
def slice43_8can:Plan:=⟨(1007/64),(47185871/2796200),0,6,12,12,13,14,0,70906559,17694702,961168999,1000000000,1964846152960,(271131856859/129005919269814272),⟨124131945,11284723,11284723,0,0,99559295,0,7111379⟩⟩
private theorem slice43_8can_ok68 : Valid slice43_8can ∧ Priced slice43_8can :=
  tested68_sound slice43_8can (by decide +kernel) (fastPoints68 slice43_8can ⟨0,0,99559295,0,0⟩ ⟨11284723,0,99559295,0,0⟩ (by decide +kernel))
theorem slice43_8can_cover:Covers 12 12 13 14 0 (1007/64) (47185871/2796200):=
  cover_leaf slice43_8can slice43_8can_ok68.1 slice43_8can_ok68.2
theorem coverX43_cover:Covers 12 12 13 14 0 (141/10) (47185871/2796200):= (join (join (join slice43_0can_cover slice43_1can_cover) (join slice43_2can_cover slice43_3can_cover)) (join (join slice43_4can_cover slice43_5can_cover) (join slice43_6can_cover (join slice43_7can_cover slice43_8can_cover))))
