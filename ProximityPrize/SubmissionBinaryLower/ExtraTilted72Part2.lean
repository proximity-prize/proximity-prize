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
def slice46_0can:Plan:=⟨(14680048/1048575),(227/16),2,12,12,10,13,14,0,105286431,14876658,818859939,1000000000,4278000000000,(2569609138967/247287421266296832),⟨0,0,0,0,0,474435379,0,0⟩⟩
private theorem slice46_0can_ok68 : Valid slice46_0can ∧ Priced slice46_0can :=
  tested68_sound slice46_0can (by decide +kernel) (fastPoints68 slice46_0can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_0can_cover:Covers 12 10 13 14 0 (14680048/1048575) (227/16):=
  cover_leaf slice46_0can slice46_0can_ok68.1 slice46_0can_ok68.2
def slice46_1can:Plan:=⟨(227/16),(919/64),2,12,12,10,13,14,0,104925983,15056882,816116687,1000000000,4278000000000,(2565883007767/246458986902061056),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_1can_ok68 : Valid slice46_1can ∧ Priced slice46_1can :=
  tested68_sound slice46_1can (by decide +kernel) (fastPoints68 slice46_1can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_1can_cover:Covers 12 10 13 14 0 (227/16) (919/64):=
  cover_leaf slice46_1can slice46_1can_ok68.1 slice46_1can_ok68.2
def slice46_2can:Plan:=⟨(919/64),(465/32),2,12,12,10,13,14,0,104565535,15237106,816116687,1000000000,4278000000000,(1136444691107/109537327512027136),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_2can_ok68 : Valid slice46_2can ∧ Priced slice46_2can :=
  tested68_sound slice46_2can (by decide +kernel) (fastPoints68 slice46_2can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_2can_cover:Covers 12 10 13 14 0 (919/64) (465/32):=
  cover_leaf slice46_2can slice46_2can_ok68.1 slice46_2can_ok68.2
def slice46_3can:Plan:=⟨(465/32),(941/64),2,12,12,10,13,14,0,104205087,15417330,813391754,1000000000,4278000000000,(1134823035555/109171593195814912),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_3can_ok68 : Valid slice46_3can ∧ Priced slice46_3can :=
  tested68_sound slice46_3can (by decide +kernel) (fastPoints68 slice46_3can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_3can_cover:Covers 12 10 13 14 0 (465/32) (941/64):=
  cover_leaf slice46_3can slice46_3can_ok68.1 slice46_3can_ok68.2
def slice46_4can:Plan:=⟨(941/64),(951/64),2,12,12,10,13,14,0,103877407,15581170,810684957,1000000000,4278000000000,(1133348803235/108808293052317696),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_4can_ok68 : Valid slice46_4can ∧ Priced slice46_4can :=
  tested68_sound slice46_4can (by decide +kernel) (fastPoints68 slice46_4can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_4can_cover:Covers 12 10 13 14 0 (941/64) (951/64):=
  cover_leaf slice46_4can slice46_4can_ok68.1 slice46_4can_ok68.2
def slice46_5can:Plan:=⟨(951/64),(961/64),2,12,12,10,13,14,0,103549729,15745009,810684957,1000000000,4278000000000,(5083315809319/489637318735429632),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_5can_ok68 : Valid slice46_5can ∧ Priced slice46_5can :=
  tested68_sound slice46_5can (by decide +kernel) (fastPoints68 slice46_5can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_5can_cover:Covers 12 10 13 14 0 (951/64) (961/64):=
  cover_leaf slice46_5can slice46_5can_ok68.1 slice46_5can_ok68.2
def slice46_6can:Plan:=⟨(961/64),(485/32),2,12,12,10,13,14,0,103254817,15892465,807996115,1000000000,4278000000000,(5077463280679/488013312546570240),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_6can_ok68 : Valid slice46_6can ∧ Priced slice46_6can :=
  tested68_sound slice46_6can (by decide +kernel) (fastPoints68 slice46_6can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_6can_cover:Covers 12 10 13 14 0 (961/64) (485/32):=
  cover_leaf slice46_6can slice46_6can_ok68.1 slice46_6can_ok68.2
def slice46_7can:Plan:=⟨(485/32),(979/64),2,12,12,10,13,14,0,102959905,16039921,807996115,1000000000,4278000000000,(5071610752039/488013312546570240),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_7can_ok68 : Valid slice46_7can ∧ Priced slice46_7can :=
  tested68_sound slice46_7can (by decide +kernel) (fastPoints68 slice46_7can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_7can_cover:Covers 12 10 13 14 0 (485/32) (979/64):=
  cover_leaf slice46_7can slice46_7can_ok68.1 slice46_7can_ok68.2
def slice46_8can:Plan:=⟨(979/64),(987/64),2,12,12,10,13,14,0,102697761,16170993,805325051,1000000000,4278000000000,(10112847133265/972800087820337152),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_8can_ok68 : Valid slice46_8can ∧ Priced slice46_8can :=
  tested68_sound slice46_8can (by decide +kernel) (fastPoints68 slice46_8can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_8can_cover:Covers 12 10 13 14 0 (979/64) (987/64):=
  cover_leaf slice46_8can slice46_8can_ok68.1 slice46_8can_ok68.2
def slice46_9can:Plan:=⟨(987/64),(497/32),2,12,12,10,13,14,0,102468385,16285681,805325051,1000000000,4278000000000,(10103936219729/972800087820337152),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_9can_ok68 : Valid slice46_9can ∧ Priced slice46_9can :=
  tested68_sound slice46_9can (by decide +kernel) (fastPoints68 slice46_9can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_9can_cover:Covers 12 10 13 14 0 (987/64) (497/32):=
  cover_leaf slice46_9can slice46_9can_ok68.1 slice46_9can_ok68.2
def slice46_10can:Plan:=⟨(497/32),(1001/64),2,12,12,10,13,14,0,102239009,16400369,802671589,1000000000,4278000000000,(10095025306193/969594813051568128),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice46_10can_ok68 : Valid slice46_10can ∧ Priced slice46_10can :=
  tested68_sound slice46_10can (by decide +kernel) (fastPoints68 slice46_10can ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice46_10can_cover:Covers 12 10 13 14 0 (497/32) (1001/64):=
  cover_leaf slice46_10can slice46_10can_ok68.1 slice46_10can_ok68.2
def slice46_11can:Plan:=⟨(1001/64),(1009/64),1,10,12,10,13,14,0,80531232,16531441,928041370,1000000000,2796291663744,(97672924481/23354925782138880),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_11can_ok68 : Valid slice46_11can ∧ Priced slice46_11can :=
  tested68_sound slice46_11can (by decide +kernel) (fastPoints68 slice46_11can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_11can_cover:Covers 12 10 13 14 0 (1001/64) (1009/64):=
  cover_leaf slice46_11can slice46_11can_ok68.1 slice46_11can_ok68.2
def slice46_12can:Plan:=⟨(1009/64),(509/32),1,10,12,10,13,14,0,80383776,16678897,924519388,1000000000,2796291663744,(97600197953/23266292202995712),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_12can_ok68 : Valid slice46_12can ∧ Priced slice46_12can :=
  tested68_sound slice46_12can (by decide +kernel) (fastPoints68 slice46_12can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_12can_cover:Covers 12 10 13 14 0 (1009/64) (509/32):=
  cover_leaf slice46_12can slice46_12can_ok68.1 slice46_12can_ok68.2
def slice46_13can:Plan:=⟨(509/32),(257/16),1,10,12,10,13,14,0,80219937,16842736,921024038,1000000000,2796291663744,(48759695581/11589164420038656),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_13can_ok68 : Valid slice46_13can ∧ Priced slice46_13can :=
  tested68_sound slice46_13can (by decide +kernel) (fastPoints68 slice46_13can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_13can_cover:Covers 12 10 13 14 0 (509/32) (257/16):=
  cover_leaf slice46_13can slice46_13can_ok68.1 slice46_13can_ok68.2
def slice46_14can:Plan:=⟨(257/16),(65/4),1,10,12,10,13,14,0,80023329,17039344,917555018,1000000000,2796291663744,(48711211229/11545514046652416),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_14can_ok68 : Valid slice46_14can ∧ Priced slice46_14can :=
  tested68_sound slice46_14can (by decide +kernel) (fastPoints68 slice46_14can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_14can_cover:Covers 12 10 13 14 0 (257/16) (65/4):=
  cover_leaf slice46_14can slice46_14can_ok68.1 slice46_14can_ok68.2
def slice46_15can:Plan:=⟨(65/4),(1053/64),1,10,12,10,13,14,0,79810337,17252336,914112031,1000000000,2796291663744,(145976059543/34506573732642816),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_15can_ok68 : Valid slice46_15can ∧ Priced slice46_15can :=
  tested68_sound slice46_15can (by decide +kernel) (fastPoints68 slice46_15can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_15can_cover:Covers 12 10 13 14 0 (65/4) (1053/64):=
  cover_leaf slice46_15can slice46_15can_ok68.1 slice46_15can_ok68.2
def slice46_16can:Plan:=⟨(1053/64),(1067/64),1,10,12,10,13,14,0,79580961,17481712,907302997,1000000000,2796291663744,(4654065423895/1095985321784377344),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem slice46_16can_ok68 : Valid slice46_16can ∧ Priced slice46_16can :=
  tested68_sound slice46_16can (by decide +kernel) (fastPoints68 slice46_16can ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_16can_cover:Covers 12 10 13 14 0 (1053/64) (1067/64):=
  cover_leaf slice46_16can slice46_16can_ok68.1 slice46_16can_ok68.2
def slice46_17can:Plan:=⟨(1067/64),(271/16),1,10,12,10,13,14,0,79302433,17760240,903936378,1000000000,2796291660544,(4647652316695/1091918582205382656),⟨0,0,0,0,0,38230614,0,2730759⟩⟩
private theorem slice46_17can_ok68 : Valid slice46_17can ∧ Priced slice46_17can :=
  tested68_sound slice46_17can (by decide +kernel) (fastPoints68 slice46_17can ⟨0,0,38230614,0,0⟩ ⟨0,0,38230614,0,0⟩ (by decide +kernel))
theorem slice46_17can_cover:Covers 12 10 13 14 0 (1067/64) (271/16):=
  cover_leaf slice46_17can slice46_17can_ok68.1 slice46_17can_ok68.2
def slice46_18can:Plan:=⟨(271/16),(82837421/4194300),0,6,12,10,13,14,0,70902719,20709356,881051893,1000000000,2031749998720,(271124052699/118252783328559104),⟨0,0,0,0,0,107855903,0,7703994⟩⟩
private theorem slice46_18can_ok68 : Valid slice46_18can ∧ Priced slice46_18can :=
  tested68_sound slice46_18can (by decide +kernel) (fastPoints68 slice46_18can ⟨0,0,107855903,0,0⟩ ⟨0,0,107855903,0,0⟩ (by decide +kernel))
theorem slice46_18can_cover:Covers 12 10 13 14 0 (271/16) (82837421/4194300):=
  cover_leaf slice46_18can slice46_18can_ok68.1 slice46_18can_ok68.2
theorem coverX46_cover:Covers 12 10 13 14 0 (14680048/1048575) (82837421/4194300):= (join (join (join (join slice46_0can_cover slice46_1can_cover) (join slice46_2can_cover slice46_3can_cover)) (join (join slice46_4can_cover slice46_5can_cover) (join slice46_6can_cover (join slice46_7can_cover slice46_8can_cover)))) (join (join (join slice46_9can_cover slice46_10can_cover) (join slice46_11can_cover (join slice46_12can_cover slice46_13can_cover))) (join (join slice46_14can_cover slice46_15can_cover) (join slice46_16can_cover (join slice46_17can_cover slice46_18can_cover)))))
