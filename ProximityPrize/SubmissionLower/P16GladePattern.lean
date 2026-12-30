import ProximityPrize.SubmissionLower.P16Hem7x8p2
import ProximityPrize.SubmissionLower.P16Shore7x8p1q7
import ProximityPrize.SubmissionLower.P16GladeYield
import ProximityPrize.SubmissionLower.P16SideTables
import ProximityPrize.SubmissionLower.P16HingeBundle
import ProximityPrize.SubmissionLower.P16BeechBills0
import ProximityPrize.SubmissionLower.P16AlderNotesS0
import ProximityPrize.SubmissionLower.P16EarlyStep7
import ProximityPrize.SubmissionLower.P16TaxChoice
import ProximityPrize.SubmissionLower.P16SloeNotesS3
import ProximityPrize.SubmissionLower.P16BevelQuartic
import ProximityPrize.SubmissionLower.P16BeckFirth
import ProximityPrize.SubmissionLower.P16RillBrook
import ProximityPrize.SubmissionLower.P16SouthTables
import ProximityPrize.SubmissionLower.P16Rill9x17p1
import ProximityPrize.SubmissionLower.P16Shore7x19p1q7
import ProximityPrize.SubmissionLower.P16Garden8x17p1q8f4
import ProximityPrize.SubmissionLower.P16PlumBills0
import ProximityPrize.SubmissionLower.P16WillowTable
import ProximityPrize.SubmissionLower.P16LinearGraph
import ProximityPrize.SubmissionLower.P16Vale6x11
import ProximityPrize.SubmissionLower.P16Fund12z1
import ProximityPrize.SubmissionLower.P16Peaks13at28
import ProximityPrize.SubmissionLower.P16Tiny7101
import ProximityPrize.SubmissionLower.P16Climb18
import ProximityPrize.SubmissionLower.P16Slateord6_19
import ProximityPrize.SubmissionLower.P16GlenPart0
import ProximityPrize.SubmissionLower.P16RiverPart14
import ProximityPrize.SubmissionLower.P16RiverPart7
import ProximityPrize.SubmissionLower.P16RiverPart9
import ProximityPrize.SubmissionLower.P16Slateord9_17
import ProximityPrize.SubmissionLower.P16CliffCompact

section PackP16GradeBase
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace PineFinal16
open ProximityPrize.Benchmark Pine71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Pine71.Raw Pine71.Tests Pine71.Contact Pine71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

def Inner : Prop :=
  ∃ (fam : Family) (D : Polynomial baseK) (S : Banner.Axis baseK)
    (R H : Form baseK), Swell.Trace embedK fam D S ∧
    Source embedK fam R extK ∧ Fits fam 132102 ∧
    PrimeCase fam (sitesK fam) R H ∧ Raw.index H ≤ 12 ∧ (Raw.index H = 12 → H.totalDegree ≤ 27)

theorem low (inside : ¬ Inner) :
    GoalPacket7101.ExcludeAt 264940000000000000 1 1030 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132102 := by omega
  let fam : Family := ⟨r,g,t,by rw [← hn];decide,hm,fun {_} hz =>
    (h.degree _ hz).trans (hd.trans (by decide)),h.inj⟩
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨D,hD,τ⟩ := Swell.exact_trace (fam:=fam) ρ h lo hi
  have hs : Fits fam 132102 := fun z hz => (h.degree z hz).trans hd
  obtain ⟨f,R,src,fit,τ',hit⟩ := entryPoint (E:=E) ρ fam hs hn.symm τ (fun src fit tr hh => Swell.closePeak src fit tr hh)
  have inlet : Inlet ρ f R E := ⟨src.seed,fit,src.table⟩
  obtain ⟨q⟩ := src.table
  obtain ⟨H,rich,cap,high,pick⟩ := src.seed.start_rank q hit
  rcases routes cap high with hg|hg|hg|hg
  · have hlo : 5 ≤ Raw.index H := by
      by_contra! hsmall
      have hb : H.totalDegree ≤ 30 := by unfold garden at hg;omega
      have hgood := inlet.beyond_four src rich (pick.short (by omega) hb) hg
      exact hsmall.not_ge hgood
    have hh : First15 f (fieldJet E ρ f) R H := ⟨rich,cap,fun h => False.elim (by omega)⟩
    obtain ⟨G,hh⟩ := settle src fit τ' hh pick ⟨hg,hlo⟩
    by_cases hp : edgePeak G.totalDegree (Raw.index G)
    · exact Swell.closePeak src fit τ' hh hp
    have hb := hh.band
    unfold core narrow at hb
    unfold edgePeak at hp
    exact inside ⟨f,D,_,R,G,τ',src,fit,hh,by omega,by omega⟩
  · exact rich.reject q src.seed (graph_sound hg)
  · exact hg.reject src fit rich
  exact hg.2.reject src fit rich pick

end PineFinal16
end
end PackP16GradeBase

section PackP16RillPlain
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Pine71.Swell
open Bevel
theorem lane5_16 : RillPlan 16 5 := by
  intro r hr hu
  exact (RillLane.plain card_River5_16_0 edge_River5_16_0)

theorem lane5_17 : RillPlan 17 5 := by
  intro r hr hu
  exact (RillLane.plain card_River5_17_0 edge_River5_17_0)

theorem lane5_18 : RillPlan 18 5 := by
  intro r hr hu
  exact (RillLane.plain card_River5_18_0 edge_River5_18_0)

theorem lane5_19 : RillPlan 19 5 := by
  intro r hr hu
  exact (RillLane.plain card_River5_19_0 edge_River5_19_0)

theorem lane6_19 : RillPlan 19 6 := by
  intro r hr hu
  exact (RillLane.plain card_River6_19_0 edge_River6_19_0)

theorem lane6_20 : RillPlan 20 6 := by
  intro r hr hu
  exact (RillLane.plain card_River6_20_0 edge_River6_20_0)

theorem lane6_21 : RillPlan 21 6 := by
  intro r hr hu
  exact (RillLane.plain card_River6_21_0 edge_River6_21_0)

theorem lane6_22 : RillPlan 22 6 := by
  intro r hr hu
  exact (RillLane.plain card_River6_22_0 edge_River6_22_0)

theorem lane7_3 : RillPlan 3 7 := by
  intro r hr hu
  exact (RillLane.plain card_Beck7_3_0 edge_Beck7_3_0)

theorem lane7_4 : RillPlan 4 7 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.join (RillLane.plain card_Firth7_4_0 edge_Firth7_4_0) (RillLane.plain card_Firth7_4_1 edge_Firth7_4_1)) (RillLane.join (RillLane.plain card_Firth7_4_2 edge_Firth7_4_2) (RillLane.plain card_Firth7_4_3 edge_Firth7_4_3))) (RillLane.join (RillLane.join (RillLane.plain card_Firth7_4_4 edge_Firth7_4_4) (RillLane.plain card_Firth7_4_5 edge_Firth7_4_5)) (RillLane.join (RillLane.plain card_Firth7_4_6 edge_Firth7_4_6) (RillLane.join (RillLane.plain card_Firth7_4_7 edge_Firth7_4_7) (RillLane.plain card_Firth7_4_8 edge_Firth7_4_8)))))

theorem lane7_5 : RillPlan 5 7 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Firth7_5_0 edge_Firth7_5_0) (RillLane.plain card_Firth7_5_1 edge_Firth7_5_1)) (RillLane.join (RillLane.plain card_Firth7_5_2 edge_Firth7_5_2) (RillLane.join (RillLane.plain card_Firth7_5_3 edge_Firth7_5_3) (RillLane.plain card_Firth7_5_4 edge_Firth7_5_4))))

theorem lane7_21 : RillPlan 21 7 := by
  intro r hr hu
  exact (RillLane.plain card_River7_21_0 edge_River7_21_0)

theorem lane7_22 : RillPlan 22 7 := by
  intro r hr hu
  exact (RillLane.plain card_River7_22_0 edge_River7_22_0)

theorem lane7_23 : RillPlan 23 7 := by
  intro r hr hu
  exact (RillLane.plain card_River7_23_0 edge_River7_23_0)

theorem lane7_24 : RillPlan 24 7 := by
  intro r hr hu
  exact (RillLane.plain card_River7_24_0 edge_River7_24_0)

theorem lane7_25 : RillPlan 25 7 := by
  intro r hr hu
  exact (RillLane.plain card_River7_25_0 edge_River7_25_0)

theorem lane8_3 : RillPlan 3 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_3_0 edge_River8_3_0)

theorem lane8_4 : RillPlan 4 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_4_0 edge_River8_4_0)

theorem lane8_5 : RillPlan 5 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_5_0 edge_River8_5_0)

theorem lane8_6 : RillPlan 6 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_6_0 edge_River8_6_0)

theorem lane8_7 : RillPlan 7 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.join (RillLane.plain card_Firth8_7_0 edge_Firth8_7_0) (RillLane.plain card_Firth8_7_1 edge_Firth8_7_1)) (RillLane.join (RillLane.plain card_Firth8_7_2 edge_Firth8_7_2) (RillLane.plain card_Firth8_7_3 edge_Firth8_7_3))) (RillLane.join (RillLane.join (RillLane.plain card_Firth8_7_4 edge_Firth8_7_4) (RillLane.plain card_Firth8_7_5 edge_Firth8_7_5)) (RillLane.join (RillLane.plain card_Firth8_7_6 edge_Firth8_7_6) (RillLane.join (RillLane.plain card_Firth8_7_7 edge_Firth8_7_7) (RillLane.plain card_Firth8_7_8 edge_Firth8_7_8)))))

theorem lane8_8 : RillPlan 8 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.join (RillLane.plain card_Firth8_8_0 edge_Firth8_8_0) (RillLane.plain card_Firth8_8_1 edge_Firth8_8_1)) (RillLane.join (RillLane.plain card_Firth8_8_2 edge_Firth8_8_2) (RillLane.plain card_Firth8_8_3 edge_Firth8_8_3))) (RillLane.join (RillLane.join (RillLane.plain card_Firth8_8_4 edge_Firth8_8_4) (RillLane.plain card_Firth8_8_5 edge_Firth8_8_5)) (RillLane.join (RillLane.plain card_Firth8_8_6 edge_Firth8_8_6) (RillLane.join (RillLane.plain card_Firth8_8_7 edge_Firth8_8_7) (RillLane.plain card_Firth8_8_8 edge_Firth8_8_8)))))

theorem lane8_9 : RillPlan 9 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck8_9_0 edge_Beck8_9_0) (RillLane.plain card_Beck8_9_1 edge_Beck8_9_1))

theorem lane8_10 : RillPlan 10 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Firth8_10_0 edge_Firth8_10_0) (RillLane.join (RillLane.plain card_Firth8_10_1 edge_Firth8_10_1) (RillLane.plain card_Firth8_10_2 edge_Firth8_10_2)))

theorem lane8_11 : RillPlan 11 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Firth8_11_0 edge_Firth8_11_0) (RillLane.plain card_Firth8_11_1 edge_Firth8_11_1)) (RillLane.join (RillLane.plain card_Firth8_11_2 edge_Firth8_11_2) (RillLane.join (RillLane.plain card_Firth8_11_3 edge_Firth8_11_3) (RillLane.plain card_Firth8_11_4 edge_Firth8_11_4))))

theorem lane8_21 : RillPlan 21 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck8_21_0 edge_Beck8_21_0) (RillLane.join (RillLane.plain card_Beck8_21_1 edge_Beck8_21_1) (RillLane.plain card_Beck8_21_2 edge_Beck8_21_2)))

theorem lane8_22 : RillPlan 22 8 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Beck8_22_0 edge_Beck8_22_0) (RillLane.plain card_Beck8_22_1 edge_Beck8_22_1)) (RillLane.join (RillLane.plain card_Beck8_22_2 edge_Beck8_22_2) (RillLane.plain card_Beck8_22_3 edge_Beck8_22_3)))

theorem lane8_23 : RillPlan 23 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_23_0 edge_River8_23_0)

theorem lane8_24 : RillPlan 24 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_24_0 edge_River8_24_0)

theorem lane8_25 : RillPlan 25 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_25_0 edge_River8_25_0)

theorem lane8_26 : RillPlan 26 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_26_0 edge_River8_26_0)

theorem lane8_27 : RillPlan 27 8 := by
  intro r hr hu
  exact (RillLane.plain card_River8_27_0 edge_River8_27_0)

theorem lane9_3 : RillPlan 3 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_3_0 edge_River9_3_0)

theorem lane9_4 : RillPlan 4 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_4_0 edge_River9_4_0)

theorem lane9_5 : RillPlan 5 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_5_0 edge_River9_5_0)

theorem lane9_6 : RillPlan 6 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_6_0 edge_River9_6_0)

theorem lane9_7 : RillPlan 7 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_7_0 edge_River9_7_0)

theorem lane9_8 : RillPlan 8 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_8_0 edge_River9_8_0)

theorem lane9_9 : RillPlan 9 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_9_0 edge_River9_9_0)

theorem lane9_10 : RillPlan 10 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_10_0 edge_River9_10_0)

theorem lane9_11 : RillPlan 11 9 := by
  intro r hr hu
  exact (RillLane.plain card_Beck9_11_0 edge_Beck9_11_0)

theorem lane9_12 : RillPlan 12 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_12_0 edge_River9_12_0)

theorem lane9_13 : RillPlan 13 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River9_13_0 edge_River9_13_0) (RillLane.plain card_River9_13_1 edge_River9_13_1))

theorem lane9_14 : RillPlan 14 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River9_14_0 edge_River9_14_0) (RillLane.plain card_River9_14_1 edge_River9_14_1))

theorem lane9_15 : RillPlan 15 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck9_15_0 edge_Beck9_15_0) (RillLane.join (RillLane.plain card_Beck9_15_1 edge_Beck9_15_1) (RillLane.plain card_Beck9_15_2 edge_Beck9_15_2)))

theorem lane9_16 : RillPlan 16 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck9_16_0 edge_Beck9_16_0) (RillLane.join (RillLane.plain card_Beck9_16_1 edge_Beck9_16_1) (RillLane.plain card_Beck9_16_2 edge_Beck9_16_2)))

theorem lane9_22 : RillPlan 22 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Glen9_22_0 edge_Glen9_22_0) (RillLane.plain card_Glen9_22_1 edge_Glen9_22_1)) (RillLane.join (RillLane.plain card_Glen9_22_2 edge_Glen9_22_2) (RillLane.plain card_Glen9_22_3 edge_Glen9_22_3)))

theorem lane9_23 : RillPlan 23 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Glen9_23_0 edge_Glen9_23_0) (RillLane.plain card_Glen9_23_1 edge_Glen9_23_1)) (RillLane.join (RillLane.plain card_Glen9_23_2 edge_Glen9_23_2) (RillLane.plain card_Glen9_23_3 edge_Glen9_23_3)))

theorem lane9_24 : RillPlan 24 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River9_24_0 edge_River9_24_0) (RillLane.plain card_River9_24_1 edge_River9_24_1))

theorem lane9_25 : RillPlan 25 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River9_25_0 edge_River9_25_0) (RillLane.plain card_River9_25_1 edge_River9_25_1))

theorem lane9_26 : RillPlan 26 9 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River9_26_0 edge_River9_26_0) (RillLane.plain card_River9_26_1 edge_River9_26_1))

theorem lane9_27 : RillPlan 27 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_27_0 edge_River9_27_0)

theorem lane9_28 : RillPlan 28 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_28_0 edge_River9_28_0)

theorem lane9_29 : RillPlan 29 9 := by
  intro r hr hu
  exact (RillLane.plain card_River9_29_0 edge_River9_29_0)

theorem lane10_4 : RillPlan 4 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_4_0 edge_River10_4_0)

theorem lane10_5 : RillPlan 5 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_5_0 edge_River10_5_0)

theorem lane10_6 : RillPlan 6 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_6_0 edge_River10_6_0)

theorem lane10_7 : RillPlan 7 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_7_0 edge_River10_7_0)

theorem lane10_8 : RillPlan 8 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_8_0 edge_River10_8_0)

theorem lane10_9 : RillPlan 9 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_9_0 edge_River10_9_0)

theorem lane10_10 : RillPlan 10 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_10_0 edge_River10_10_0)

theorem lane10_11 : RillPlan 11 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_11_0 edge_River10_11_0)

theorem lane10_12 : RillPlan 12 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_12_0 edge_River10_12_0)

theorem lane10_13 : RillPlan 13 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_13_0 edge_River10_13_0)

theorem lane10_14 : RillPlan 14 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_14_0 edge_River10_14_0)

theorem lane10_15 : RillPlan 15 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_15_0 edge_River10_15_0)

theorem lane10_16 : RillPlan 16 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_16_0 edge_River10_16_0) (RillLane.plain card_River10_16_1 edge_River10_16_1))

theorem lane10_17 : RillPlan 17 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_17_0 edge_River10_17_0) (RillLane.plain card_River10_17_1 edge_River10_17_1))

theorem lane10_18 : RillPlan 18 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_18_0 edge_River10_18_0) (RillLane.plain card_River10_18_1 edge_River10_18_1))

theorem lane10_19 : RillPlan 19 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_19_0 edge_River10_19_0) (RillLane.plain card_River10_19_1 edge_River10_19_1))

theorem lane10_20 : RillPlan 20 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_20_0 edge_River10_20_0) (RillLane.plain card_River10_20_1 edge_River10_20_1))

theorem lane10_21 : RillPlan 21 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_21_0 edge_River10_21_0) (RillLane.plain card_River10_21_1 edge_River10_21_1))

theorem lane10_22 : RillPlan 22 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_22_0 edge_River10_22_0) (RillLane.plain card_River10_22_1 edge_River10_22_1))

theorem lane10_23 : RillPlan 23 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_23_0 edge_River10_23_0) (RillLane.plain card_River10_23_1 edge_River10_23_1))

theorem lane10_24 : RillPlan 24 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck10_24_0 edge_Beck10_24_0) (RillLane.join (RillLane.plain card_Beck10_24_1 edge_Beck10_24_1) (RillLane.plain card_Beck10_24_2 edge_Beck10_24_2)))

theorem lane10_25 : RillPlan 25 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_25_0 edge_River10_25_0) (RillLane.plain card_River10_25_1 edge_River10_25_1))

theorem lane10_26 : RillPlan 26 10 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River10_26_0 edge_River10_26_0) (RillLane.plain card_River10_26_1 edge_River10_26_1))

theorem lane10_27 : RillPlan 27 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_27_0 edge_River10_27_0)

theorem lane10_28 : RillPlan 28 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_28_0 edge_River10_28_0)

theorem lane10_29 : RillPlan 29 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_29_0 edge_River10_29_0)

theorem lane10_30 : RillPlan 30 10 := by
  intro r hr hu
  exact (RillLane.plain card_River10_30_0 edge_River10_30_0)

theorem lane11_4 : RillPlan 4 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_4_0 edge_River11_4_0)

theorem lane11_5 : RillPlan 5 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_5_0 edge_River11_5_0)

theorem lane11_6 : RillPlan 6 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_6_0 edge_River11_6_0)

theorem lane11_7 : RillPlan 7 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_7_0 edge_River11_7_0)

theorem lane11_8 : RillPlan 8 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_8_0 edge_River11_8_0)

theorem lane11_9 : RillPlan 9 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_9_0 edge_River11_9_0)

theorem lane11_10 : RillPlan 10 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_10_0 edge_River11_10_0)

theorem lane11_11 : RillPlan 11 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_11_0 edge_River11_11_0)

theorem lane11_12 : RillPlan 12 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_12_0 edge_River11_12_0)

theorem lane11_13 : RillPlan 13 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_13_0 edge_River11_13_0)

theorem lane11_14 : RillPlan 14 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_14_0 edge_River11_14_0)

theorem lane11_15 : RillPlan 15 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_15_0 edge_River11_15_0) (RillLane.plain card_River11_15_1 edge_River11_15_1))

theorem lane11_16 : RillPlan 16 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_16_0 edge_River11_16_0)

theorem lane11_17 : RillPlan 17 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_17_0 edge_River11_17_0) (RillLane.plain card_River11_17_1 edge_River11_17_1))

theorem lane11_18 : RillPlan 18 11 := by
  intro r hr hu
  exact (RillLane.plain card_River11_18_0 edge_River11_18_0)

theorem lane11_19 : RillPlan 19 11 := by
  intro r hr hu
  exact (RillLane.plain card_Beck11_19_0 edge_Beck11_19_0)

theorem lane11_20 : RillPlan 20 11 := by
  intro r hr hu
  exact (RillLane.plain card_Beck11_20_0 edge_Beck11_20_0)

theorem lane11_21 : RillPlan 21 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_21_0 edge_River11_21_0) (RillLane.plain card_River11_21_1 edge_River11_21_1))

theorem lane11_22 : RillPlan 22 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_22_0 edge_River11_22_0) (RillLane.plain card_River11_22_1 edge_River11_22_1))

theorem lane11_23 : RillPlan 23 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_23_0 edge_River11_23_0) (RillLane.plain card_River11_23_1 edge_River11_23_1))

theorem lane11_24 : RillPlan 24 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_24_0 edge_River11_24_0) (RillLane.plain card_River11_24_1 edge_River11_24_1))

theorem lane11_25 : RillPlan 25 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_25_0 edge_River11_25_0) (RillLane.plain card_River11_25_1 edge_River11_25_1))

theorem lane11_26 : RillPlan 26 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_26_0 edge_River11_26_0) (RillLane.plain card_River11_26_1 edge_River11_26_1))

theorem lane11_27 : RillPlan 27 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_27_0 edge_River11_27_0) (RillLane.plain card_River11_27_1 edge_River11_27_1))

theorem lane11_28 : RillPlan 28 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_28_0 edge_River11_28_0) (RillLane.plain card_River11_28_1 edge_River11_28_1))

theorem lane11_29 : RillPlan 29 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_29_0 edge_River11_29_0) (RillLane.plain card_River11_29_1 edge_River11_29_1))

theorem lane11_30 : RillPlan 30 11 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River11_30_0 edge_River11_30_0) (RillLane.plain card_River11_30_1 edge_River11_30_1))

theorem lane12_4 : RillPlan 4 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_4_0 edge_River12_4_0)

theorem lane12_5 : RillPlan 5 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_5_0 edge_River12_5_0)

theorem lane12_6 : RillPlan 6 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_6_0 edge_River12_6_0) (RillLane.plain card_River12_6_1 edge_River12_6_1))

theorem lane12_7 : RillPlan 7 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_7_0 edge_River12_7_0) (RillLane.plain card_River12_7_1 edge_River12_7_1))

theorem lane12_8 : RillPlan 8 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_8_0 edge_River12_8_0)

theorem lane12_9 : RillPlan 9 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_9_0 edge_River12_9_0) (RillLane.plain card_River12_9_1 edge_River12_9_1))

theorem lane12_10 : RillPlan 10 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_10_0 edge_River12_10_0) (RillLane.plain card_River12_10_1 edge_River12_10_1))

theorem lane12_11 : RillPlan 11 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_11_0 edge_River12_11_0)

theorem lane12_12 : RillPlan 12 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_12_0 edge_River12_12_0)

theorem lane12_13 : RillPlan 13 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_13_0 edge_River12_13_0)

theorem lane12_14 : RillPlan 14 12 := by
  intro r hr hu
  exact (RillLane.plain card_River12_14_0 edge_River12_14_0)

theorem lane12_15 : RillPlan 15 12 := by
  intro r hr hu
  exact (RillLane.plain card_Beck12_15_0 edge_Beck12_15_0)

theorem lane12_16 : RillPlan 16 12 := by
  intro r hr hu
  exact (RillLane.plain card_Glen12_16_0 edge_Glen12_16_0)

theorem lane12_17 : RillPlan 17 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_17_0 edge_River12_17_0) (RillLane.plain card_River12_17_1 edge_River12_17_1))

theorem lane12_18 : RillPlan 18 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_18_0 edge_River12_18_0) (RillLane.plain card_River12_18_1 edge_River12_18_1))

theorem lane12_19 : RillPlan 19 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_19_0 edge_River12_19_0) (RillLane.plain card_River12_19_1 edge_River12_19_1))

theorem lane12_20 : RillPlan 20 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_River12_20_0 edge_River12_20_0) (RillLane.plain card_River12_20_1 edge_River12_20_1))

theorem lane12_21 : RillPlan 21 12 := by
  intro r hr hu
  exact (RillLane.plain card_Glen12_21_0 edge_Glen12_21_0)

theorem lane12_22 : RillPlan 22 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck12_22_0 edge_Beck12_22_0) (RillLane.plain card_Beck12_22_1 edge_Beck12_22_1))

theorem lane12_23 : RillPlan 23 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.plain card_Beck12_23_0 edge_Beck12_23_0) (RillLane.plain card_Beck12_23_1 edge_Beck12_23_1)) (RillLane.join (RillLane.plain card_Beck12_23_2 edge_Beck12_23_2) (RillLane.plain card_Beck12_23_3 edge_Beck12_23_3)))

theorem lane12_24 : RillPlan 24 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.plain card_Beck12_24_0 edge_Beck12_24_0) (RillLane.join (RillLane.plain card_Beck12_24_1 edge_Beck12_24_1) (RillLane.plain card_Beck12_24_2 edge_Beck12_24_2)))

theorem lane12_25 : RillPlan 25 12 := by
  intro r hr hu
  exact (RillLane.join (RillLane.join (RillLane.join (RillLane.plain card_Firth12_25_0 edge_Firth12_25_0) (RillLane.plain card_Firth12_25_1 edge_Firth12_25_1)) (RillLane.join (RillLane.plain card_Firth12_25_2 edge_Firth12_25_2) (RillLane.join (RillLane.plain card_Firth12_25_3 edge_Firth12_25_3) (RillLane.plain card_Firth12_25_4 edge_Firth12_25_4)))) (RillLane.join (RillLane.join (RillLane.plain card_Firth12_25_5 edge_Firth12_25_5) (RillLane.join (RillLane.plain card_Firth12_25_6 edge_Firth12_25_6) (RillLane.plain card_Firth12_25_7 edge_Firth12_25_7))) (RillLane.join (RillLane.plain card_Firth12_25_8 edge_Firth12_25_8) (RillLane.join (RillLane.plain card_Firth12_25_9 edge_Firth12_25_9) (RillLane.plain card_Firth12_25_10 edge_Firth12_25_10)))))

end Pine71.Swell
end PackP16RillPlain

section PackP16HemlockNorth
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Pine71.Swell
open Bevel
theorem lane7_6 : HemlockPlan 6 7 := by
  intro r f q hr hb hq hu hf hp he hx
  have h : r ≤ 2 := by omega
  interval_cases r
  · exact HemlockLane.lift (ShoreLane.join (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x6p1q7k0 edge_Shore7x6p1q7k0 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x6p1q7k1 edge_Shore7x6p1q7k1 (by omega) (by decide +kernel) (by omega))) (ShoreLane.join (ShoreLane.line card_Shore7x6p1q7k2 edge_Shore7x6p1q7k2 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x6p1q7k3 edge_Shore7x6p1q7k3 (by omega) (by decide +kernel) (by omega)))) (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x6p1q7k4 edge_Shore7x6p1q7k4 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x6p1q7k5 edge_Shore7x6p1q7k5 (by omega) (by decide +kernel) (by omega))) (ShoreLane.join (ShoreLane.line card_Shore7x6p1q7k6 edge_Shore7x6p1q7k6 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x6p1q7k7 edge_Shore7x6p1q7k7 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x6p1q7k8 edge_Shore7x6p1q7k8 (by omega) (by decide +kernel) (by omega))))))
  · have hbnd : 2≤f ∧ f≤3 := by omega
    obtain ⟨hl,hh⟩ := hbnd
    interval_cases f
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p2k0 Hemlock.passHem7x6p2k0 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p2k1 Hemlock.passHem7x6p2k1 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p2k2 Hemlock.passHem7x6p2k2 (by omega)))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p2k3 Hemlock.passHem7x6p2k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p2k4 Hemlock.passHem7x6p2k4 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p2k5 Hemlock.passHem7x6p2k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p2k6 Hemlock.passHem7x6p2k6 (by omega)))))
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p3k0 Hemlock.passHem7x6p3k0 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p3k1 Hemlock.passHem7x6p3k1 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p3k2 Hemlock.passHem7x6p3k2 (by omega)))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p3k3 Hemlock.passHem7x6p3k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p3k4 Hemlock.passHem7x6p3k4 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p3k5 Hemlock.passHem7x6p3k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p3k6 Hemlock.passHem7x6p3k6 (by omega)))))
theorem lane7_7 : HemlockPlan 7 7 := by
  intro r f q hr hb hq hu hf hp he hx
  have h : r ≤ 2 := by omega
  interval_cases r
  · exact HemlockLane.lift (ShoreLane.join (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k0 edge_Shore7x7p1q7k0 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k1 edge_Shore7x7p1q7k1 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x7p1q7k2 edge_Shore7x7p1q7k2 (by omega) (by decide +kernel) (by omega)))) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k3 edge_Shore7x7p1q7k3 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k4 edge_Shore7x7p1q7k4 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x7p1q7k5 edge_Shore7x7p1q7k5 (by omega) (by decide +kernel) (by omega))))) (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k6 edge_Shore7x7p1q7k6 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k7 edge_Shore7x7p1q7k7 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x7p1q7k8 edge_Shore7x7p1q7k8 (by omega) (by decide +kernel) (by omega)))) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k9 edge_Shore7x7p1q7k9 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k10 edge_Shore7x7p1q7k10 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x7p1q7k11 edge_Shore7x7p1q7k11 (by omega) (by decide +kernel) (by omega))))))
  · have hbnd : 2≤f ∧ f≤3 := by omega
    obtain ⟨hl,hh⟩ := hbnd
    interval_cases f
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k0 Hemlock.passHem7x7p2k0 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p2k1 Hemlock.passHem7x7p2k1 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k2 Hemlock.passHem7x7p2k2 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k3 Hemlock.passHem7x7p2k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p2k4 Hemlock.passHem7x7p2k4 (by omega))))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k5 Hemlock.passHem7x7p2k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p2k6 Hemlock.passHem7x7p2k6 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k7 Hemlock.passHem7x7p2k7 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k8 Hemlock.passHem7x7p2k8 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p2k9 Hemlock.passHem7x7p2k9 (by omega))))))
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k0 Hemlock.passHem7x7p3k0 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p3k1 Hemlock.passHem7x7p3k1 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k2 Hemlock.passHem7x7p3k2 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k3 Hemlock.passHem7x7p3k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p3k4 Hemlock.passHem7x7p3k4 (by omega))))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k5 Hemlock.passHem7x7p3k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p3k6 Hemlock.passHem7x7p3k6 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k7 Hemlock.passHem7x7p3k7 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k8 Hemlock.passHem7x7p3k8 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p3k9 Hemlock.passHem7x7p3k9 (by omega))))))
theorem lane7_8 : HemlockPlan 8 7 := by
  intro r f q hr hb hq hu hf hp he hx
  refine HemlockLane.join ?_ (HemlockLane.lift (ShoreLane.lift (BrookLane.lift (RillLane.plain card_Rill7x8p0k0 edge_Rill7x8p0k0))))
  have h : r ≤ 2 := by omega
  interval_cases r
  · exact HemlockLane.lift (ShoreLane.join (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x8p1q7k0 edge_Shore7x8p1q7k0 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x8p1q7k1 edge_Shore7x8p1q7k1 (by omega) (by decide +kernel) (by omega))) (ShoreLane.join (ShoreLane.line card_Shore7x8p1q7k2 edge_Shore7x8p1q7k2 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x8p1q7k3 edge_Shore7x8p1q7k3 (by omega) (by decide +kernel) (by omega)))) (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x8p1q7k4 edge_Shore7x8p1q7k4 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x8p1q7k5 edge_Shore7x8p1q7k5 (by omega) (by decide +kernel) (by omega))) (ShoreLane.join (ShoreLane.line card_Shore7x8p1q7k6 edge_Shore7x8p1q7k6 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x8p1q7k7 edge_Shore7x8p1q7k7 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x8p1q7k8 edge_Shore7x8p1q7k8 (by omega) (by decide +kernel) (by omega))))))
  · have hbnd : 2≤f ∧ f≤3 := by omega
    obtain ⟨hl,hh⟩ := hbnd
    interval_cases f
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p2k0 Hemlock.passHem7x8p2k0 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p2k1 Hemlock.passHem7x8p2k1 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p2k2 Hemlock.passHem7x8p2k2 (by omega)))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p2k3 Hemlock.passHem7x8p2k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p2k4 Hemlock.passHem7x8p2k4 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p2k5 Hemlock.passHem7x8p2k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p2k6 Hemlock.passHem7x8p2k6 (by omega)))))
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p3k0 Hemlock.passHem7x8p3k0 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p3k1 Hemlock.passHem7x8p3k1 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p3k2 Hemlock.passHem7x8p3k2 (by omega)))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p3k3 Hemlock.passHem7x8p3k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p3k4 Hemlock.passHem7x8p3k4 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p3k5 Hemlock.passHem7x8p3k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p3k6 Hemlock.passHem7x8p3k6 (by omega)))))
end Pine71.Swell
end PackP16HemlockNorth

section PackP16BeechNotesS2
set_option linter.all false
set_option Elab.async false

section UnitBeechNotesS2
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
def beechCellS23 : List Packet := [
  ⟨75000,29250,138750,1536984823269836416340,549,[⟨68741,645,3715062,1296113460960942722⟩,⟨68594,621,3818088,1311911339256674829⟩,⟨68975,622,3920939,1328761807572901569⟩,⟨69106,612,4023781,1345341196483032432⟩,⟨69484,613,4126933,1362283381837506988⟩,⟨69623,604,4229999,1378896763845227183⟩,⟨69775,596,4332718,1395560826964818282⟩,⟨70120,596,4435769,1412382306991536656⟩,⟨70233,587,4538657,1429008984953148986⟩,⟨70599,588,4641680,1445888056799940882⟩,⟨70697,579,4744570,1462479621168941430⟩,⟨71060,580,4847736,1479433710343480799⟩,⟨71171,572,4950623,1496018995875297811⟩,⟨71273,564,5053582,1512695359329093628⟩,⟨71599,564,5156474,1529499725391524564⟩,⟨71688,556,5259706,1546181587784105594⟩,⟨72039,557,5362367,1563016487629087104⟩,⟨72114,549,5465370,1579634449942310753⟩,⟨72304,550,5516856,1588081639962773754⟩],5516857⟩,
  ⟨75000,29250,138750,1539302010397896272852,541,[⟨72180,541,5568451,1596351074363025737⟩,⟨72557,543,5671387,1613162430760968513⟩],5671388⟩,
  ⟨75000,29250,138750,1584915392965457295024,427,[⟨72455,535,5722805,1621451937332824056⟩,⟨72610,535,5774372,1629819154691626888⟩,⟨72798,536,5825961,1638258375336468199⟩,⟨72886,534,5877249,1646636167012025181⟩,⟨72840,528,5928939,1654936013880264039⟩,⟨73026,529,5980245,1663307702658147371⟩,⟨73179,529,6031723,1671727372270022396⟩,⟨73057,521,6083210,1680019489264000292⟩,⟨73243,522,6134908,1688422955192450833⟩,⟨73429,523,6186408,1696851294887163466⟩,⟨73509,521,6237621,1705215129274730923⟩,⟨73482,516,6289091,1713497597362404292⟩,⟨73632,516,6340829,1721912526226352277⟩,⟨73817,517,6392184,1730335146967090667⟩,⟨73675,509,6443543,1738590051961741500⟩,⟨73859,510,6495052,1746980831687269216⟩,⟨74007,510,6546700,1755407748294476077⟩,⟨71061,427,6597988,1762558777148698936⟩],6597989⟩]
theorem beechCellS23_ok : sequenceOK 25 12 3276775 beechCellS23 = true := by decide +kernel
theorem owed8_17_160000_4_8_6083 : JointPlan 17 8 160000000000000000 8 4 24332000000000000 :=
  packetPrice (x:=159779922929) (y:=24320428676) (os:=[⟨⟨11116624,17131092,23810652,30498622,37189656,43882126⟩,⟨6082499,8605055,11470442,14651077,17997574,21344491⟩⟩,⟨⟨11116624,17186281,23865686,30553579,37244566,43937004⟩,⟨6082499,8605055,11470442,14669720,18016205,21363115⟩⟩,⟨⟨11563617,18196926,24873760,31560320,38250498,44942395⟩,⟨6082499,8605055,11666236,15011280,18357535,21704308⟩⟩]) beechCellS23_ok (by decide +kernel) (by decide +kernel)

def beechCellS22 : List Packet := [
  ⟨75000,29250,138750,1510160479375924650899,604,[⟨68384,652,3577039,1273578004882944326⟩,⟨68699,632,3780290,1306011483660661632⟩,⟨68839,622,3881800,1322331273841038518⟩,⟨68967,612,3983131,1338712226746261331⟩,⟨69339,613,4084607,1355307954000002806⟩,⟨69475,604,4186159,1371730268296745461⟩,⟨69820,604,4287848,1388378362584823310⟩],4287849⟩,
  ⟨75000,29250,138750,1530449223407483474269,528,[⟨69940,595,4389215,1404728233167591460⟩,⟨70305,596,4490809,1421420162553007415⟩,⟨70437,588,4592411,1437806324137387416⟩,⟨70533,579,4693921,1454226151583691017⟩,⟨70890,580,4795333,1470805080526198715⟩,⟨70972,571,4897092,1487241088400910431⟩,⟨71325,572,4998321,1503834468439827525⟩,⟨71421,564,5100062,1520251426178889125⟩,⟨71772,565,5201554,1536925797819813561⟩,⟨71854,557,5303011,1553264807290499929⟩,⟨71927,549,5404501,1569705323079378092⟩,⟨72272,550,5506262,1586338391308982740⟩,⟨72332,542,5607786,1602747644902338457⟩,⟨72673,543,5709171,1619360383936865397⟩,⟨72753,536,5810774,1635773414445107069⟩,⟨72872,535,5861293,1644031707761957634⟩,⟨72791,528,5912174,1652214309354374156⟩,⟨73126,529,6013644,1668764108228947925⟩],6013645⟩,
  ⟨75000,29250,138750,1563237734493973453640,443,[⟨73037,522,6064419,1676984517714189874⟩,⟨73186,522,6115222,1685221145167138165⟩,⟨73335,522,6166026,1693507342577648668⟩,⟨73519,523,6216786,1701820488460988007⟩,⟨73420,516,6267452,1709981909712001281⟩,⟨73567,516,6318155,1718214798700708672⟩,⟨73715,516,6369204,1726558322551864388⟩,⟨71214,443,6419664,1733735836342550619⟩],6419665⟩]
theorem beechCellS22_ok : sequenceOK 24 12 3145704 beechCellS22 = true := by decide +kernel
theorem owed8_17_160000_4_7_5948 : JointPlan 17 8 160000000000000000 7 4 23792000000000000 :=
  packetPrice (x:=159782161345) (y:=23782093614) (os:=[⟨⟨11116579,16791127,23471673,30160139,36851468,43544132⟩,⟨5863839,8426564,11326636,14408057,17754826,21101903⟩⟩,⟨⟨11116579,17279469,23958617,30646379,37337288,44029674⟩,⟨5863839,8426564,11326636,14554567,17901243,21248265⟩⟩,⟨⟨11389371,18023700,24700944,31387719,38078030,44770016⟩,⟨5863839,8426564,11432377,14777967,18124506,21471446⟩⟩]) beechCellS22_ok (by decide +kernel) (by decide +kernel)

def beechCellS2 : List Packet := [
  ⟨75000,30750,157500,1605208859824956614760,719,[⟨69655,719,3554687,1342864029381825741⟩],3554688⟩,
  ⟨75000,30750,157500,1623366548269725042965,639,[⟨69877,693,3746591,1377665386301711319⟩,⟨69989,681,3842543,1395330339719142610⟩,⟨70378,682,3938495,1413308671562803399⟩,⟨70471,670,4034446,1430925696895604539⟩,⟨70855,671,4130398,1448931780007557577⟩,⟨70953,660,4226350,1466537633157347971⟩,⟨71334,661,4322302,1484630623230656305⟩,⟨71414,650,4418254,1502169042387894663⟩,⟨71483,639,4514206,1519888672018433797⟩,⟨71854,640,4610158,1537834892412960907⟩],4610159⟩,
  ⟨75000,30750,157500,1645411047768886522967,563,[⟨71932,630,4706110,1555520855657794692⟩,⟨72299,631,4802061,1573473829341351650⟩,⟨72362,621,4898013,1591168857780983154⟩,⟨72725,622,4993965,1609134729005910622⟩,⟨72772,612,5089917,1626776133087832247⟩,⟨73131,613,5185869,1644760456410351426⟩,⟨73192,604,5281821,1662392673542244153⟩,⟨73518,604,5377773,1680401538999063298⟩,⟨73565,595,5473725,1698033671435117437⟩,⟨73602,586,5569676,1715774208546866106⟩,⟨73950,587,5665628,1733665521765726703⟩,⟨73973,578,5761580,1751377466432615656⟩,⟨74351,580,5857532,1769330631414369749⟩,⟨74327,570,5953484,1786998604813820917⟩,⟨74703,572,6049436,1804971353461111123⟩,⟨74699,563,6145388,1822659192893772830⟩,⟨75073,565,6241340,1840646333496345607⟩],6241341⟩]
theorem beechCellS2_ok : sequenceOK 24 11 3145704 beechCellS2 = true := by decide +kernel
theorem owed8_17_160000_3_7_7815 : JointPlan 17 8 160000000000000000 7 3 23445000000000000 :=
  packetPrice (x:=159795837733) (y:=23442963915) (os:=[⟨⟨11901135,17439286,24462719,31493688,38527740,45564257⟩,⟨3671434,5915744,8367311,10902437,13475360,16070164⟩⟩,⟨⟨11901135,17859287,24881375,31911672,38945326,45981580⟩,⟨3671434,5915744,8367311,10902437,13475360,16085284⟩⟩,⟨⟨11901135,18368604,25389186,32418717,39451911,46487859⟩,⟨3671434,5915744,8367311,10902437,13479055,16118901⟩⟩]) beechCellS2_ok (by decide +kernel) (by decide +kernel)

def beechCellS20 : List Packet := [
  ⟨75000,29250,138750,1528478441169037204953,542,[⟨67639,666,3301397,1228684329949874201⟩,⟨68098,652,3498536,1260452445431099845⟩,⟨68235,641,3597343,1276222483582702678⟩,⟨68380,631,3695923,1292078886473047364⟩,⟨68686,629,3794421,1308227879196299468⟩,⟨68880,622,3893115,1324153008459426655⟩,⟨69021,613,3991824,1340130327150459547⟩,⟨69361,613,4090570,1356272988612598267⟩,⟨69486,604,4188968,1372161029147179289⟩,⟨69845,605,4287618,1388339659832629611⟩,⟨69957,596,4386423,1404273377792746659⟩,⟨70312,597,4484870,1420444771183097723⟩,⟨70409,588,4583488,1436319037663419064⟩,⟨70576,582,4682227,1452386495298585138⟩,⟨70844,580,4780764,1468400533643443859⟩,⟨70945,572,4879603,1484407040469183303⟩,⟨71290,573,4978200,1500540217160858852⟩,⟨71349,564,5076873,1516455015344705801⟩,⟨71691,565,5175571,1532636721307911340⟩,⟨71765,557,5274098,1548528209517058719⟩,⟨72104,558,5372722,1564724175689338748⟩,⟨72166,550,5471480,1580629629525805462⟩,⟨72218,542,5569865,1596572344336652512⟩,⟨72551,543,5668697,1612711239691488268⟩],5668698⟩,
  ⟨75000,29250,138750,1532497760514359278799,529,[⟨72623,536,5767116,1628654007477078684⟩,⟨72954,537,5866021,1644822905613414633⟩,⟨72982,529,5964699,1660759571589258739⟩,⟨73309,530,6063016,1676898992528396554⟩],6063017⟩]
theorem beechCellS20_ok : sequenceOK 22 12 2883562 beechCellS20 = true := by decide +kernel
theorem owed8_17_160000_4_5_2276 : JointPlan 17 8 160000000000000000 5 4 9104000000000000 :=
  packetPrice (x:=159786638179) (y:=9097423490) (os:=[⟨⟨11116489,17179133,23858559,30546462,37237455,43929898⟩,⟨7147117,9506447,12219274,15462887,18807985,22154079⟩⟩,⟨⟨11116489,17272024,23951193,30638966,37329881,44022271⟩,⟨7147117,9506447,12219274,15513800,18858850,22204916⟩⟩]) beechCellS20_ok (by decide +kernel) (by decide +kernel)

def beechCellS43 : List Packet := [
  ⟨75000,29250,138750,1766964196699856898316,501,[⟨69357,585,4288746,1446489504415212252⟩,⟨69597,565,4517379,1482742370669359702⟩,⟨69750,557,4631695,1501161490386042247⟩,⟨69892,549,4746012,1519602478203178508⟩,⟨70272,550,4860328,1538377895426860799⟩,⟨70429,543,4974645,1556885283713483417⟩,⟨70547,535,5088961,1575349131494269921⟩,⟨70920,536,5203278,1594099220868497294⟩,⟨71054,529,5317594,1612577730587287786⟩,⟨71178,522,5431911,1631050451590230913⟩,⟨71545,523,5546227,1649807204552722408⟩,⟨71657,516,5660544,1668284330483232750⟩,⟨71825,511,5774860,1686857221665720198⟩,⟨72153,511,5889177,1705519645522498846⟩,⟨72244,504,6003493,1723999464875147622⟩,⟨72464,501,6117810,1742657556848030528⟩],6117811⟩,
  ⟨75000,29250,138750,1782119677199034250523,461,[⟨72715,499,6232126,1761225793881556090⟩,⟨72785,492,6346443,1779731030641881298⟩,⟨73101,492,6460759,1798459283545596250⟩,⟨73231,487,6575076,1816929427098769377⟩,⟨73318,481,6689392,1835486944438481311⟩,⟨73665,482,6803709,1854209535027486402⟩,⟨73740,476,6918025,1872662475189175875⟩,⟨73848,471,7032342,1891258771188949408⟩,⟨74150,471,7146658,1909912214287503235⟩,⟨74248,466,7260975,1928434029394478901⟩,⟨74339,461,7375291,1946979837322172121⟩,⟨74635,461,7489608,1965634592730064754⟩],7489609⟩]
theorem beechCellS43_ok : sequenceOK 29 13 3801059 beechCellS43 = true := by decide +kernel
theorem owed8_17_160000_5_12_2212 : JointPlan 17 8 160000000000000000 12 5 11060000000000000 :=
  packetPrice (x:=159757292874) (y:=11016420626) (os:=[⟨⟨11117080,17489198,24167780,30855253,37545988,44238258⟩,⟨8767509,11737494,15149294,18822452,22651558,26760650⟩⟩,⟨⟨11208509,17843937,24521615,31208618,37899068,44591148⟩,⟨8767509,11737494,15149294,18822452,22720815,26904169⟩⟩]) beechCellS43_ok (by decide +kernel) (by decide +kernel)

def beechCellS18 : List Packet := [
  ⟨75000,29250,138750,1471234393796647676500,652,[⟨66866,681,3025396,1183672279530364235⟩,⟨67251,662,3216894,1214364002038550081⟩,⟨67769,652,3408392,1245496171376524994⟩],3408393⟩,
  ⟨75000,29250,138750,1497451395124589699905,543,[⟨67901,641,3504141,1260894332056526567⟩,⟨68266,642,3599890,1276635524293210098⟩,⟨68401,632,3695639,1292018896150172591⟩,⟨68548,623,3791388,1307576974350357924⟩,⟨68883,623,3887137,1323196521399443519⟩,⟨68992,613,3982886,1338666025582702025⟩,⟨69344,614,4078635,1354284806241898094⟩,⟨69438,604,4174384,1369765748258919302⟩,⟨69787,605,4270133,1385445750258682946⟩,⟨69890,596,4365882,1400914850343300100⟩,⟨70236,597,4461631,1416623076860485713⟩,⟨70324,588,4557380,1432022425328742983⟩,⟨70667,589,4653129,1447761140188727350⟩,⟨70742,580,4748878,1463187911638316963⟩,⟨71081,581,4844627,1478906156280452882⟩,⟨71170,573,4940376,1494341861412723467⟩,⟨71250,565,5036125,1509851176479228084⟩,⟨71554,565,5131874,1525463140122176954⟩,⟨71621,557,5227623,1540948933297420869⟩,⟨71951,558,5323372,1556611645571071817⟩,⟨72006,550,5419121,1572098410954113242⟩,⟨72333,551,5514870,1587764537369683883⟩,⟨72375,543,5610619,1603192969740437036⟩,⟨72700,544,5706368,1618919665778217736⟩],5706369⟩]
theorem beechCellS18_ok : sequenceOK 20 12 2621420 beechCellS18 = true := by decide +kernel
theorem owed8_17_160000_4_3_2056 : JointPlan 17 8 160000000000000000 3 4 8224000000000000 :=
  packetPrice (x:=159791115013) (y:=8220120690) (os:=[⟨⟨11116399,16541086,23222398,29911244,36602797,43295609⟩,⟨6414141,8881026,11696141,14703314,17990201,21337078⟩⟩,⟨⟨11116399,17172064,23851510,30539424,37230423,43922870⟩,⟨6414141,8881026,11696141,14895399,18241624,21588390⟩⟩]) beechCellS18_ok (by decide +kernel) (by decide +kernel)

def beechCellS40 : List Packet := [
  ⟨75000,29250,138750,1701956038463468923494,573,[⟨68374,602,3875059,1379042199068311963⟩,⟨68630,581,4095029,1413978038598241337⟩,⟨69152,573,4314999,1449762751151580300⟩],4315000⟩,
  ⟨75000,29250,138750,1730777484239546076602,477,[⟨69306,565,4424983,1467534607149601952⟩,⟨69449,557,4534968,1485304232750811077⟩,⟨69820,558,4644953,1503354300107089711⟩,⟨69949,550,4754938,1521086531014013442⟩,⟨70289,550,4864923,1539147649512325686⟩,⟨70432,543,4974908,1556907800652935485⟩,⟨70566,536,5084893,1574706520799473688⟩,⟨70926,537,5194878,1592710190094044912⟩,⟨71048,530,5304862,1610492033219671118⟩,⟨71192,524,5414847,1628361834795993028⟩,⟨71516,524,5524832,1646339355205361680⟩,⟨71616,517,5634817,1664073002666974420⟩,⟨71936,517,5744802,1682128034480184526⟩,⟨72057,511,5854787,1699895681522090480⟩,⟨72137,504,5964772,1717704766012841276⟩,⟨72482,505,6074757,1735680472834799992⟩,⟨72585,499,6184741,1753501522552565047⟩,⟨72680,493,6294726,1771347026659966880⟩,⟨72984,493,6404711,1789255800725929298⟩,⟨73068,487,6514696,1807056893592032448⟩,⟨73407,488,6624681,1825135558400429302⟩,⟨73480,482,6734666,1842869334631565913⟩,⟨73585,477,6844651,1860755342973704309⟩,⟨73880,477,6954636,1878725564052958264⟩],6954637⟩]
theorem beechCellS40_ok : sequenceOK 26 13 3407846 beechCellS40 = true := by decide +kernel
theorem owed8_17_160000_5_9_1939 : JointPlan 17 8 160000000000000000 9 5 9695000000000000 :=
  packetPrice (x:=159764008125) (y:=9663560800) (os:=[⟨⟨11116944,16975115,23655118,30343312,37034480,43727037⟩,⟨8312450,11348567,14823520,18548580,22418125,26377454⟩⟩,⟨⟨11116944,17694733,24372785,31059984,37750552,44442711⟩,⟨8312450,11348567,14823520,18548580,22418125,26594152⟩⟩]) beechCellS40_ok (by decide +kernel) (by decide +kernel)

def beechCellS37 : List Packet := [
  ⟨75000,29250,138750,1645011435289264825138,581,[⟨67331,620,3461373,1311567176301120024⟩,⟨67775,606,3672679,1345580310357087024⟩,⟨68318,598,3883986,1380049933198222982⟩,⟨68633,581,4095292,1413966698101718696⟩],4095293⟩,
  ⟨75000,29250,138750,1669858022935789849530,493,[⟨68764,572,4200945,1431045448396467488⟩,⟨69127,573,4306599,1448340367588905692⟩,⟨69267,565,4412252,1465374006425815186⟩,⟨69424,558,4517905,1482565193543458304⟩,⟨69755,558,4623558,1499802545981244300⟩,⟨69872,550,4729212,1516880902854193169⟩,⟨70226,551,4834865,1534222231497110298⟩,⟨70357,544,4940518,1551278147887191618⟩,⟨70480,537,5046171,1568410320995724102⟩,⟨70799,537,5151825,1585660293332418573⟩,⟨70909,530,5257478,1602733504367175548⟩,⟨71254,531,5363131,1620051152564864185⟩,⟨71353,524,5468784,1637136178112910746⟩,⟨71664,524,5574438,1654464063946972423⟩,⟨71750,517,5680091,1671483463383048832⟩,⟨71861,511,5785744,1688619582425774202⟩,⟨72164,511,5891397,1705881659688903083⟩,⟨72264,505,5997051,1722958340280445715⟩,⟨72564,505,6102704,1740299009328339409⟩,⟨72653,499,6208357,1757336526158898866⟩,⟨72735,493,6314010,1774437439356333657⟩,⟨73064,494,6419664,1791734430941142600⟩],6419665⟩]
theorem beechCellS37_ok : sequenceOK 23 13 3014633 beechCellS37 = true := by decide +kernel
theorem owed8_17_160000_5_6_2128 : JointPlan 17 8 160000000000000000 6 5 10640000000000000 :=
  packetPrice (x:=159770723375) (y:=10620700974) (os:=[⟨⟨11116809,16925713,23605860,30294126,36985337,43677923⟩,⟨7103016,10350571,14012058,17879728,21855163,25894070⟩⟩,⟨⟨11116809,17555196,24233608,30920992,37611673,44303907⟩,⟨7103016,10350571,14012058,17879728,21855163,25982103⟩⟩]) beechCellS37_ok (by decide +kernel) (by decide +kernel)

def beechCellS34 : List Packet := [
  ⟨75000,29250,138750,1608291774692871535991,599,[⟨66240,640,3047686,1244203079608553262⟩,⟨66673,624,3250329,1276769924751690904⟩,⟨67206,615,3452973,1309729436473947512⟩,⟨67740,607,3655616,1342756535322939556⟩,⟨68256,599,3858259,1375798263002055764⟩],3858260⟩,
  ⟨75000,29250,138750,1631459355447781482044,511,[⟨68395,590,3959580,1392022291243569956⟩,⟨68523,581,4060902,1408294328713890668⟩,⟨68665,573,4162224,1424720215536398406⟩,⟨68991,573,4263546,1441264270791154828⟩,⟨69119,565,4364867,1457626978936410002⟩,⟨69466,566,4466189,1474242181095440892⟩,⟨69581,558,4567510,1490579250954821345⟩,⟨69899,558,4668832,1507223509317207717⟩,⟨70027,551,4770153,1523537154811245180⟩,⟨70176,545,4871475,1540044111443546452⟩,⟨70458,544,4972797,1556549829507153751⟩,⟨70566,537,5074119,1572908635800399937⟩,⟨70901,538,5175440,1589506102130850470⟩,⟨70969,530,5276762,1605888068939927636⟩,⟨71301,531,5378083,1622509570209185848⟩,⟨71386,524,5479405,1638826350623398789⟩,⟨71464,517,5580726,1655278493390568840⟩,⟨71790,518,5682048,1671810690847607391⟩,⟨71856,511,5783370,1688195965358465368⟩,⟨72180,512,5884692,1704781672640434565⟩],5884693⟩]
theorem beechCellS34_ok : sequenceOK 20 13 2621420 beechCellS34 = true := by decide +kernel
theorem owed8_17_160000_5_3_1565 : JointPlan 17 8 160000000000000000 3 5 7825000000000000 :=
  packetPrice (x:=159777438625) (y:=7811453103) (os:=[⟨⟨11116674,16819556,23500016,30188440,36879744,43572391⟩,⟨7168541,10403527,14054341,17914184,21883965,25918697⟩⟩,⟨⟨11116674,17408664,24087462,30775045,37465847,44158161⟩,⟨7168541,10403527,14054341,17914184,21883965,25978497⟩⟩]) beechCellS34_ok (by decide +kernel) (by decide +kernel)

def beechCellS47 : List Packet := [
  ⟨75000,29250,138750,1874827201023783142081,553,[⟨66378,591,3345768,1349538822405514972⟩,⟨66762,574,3565332,1384742197536434639⟩,⟨67320,567,3784896,1420553748277412920⟩,⟨67860,560,4004460,1456335722511238660⟩,⟨68383,553,4224024,1492131638896789656⟩],4224025⟩,
  ⟨75000,29250,138750,1914984827041650594234,472,[⟨68528,545,4333806,1509755183591822941⟩,⟨68688,538,4443588,1527470044308695273⟩,⟨68839,531,4553370,1545222964393735419⟩,⟨69166,531,4663152,1563170396145210119⟩,⟨69305,524,4772934,1580934188765537194⟩,⟨69490,519,4882716,1598780860743556274⟩,⟨69782,518,4992498,1616690340415444050⟩,⟨69928,512,5102280,1634447417800802222⟩,⟨70244,512,5212062,1652450890478337720⟩,⟨70379,506,5321844,1670165138532729135⟩,⟨70507,500,5431626,1687976674654084285⟩,⟨70815,500,5541408,1705905004788090406⟩,⟨70932,494,5651190,1723663902722959976⟩,⟨71074,489,5760972,1741516920252938469⟩,⟨71375,489,5870754,1759388661928499672⟩,⟨71474,483,5980536,1777168690865088688⟩,⟨71807,484,6090318,1795211010181973788⟩,⟨71895,478,6200100,1812916239711538051⟩,⟨71976,472,6309882,1830699257357405589⟩,⟨72303,473,6419664,1848633935933577127⟩],6419665⟩]
theorem beechCellS47_ok : sequenceOK 22 14 2883562 beechCellS47 = true := by decide +kernel
theorem owed8_17_160000_6_5_4514 : JointPlan 17 8 160000000000000000 5 6 27084000000000000 :=
  packetPrice (x:=159759285404) (y:=27047152141) (os:=[⟨⟨11117040,17104579,23784211,30472219,37163275,43855759⟩,⟨10074153,13880381,18882731,23895946,28912912,33931553⟩⟩,⟨⟨11117040,17740347,24418283,31105422,37795954,44488088⟩,⟨10074153,14536681,19537140,24549428,29565858,34584156⟩⟩]) beechCellS47_ok (by decide +kernel) (by decide +kernel)

def beechCellS6 : List Packet := [
  ⟨75000,33750,150000,2329325257564275426816,565,[⟨71996,724,4106269,1754472251012256831⟩,⟨72164,697,4309724,1801482933502399241⟩,⟨72679,686,4513179,1849718831408594571⟩,⟨73195,676,4716633,1897974529247833090⟩,⟨73689,666,4920088,1946276958140674187⟩,⟨74160,656,5123543,1994554129499164703⟩,⟨74217,633,5326998,2041879564139609167⟩,⟨74659,624,5530452,2090105130502102652⟩,⟨75112,616,5733907,2138330187158287087⟩,⟨75514,607,5937362,2186544388427331112⟩,⟨75930,599,6140817,2234810198840267861⟩,⟨76328,591,6344271,2283097841056369600⟩,⟨76301,572,6547726,2330588192227337034⟩,⟨76688,565,6751181,2378812894524882602⟩],6751182⟩,
  ⟨75000,33750,150000,2332777412844428810769,558,[⟨77059,558,6954636,2427037422279180349⟩],6954637⟩]
theorem beechCellS6_ok : sequenceOK 28 11 3669988 beechCellS6 = true := by decide +kernel
theorem owed8_17_160000_3_11_851 : JointPlan 17 8 160000000000000000 11 3 2553000000000000 :=
  packetPrice (x:=159786884066) (y:=2549613465) (os:=[⟨⟨12449261,19801783,27510389,35227889,42948643,50670928⟩,⟨9461781,11189536,13216842,16049589,18935019,21825912⟩⟩,⟨⟨12449261,19856255,27564722,35282152,43002864,50725120⟩,⟨9461781,11189536,13229070,16105434,18990780,21881619⟩⟩]) beechCellS6_ok (by decide +kernel) (by decide +kernel)

def beechCellS27 : List Packet := [
  ⟨75000,31872,109500,2062927996896326644236,658,[⟨71050,658,4266455,1655052072924418354⟩],4266456⟩,
  ⟨75000,31872,109500,2123016248329575348470,508,[⟨71117,629,4483943,1697679671316758582⟩,⟨71646,620,4701431,1742159936051334247⟩,⟨72180,612,4918918,1786659062809426755⟩,⟨72695,604,5136406,1831211117619351629⟩,⟨72888,586,5353894,1874993856382039502⟩,⟨73352,578,5571382,1919421052417249577⟩,⟨73829,571,5788869,1963932350135704537⟩,⟨74289,564,6006357,2008462939696007131⟩,⟨74380,547,6223845,2052221637931219886⟩,⟨74830,541,6441333,2096697408018854156⟩,⟨75266,535,6658820,2141245333016660743⟩,⟨75648,528,6876308,2185703599597033135⟩,⟨75732,514,7093796,2229601337233793180⟩,⟨76113,508,7311284,2274046420560468311⟩],7311285⟩]
theorem beechCellS27_ok : sequenceOK 29 12 3801059 beechCellS27 = true := by decide +kernel
theorem owed8_17_160000_4_12_1954 : JointPlan 17 8 160000000000000000 12 4 7816000000000000 :=
  packetPrice (x:=159770969262) (y:=7797768923) (os:=[⟨⟨11018288,17202700,24489526,31780143,39073496,46367636⟩,⟨10323311,12623397,15303863,18866624,22504562,26147213⟩⟩,⟨⟨11018288,17972962,25257930,32547646,39840475,47134272⟩,⟨10323311,12897851,16499724,20126645,23762913,27404472⟩⟩]) beechCellS27_ok (by decide +kernel) (by decide +kernel)

def beechCellS30 : List Packet := [
  ⟨75000,31872,109500,2162745225349887534527,631,[⟨71861,631,4680142,1739068252554845969⟩],4680143⟩,
  ⟨75000,31872,109500,2241551832383156866498,490,[⟨72079,610,4906293,1784190252119493281⟩,⟨72622,602,5132444,1830562245898212654⟩,⟨72871,585,5358595,1876159870463856119⟩,⟨73362,577,5584746,1922397519475938920⟩,⟨73865,570,5810897,1968715623390128699⟩,⟨74350,563,6037048,2015046599891077075⟩,⟨74499,547,6263199,2060574521918553625⟩,⟨74974,541,6489350,2106882040840656560⟩,⟨75396,534,6715501,2153149195799175463⟩,⟨75526,520,6941652,2198849824281783547⟩,⟨75944,514,7167803,2245067480606152420⟩,⟨76388,509,7393954,2291380073605677077⟩,⟨76777,503,7620105,2337672998917649484⟩,⟨76841,490,7846256,2383334178274647968⟩],7846257⟩]
theorem beechCellS30_ok : sequenceOK 32 12 4194272 beechCellS30 = true := by decide +kernel
theorem owed8_17_160000_4_15_1860 : JointPlan 17 8 160000000000000000 15 4 7440000000000000 :=
  packetPrice (x:=159764254011) (y:=7416774109) (os:=[⟨⟨11018407,17314465,24601006,31891485,39184760,46478849⟩,⟨11594746,13790949,16895093,20514246,24146247,27785160⟩⟩,⟨⟨11018407,18097191,25381881,32671461,39964208,47257952⟩,⟨11607966,15019259,18597648,22213238,25842979,29480354⟩⟩]) beechCellS30_ok (by decide +kernel) (by decide +kernel)

def beechCellS7 : List Packet := [
  ⟨75000,33750,150000,2365013608674221057088,550,[⟨72556,724,4244165,1788574821100891470⟩,⟨72386,684,4450507,1834727635689250581⟩,⟨72915,674,4656850,1883678136878657542⟩,⟨73421,664,4863192,1932639850192111673⟩,⟨73903,654,5069535,1981547376714440334⟩,⟨74393,645,5275877,2030603000717024841⟩,⟨74861,636,5482220,2079586576314110521⟩,⟨74890,614,5688562,2127524162288943335⟩,⟨75336,606,5894905,2176523227705259217⟩,⟨75762,598,6101247,2225421437095276171⟩,⟨76170,590,6307590,2274365098274524977⟩,⟨76560,582,6513932,2323353350639600523⟩,⟨76551,564,6720275,2371550109016541222⟩,⟨76931,557,6926617,2420432823929284637⟩,⟨77295,550,7132960,2469340902307615686⟩],7132961⟩]
theorem beechCellS7_ok : sequenceOK 29 11 3801059 beechCellS7 = true := by decide +kernel
theorem owed8_17_160000_3_12_851 : JointPlan 17 8 160000000000000000 12 3 2553000000000000 :=
  packetPrice (x:=159784645649) (y:=2549275853) (os:=[⟨⟨12449310,19920266,27628572,35345919,43066582,50788805⟩,⟨9846683,11546259,13752482,16625386,19508820,22398479⟩⟩]) beechCellS7_ok (by decide +kernel) (by decide +kernel)

def beechCellS11 : List Packet := [
  ⟨75000,33750,150000,2488964744667580759534,543,[⟨73818,688,4795747,1919948607070327426⟩,⟨74525,655,5231534,2021818540881893634⟩,⟨74618,632,5449427,2072130859511392147⟩,⟨75135,624,5667321,2123966799895329509⟩,⟨75233,604,5885214,2174748514272395543⟩,⟨75696,596,6103108,2226412372828496331⟩,⟨76140,588,6321001,2278146720795750962⟩,⟨76601,581,6538895,2329942360840504937⟩,⟨76626,563,6756788,2380872840918149837⟩,⟨77039,556,6974682,2432496700616559153⟩,⟨77476,550,7192575,2484274892116041773⟩,⟨77857,543,7410469,2536023961972900047⟩],7410470⟩,
  ⟨75000,33750,150000,2507035466202126867335,521,[⟨77833,527,7628362,2587001331718764412⟩,⟨78212,521,7846256,2638615459564271968⟩],7846257⟩]
theorem beechCellS11_ok : sequenceOK 33 11 4325343 beechCellS11 = true := by decide +kernel
theorem owed8_17_160000_3_16_851 : JointPlan 17 8 160000000000000000 16 3 2553000000000000 :=
  packetPrice (x:=159775691982) (y:=2547925403) (os:=[⟨⟨12449505,19978021,27686182,35403454,43124072,50846265⟩,⟨11250170,12867704,15676842,18535503,21410926,24295569⟩⟩,⟨⟨12503716,20168783,27876477,35593510,43313982,51036078⟩,⟨11250170,13161613,15969667,18827674,21702675,24587028⟩⟩]) beechCellS11_ok (by decide +kernel) (by decide +kernel)

def beechCellS14 : List Packet := [
  ⟨75000,33750,150000,2315285687975662171734,592,[⟨74736,665,5209433,2018821592727932281⟩,⟨75468,635,5662547,2124979667396267396⟩,⟨76116,607,6115660,2231265606497598496⟩,⟨77105,592,6568774,2339513984714834655⟩],6568775⟩,
  ⟨75000,33750,150000,2357233977436154769440,502,[⟨76707,562,6795330,2390484600075030031⟩,⟨77185,556,7021887,2444395294405368409⟩,⟨77606,549,7248444,2498191378825276302⟩,⟨77630,533,7475001,2551205434421124699⟩,⟨78047,527,7701557,2604913987026716180⟩,⟨78450,521,7928114,2658770865553624063⟩,⟨78883,516,8154671,2712674264859402910⟩,⟨78878,502,8381228,2765684243423014167⟩],8381229⟩]
theorem beechCellS14_ok : sequenceOK 36 11 4718556 beechCellS14 = true := by decide +kernel
theorem owed8_17_160000_3_19_7509 : JointPlan 17 8 160000000000000000 19 3 22527000000000000 :=
  packetPrice (x:=159768976732) (y:=22520912566) (os:=[⟨⟨12449651,19604193,27313310,35031069,42751979,50474367⟩,⟨5225024,7415679,9901020,12542142,15339470,18236520⟩⟩,⟨⟨12683211,20347171,28054440,35771252,43491591,51213598⟩,⟨5225024,7415679,9901020,12597190,15492852,18389846⟩⟩]) beechCellS14_ok (by decide +kernel) (by decide +kernel)

def beechCellS16 : List Packet := [
  ⟨75000,33750,150000,2357922615671791598110,551,[⟨75082,643,5485224,2083296633360825753⟩,⟨75819,615,5949889,2192558255062697976⟩,⟨76844,599,6414553,2303503329316716850⟩,⟨77437,574,6879218,2412638017244867306⟩,⟨77982,551,7343882,2521929302711646113⟩],7343883⟩,
  ⟨75000,33750,150000,2391547070459538239757,489,[⟨77974,534,7576214,2575825275352383773⟩,⟨78407,528,7808547,2631124177441643862⟩,⟨78416,513,8040879,2685449827504444036⟩,⟨78852,508,8273211,2740638118700039639⟩,⟨79275,503,8505543,2795896022202984622⟩,⟨79242,489,8737876,2850259988798801977⟩],8737877⟩]
theorem beechCellS16_ok : sequenceOK 38 11 4980698 beechCellS16 = true := by decide +kernel
theorem owed8_17_160000_3_21_8015 : JointPlan 17 8 160000000000000000 21 3 24045000000000000 :=
  packetPrice (x:=159764499898) (y:=24038237341) (os:=[⟨⟨12449748,19912738,27621061,35338417,43059084,50781311⟩,⟨5289780,7468933,9944174,12577627,15439974,18336972⟩⟩,⟨⟨12814014,20477194,28184161,35900816,43621059,51343002⟩,⟨5289780,7468933,9944174,12665596,15561187,18458140⟩⟩]) beechCellS16_ok (by decide +kernel) (by decide +kernel)

end Pine71.Swell
end
end UnitBeechNotesS2

section UnitBeechFinal
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
def beechId (t : ℕ) : Third :=
  (if Nat.ble t 1 then (if Nat.ble t 0 then pickbeechEnd0 else pickbeechEnd1) else (if Nat.ble t 2 then pickbeechEnd2 else pickbeechEnd3))
def beechAt (t : ℕ) : Relay :=
  (if Nat.ble t 1 then (if Nat.ble t 0 then pickbeechEnd0.relay else pickbeechEnd1.relay) else (if Nat.ble t 2 then pickbeechEnd2.relay else pickbeechEnd3.relay))
def beechPath (xs : List ℕ) (e v : ℕ) : Relay := beechAt (indexKey xs e v)

theorem issue8x17p160000 : OpenBill 17 8 182000000000000000 160000000000000000 := by
  refine ⟨start8_17_160000,191,80,[⟨5,3,2553000000000000,Or.inl Swell.owed8_17_160000_3_5_851⟩,
    ⟨6,3,27579000000000000,Or.inl Swell.owed8_17_160000_3_6_9193⟩,
    ⟨7,3,23445000000000000,Or.inl Swell.owed8_17_160000_3_7_7815⟩,
    ⟨8,3,12240000000000000,Or.inl Swell.owed8_17_160000_3_8_4080⟩,
    ⟨9,3,20862000000000000,Or.inl Swell.owed8_17_160000_3_9_6954⟩,
    ⟨10,3,28860000000000000,Or.inl Swell.owed8_17_160000_3_10_9620⟩,
    ⟨11,3,2553000000000000,Or.inl Swell.owed8_17_160000_3_11_851⟩,
    ⟨12,3,2553000000000000,Or.inl Swell.owed8_17_160000_3_12_851⟩,
    ⟨13,3,14331000000000000,Or.inl Swell.owed8_17_160000_3_13_4777⟩,
    ⟨14,3,3726000000000000,Or.inl Swell.owed8_17_160000_3_14_1242⟩,
    ⟨15,3,2553000000000000,Or.inl Swell.owed8_17_160000_3_15_851⟩,
    ⟨16,3,2553000000000000,Or.inl Swell.owed8_17_160000_3_16_851⟩,
    ⟨17,3,6963000000000000,Or.inl Swell.owed8_17_160000_3_17_2321⟩,
    ⟨18,3,3984000000000000,Or.inl Swell.owed8_17_160000_3_18_1328⟩,
    ⟨19,3,22527000000000000,Or.inl Swell.owed8_17_160000_3_19_7509⟩,
    ⟨20,3,7611000000000000,Or.inl Swell.owed8_17_160000_3_20_2537⟩,
    ⟨21,3,24045000000000000,Or.inl Swell.owed8_17_160000_3_21_8015⟩,
    ⟨2,4,3908000000000000,Or.inl Swell.owed8_17_160000_4_2_977⟩,
    ⟨3,4,8224000000000000,Or.inl Swell.owed8_17_160000_4_3_2056⟩,
    ⟨4,4,4956000000000000,Or.inl Swell.owed8_17_160000_4_4_1239⟩,
    ⟨5,4,9104000000000000,Or.inl Swell.owed8_17_160000_4_5_2276⟩,
    ⟨6,4,18204000000000000,Or.inl Swell.owed8_17_160000_4_6_4551⟩,
    ⟨7,4,23792000000000000,Or.inl Swell.owed8_17_160000_4_7_5948⟩,
    ⟨8,4,24332000000000000,Or.inl Swell.owed8_17_160000_4_8_6083⟩,
    ⟨9,4,29012000000000000,Or.inl Swell.owed8_17_160000_4_9_7253⟩,
    ⟨10,4,27904000000000000,Or.inl Swell.owed8_17_160000_4_10_6976⟩,
    ⟨11,4,7864000000000000,Or.inl Swell.owed8_17_160000_4_11_1966⟩,
    ⟨12,4,7816000000000000,Or.inl Swell.owed8_17_160000_4_12_1954⟩,
    ⟨13,4,6892000000000000,Or.inl Swell.owed8_17_160000_4_13_1723⟩,
    ⟨14,4,6812000000000000,Or.inl Swell.owed8_17_160000_4_14_1703⟩,
    ⟨15,4,7440000000000000,Or.inl Swell.owed8_17_160000_4_15_1860⟩,
    ⟨16,4,7072000000000000,Or.inl Swell.owed8_17_160000_4_16_1768⟩,
    ⟨17,4,6884000000000000,Or.inl Swell.owed8_17_160000_4_17_1721⟩,
    ⟨2,5,4420000000000000,Or.inl Swell.owed8_17_160000_5_2_884⟩,
    ⟨3,5,7825000000000000,Or.inl Swell.owed8_17_160000_5_3_1565⟩,
    ⟨4,5,24175000000000000,Or.inl Swell.owed8_17_160000_5_4_4835⟩,
    ⟨5,5,4255000000000000,Or.inl Swell.owed8_17_160000_5_5_851⟩,
    ⟨6,5,10640000000000000,Or.inl Swell.owed8_17_160000_5_6_2128⟩,
    ⟨7,5,4255000000000000,Or.inl Swell.owed8_17_160000_5_7_851⟩,
    ⟨8,5,5355000000000000,Or.inl Swell.owed8_17_160000_5_8_1071⟩,
    ⟨9,5,9695000000000000,Or.inl Swell.owed8_17_160000_5_9_1939⟩,
    ⟨10,5,25595000000000000,Or.inl Swell.owed8_17_160000_5_10_5119⟩,
    ⟨11,5,7465000000000000,Or.inl Swell.owed8_17_160000_5_11_1493⟩,
    ⟨12,5,11060000000000000,Or.inl Swell.owed8_17_160000_5_12_2212⟩,
    ⟨2,6,20316000000000000,Or.inl Swell.owed8_17_160000_6_2_3386⟩,
    ⟨3,6,26376000000000000,Or.inl Swell.owed8_17_160000_6_3_4396⟩,
    ⟨4,6,20976000000000000,Or.inl Swell.owed8_17_160000_6_4_3496⟩,
    ⟨5,6,27084000000000000,Or.inl Swell.owed8_17_160000_6_5_4514⟩,
    ⟨6,6,17652000000000000,Or.inl Swell.owed8_17_160000_6_6_2942⟩],
    beechPath [5301835587789203082561234580073780463706942447076440942799675318100557824,649195602341678768122755475832832,0,0],⟨by decide,by decide,Or.inr launchstart8_17_160000⟩,Passstart8_17_160000.valid,?_⟩
  decide +kernel

end Pine71.Tests
end
end UnitBeechFinal

section UnitHarvestCount
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {W : Trial} {A U floor : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}


theorem harvestCount (src : Source ρ fam R E) (fit : Fits fam 132102)
    (τ : Swell.Trace ρ fam D S)
    (h : PrimeCase fam jets R H) :
    Swell.Harvest.budget H.totalDegree (Raw.index H)<(hits fam jets H).card := by
  by_cases hu : Raw.index H = 8
  · have use (high : OpenBill H.totalDegree (Raw.index H)
        (Swell.Harvest.budget H.totalDegree (Raw.index H))
        (income H.totalDegree (Raw.index H))) :=
      (raiseCount src fit τ h.toRich high).large
    by_cases h13 : H.totalDegree = 13
    · apply use
      rw [h13, hu]
      exact issue8x13p120100
    by_cases h14 : H.totalDegree = 14
    · apply use
      rw [h14, hu]
      exact issue8x14p120100
    by_cases h16 : H.totalDegree = 16
    · apply use
      rw [h16, hu]
      exact issue8x16p160000
    by_cases h17 : H.totalDegree = 17
    · apply use
      rw [h17, hu]
      exact issue8x17p160000
    simpa [Swell.Harvest.budget,hu,h13,h14,h16,h17] using h.large
  simpa [Swell.Harvest.budget,hu] using h.large

end Pine71.Contact
end
end UnitHarvestCount

section UnitOrdinaryFifteen
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
noncomputable section
namespace Pine71.Contact
open MvPolynomial Koala73.Geometry Koala73.Loom
open Layers Raw Tests Swell
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
def Special (b u : ℕ) := (u=6 ∧ 2≤b ∧ b≤17) ∨ (u=7 ∧ 10≤b ∧ b≤17)
inductive Approved (b u : ℕ) : Prop
  | plain (h : RillPlan b u)
  | brook (h : BrookPlan b u)
  | grove (h : GrovePlan b u)
  | garden (h : GardenPlan b u)
  | shore (h : ShorePlan b u)
  | hem (h : HemlockPlan b u)
  | exceptional (h : (u=5 ∧ (b=15 ∨ b=20)) ∨ (u=7 ∧ (b=9 ∨ b=18)))
  | special (h : Special b u)

theorem approved (b u : ℕ) (h : core b u) (hu : u≤12) (hb : u=12 → b≤27) : Approved b u := by
  unfold core narrow at h
  have hl : 5 ≤ u := by omega
  interval_cases u
  · have hlo : 15 ≤ b := by omega
    have hhi : b ≤ 20 := by omega
    interval_cases b
    · exact .exceptional (by omega)
    · exact .plain lane5_16
    · exact .plain lane5_17
    · exact .plain lane5_18
    · exact .plain lane5_19
    · exact .exceptional (by omega)
  · have hlo : 2 ≤ b := by omega
    have hhi : b ≤ 22 := by omega
    interval_cases b
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .shore lane6_18
    · exact .plain lane6_19
    · exact .plain lane6_20
    · exact .plain lane6_21
    · exact .plain lane6_22
  · have hlo : 3 ≤ b := by omega
    have hhi : b ≤ 25 := by omega
    interval_cases b
    · exact .plain lane7_3
    · exact .plain lane7_4
    · exact .plain lane7_5
    · exact .hem lane7_6
    · exact .hem lane7_7
    · exact .hem lane7_8
    · exact .exceptional (by omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .special (by unfold Special; omega)
    · exact .exceptional (by omega)
    · exact .shore lane7_19
    · exact .shore lane7_20
    · exact .plain lane7_21
    · exact .plain lane7_22
    · exact .plain lane7_23
    · exact .plain lane7_24
    · exact .plain lane7_25
  · have hlo : 3 ≤ b := by omega
    have hhi : b ≤ 27 := by omega
    interval_cases b
    · exact .plain lane8_3
    · exact .plain lane8_4
    · exact .plain lane8_5
    · exact .plain lane8_6
    · exact .plain lane8_7
    · exact .plain lane8_8
    · exact .plain lane8_9
    · exact .plain lane8_10
    · exact .plain lane8_11
    · exact .brook lane8_12
    · exact .garden lane8_13
    · exact .garden lane8_14
    · exact .grove lane8_15
    · exact .garden lane8_16
    · exact .garden lane8_17
    · exact .grove lane8_18
    · exact .brook lane8_19
    · exact .grove lane8_20
    · exact .plain lane8_21
    · exact .plain lane8_22
    · exact .plain lane8_23
    · exact .plain lane8_24
    · exact .plain lane8_25
    · exact .plain lane8_26
    · exact .plain lane8_27
  · have hlo : 3 ≤ b := by omega
    have hhi : b ≤ 29 := by omega
    interval_cases b
    · exact .plain lane9_3
    · exact .plain lane9_4
    · exact .plain lane9_5
    · exact .plain lane9_6
    · exact .plain lane9_7
    · exact .plain lane9_8
    · exact .plain lane9_9
    · exact .plain lane9_10
    · exact .plain lane9_11
    · exact .plain lane9_12
    · exact .plain lane9_13
    · exact .plain lane9_14
    · exact .plain lane9_15
    · exact .plain lane9_16
    · exact .plain lane9_17
    · exact .plain lane9_18
    · exact .brook lane9_19
    · exact .brook lane9_20
    · exact .brook lane9_21
    · exact .plain lane9_22
    · exact .plain lane9_23
    · exact .plain lane9_24
    · exact .plain lane9_25
    · exact .plain lane9_26
    · exact .plain lane9_27
    · exact .plain lane9_28
    · exact .plain lane9_29
  · have hlo : 4 ≤ b := by omega
    have hhi : b ≤ 30 := by omega
    interval_cases b
    · exact .plain lane10_4
    · exact .plain lane10_5
    · exact .plain lane10_6
    · exact .plain lane10_7
    · exact .plain lane10_8
    · exact .plain lane10_9
    · exact .plain lane10_10
    · exact .plain lane10_11
    · exact .plain lane10_12
    · exact .plain lane10_13
    · exact .plain lane10_14
    · exact .plain lane10_15
    · exact .plain lane10_16
    · exact .plain lane10_17
    · exact .plain lane10_18
    · exact .plain lane10_19
    · exact .plain lane10_20
    · exact .plain lane10_21
    · exact .plain lane10_22
    · exact .plain lane10_23
    · exact .plain lane10_24
    · exact .plain lane10_25
    · exact .plain lane10_26
    · exact .plain lane10_27
    · exact .plain lane10_28
    · exact .plain lane10_29
    · exact .plain lane10_30
  · have hlo : 4 ≤ b := by omega
    have hhi : b ≤ 30 := by omega
    interval_cases b
    · exact .plain lane11_4
    · exact .plain lane11_5
    · exact .plain lane11_6
    · exact .plain lane11_7
    · exact .plain lane11_8
    · exact .plain lane11_9
    · exact .plain lane11_10
    · exact .plain lane11_11
    · exact .plain lane11_12
    · exact .plain lane11_13
    · exact .plain lane11_14
    · exact .plain lane11_15
    · exact .plain lane11_16
    · exact .plain lane11_17
    · exact .plain lane11_18
    · exact .plain lane11_19
    · exact .plain lane11_20
    · exact .plain lane11_21
    · exact .plain lane11_22
    · exact .plain lane11_23
    · exact .plain lane11_24
    · exact .plain lane11_25
    · exact .plain lane11_26
    · exact .plain lane11_27
    · exact .plain lane11_28
    · exact .plain lane11_29
    · exact .plain lane11_30
  · have hlo : 4 ≤ b := by omega
    have hhi : b ≤ 27 := by omega
    interval_cases b
    · exact .plain lane12_4
    · exact .plain lane12_5
    · exact .plain lane12_6
    · exact .plain lane12_7
    · exact .plain lane12_8
    · exact .plain lane12_9
    · exact .plain lane12_10
    · exact .plain lane12_11
    · exact .plain lane12_12
    · exact .plain lane12_13
    · exact .plain lane12_14
    · exact .plain lane12_15
    · exact .plain lane12_16
    · exact .plain lane12_17
    · exact .plain lane12_18
    · exact .plain lane12_19
    · exact .plain lane12_20
    · exact .plain lane12_21
    · exact .plain lane12_22
    · exact .plain lane12_23
    · exact .plain lane12_24
    · exact .plain lane12_25
    · exact .plain lane12_26
    · exact .plain lane12_27

variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {R H : Form k}
  {D : Polynomial k} {S : Banner.Axis k}
  {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

theorem onlySpecial (τ : Swell.Trace ρ fam D S) (src : Source ρ fam R E)
    (fit : Fits fam 132102) (hh : PrimeCase fam (fieldJet E ρ fam) R H)
    (hu : Raw.index H ≤ 12) (hb : Raw.index H = 12 → H.totalDegree ≤ 27) :
    Special H.totalDegree (Raw.index H) := by
  have g : Inlet ρ fam R E := ⟨src.seed,fit,src.table⟩
  have h₅ : Raw.index H=5 → H.totalDegree≤20 := by
    have hc := hh.band
    unfold core narrow at hc
    omega
  by_cases hx : Raw.index H=5
  · have lo := hh.band.2 hx
    by_cases h : H.totalDegree=15
    · exact (closeFive src fit τ hh h hx).elim
    by_cases h' : H.totalDegree=20
    · have hsolo : Solo H.totalDegree (Raw.index H) (income H.totalDegree (Raw.index H)) := by
        rw [h',hx]
        exact degreeTwenty
      exact (hsolo.reject src hh.toRich fit τ).elim
    have main : RillPlan H.totalDegree (Raw.index H) := by
      rw [hx]
      have hp : H.totalDegree=16 ∨ H.totalDegree=17 ∨ H.totalDegree=18 ∨ H.totalDegree=19 := by omega
      rcases hp with h|h|h|h
      · rw [h];exact lane5_16
      · rw [h];exact lane5_17
      · rw [h];exact lane5_18
      rw [h];exact lane5_19
    exact (τ.haltLane g hh hu main).elim
  rcases approved _ _ hh.band hu hb with h|h|h|h|h|h|h|h
  · exact (τ.haltLane g hh hu h).elim
  · exact (τ.haltBrook g hh hu h).elim
  · exact (τ.haltGrove g hh hu hx h).elim
  · exact (τ.haltGarden g hh hu (harvestCount src fit τ hh) hx h).elim
  · exact (τ.haltShore g hh hu h).elim
  · exact (τ.haltHemlock g hh hu h).elim
  · obtain ⟨h7,h9|h18⟩ := h.resolve_left (by omega)
    · exact (closeCedar src fit g τ hh h9 h7).elim
    exact (closePear src fit g τ hh h18 h7).elim
  exact h
end Pine71.Contact
end
end UnitOrdinaryFifteen
end PackP16BeechNotesS2

section PackP16GladeSlot
set_option linter.all false
set_option Elab.async false

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Spire Spire.Third

theorem three_size (ha : Station H v) (hw : wt=7 ∨ wt=6 ∧ endWeight H=1) :
    3≤v ∧ v≤wt := by
  obtain ⟨⟨a,b,c⟩,hl,rfl,hp,_⟩ := ha
  obtain ⟨x,hx,he⟩ := located hp
  have hc : Finsupp.weight Clipped.tag x ≤ endWeight H := Finset.le_sup hx
  rw [Clipped.tag_eq] at hc
  simp only [triplet,Slot.mk.injEq] at he
  simp only [Slot.load,Slot.size] at hl ⊢
  omega

theorem two_peak (hn : H≠0) (hu : wt=6) (hr : endWeight H=2) : Station H 2 := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight Clipped.tag)
  change endWeight H = _ at he
  have ht : ord x ≤ wt := Finset.le_sup hx
  rw [ord_eq] at ht
  rw [Clipped.tag_eq] at he
  refine ⟨triplet x,?_,?_,pencil_ne hx,.inl (.inl ?_)⟩ <;>
    simp only [triplet,Slot.load,Slot.size,Slot.mk.injEq] <;> omega

theorem three_peak (hn : H≠0) (hu : wt=6) (hf : tp=3) : Station H 3 := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight DoubleCut.tag)
  change tp = _ at he
  have ht : ord x ≤ wt := Finset.le_sup hx
  rw [ord_eq] at ht
  rw [DoubleCut.tag_eq] at he
  refine ⟨triplet x,?_,?_,pencil_ne hx,.inl (.inr (.inr (.inr ?_)))⟩ <;>
    simp only [triplet,Slot.load,Slot.size,Slot.mk.injEq] <;> omega

theorem seven_peak (hn : toE H≠0) (hu : wt=7) (hq : bw=7) : Station H 3 := by
  obtain ⟨x,hx,he⟩ := (toE H).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight Banner.scale)
  change bw = Banner.tail x at he
  rw [Raw.base_support] at hx
  have ht : ord x ≤ wt := Finset.le_sup hx
  rw [ord_eq] at ht
  rw [Banner.tail_eq] at he
  refine ⟨triplet x,?_,?_,pencil_ne hx,.inl (.inr (.inr (.inl ?_)))⟩ <;>
    simp only [triplet,Slot.load,Slot.size,Slot.mk.injEq] <;> omega

theorem lone_seven (ha : Station H 7) (hu : wt=7) (hc : Ceiling H wt 7) :
    Plane.Lone (toE H) ∧ 7≤(toE H).degreeOf 1 := by
  constructor
  · intro x hx
    rw [Raw.base_support] at hx
    have ht : ord x ≤ wt := Finset.le_sup hx
    rcases le_or_gt (ord x) 6 with ht'|ht'
    · exact .inl ht'
    right
    have hh := hc (triplet x) (by rw [triplet_load];omega) (pencil_ne hx)
    simp only [triplet,Slot.size] at hh
    rw [ord_eq] at ht
    omega
  obtain ⟨⟨a,b,c⟩,hl,hs,hp,_⟩ := ha
  obtain ⟨x,hx,he⟩ := located hp
  refine le_trans ?_ (MvPolynomial.le_degreeOf_of_mem_support 1 (s:=x) (by rw [Raw.base_support]; exact hx))
  simp only [triplet,Slot.mk.injEq] at he
  simp only [Slot.load,Slot.size] at hl hs
  omega

end Pine71.Swell
end
end
end PackP16GladeSlot

section PackP16GladePattern
set_option linter.all false
set_option Elab.async false

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Spire Spire.Third

theorem span_size (hn : H ≠ 0) : tp ≤ sz := by
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight DoubleCut.tag)
  change tp = _ at he
  rw [DoubleCut.tag_eq] at he
  have ht : x.degree ≤ sz := Finset.le_sup (f:=fun y => y.degree) hx
  have hc := triplet_degree x
  simp only [triplet,Slot.size] at hc
  omega

theorem glade_fuel (sp : Special b u) (hb : 3≤b) : 90000000000 ≤ Timber.fuel b u := by
  rcases sp with ⟨rfl,_,hr⟩|⟨rfl,hl,hr⟩
  · interval_cases b <;> decide +kernel
  · clear hb
    interval_cases b <;> decide +kernel

theorem choose_pattern (g : Inlet ρ fam R E) (hh : PrimeCase fam jets R H)
    (sp : Special sz wt) :
    ∃ l h m v, Station H v ∧ (l≤v ∧ v≤h) ∧ Pattern sz wt (endWeight H) tp bw l h m ∧
      (m=5 → pderiv 2 (pderiv 3 (toE H))≠0 ∨ bw=7) ∧
      (endWeight H=2 → m≠0 → 8≤sz ∧ (wt=7 → bw=7 ∨ tp=3 ∧ Plane.Lone (toE H) ∧ 7≤(toE H).degreeOf 1)) ∧
      (endWeight H=2 → tp=2 → bw=6) := by
  have hn := hh.prime.ne_zero
  have hn' := hh.full.prime.ne_zero
  obtain ⟨v,hv,hc,hb⟩ := origin hn
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have ha := widthSix (toE H) hn'
  rw [DoubleCut.base_top] at ha
  have span := brook_span (toE H) hn'
  rw [DoubleCut.base_pair,DoubleCut.base_top] at span
  change 2*tp≤bw ∧ bw≤2*tp+endWeight H ∧ bw≤3*tp at span
  have hs := span_size hn
  rcases sp with ⟨hu,hb₁,hb₂⟩|⟨hu,hb₁,hb₂⟩
  · have hq : endWeight H=1 ∨ endWeight H=2 := by omega
    rcases hq with he|he
    · have hp : pderiv 2 (pderiv 3 (toE H)) ≠ 0 := by
        obtain ⟨table⟩ := g.table
        have ht : endWeight (toE H) ≤ 1 := by rw [DoubleCut.base_top,he]
        by_cases hd : sz≤16
        · exact hh.close_sixteen table g.seed hu hb₁ hd ht
        exact hh.close_seventeen table g.seed hu (by omega) ht
      have hq := Plane.mixed_width hp
      have hsize := three_size hv (.inr ⟨hu,he⟩)
      by_cases hf : tp=2
      · refine ⟨3,min 6 sz,5,v,hv,by omega,?_,fun _ => .inl hp,by omega,by omega⟩
        rw [hu,he,hf,show bw=5 by omega]
        exact .sixWing (by omega)
      have hf' : tp=3 := by omega
      refine ⟨3,3,5,3,three_peak hn hu hf',by omega,?_,fun _ => .inl hp,by omega,by omega⟩
      rw [hu,he,hf',show bw=6 by omega]
      exact .sixWide (by omega)
    have hq : bw=6 := by omega
    have fast : (if 8≤sz then 1 else 0)≠0 → 8≤sz := by split <;> omega
    by_cases hf : tp=2
    · refine ⟨2,2,if 8≤sz then 1 else 0,2,two_peak hn hu he,by omega,?_,by split <;> omega,
        fun _ h => ⟨fast h,by omega⟩,by omega⟩
      rw [hu,he,hf,hq]
      exact .sixTwo
    have hf' : tp=3 := by omega
    refine ⟨3,3,if 8≤sz then 1 else 0,3,three_peak hn hu hf',by omega,?_,by split <;> omega,
      fun _ h => ⟨fast h,by omega⟩,by omega⟩
    rw [hu,he,hf',hq]
    exact .sixThree (by omega)
  have hsize := three_size hv (.inl hu)
  by_cases hq : bw=7
  · have hf : tp=3 := by omega
    have htop := seven_peak hn' hu hq
    by_cases he : endWeight H=1
    · refine ⟨3,3,5,3,htop,by omega,?_,fun _ => .inr hq,by omega,by omega⟩
      rw [hu,he,hf,hq]
      exact .sevenWide
    refine ⟨3,3,1,3,htop,by omega,?_,by omega,fun _ _ => ⟨by omega,fun _ => .inl hq⟩,by omega⟩
    rw [hu,show endWeight H=2 by omega,hf,hq]
    exact .sevenHigh
  by_cases he : endWeight H=1
  · refine ⟨3,7,6,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he]
    rcases show tp=1 ∨ tp=2 ∨ tp=3 by omega with hf|hf|hf
    · rw [hf,show bw=3 by omega]
      exact .sevenOne
    · rcases show bw=4 ∨ bw=5 by omega with h|h
      · rw [hf,h]
        exact .sevenLow
      rw [hf,h]
      exact .sevenMid
    rw [hf,show bw=6 by omega]
    exact .sevenFull
  have he' : endWeight H=2 := by omega
  have hq' : bw=6 := by omega
  by_cases hf : tp=2
  · refine ⟨3,7,0,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he',hf,hq']
    exact .sevenTwo
  have hf' : tp=3 := by omega
  by_cases hn₁ : sz≤15
  · refine ⟨3,7,0,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he',hf',hq']
    exact .sevenThree hn₁
  by_cases hn₂ : v≤6
  · refine ⟨3,6,0,v,hv,by omega,?_,by omega,by omega,by omega⟩
    rw [hu,he',hf',hq']
    exact .sevenNarrow (by omega)
  have : v=7 := by omega
  subst v
  refine ⟨7,7,1,7,hv,by omega,?_,by omega,fun _ _ => ⟨by omega,fun _ => .inr ⟨hf',lone_seven hv hu hc⟩⟩,by omega⟩
  rw [hu,he',hf',hq']
  exact .sevenLone (by omega)

end Pine71.Swell
end
end
end PackP16GladePattern
