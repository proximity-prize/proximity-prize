import ProximityPrize.SubmissionLower.P16Fund12z1
import ProximityPrize.SubmissionLower.P16Peaks13at28
import ProximityPrize.SubmissionLower.P16Climb18
import ProximityPrize.SubmissionLower.P16BeckFirth
import ProximityPrize.SubmissionLower.P16GlenPart0
import ProximityPrize.SubmissionLower.P16RiverPart14
import ProximityPrize.SubmissionLower.P16RiverPart7
import ProximityPrize.SubmissionLower.P16RiverPart9
import ProximityPrize.SubmissionLower.P16Hem7x8p2
import ProximityPrize.SubmissionLower.P16Shore7x8p1q7
import ProximityPrize.SubmissionLower.P16AlderNotesS0
import ProximityPrize.SubmissionLower.P16SouthTables
import ProximityPrize.SubmissionLower.P16WillowTable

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
    GoalPacket7101.ExcludeAt 264940000000000000 1 1031 := by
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
  ⟨75000,29250,138750,1480387434090072778982,549,[⟨68745,645,3715062,1296297759652507349⟩,⟨68598,621,3818088,1312097992684790623⟩,⟨68979,622,3920939,1328949621022878163⟩,⟨69110,612,4023781,1345530834752401888⟩,⟨69488,613,4126933,1362474899591776310⟩,⟨69627,604,4229999,1379089382276686513⟩,⟨69779,596,4332718,1395755320577917085⟩,⟨70124,596,4435769,1412577888214127332⟩,⟨70237,587,4538657,1429206453127927963⟩,⟨70603,588,4641680,1446086589912415604⟩,⟨70701,579,4744570,1462680053098109965⟩,⟨71064,580,4847736,1479636089662287829⟩,⟨71175,572,4950623,1496222383892464133⟩,⟨71277,564,5053582,1512900690783094064⟩,⟨71603,564,5156474,1529707032010065406⟩,⟨71692,556,5259706,1546390885163968280⟩,⟨72043,557,5362367,1563226762421534742⟩,⟨72118,549,5465370,1579846723460653103⟩,⟨72308,550,5516856,1588294394026701306⟩],5516857⟩,
  ⟨75000,29250,138750,1482565962413699965830,541,[⟨72184,541,5568451,1596565373409156570⟩,⟨72561,543,5671387,1613376592529462830⟩],5671388⟩,
  ⟨75000,29250,138750,1527590898432194071836,427,[⟨72459,535,5722805,1621667640455624967⟩,⟨72614,535,5774372,1630035319495852902⟩,⟨72802,536,5825961,1638475002557076628⟩,⟨72890,534,5877249,1646854364640690850⟩,⟨72844,528,5928939,1655154661777640964⟩,⟨73030,529,5980245,1663526801532299105⟩,⟨73183,529,6031723,1671948067151023319⟩,⟨73061,521,6083210,1680241797730010987⟩,⟨73247,522,6134908,1688644537634383471⟩,⟨73433,523,6186408,1697073320538077110⟩,⟨73513,521,6237621,1705438769646546460⟩,⟨73486,516,6289091,1713721669245870087⟩,⟨73636,516,6340829,1722138238199913095⟩,⟨73821,517,6392184,1730560086353774012⟩,⟨73679,509,6443543,1738816621930918870⟩,⟨73863,510,6495052,1747207828509898039⟩,⟨74011,510,6546700,1755636406425549119⟩,⟨71065,427,6597988,1762787796116288728⟩],6597989⟩]
theorem beechCellS23_ok : sequenceOK 25 12 3276775 beechCellS23 = true := by decide +kernel
theorem owed8_17_160000_4_8_6083 : JointPlan 17 8 160000000000000000 8 4 24332000000000000 :=
  packetPrice (x:=159779922929) (y:=24320428676) (os:=[⟨⟨9635008,12764511,17147724,21603293,26064041,30528233,34992700,39457948,43924730⟩,⟨5372165,6874198,8611564,10497412,12481296,14665301,16897715,19131394,21365214⟩⟩,⟨⟨9635008,12764511,17202967,21658420,26119098,30583243,35047676,39512900,43979662⟩,⟨5372165,6874198,8611564,10497412,12481296,14683963,16916367,19150040,21383855⟩⟩,⟨⟨9635008,13776021,18214592,22668129,27127620,31590961,36054817,40519605,44986028⟩,⟨5372165,6874198,8611564,10561356,12793097,15025854,17258092,19491648,21725380⟩⟩]) beechCellS23_ok (by decide +kernel) (by decide +kernel)

def beechCellS22 : List Packet := [
  ⟨75000,29250,138750,1454678575019194839495,604,[⟨68388,652,3577039,1273760618302574001⟩,⟨68703,632,3780290,1306196987918013318⟩,⟨68843,622,3881800,1322518565747519550⟩,⟨68971,612,3983131,1338901342379718061⟩,⟨69343,613,4084607,1355498356649867490⟩,⟨69479,604,4186159,1371922337542658288⟩,⟨69824,604,4287848,1388572317853526321⟩],4287849⟩,
  ⟨75000,29250,138750,1474137987311842228602,528,[⟨69944,595,4389215,1404924082484690265⟩,⟨70309,596,4490809,1421617075845436345⟩,⟨70441,588,4592411,1438004269372729381⟩,⟨70537,579,4693921,1454425997110289895⟩,⟨70894,580,4795333,1471005945240726834⟩,⟨70976,571,4897092,1487444821432530781⟩,⟨71329,572,4998321,1504039198791930475⟩,⟨71425,564,5100062,1520457130620025035⟩,⟨71776,565,5201554,1537133470175294241⟩,⟨71858,557,5303011,1553473885450127284⟩,⟨71931,549,5404501,1569915909368959066⟩,⟨72276,550,5506262,1586550978316249135⟩,⟨72336,542,5607786,1602962241191111822⟩,⟨72677,543,5709171,1619575901354434719⟩,⟨72757,536,5810774,1635989829197174663⟩,⟨72876,535,5861293,1644249695357261827⟩,⟨72795,528,5912174,1652432738578878174⟩,⟨72979,529,5962909,1660687018266414393⟩,⟨73130,529,6013644,1668984577773925483⟩],6013645⟩,
  ⟨75000,29250,138750,1506823607164190885707,443,[⟨73041,522,6064419,1677205423770603280⟩,⟨73190,522,6115222,1685442485406923956⟩,⟨73339,522,6166026,1693730302711760538⟩,⟨73523,523,6216786,1702043882992712452⟩,⟨73424,516,6267452,1710205727553151779⟩,⟨73571,516,6318155,1718439040372196297⟩,⟨73719,516,6369204,1726784208315505626⟩,⟨71218,443,6419664,1733962088672882903⟩],6419665⟩]
theorem beechCellS22_ok : sequenceOK 24 12 3145704 beechCellS22 = true := by decide +kernel
theorem owed8_17_160000_4_7_5948 : JointPlan 17 8 160000000000000000 7 4 23792000000000000 :=
  packetPrice (x:=159782161345) (y:=23782093614) (os:=[⟨⟨9634960,12764469,16807429,21263737,25724932,30189421,34654099,39119505,43586408⟩,⟨5140495,6668837,8433048,10343017,12347062,14422045,16654657,18888471,21122390⟩⟩,⟨⟨9634960,12854490,17296245,21751506,26212066,30676133,35140510,39605692,44072421⟩,⟨5140495,6668837,8433048,10343017,12347062,14568698,16801242,19035009,21268894⟩⟩,⟨⟨9634960,13602078,18041199,22495039,26954721,31418193,35882143,40347003,44813482⟩,⟨5140495,6668837,8433048,10343017,12559240,14792315,17024759,19258458,21492292⟩⟩]) beechCellS22_ok (by decide +kernel) (by decide +kernel)

def beechCellS2 : List Packet := [
  ⟨75000,30750,157500,1545777272323141460435,719,[⟨69659,719,3554687,1343052808487145555⟩],3554688⟩,
  ⟨75000,30750,157500,1562965424873809596194,639,[⟨69881,693,3746591,1377858128678489890⟩,⟨69993,681,3842543,1395525059687922686⟩,⟨70382,682,3938495,1413505496661439179⟩,⟨70475,670,4034446,1431124644812638721⟩,⟨70859,671,4130398,1449131870327754737⟩,⟨70957,660,4226350,1466738827257231569⟩,⟨71338,661,4322302,1484833975682025693⟩,⟨71418,650,4418254,1502374557285568982⟩,⟨71487,639,4514206,1520095252610995836⟩,⟨71858,640,4610158,1538043681397748635⟩],4610159⟩,
  ⟨75000,30750,157500,1584296547065546734151,563,[⟨71936,630,4706110,1555730680231356783⟩,⟨72303,631,4802061,1573685883179723909⟩,⟨72366,621,4898013,1591381920402768096⟩,⟨72729,622,4993965,1609350041636815774⟩,⟨72776,612,5089917,1626992424919114113⟩,⟨73135,613,5185869,1644979018865037144⟩,⟨73196,604,5281821,1662612188874247487⟩,⟨73522,604,5377773,1680623345420998176⟩,⟨73569,595,5473725,1698257778898067454⟩,⟨73606,586,5569676,1715999238633559837⟩,⟨73954,587,5665628,1733892884463886959⟩,⟨73977,578,5761580,1751605726303669251⟩,⟨74355,580,5857532,1769559786650311177⟩,⟨74331,570,5953484,1787231583179854273⟩,⟨74707,572,6049436,1805205209331244798⟩,⟨74703,563,6145388,1822893898537483991⟩,⟨75077,565,6241340,1840881889128848362⟩],6241341⟩]
theorem beechCellS2_ok : sequenceOK 24 11 3145704 beechCellS2 = true := by decide +kernel
theorem owed8_17_160000_3_7_7815 : JointPlan 17 8 160000000000000000 7 3 23445000000000000 :=
  packetPrice (x:=159795837733) (y:=23442963915) (os:=[⟨⟨10357819,13618248,17456217,22140539,26831180,31524264,36217632,40912812,45608494⟩,⟨3024364,4384424,5920807,7544135,9214344,10912627,12626698,14351790,16085493⟩⟩,⟨⟨10357819,13618248,17876627,22559938,27249972,31942654,36635736,41330704,46026222⟩,⟨3024364,4384424,5920807,7544135,9214344,10912627,12626698,14351790,16100901⟩⟩,⟨⟨10357819,13719944,18386438,23068624,27757970,32450191,37142945,41837666,46532993⟩,⟨3024364,4384424,5920807,7544135,9214344,10912627,12626698,14372598,16134550⟩⟩]) beechCellS2_ok (by decide +kernel) (by decide +kernel)

def beechCellS20 : List Packet := [
  ⟨75000,29250,138750,1473156444194171582477,542,[⟨67643,666,3301397,1228862424557327154⟩,⟨68102,652,3498536,1260633966833547186⟩,⟨68239,641,3597343,1276405762538560032⟩,⟨68384,631,3695923,1292263961188668223⟩,⟨68690,629,3794421,1308414057315201704⟩,⟨68884,622,3893115,1324341004167777834⟩,⟨69025,613,3991824,1340319388783451073⟩,⟨69365,613,4090570,1356463898969166788⟩,⟨69490,604,4188968,1372352974454835157⟩,⟨69849,605,4287618,1388533472307462333⟩,⟨69961,596,4386423,1404468203722485485⟩,⟨70316,597,4484870,1420641479577010784⟩,⟨70413,588,4583488,1436516731961206031⟩,⟨70580,582,4682227,1452586081254847896⟩,⟨70848,580,4780764,1468602033483074777⟩,⟨70949,572,4879603,1484609501087143428⟩,⟨71294,573,4978200,1500743633222379712⟩,⟨71353,564,5076873,1516660424483624273⟩,⟨71695,565,5175571,1532844003343544716⟩,⟨71769,557,5274098,1548736401684083502⟩,⟨72108,558,5372722,1564934335332667409⟩,⟨72170,550,5471480,1580841762186570665⟩,⟨72222,542,5569865,1596785361026932640⟩,⟨72555,543,5668697,1612926255670540114⟩],5668698⟩,
  ⟨75000,29250,138750,1477379554615087713663,529,[⟨72627,536,5767116,1628869887250287418⟩,⟨72958,537,5866021,1645039648428563374⟩,⟨72986,529,5964699,1660979486122933091⟩,⟨73166,530,6013858,1669022094681360881⟩,⟨73313,530,6063016,1677119754739256920⟩],6063017⟩]
theorem beechCellS20_ok : sequenceOK 22 12 2883562 beechCellS20 = true := by decide +kernel
theorem owed8_17_160000_4_5_2276 : JointPlan 17 8 160000000000000000 5 4 9104000000000000 :=
  packetPrice (x:=159786638179) (y:=9097423490) (os:=[⟨⟨9634864,12764385,17195812,21651280,26111967,30576118,35040557,39505783,43972548⟩,⟨6490364,7885807,9513117,11294217,13246458,15477899,17709293,19942271,22175588⟩⟩,⟨⟨9634864,12847008,17288793,21744069,26204640,30668712,35133095,39598279,44065012⟩,⟨6490364,7885807,9513117,11294217,13297473,15528862,17760221,19993175,22226474⟩⟩]) beechCellS20_ok (by decide +kernel) (by decide +kernel)

def beechCellS43 : List Packet := [
  ⟨75000,29250,138750,1705100297051132731865,501,[⟨69361,585,4288746,1446693142141426960⟩,⟨69601,565,4517379,1482949789432380386⟩,⟨69754,557,4631695,1501370860028581613⟩,⟨69896,549,4746012,1519814626717043516⟩,⟨70276,550,4860328,1538591264869660686⟩,⟨70433,543,4974645,1557099843443214571⟩,⟨70551,535,5088961,1575566574419598159⟩,⟨70924,536,5203278,1594317838986679098⟩,⟨71058,529,5317594,1612798401769350282⟩,⟨71182,522,5431911,1631272350591834217⟩,⟨71549,523,5546227,1650031082286970363⟩,⟨71661,516,5660544,1668510287168547546⟩,⟨71829,511,5774860,1687084274321250418⟩,⟨72157,511,5889177,1705747785782512650⟩,⟨72248,504,6003493,1724230717097878893⟩,⟨72468,501,6117810,1742889871422687686⟩],6117811⟩,
  ⟨75000,29250,138750,1720376475291704292076,461,[⟨72719,499,6232126,1761459152007945922⟩,⟨72789,492,6346443,1779967588150588610⟩,⟨73105,492,6460759,1798696870475636498⟩,⟨73235,487,6575076,1817169146209572514⟩,⟨73322,481,6689392,1835728816703472581⟩,⟨73669,482,6803709,1854452401241673242⟩,⟨73744,476,6918025,1872907494607506029⟩,⟨73852,471,7032342,1891504754119894056⟩,⟨74154,471,7146658,1910160366540601785⟩,⟨74252,466,7260975,1928683117921734079⟩,⟨74195,461,7318133,1937942870984823039⟩,⟨74343,461,7375291,1947231095551261512⟩,⟨74491,461,7432450,1956536409133475606⟩,⟨74639,461,7489608,1965888040725605134⟩],7489609⟩]
theorem beechCellS43_ok : sequenceOK 29 13 3801059 beechCellS43 = true := by decide +kernel
theorem owed8_17_160000_5_12_2212 : JointPlan 17 8 160000000000000000 12 5 11060000000000000 :=
  packetPrice (x:=159757292874) (y:=11016420626) (os:=[⟨⟨9635496,13065217,17506177,21961016,26421318,30885210,35349463,39814551,44281208⟩,⟨7940597,9697441,11745802,13986960,16364155,18838508,21380801,23994529,26786631⟩⟩,⟨⟨9635496,13421551,17861261,22315425,26775309,31238918,35702968,40167903,44634440⟩,⟨7940597,9697441,11745802,13986960,16364155,18838508,21380801,24138255,26930290⟩⟩]) beechCellS43_ok (by decide +kernel) (by decide +kernel)

def beechCellS18 : List Packet := [
  ⟨75000,29250,138750,1417867068327374719121,652,[⟨66870,681,3025396,1183846385398476715⟩,⟨67255,662,3216894,1214540883219844224⟩,⟨67773,652,3408392,1245675854865118520⟩],3408393⟩,
  ⟨75000,29250,138750,1442584373789329773873,543,[⟨67905,641,3504141,1261075726814909919⟩,⟨68270,642,3599890,1276818687610446475⟩,⟨68405,632,3695639,1292203108356616233⟩,⟨68551,623,3791388,1307716463948378649⟩,⟨68886,623,3887137,1323336790966839815⟩,⟨68995,613,3982886,1338807636669517678⟩,⟨69348,614,4078635,1354474638071138954⟩,⟨69442,604,4174384,1369958239212190020⟩,⟨69791,605,4270133,1385639239555913264⟩,⟨69894,596,4365882,1401109311737095682⟩,⟨70239,597,4461631,1416770322795441691⟩,⟨70328,588,4557380,1432219700204222859⟩,⟨70671,589,4653129,1447960301597044524⟩,⟨70746,580,4748878,1463388965722834979⟩,⟨71085,581,4844627,1479108144626110060⟩,⟨71174,573,4940376,1494544754444074217⟩,⟨71254,565,5036125,1510055974963379671⟩,⟨71558,565,5131874,1525669873303455991⟩,⟨71625,557,5227623,1541156545989645240⟩,⟨71955,558,5323372,1556821210787310139⟩,⟨72010,550,5419121,1572308835942225619⟩,⟨72337,551,5514870,1587976929683565972⟩,⟨72379,543,5610619,1603406199349246935⟩,⟨72704,544,5706368,1619134880308648368⟩],5706369⟩]
theorem beechCellS18_ok : sequenceOK 20 12 2621420 beechCellS18 = true := by decide +kernel
theorem owed8_17_160000_4_3_2056 : JointPlan 17 8 160000000000000000 3 4 8224000000000000 :=
  packetPrice (x:=159791115013) (y:=8220120690) (os:=[⟨⟨9634767,12764302,16557145,21014028,25475567,29940284,34405123,38870648,43337643⟩,⟨5721739,7187659,8887577,10738689,12692755,14716163,16890356,19123996,21357793⟩⟩,⟨⟨9634767,12764302,17188736,21644220,26104916,30569074,35033516,39498746,43965513⟩,⟨5721739,7187659,8887577,10738689,12692755,14909861,17142074,19375621,21609350⟩⟩]) beechCellS18_ok (by decide +kernel) (by decide +kernel)

def beechCellS40 : List Packet := [
  ⟨75000,29250,138750,1641096049130565621596,573,[⟨68378,602,3875059,1379239641264992478⟩,⟨68634,581,4095029,1414179154619780395⟩,⟨69156,573,4314999,1449966990423127788⟩],4315000⟩,
  ⟨75000,29250,138750,1670413004664621897611,477,[⟨69310,565,4424983,1467740757781173336⟩,⟨69453,557,4534968,1485512320365255658⟩,⟨69824,558,4644953,1503563567539455502⟩,⟨69953,550,4754938,1521297742905760231⟩,⟨70293,550,4864923,1539360850722807298⟩,⟨70436,543,4974908,1557122994685559742⟩,⟨70570,536,5084893,1574922823011977125⟩,⟨70930,537,5194878,1592928509131263308⟩,⟨71052,530,5304862,1610711433017148014⟩,⟨71196,524,5414847,1628583252079962520⟩,⟨71520,524,5524832,1646561839011998131⟩,⟨71620,517,5634817,1664297504898651628⟩,⟨71940,517,5744802,1682354594022182354⟩,⟨72061,511,5854787,1700123258629155947⟩,⟨72141,504,5964772,1717935466272783157⟩,⟨72486,505,6074757,1735912181557612380⟩,⟨72589,499,6184741,1753734217250130756⟩,⟨72684,493,6294726,1771581802200185716⟩,⟨72989,493,6404711,1789551899474097898⟩,⟨73072,487,6514696,1807295041099079304⟩,⟨73411,488,6624681,1825375506471740506⟩,⟨73484,482,6734666,1843111399604545526⟩,⟨73589,477,6844651,1860998333107460039⟩,⟨73884,477,6954636,1878970690911165808⟩],6954637⟩]
theorem beechCellS40_ok : sequenceOK 26 13 3407846 beechCellS40 = true := by decide +kernel
theorem owed8_17_160000_5_9_1939 : JointPlan 17 8 160000000000000000 9 5 9695000000000000 :=
  packetPrice (x:=159764008125) (y:=9663560800) (os:=[⟨⟨9635351,12764808,16991596,21447496,25908445,30372772,34837334,39302654,43769491⟩,⟨7463562,9263786,11356800,13641161,16057031,18564637,21135038,23751101,26401629⟩⟩,⟨⟨9635351,13271688,17711913,22166355,26626412,31090139,35554274,40019272,44485860⟩,⟨7463562,9263786,11356800,13641161,16057031,18564637,21135038,23827653,26619971⟩⟩]) beechCellS40_ok (by decide +kernel) (by decide +kernel)

def beechCellS37 : List Packet := [
  ⟨75000,29250,138750,1584851666975348884126,581,[⟨67335,620,3461373,1311758395803626156⟩,⟨67779,606,3672679,1345775117823745640⟩,⟨68322,598,3883986,1380247798262213254⟩,⟨68637,581,4095292,1414167567323601244⟩],4095293⟩,
  ⟨75000,29250,138750,1609781519239312608155,493,[⟨68767,572,4200945,1431198072673788404⟩,⟨69131,573,4306599,1448545018844060504⟩,⟨69271,565,4412252,1465580576768767703⟩,⟨69427,558,4517905,1482720957739129638⟩,⟨69759,558,4623558,1500012177147530680⟩,⟨69876,550,4729212,1517092490923665512⟩,⟨70229,551,4834865,1534381737632353481⟩,⟨70361,544,4940518,1551491881085983791⟩,⟨70484,537,5046171,1568626014338678661⟩,⟨70803,537,5151825,1585877975939676887⟩,⟨70913,530,5257478,1602952209332860812⟩,⟨71258,531,5363131,1620270880449164628⟩,⟨71357,524,5468784,1637357886128767370⟩,⟨71668,524,5574438,1654687787012115660⟩,⟨71754,517,5680091,1671709203628787765⟩,⟨71865,511,5785744,1688846292149218194⟩,⟨72168,511,5891397,1706110410601026836⟩,⟨72268,505,5997051,1723188034762374165⟩,⟨72568,505,6102704,1740530759323456767⟩,⟨72657,499,6208357,1757570333176758309⟩,⟨72739,493,6314010,1774672161341276207⟩,⟨73068,494,6419664,1791971233542767663⟩],6419665⟩]
theorem beechCellS37_ok : sequenceOK 23 13 3014633 beechCellS37 = true := by decide +kernel
theorem owed8_17_160000_5_6_2128 : JointPlan 17 8 160000000000000000 6 5 10640000000000000 :=
  packetPrice (x:=159770723375) (y:=10620700974) (os:=[⟨⟨9635207,12764683,16942145,21398154,25859169,30323538,34788132,39253475,43720329⟩,⟨6185404,8124014,10358655,12772311,15297829,17895817,20540226,23217192,25918305⟩⟩,⟨⟨9635207,13131518,17572240,22026950,26487173,30951012,35415227,39880286,44346921⟩,⟨6185404,8124014,10358655,12772311,15297829,17895817,20540226,23217192,26007329⟩⟩]) beechCellS37_ok (by decide +kernel) (by decide +kernel)

def beechCellS34 : List Packet := [
  ⟨75000,29250,138750,1549669268458333581758,599,[⟨66244,640,3047686,1244388056422087934⟩,⟨66676,624,3250329,1276910840071466359⟩,⟨67210,615,3452973,1309920846609432376⟩,⟨67744,607,3655616,1342950913892347736⟩,⟨68260,599,3858259,1375994919230260071⟩],3858260⟩,
  ⟨75000,29250,138750,1572444894466681669368,511,[⟨68398,590,3959580,1392171116245562894⟩,⟨68527,581,4060902,1408495334870920852⟩,⟨68669,573,4162224,1424922310631876678⟩,⟨68995,573,4263546,1441468248505065227⟩,⟨69123,565,4364867,1457832852111867962⟩,⟨69470,566,4466189,1474449119747483115⟩,⟨69585,558,4567510,1490788096980122502⟩,⟨69903,558,4668832,1507433398375401044⟩,⟨70031,551,4770153,1523748963202007897⟩,⟨70180,545,4871475,1540256930763563660⟩,⟨70462,544,4972797,1556764593101529037⟩,⟨70570,537,5074119,1573124378434623515⟩,⟨70905,538,5175440,1589723807359169638⟩,⟨70973,530,5276762,1606107744887952987⟩,⟨71305,531,5378083,1622730210043245117⟩,⟨71390,524,5479405,1639048969709017755⟩,⟨71468,517,5580726,1655502045095666596⟩,⟨71794,518,5682048,1672036246138219606⟩,⟨71860,511,5783370,1688422428480435548⟩,⟨72184,512,5884692,1705010154101261330⟩],5884693⟩]
theorem beechCellS34_ok : sequenceOK 20 13 2621420 beechCellS34 = true := by decide +kernel
theorem owed8_17_160000_5_3_1565 : JointPlan 17 8 160000000000000000 3 5 7825000000000000 :=
  packetPrice (x:=159777438625) (y:=7811453103) (os:=[⟨⟨9635062,12764557,16835886,21292129,25753286,30217749,34682409,39147802,43614695⟩,⟨6254874,8185384,10411617,12817821,15337211,17930270,20570715,23244463,25942929⟩⟩,⟨⟨9635062,12984303,17425565,21880565,26340965,30804924,35269225,39734349,44201033⟩,⟨6254874,8185384,10411617,12817821,15337211,17930270,20570715,23244463,26003719⟩⟩]) beechCellS34_ok (by decide +kernel) (by decide +kernel)

def beechCellS47 : List Packet := [
  ⟨75000,29250,138750,1808346087164003493214,553,[⟨66381,591,3345768,1349688714875031254⟩,⟨66766,574,3565332,1384945657765415081⟩,⟨67324,567,3784896,1420760356759145955⟩,⟨67864,560,4004460,1456545457274296725⟩,⟨68387,553,4224024,1492344481756831494⟩],4224025⟩,
  ⟨75000,29250,138750,1848518551499603195523,472,[⟨68532,545,4333806,1509970634112471539⟩,⟨68691,538,4443588,1527632517150209818⟩,⟨68843,531,4553370,1545441532903396126⟩,⟨69170,531,4663152,1563390935990659990⟩,⟨69309,524,4772934,1581156709339584068⟩,⟨69494,519,4882716,1599004519647931228⟩,⟨69786,518,4992498,1616915998344649477⟩,⟨69932,512,5102280,1634674181988551911⟩,⟨70248,512,5212062,1652679668404933537⟩,⟨70383,506,5321844,1670395523724046717⟩,⟨70511,500,5431626,1688208541441646591⟩,⟨70819,500,5541408,1706138908677377783⟩,⟨70936,494,5651190,1723899851900976776⟩,⟨71078,489,5760972,1741753910748034265⟩,⟨71379,489,5870754,1759626679763252630⟩,⟨71478,483,5980536,1777408754595601637⟩,⟨71811,484,6090318,1795452086608110762⟩,⟨71899,478,6200100,1813159366695684329⟩,⟨71980,472,6309882,1830944456329800091⟩,⟨72308,473,6419664,1848941654940745157⟩],6419665⟩]
theorem beechCellS47_ok : sequenceOK 22 14 2883562 beechCellS47 = true := by decide +kernel
theorem owed8_17_160000_6_5_4514 : JointPlan 17 8 160000000000000000 5 6 27084000000000000 :=
  packetPrice (x:=159759285404) (y:=27047152141) (os:=[⟨⟨9635453,12764897,17121185,21576808,26037590,30501804,34966287,39431547,43898337⟩,⟨9060362,11211001,13893857,17230088,20573095,23919146,27266789,30615354,33964497⟩⟩,⟨⟨9635453,13317506,17757570,22211927,26671930,31135621,35599729,40064708,44531280⟩,⟨9060362,11236604,14550794,17885606,21227765,24573263,27920520,31268804,34617733⟩⟩]) beechCellS47_ok (by decide +kernel) (by decide +kernel)

def beechCellS6 : List Packet := [
  ⟨75000,33750,150000,2248880189232140273829,565,[⟨72000,724,4106269,1754711697903906104⟩,⟨72168,697,4309724,1801727768790200039⟩,⟨72683,686,4513179,1849969389307324169⟩,⟨73199,676,4716633,1898227956553920416⟩,⟨73693,666,4920088,1946534656292794853⟩,⟨74164,656,5123543,1994817714282158356⟩,⟨74221,633,5326998,2042147419254047308⟩,⟨74663,624,5530452,2090379103102825818⟩,⟨75117,616,5733907,2138675677055738961⟩,⟨75519,607,5937362,2186897658325016923⟩,⟨75935,599,6140817,2235168840081705287⟩,⟨76333,591,6344271,2283461834241373975⟩,⟨76305,572,6547726,2330883616438477445⟩,⟨76692,565,6751181,2379112567560203984⟩],6751182⟩,
  ⟨75000,33750,150000,2252511398450192738954,558,[⟨77063,558,6954636,2427341329483378948⟩],6954637⟩]
theorem beechCellS6_ok : sequenceOK 28 11 3669988 beechCellS6 = true := by decide +kernel
theorem owed8_17_160000_3_11_851 : JointPlan 17 8 160000000000000000 11 3 2553000000000000 :=
  packetPrice (x:=159786884066) (y:=2549613465) (os:=[⟨⟨10712842,14693466,19821008,24963535,30111534,35262091,40414035,45566811,50720123⟩,⟨9024062,9996648,11196125,12523984,14144226,16065171,17990342,19917961,21847103⟩⟩,⟨⟨10712842,14748187,19875533,25017956,30165892,35316406,40468320,45621073,50774368⟩,⟨9024062,9996648,11196125,12523984,14200211,16121071,18046181,19973756,21902864⟩⟩]) beechCellS6_ok (by decide +kernel) (by decide +kernel)

def beechCellS27 : List Packet := [
  ⟨75000,31872,109500,1989955427421576407460,658,[⟨71054,658,4266455,1655280871958767037⟩],4266456⟩,
  ⟨75000,31872,109500,2047836385315680402303,508,[⟨71121,629,4483943,1697913175525026847⟩,⟨71650,620,4701431,1742398439418516548⟩,⟨72184,612,4918918,1786901479700634797⟩,⟨72699,604,5136406,1831457425954612353⟩,⟨72892,586,5353894,1875243987747234569⟩,⟨73356,578,5571382,1919675021539335449⟩,⟨73833,571,5788869,1964190139165721782⟩,⟨74293,564,6006357,2008726014417892257⟩,⟨74384,547,6223845,2052490079651660860⟩,⟨74835,541,6441333,2097035739933777132⟩,⟨75270,535,6658820,2141519782841193524⟩,⟨75652,528,6876308,2185983524465616468⟩,⟨75736,514,7093796,2229885022909712634⟩,⟨76117,508,7311284,2274335704475698325⟩],7311285⟩]
theorem beechCellS27_ok : sequenceOK 29 12 3801059 beechCellS27 = true := by decide +kernel
theorem owed8_17_160000_4_12_1954 : JointPlan 17 8 160000000000000000 12 4 7816000000000000 :=
  packetPrice (x:=159770969262) (y:=7797768923) (os:=[⟨⟨9318484,12901263,17219401,22080132,26944883,31810997,36677838,41544078,46412653⟩,⟨9711089,11039597,12631246,14387262,16460994,18884941,21312385,23740829,26172599⟩⟩,⟨⟨9318484,13138976,17990412,22849741,27713669,32579246,37445710,42311672,47180034⟩,⟨9711089,11039597,12910373,15309106,17723918,20146185,22572432,24999989,27431078⟩⟩]) beechCellS27_ok (by decide +kernel) (by decide +kernel)

def beechCellS30 : List Packet := [
  ⟨75000,31872,109500,2087372304912770401938,631,[⟨71865,631,4680142,1739304998002369399⟩],4680143⟩,
  ⟨75000,31872,109500,2165225667369291375479,490,[⟨72083,610,4906293,1784432982087567551⟩,⟨72626,602,5132444,1830808996738034130⟩,⟨72875,585,5358595,1876410565625484037⟩,⟨73366,577,5584746,1922653492358921709⟩,⟨73869,570,5810897,1968975574130957057⟩,⟨74354,563,6037048,2015310500968741412⟩,⟨74503,547,6263199,2060842304109364139⟩,⟨74978,541,6489350,2107153719589888717⟩,⟨75400,534,6715501,2153426351835316712⟩,⟨75530,520,6941652,2199130841159360688⟩,⟨75948,514,7167803,2245352504171010037⟩,⟨76393,509,7393954,2291740977560289487⟩,⟨76781,503,7620105,2337967356130886930⟩,⟨76845,490,7846256,2383632345390067970⟩],7846257⟩]
theorem beechCellS30_ok : sequenceOK 32 12 4194272 beechCellS30 = true := by decide +kernel
theorem owed8_17_160000_4_15_1860 : JointPlan 17 8 160000000000000000 15 4 7440000000000000 :=
  packetPrice (x:=159764254011) (y:=7416774109) (os:=[⟨⟨9318613,12901371,17331275,22191790,27056415,31922448,36789232,41655430,46523974⟩,⟨11031677,12275162,13799156,15708999,18116475,20534163,22957324,25382682,27812136⟩⟩,⟨⟨9318613,13263736,18114761,22973882,27837686,32703181,37569587,42435505,47303834⟩,⟨11031677,12714458,15033841,17414877,19819292,22234804,24656356,27080486,29508976⟩⟩]) beechCellS30_ok (by decide +kernel) (by decide +kernel)

def beechCellS7 : List Packet := [
  ⟨75000,33750,150000,2283828270115031759151,550,[⟨72560,724,4244165,1788817890968284531⟩,⟨72390,684,4450507,1834977506543132809⟩,⟨72919,674,4656850,1883930977075638329⟩,⟨73425,664,4863192,1932897031748360135⟩,⟨73907,654,5069535,1981810482884851836⟩,⟨74397,645,5275877,2030869191729250945⟩,⟨74865,636,5482220,2079858403484679755⟩,⟨74895,614,5688562,2127871647787045978⟩,⟨75340,606,5894905,2176803640539606893⟩,⟨75766,598,6101247,2225706137103715693⟩,⟨76174,590,6307590,2274656132683431602⟩,⟨76564,582,6513932,2323648698570527964⟩,⟨76555,564,6720275,2371849719044053329⟩,⟨76935,557,6926617,2420736709404855471⟩,⟨77299,550,7132960,2469651381040946912⟩],7132961⟩]
theorem beechCellS7_ok : sequenceOK 29 11 3801059 beechCellS7 = true := by decide +kernel
theorem owed8_17_160000_3_12_851 : JointPlan 17 8 160000000000000000 12 3 2553000000000000 :=
  packetPrice (x:=159784645649) (y:=2549275853) (os:=[⟨⟨10712894,14812489,19939606,25081909,30229771,35380236,40532114,45684841,50838114⟩,⟨9424107,10371380,11552963,12862821,14722712,16641527,18565255,20491846,22420225⟩⟩]) beechCellS7_ok (by decide +kernel) (by decide +kernel)

def beechCellS11 : List Packet := [
  ⟨75000,33750,150000,2406276062202168502908,543,[⟨73822,688,4795747,1920203568131553654⟩,⟨74529,655,5231534,2022083472623530541⟩,⟨74622,632,5449427,2072403246221876227⟩,⟨75139,624,5667321,2124243698893797901⟩,⟨75237,604,5885214,2175029841270187961⟩,⟨75701,596,6103108,2226769592623024140⟩,⟨76144,588,6321001,2278438862285315077⟩,⟨76606,581,6538895,2330313110526654399⟩,⟨76630,563,6756788,2381173830213057241⟩,⟨77044,556,6974682,2432881153936199437⟩,⟨77481,550,7192575,2484662104950029984⟩,⟨77861,543,7410469,2536340362346786716⟩],7410470⟩,
  ⟨75000,33750,150000,2423808990926964379233,521,[⟨77837,527,7628362,2587322085285922042⟩,⟨78217,521,7846256,2639024876040543329⟩],7846257⟩]
theorem beechCellS11_ok : sequenceOK 33 11 4325343 beechCellS11 = true := by decide +kernel
theorem owed8_17_160000_3_16_851 : JointPlan 17 8 160000000000000000 16 3 2553000000000000 :=
  packetPrice (x:=159775691982) (y:=2547925403) (os:=[⟨⟨10713104,14870503,19997417,25139612,30287407,35437827,40589673,45742376,50895631⟩,⟨10884954,11738658,12880197,14746796,16643131,18553499,20471445,22393880,24319157⟩⟩,⟨⟨10713104,15062103,20188364,25330210,30477791,35628066,40779809,45932434,51085628⟩,⟨10884954,11738658,13174392,15040205,16935987,18845953,20763600,22685803,24610899⟩⟩]) beechCellS11_ok (by decide +kernel) (by decide +kernel)

def beechCellS14 : List Packet := [
  ⟨75000,33750,150000,2229177545790151451882,592,[⟨74740,665,5209433,2019087232781501527⟩,⟨75472,635,5662547,2125255767558751475⟩,⟨76121,607,6115660,2231621968643841893⟩,⟨77109,592,6568774,2339809855880783281⟩],6568775⟩,
  ⟨75000,33750,150000,2271365183702469332532,502,[⟨76711,562,6795330,2390788811722114290⟩,⟨77189,556,7021887,2444701974997677439⟩,⟨77610,549,7248444,2498504668758414920⟩,⟨77634,533,7475001,2551523182433346361⟩,⟨78052,527,7701557,2605319619036996234⟩,⟨78454,521,7928114,2659099853968151471⟩,⟨78887,516,8154671,2713007711459872180⟩,⟨78883,502,8381228,2766106551592458837⟩],8381229⟩]
theorem beechCellS14_ok : sequenceOK 36 11 4718556 beechCellS14 = true := by decide +kernel
theorem owed8_17_160000_3_19_7509 : JointPlan 17 8 160000000000000000 19 3 22527000000000000 :=
  packetPrice (x:=159768976732) (y:=22520912566) (os:=[⟨⟨10713261,14494956,19623226,24766136,29914368,35065080,40217135,45369994,50523371⟩,⟨4608521,5913188,7421307,9058087,10778206,12553270,14388477,16321307,18254225⟩⟩,⟨⟨10713261,15241251,20366925,25508455,30655839,35805982,40957629,46110182,51263320⟩,⟨4608521,5913188,7421307,9058087,10778206,12609420,14542033,16474816,18407700⟩⟩]) beechCellS14_ok (by decide +kernel) (by decide +kernel)

def beechCellS16 : List Packet := [
  ⟨75000,33750,150000,2271774338209891806906,551,[⟨75086,643,5485224,2083568076478336445⟩,⟨75823,615,5949889,2192840238797313271⟩,⟨76848,599,6414553,2303796148837526532⟩,⟨77441,574,6879218,2412941754149991336⟩,⟨77986,551,7343882,2522242047565446931⟩],7343883⟩,
  ⟨75000,33750,150000,2304164185975028974756,489,[⟨77978,534,7576214,2576146762104758878⟩,⟨78411,528,7808547,2631450215822141100⟩,⟨78420,513,8040879,2685782688301969606⟩,⟨78856,508,8273211,2740975509508251813⟩,⟨79280,503,8505543,2796323390178403382⟩,⟨79247,489,8737876,2850692907186585979⟩],8737877⟩]
theorem beechCellS16_ok : sequenceOK 38 11 4980698 beechCellS16 = true := by decide +kernel
theorem owed8_17_160000_3_21_8015 : JointPlan 17 8 160000000000000000 21 3 24045000000000000 :=
  packetPrice (x:=159764499898) (y:=24038237341) (os:=[⟨⟨10713366,14804930,19932071,25074387,30222256,35372726,40524608,45677337,50830613⟩,⟨4676990,5974152,7474568,9104338,10818542,12588753,14489103,16421889,18354775⟩⟩,⟨⟨10713366,15371816,20497075,25638379,30785624,35935672,41087250,46239751,51392849⟩,⟨4676990,5974152,7474568,9104338,10818542,12677893,14610454,16543201,18476060⟩⟩]) beechCellS16_ok (by decide +kernel) (by decide +kernel)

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
