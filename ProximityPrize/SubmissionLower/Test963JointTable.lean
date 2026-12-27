import ProximityPrize.SubmissionLower.Test963JointValuesA
import ProximityPrize.SubmissionLower.Test963JointValuesB
import ProximityPrize.SubmissionLower.Test963JointValuesC
import ProximityPrize.SubmissionLower.Test963JointValuesD
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

def subtotals : List (ℕ × ℕ) := [
  (4620398040545,15471230),
  (4369541747026,14840777),
  (4123887960426,14212652),
  (3883560101715,13586437),
  (3648681591863,12961834),
  (3419375851840,12338665),
  (3195766302616,11716872),
  (2977976365161,11096517),
  (2766129460445,10477782),
  (2560349009438,9860969),
  (2360758433110,9246500),
  (2167481152431,8634917),
  (1980640588371,8026882),
  (1800360161900,7423177),
  (1626763293988,6824704),
  (1462128995964,6242566),
  (1304449023600,5668335),
  (1156026445428,5113718),
  (1014829356143,4570213),
  (883185013522,4050149),
  (759037719141,3544932),
  (644739052064,3067531),
  (538209946680,2609247),
  (441828871750,2183727),
  (353496695526,1782175),
  (275620697484,1418946),
  (206081781975,1085130),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals[i]?.getD (0,0)).1
def fees (i : ℕ) := (subtotals[i]?.getD (0,0)).2

theorem read_sums (i : ℕ) (hi : i<32) :
    subtotal capacity i = cols i ∧ subtotal demand i = fees i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
  · exact sum28
  · exact sum29
  · exact sum30
  · exact sum31

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<32 → subtotal g i = data i) :
    rows 95 26 g = loop data 32 := by
  unfold rows
  rw [show 95/3+1=32 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem join {a b c d : ℕ} (ha : a=c) (hb : b=d) (he : c=262144*d+518504056) :
    a = 262144*b+518504056 := by rw [ha,hb,he]

theorem surplus :
    heightSum 132042 (163*178373) = 262144 * bill 163 + 518504056 := by
  have hc := table capacity cols (fun i hi => (read_sums i hi).1)
  have hf := table demand fees (fun i hi => (read_sums i hi).2)
  have ha := (col_rows (show 0 < 132042 by decide) (163*178373)).symm.trans hc
  have hb := (fee_rows 163).symm.trans hf
  exact join ha hb (by decide +kernel)

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 163 220 95 26 132042 (163*178373),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed
end
