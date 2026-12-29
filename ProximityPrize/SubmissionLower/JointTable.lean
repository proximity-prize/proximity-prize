import ProximityPrize.SubmissionLower.TowerSeeds
import ProximityPrize.SubmissionLower.JointValuesA
import ProximityPrize.SubmissionLower.JointValuesB
import ProximityPrize.SubmissionLower.JointValuesC
import ProximityPrize.SubmissionLower.JointValuesD
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical

def subtotals : List (ℕ × ℕ) := [
  (7838520620472,26220733),
  (7466351246466,25287506),
  (7100886512952,24357465),
  (6742266920370,23430090),
  (6390632969160,22504981),
  (6046125159762,21581858),
  (5708883992616,20660561),
  (5379049968162,19741050),
  (5056763586840,18823405),
  (4742165349090,17907826),
  (4435395755352,16994633),
  (4136595306066,16084266),
  (3845904501672,15177285),
  (3563463842610,14274370),
  (3289413829320,13376321),
  (3023894962242,12484058),
  (2767047741816,11598621),
  (2521804932768,10734196),
  (2285541996006,9879616),
  (2061219053088,9049716),
  (1846184604324,8233210),
  (1643426260182,7445600),
  (1450265428296,6675463),
  (1269717340122,5938986),
  (1099076178540,5224591),
  (941385521718,4549173),
  (793914703776,3901001),
  (659739215700,3297722),
  (536105129196,2727446),
  (426120178968,2208591),
  (327007042230,1729090),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]

def cols (i : ℕ) := (subtotals.getD i (0,0)).1
def fees (i : ℕ) := (subtotals.getD i (0,0)).2

theorem read_sums (i : ℕ) (hi : i < 37) :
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
  · exact sum32
  · exact sum33
  · exact sum34
  · exact sum35
  · exact sum36

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<37 → subtotal g i = data i) :
    rows 109 30 g = loop data 37 := by
  unfold rows
  rw [show 109/3+1=37 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

open Module
theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 186 251 109 30 132078 (186*178324),F ≠ 0 := by
  have h : 1 ≤ Module.finrank k (vault pin msg 186 251 109 30 132078 (186*178324)) :=
    Bevel.Tilt.Stair.facetBound (cutFrame:=Bevel.Tilt.Stair.cutSeed) pin msg hn (by decide : 30 ≤ 30)
      Bevel.Tilt.Stair.SeedFee186 Bevel.Tilt.Stair.SeedVolume (by decide +kernel)
  by_contra! he
  have hz : vault pin msg 186 251 109 30 132078 (186*178324) = ⊥ :=
    eq_bot_iff.mpr fun F hF => (Submodule.mem_bot _).mpr (he F hF)
  rw [hz,finrank_bot] at h
  omega

end Aster71.Contact.JointSeed
end
