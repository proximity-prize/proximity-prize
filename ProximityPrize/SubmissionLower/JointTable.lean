import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.LinearSmallFast19
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical
def subtotals:List (ℕ×ℕ):=[
 (7841670066312,26220733),
 (7469352244782,25287506),
 (7103741209836,24357465),
 (6744977568930,23430090),
 (6393201929520,22504981),
 (6048554899062,21581858),
 (5711177085012,20660561),
 (5381209094826,19741050),
 (5058791535960,18823405),
 (4744065015870,17907826),
 (4437170142012,16994633),
 (4138247521842,16084266),
 (3847437762816,15177285),
 (3564881472390,14274370),
 (3290719258020,13376321),
 (3025091727162,12484058),
 (2768139487272,11598621),
 (2522796523728,10734196),
 (2286437287530,9879616),
 (2062023117516,9049716),
 (1846901507208,8233210),
 (1644061280898,7445600),
 (1450822842636,6675463),
 (1270202634162,5938986),
 (1099493838060,5224591),
 (941741182674,4549173),
 (794212891392,3901001),
 (659985543000,3297722),
 (536304099240,2727446),
 (426277376136,2208591),
 (327126941790,1729090),
 (0,0),
 (0,0),
 (0,0),
 (0,0),
 (0,0),
 (0,0)]
def cols(i:ℕ):=(subtotals.getD i (0,0)).1
def fees(i:ℕ):=(subtotals.getD i (0,0)).2
theorem read_sums(i:ℕ)(hi:i<37):
  subtotal capacity i=cols i∧subtotal demand i=fees i:=by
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
theorem table(g:ℕ→ℕ→ℕ→ℕ)(data:ℕ→ℕ)(h:∀i:ℕ,i<37→subtotal g i=data i):
  rows 109 30 g=loop data 37:=by
 unfold rows
 rw[show 109/3+1=37 by decide,loop_eq,loop_eq]
 exact sum_congr rfl fun i hi=>h i (mem_range.mp hi)
open Module
theorem small_pick{k ι:Type} [Field k][Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144):
  ∃F∈vault pin msg 186 251 109 30 131994 (186*178286),F≠0:=by
 have h:1≤Module.finrank k (vault pin msg 186 251 109 30 131994 (186*178286)):=
  Bevel.Tilt.Mix.facetBound (cutFrame:=Bevel.Tilt.Mix.cutSeed) pin msg hn (by decide:30≤30)
   Bevel.Tilt.Mix.ne7X Bevel.Tilt.Mix.SeedVolume (by decide+kernel)
 by_contra! he
 have hz:vault pin msg 186 251 109 30 131994 (186*178286)= ⊥ :=
  eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (he F hF)
 rw[hz,finrank_bot] at h
 omega
end Aster71.Contact.JointSeed
end
