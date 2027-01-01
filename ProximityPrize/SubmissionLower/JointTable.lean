import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.JointValuesD
import ProximityPrize.SubmissionLower.JointValuesD
import ProximityPrize.SubmissionLower.JointValuesD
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
def subtotals:List (ℕ×ℕ):=[
 (7840138437676,26220733),
 (7467892902637,25287506),
 (7102353063142,24357465),
 (6743659478975,23430090),
 (6391952709920,22504981),
 (6047373315761,21581858),
 (5710061856282,20660561),
 (5380158891267,19741050),
 (5057804980500,18823405),
 (4743140683765,17907826),
 (4436306560846,16994633),
 (4137443171527,16084266),
 (3846691075592,15177285),
 (3564190832825,14274370),
 (3290083003010,13376321),
 (3024508145931,12484058),
 (2767606821372,11598621),
 (2522312424744,10734196),
 (2285999902039,9879616),
 (2061630002526,9049716),
 (1846550714408,8233210),
 (1643750272835,7445600),
 (1450549576198,6675463),
 (1269964477551,5938986),
 (1099288653450,5224591),
 (941566266603,4549173),
 (794066079392,3901001),
 (659864128800,3297722),
 (536205916064,2727446),
 (426199716876,2208591),
 (327067639305,1729090),
 (0,0),
 (0,0),
 (0,0),
 (0,0),
 (0,0),
 (0,0)]
def cols(i:ℕ):=(subtotals.getD i (0,0)).1
def fees(i:ℕ):=(subtotals.getD i (0,0)).2
theorem table(g:ℕ→ℕ→ℕ→ℕ)(data:ℕ→ℕ)(h:∀i:ℕ,i<37→subtotal g i=data i):
  rows 109 30 g=loop data 37:=by
 unfold rows
 rw[show 109/3+1=37 by decide,loop_eq,loop_eq]
 exact sum_congr rfl fun i hi=>h i (mem_range.mp hi)
open Module
theorem small_pick{k ι:Type} [Field k][Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144):
  ∃F∈vault pin msg 186 251 109 30 132023 (186*178295),F≠0:=by
 have h:1≤Module.finrank k (vault pin msg 186 251 109 30 132023 (186*178295)):=
  Bevel.Tilt.Mix.facetBound (cutFrame:=Bevel.Tilt.Mix.cutSeed) pin msg hn (by decide:30≤30)
   Bevel.Tilt.Mix.nf6s Bevel.Tilt.Mix.SeedVolume (by decide+kernel)
 by_contra! he
 have hz:vault pin msg 186 251 109 30 132023 (186*178295)= ⊥ :=
  eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (he F hF)
 rw[hz,finrank_bot] at h
 omega
end Aster71.Contact.JointSeed
end
