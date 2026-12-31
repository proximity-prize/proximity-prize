import ProximityPrize.SubmissionLower.FourthLeftSum
import ProximityPrize.SubmissionLower.TowerReserve
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed
open Finset
open scoped Classical
section
theorem sum0:subtotal capacity 0=7838800970172∧subtotal demand 0=26220733:=Kq
theorem sum4:subtotal capacity 4=6390861826440∧subtotal demand 4=22504981:=Kq
theorem sum8:subtotal capacity 8=5056943562900∧subtotal demand 8=18823405:=Kq
theorem sum12:subtotal capacity 12=3846039278304∧subtotal demand 12=15177285:=Kq
theorem sum16:subtotal capacity 16=2767142071404∧subtotal demand 16=11598621:=Kq
theorem sum20:subtotal capacity 20=1846244876556∧subtotal demand 20=8233210:=Kq
theorem sum24:subtotal capacity 24=1099109947050∧subtotal demand 24=5224591:=Kq
theorem sum28:subtotal capacity 28=536120500188∧subtotal demand 28=2727446:=Kq
theorem sum32:subtotal capacity 32=0∧subtotal demand 32=0:=Kq
theorem sum36:subtotal capacity 36=0∧subtotal demand 36=0:=Kq

end
section
theorem sum1:subtotal capacity 1=7466618536809∧subtotal demand 1=25287506:=Kq
theorem sum5:subtotal capacity 5=6046341510117∧subtotal demand 5=21581858:=Kq
theorem sum9:subtotal capacity 9=4742333638305∧subtotal demand 9=17907826:=Kq
theorem sum13:subtotal capacity 13=3563588020125∧subtotal demand 13=14274370:=Kq
theorem sum17:subtotal capacity 17=2521890116568∧subtotal demand 17=10734196:=Kq
theorem sum21:subtotal capacity 21=1643479184415∧subtotal demand 21=7445600:=Kq
theorem sum25:subtotal capacity 25=941413965111∧subtotal demand 25=4549173:=Kq
theorem sum29:subtotal capacity 29=426132175932∧subtotal demand 29=2208591:=Kq
theorem sum33:subtotal capacity 33=0∧subtotal demand 33=0:=Kq

end
section
theorem sum2:subtotal capacity 2=7101140856954∧subtotal demand 2=24357465:=Kq
theorem sum6:subtotal capacity 6=5709088015974∧subtotal demand 6=20660561:=Kq
theorem sum10:subtotal capacity 10=4435552604562∧subtotal demand 10=16994633:=Kq
theorem sum14:subtotal capacity 14=3289527721470∧subtotal demand 14=13376321:=Kq
theorem sum18:subtotal capacity 18=2285618412363∧subtotal demand 18=9879616:=Kq
theorem sum22:subtotal capacity 22=1450311444906∧subtotal demand 22=6675463:=Kq
theorem sum26:subtotal capacity 26=793938284544∧subtotal demand 26=3901001:=Kq
theorem sum30:subtotal capacity 30=327016078785∧subtotal demand 30=1729090:=Kq
theorem sum34:subtotal capacity 34=0∧subtotal demand 34=0:=Kq

end
section
theorem sum3:subtotal capacity 3=6742508447775∧subtotal demand 3=23430090:=Kq
theorem sum7:subtotal capacity 7=5379241861179∧subtotal demand 7=19741050:=Kq
theorem sum11:subtotal capacity 11=4136740978839∧subtotal demand 11=16084266:=Kq
theorem sum15:subtotal capacity 15=3023998899507∧subtotal demand 15=12484058:=Kq
theorem sum19:subtotal capacity 19=2061287192682∧subtotal demand 19=9049716:=Kq
theorem sum23:subtotal capacity 23=1269756997047∧subtotal demand 23=5938986:=Kq
theorem sum27:subtotal capacity 27=659758472100∧subtotal demand 27=3297722:=Kq
theorem sum31:subtotal capacity 31=0∧subtotal demand 31=0:=Kq
theorem sum35:subtotal capacity 35=0∧subtotal demand 35=0:=Kq

end
section
def subtotals:List (ℕ×ℕ):=[
 (7838800970172,26220733),
 (7466618536809,25287506),
 (7101140856954,24357465),
 (6742508447775,23430090),
 (6390861826440,22504981),
 (6046341510117,21581858),
 (5709088015974,20660561),
 (5379241861179,19741050),
 (5056943562900,18823405),
 (4742333638305,17907826),
 (4435552604562,16994633),
 (4136740978839,16084266),
 (3846039278304,15177285),
 (3563588020125,14274370),
 (3289527721470,13376321),
 (3023998899507,12484058),
 (2767142071404,11598621),
 (2521890116568,10734196),
 (2285618412363,9879616),
 (2061287192682,9049716),
 (1846244876556,8233210),
 (1643479184415,7445600),
 (1450311444906,6675463),
 (1269756997047,5938986),
 (1099109947050,5224591),
 (941413965111,4549173),
 (793938284544,3901001),
 (659758472100,3297722),
 (536120500188,2727446),
 (426132175932,2208591),
 (327016078785,1729090),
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
  ∃F∈vault pin msg 186 251 109 30 132051 (186*178305),F≠0:=by
 have h:1≤Module.finrank k (vault pin msg 186 251 109 30 132051 (186*178305)):=
  Bevel.Tilt.Mix.facetBound (cutFrame:=Bevel.Tilt.Mix.cutSeed) pin msg hn (by decide:30≤30)
   Bevel.Tilt.Mix.SeedFee186 Bevel.Tilt.Mix.SeedVolume Kq
 by_contra! he
 have hz:vault pin msg 186 251 109 30 132051 (186*178305)= ⊥ :=
  eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (he F hF)
 rw[hz,finrank_bot] at h
 omega

end
end Aster71.Contact.JointSeed
end
