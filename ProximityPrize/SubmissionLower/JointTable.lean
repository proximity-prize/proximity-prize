import ProximityPrize.SubmissionLower.TowerReserve
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace aaa.adI.be3
open Finset
open scoped Classical
def kE2:List (ℕ×ℕ):=[
 (7843438991556,26220733),
 (7471037680215,25287506),
 (7105344417504,24357465),
 (6746499865755,23430090),
 (6394644687300,22504981),
 (6049919544471,21581858),
 (5712465099600,20660561),
 (5382422015019,19741050),
 (5059930953060,18823405),
 (4745132576055,17907826),
 (4438167546336,16994633),
 (4139176526235,16084266),
 (3848300178084,15177285),
 (3565679164215,14274370),
 (3291454146960,13376321),
 (3025765788651,12484058),
 (2768754751620,11598621),
 (2523355702464,10734196),
 (2286942520341,9879616),
 (2062477224900,9049716),
 (1847306738130,8233210),
 (1644420564693,7445600),
 (1451138537448,6675463),
 (1270477778031,5938986),
 (1099730898210,5224591),
 (941943279861,4549173),
 (794382523920,3901001),
 (660125835450,3297722),
 (536417553126,2727446),
 (426367117620,2208591),
 (327195473385,1729090),
 (0,0),
 (0,0),
 (0,0),
 (0,0),
 (0,0),
 (0,0)]
def kcB(i:ℕ):=(kE2.getD i (0,0)).1
def ajC(i:ℕ):=(kE2.getD i (0,0)).2
theorem kE1(i:ℕ)(hi:i<37):
  fRc capacity i=kcB i∧fRc hMk i=ajC i:=by
 interval_cases i
 · exact hMs
 · exact hMt
 · exact hMG
 · exact hMT
 · exact hMU
 · exact hMV
 · exact hMW
 · exact hMX
 · exact hMY
 · exact hMZ
 · exact hMv
 · exact hMw
 · exact hMx
 · exact hMy
 · exact hMz
 · exact hMA
 · exact hMC
 · exact hMD
 · exact hME
 · exact hMF
 · exact hMH
 · exact hMI
 · exact hMK
 · exact hML
 · exact hMM
 · exact hMO
 · exact hMP
 · exact hMQ
 · exact hMR
 · exact hMS
 · exact kE3
 · exact kE4
 · exact kE5
 · exact kE6
 · exact kE7
 · exact kE8
 · exact kE9
theorem table(g:ℕ→ℕ→ℕ→ℕ)(data:ℕ→ℕ)(h:∀i:ℕ,i<37→fRc g i=data i):
  rows 109 30 g=loop data 37:=by
 unfold rows
 rw[show 109/3+1=37 by decide,loop_eq,loop_eq]
 exact sum_congr rfl fun i hi=>h i (mem_range.mp hi)
open Module
theorem bfi{k ι:Type} [Field k][Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144):
  ∃F∈aHu pin msg 186 251 109 30 131961 (186*178276),F≠0:=by
 have h:1≤Module.finrank k (aHu pin msg 186 251 109 30 131961 (186*178276)):=
  adH.Tilt.Mix.kE0 (cutFrame:=adH.Tilt.Mix.kEZ) pin msg hn (by decide:30≤30)
   adH.Tilt.Mix.kEX adH.Tilt.Mix.kEY (by decide+kernel)
 by_contra! he
 have hz:aHu pin msg 186 251 109 30 131961 (186*178276)= ⊥ :=
  eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (he F hF)
 rw[hz,finrank_bot] at h
 omega
end aaa.adI.be3
end
