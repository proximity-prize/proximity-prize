import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem sail7_21 : Page 21 7 6485 3090 24000 67 75120922593604146 := by
  refine run_page (i:=297) (x:=951589) (xs:=[
    ⟨303,951717⟩,
    ⟨319,953071⟩,
    ⟨345,957791⟩,
    ⟨382,968383⟩,
    ⟨430,986681⟩,
    ⟨488,1013276⟩,
    ⟨557,1049141⟩,
    ⟨636,1094088⟩,
    ⟨726,1148963⟩,
    ⟨827,1214112⟩,
    ⟨938,1289195⟩,
    ⟨1060,1375185⟩,
    ⟨1192,1471652⟩,
    ⟨1335,1579553⟩,
    ⟨1488,1720103⟩,
    ⟨1652,1872495⟩,
    ⟨1827,2035294⟩,
    ⟨2012,2207543⟩,
    ⟨2208,2390150⟩,
    ⟨2415,2583099⟩,
    ⟨2632,2785445⟩,
    ⟨2859,2997178⟩,
    ⟨3097,3219222⟩,
    ⟨3346,3451571⟩,
    ⟨3605,3693288⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail7_21blk0 : Coverage 21 7 6485 3090 24000 67 75120922593604146 2752491 4995789 :=
  agree (xs:=[
    ⟨6545,96,3257493,80543125960842⟩,
    ⟨6590,89,3603747,85663467767945⟩,
    ⟨6668,85,3935389,90738583649360⟩,
    ⟨6729,81,4262397,95729179473874⟩,
    ⟨6802,78,4590929,100789583258836⟩,
    ⟨6866,75,4924268,105916125560398⟩,
    ⟨6869,74,4995788,107023363625440⟩]) sail7_21 (by decide +kernel)

theorem sailPlan7_21 : Plan 21 7 :=
  assemble sail7_21 sail7_21blk0

end Aster71.Swell
end
