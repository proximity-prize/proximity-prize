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

theorem sail8_4 : Page 4 8 5404 1880 16000 60 10723716470385584 := by
  refine run_page (i:=154) (x:=503073) (xs:=[
    ⟨158,503189⟩,
    ⟨170,504551⟩,
    ⟨188,508724⟩,
    ⟨215,518114⟩,
    ⟨249,533222⟩,
    ⟨290,554411⟩,
    ⟨339,582476⟩,
    ⟨395,617081⟩,
    ⟨459,659091⟩,
    ⟨531,708820⟩,
    ⟨610,765823⟩,
    ⟨696,830269⟩,
    ⟨790,903067⟩,
    ⟨892,984351⟩,
    ⟨1001,1073368⟩,
    ⟨1118,1170928⟩,
    ⟨1242,1276158⟩,
    ⟨1374,1389842⟩,
    ⟨1513,1517284⟩,
    ⟨1660,1654511⟩,
    ⟨1814,1798286⟩,
    ⟨1976,1949542⟩,
    ⟨2145,2107344⟩,
    ⟨2322,2272623⟩,
    ⟨2506,2444445⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail8_4blk0 : Coverage 4 8 5404 1880 16000 60 10723716470385584 524284 1999995 :=
  agree (xs:=[
    ⟨4465,77,1092569,14108700019040⟩,
    ⟨4515,73,1274741,14670363925765⟩,
    ⟨4553,71,1405632,15089954467054⟩,
    ⟨4586,70,1509025,15424980135857⟩,
    ⟨4612,69,1597530,15711167651016⟩,
    ⟨4633,68,1675670,15961889471763⟩,
    ⟨4660,68,1745487,16190008106102⟩,
    ⟨4673,67,1805962,16385583276763⟩,
    ⟨4694,67,1861063,16565148936749⟩,
    ⟨4713,67,1910916,16728426403863⟩,
    ⟨4708,65,1956741,16873129811504⟩,
    ⟨4724,65,1999994,17013060135072⟩]) sail8_4 (by decide +kernel)

theorem sail8_4blk12 : Coverage 4 8 5404 1880 16000 60 10723716470385584 1999995 2141053 :=
  agree (xs:=[
    ⟨4739,65,2040544,17144752362816⟩,
    ⟨4753,65,2078391,17268105689388⟩,
    ⟨4766,65,2113535,17383026815204⟩,
    ⟨4715,60,2141052,17462800181688⟩]) sail8_4 (by decide +kernel)

theorem sailPlan8_4 : Plan 4 8 :=
  assemble sail8_4 (Coverage.join sail8_4blk0 sail8_4blk12)

end Aster71.Swell
end
