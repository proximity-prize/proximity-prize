import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
theorem sail7_5 : Page .std 5 7 7000 2584 31500 77 27115104297784994 := by
  refine run_page (i:=155) (x:=518439) (xs:=[
    ⟨178,521267⟩,
    ⟨249,547866⟩,
    ⟨367,613062⟩,
    ⟨533,721622⟩,
    ⟨745,876009⟩,
    ⟨1005,1080560⟩,
    ⟨1312,1335477⟩,
    ⟨1667,1641042⟩,
    ⟨2068,2001997⟩,
    ⟨2517,2417280⟩,
    ⟨3014,2876976⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_5blk0 : Coverage 5 7 7000 2584 31500 77 27115104297784994 655355 1911692 :=
  agree (xs:=[
    ⟨5860,117,1044261,39586822475768⟩,
    ⟨5919,112,1185726,41056551474190⟩,
    ⟨5977,111,1289138,42172002086673⟩,
    ⟨6008,108,1376669,43092056093664⟩,
    ⟨6054,108,1451970,43906870772557⟩,
    ⟨6081,106,1525019,44675287035718⟩,
    ⟨6110,105,1588669,45359243240235⟩,
    ⟨6128,103,1651013,46015817315115⟩,
    ⟨6163,103,1711062,46660088732693⟩,
    ⟨6194,103,1764248,47236269162164⟩,
    ⟨6192,100,1814525,47764118106296⟩,
    ⟨6220,100,1863991,48293533306029⟩,
    ⟨6247,100,1911691,48806636989266⟩]) sail7_5 (by decide +kernel)
theorem sail7_5blk13 : Coverage 5 7 7000 2584 31500 77 27115104297784994 1911692 2141173 :=
  agree (xs:=[
    ⟨6272,100,1955857,49283985643046⟩,
    ⟨6274,98,1999931,49744260239005⟩,
    ⟨6299,98,2044989,50225798224204⟩,
    ⟨6322,98,2086443,50673402712682⟩,
    ⟨6270,92,2124339,51064424811352⟩,
    ⟨6095,77,2141172,51162393740211⟩]) sail7_5 (by decide +kernel)
theorem sail7_5Plan : ModePlan .std 5 7 :=
  assemble sail7_5 (Coverage.join sail7_5blk0 sail7_5blk13)
end Aster71.Swell
end
