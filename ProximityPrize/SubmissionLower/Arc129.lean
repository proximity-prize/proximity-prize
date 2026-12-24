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
theorem sail8_5 : Page 5 8 5404 1900 16000 60 11392664787164533 := by
  refine run_page (i:=156) (x:=512840) (xs:=[
    ⟨304,570655⟩,
    ⟨453,663588⟩,
    ⟨601,767998⟩,
    ⟨750,880956⟩,
    ⟨898,998766⟩,
    ⟨1047,1121568⟩,
    ⟨1195,1246694⟩,
    ⟨1344,1375095⟩,
    ⟨1493,1511393⟩,
    ⟨1641,1650434⟩,
    ⟨1790,1790429⟩,
    ⟨1938,1929497⟩,
    ⟨2087,2069512⟩,
    ⟨2235,2208595⟩,
    ⟨2384,2348623⟩,
    ⟨2533,2488655⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_5blk0 : Coverage 5 8 5404 1900 16000 60 11392664787164533 655355 2277913 :=
  agree (xs:=[
    ⟨4525,77,1233720,14847451854936⟩,
    ⟨4568,72,1426588,15446657478876⟩,
    ⟨4606,70,1563622,15899868356216⟩,
    ⟨4641,69,1675867,16273971176571⟩,
    ⟨4668,68,1770673,16589872526014⟩,
    ⟨4701,68,1856024,16877088514430⟩,
    ⟨4720,67,1933879,17133846684798⟩,
    ⟨4746,67,2002114,17364508541431⟩,
    ⟨4759,66,2067330,17578738932823⟩,
    ⟨4769,65,2126411,17775161152602⟩,
    ⟨4789,65,2180489,17956461714857⟩,
    ⟨4795,64,2231238,18123944195942⟩,
    ⟨4812,64,2277912,18280207520621⟩]) sail8_5 (by decide +kernel)
theorem sail8_5blk13 : Coverage 5 8 5404 1900 16000 60 11392664787164533 2277913 2319981 :=
  agree (xs:=[
    ⟨4776,60,2325070,18427855411173⟩]) sail8_5 (by decide +kernel)
theorem sailPlan8_5 : Plan 5 8 :=
  assemble sail8_5 (Coverage.join sail8_5blk0 sail8_5blk13)
end Aster71.Swell
end
