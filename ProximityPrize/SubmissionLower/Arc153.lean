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
theorem sail8_15 : Page 15 8 5404 2140 16000 60 20980340520725084 := by
  refine run_page (i:=206) (x:=662818) (xs:=[
    ⟨371,722623⟩,
    ⟨536,821417⟩,
    ⟨702,934791⟩,
    ⟨867,1056322⟩,
    ⟨1033,1185077⟩,
    ⟨1198,1317959⟩,
    ⟨1364,1459581⟩,
    ⟨1529,1614367⟩,
    ⟨1694,1769224⟩,
    ⟨1860,1925069⟩,
    ⟨2025,2080012⟩,
    ⟨2191,2235921⟩,
    ⟨2356,2390912⟩,
    ⟨2522,2546858⟩,
    ⟨2687,2701877⟩,
    ⟨2853,2857847⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_15blk0 : Coverage 15 8 5404 2140 16000 60 20980340520725084 1966065 3900038 :=
  agree (xs:=[
    ⟨4966,72,2417516,23770127920583⟩,
    ⟨4999,69,2607286,24611209485769⟩,
    ⟨5029,67,2764097,25321632770406⟩,
    ⟨5049,65,2903373,25952252664095⟩,
    ⟨5059,63,3023468,26499075891240⟩,
    ⟨5105,63,3151737,27087471401701⟩,
    ⟨5129,62,3270501,27632633388132⟩,
    ⟨5171,62,3389474,28182502286670⟩,
    ⟨5191,61,3502476,28700561518980⟩,
    ⟨5228,61,3608976,29196226825977⟩,
    ⟨5244,60,3715725,29683558222633⟩,
    ⟨5277,60,3812269,30135083506321⟩,
    ⟨5307,60,3900037,30547942805484⟩]) sail8_15 (by decide +kernel)
theorem sail8_15blk13 : Coverage 15 8 5404 2140 16000 60 20980340520725084 3900038 4104581 :=
  agree (xs:=[
    ⟨5332,60,3973176,30896155372792⟩,
    ⟨5353,60,4034613,31190107601783⟩,
    ⟨5370,60,4084348,31428862849216⟩,
    ⟨5383,60,4122380,31611914868698⟩]) sail8_15 (by decide +kernel)
theorem sailPlan8_15 : Plan 15 8 :=
  assemble sail8_15 (Coverage.join sail8_15blk0 sail8_15blk13)
end Aster71.Swell
end
