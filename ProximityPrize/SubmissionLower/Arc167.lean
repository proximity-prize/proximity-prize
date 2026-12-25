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
theorem sail8_19 : Page 19 8 5404 2310 16000 60 26350809084426092 := by
  refine run_page (i:=202) (x:=620657) (xs:=[
    ⟨226,622799⟩,
    ⟨298,644865⟩,
    ⟨417,702310⟩,
    ⟨583,799843⟩,
    ⟨797,941343⟩,
    ⟨1059,1129854⟩,
    ⟨1368,1366229⟩,
    ⟨1725,1673179⟩,
    ⟨2129,2027957⟩,
    ⟨2581,2425027⟩,
    ⟨3080,2863474⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_19blk0 : Coverage 19 8 5404 2310 16000 60 26350809084426092 2490349 4818151 :=
  agree (xs:=[
    ⟨5208,71,3058143,31333004839806⟩,
    ⟨5228,66,3343167,32852698511790⟩,
    ⟨5281,64,3592997,34251514731071⟩,
    ⟨5323,62,3827532,35559504910849⟩,
    ⟨5380,61,4054089,36840735482256⟩,
    ⟨5431,60,4270522,38065442008012⟩,
    ⟨5495,60,4457748,39159613706348⟩,
    ⟨5547,60,4609870,40057025619330⟩,
    ⟨5588,60,4729811,40769753254331⟩,
    ⟨5619,60,4818150,41313720005582⟩]) sail8_19 (by decide +kernel)
theorem sailPlan8_19 : Plan 19 8 :=
  assemble sail8_19 sail8_19blk0
end Aster71.Swell
end
