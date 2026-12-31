import ProximityPrize.SubmissionLower.QuadLoomFluxScale51
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cramer.Flux
open Polynomial Filter
open scoped Classical
open Finset
variable {ι : Type} {I : Finset ι} {μ : ι→ℕ} {h m : ℕ}
private def u : Frame := ⟨1016,302,14211,740,1323,0⟩
private def v : Frame := ⟨141,74,14737,100,154,25⟩
private def b : Wage := ⟨849546816337793121,0,141591136056298853,150442477876106208,106193352042224139⟩
private def r (i:ℕ) := [0, 141591136056298853, 389375624154821845, 814149032323718404, 1415911360562988533, 2123867040844482798, 2973413857182275919].getD i 0

private theorem test : Inspect b 1 3 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤6) :
    6511*u.right 5 i + 407422*v.right 5 i ≤
    6511*u.left 5 i + 407422*v.left 5 i + r i + 753952599796460651474 := by
  interval_cases i <;> decide +kernel

theorem Waged.scale53 (z : Waged I μ 1 3 132162 h m)
    (hu : ∀i∈I,μ i≤6) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨1016,302,14211,740,1323,0⟩ I μ 5 h m)
    (h₂ : Frame.draw ⟨141,74,14737,100,154,25⟩ I μ 5 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid 1 3) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.cap,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
