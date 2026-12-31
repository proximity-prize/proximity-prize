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
private def u : Frame := ⟨65,59,10522,46,140,18⟩
private def v : Frame := ⟨232,226,10265,168,289,0⟩
private def b : Wage := ⟨1000000021897316865,75014582218905104,450087493313430912,0,75014582218905152⟩
private def r (i:ℕ) := [0, 0, 150029164437810208, 300058328875620416, 600116657751240832, 1050204151064671504, 1500291644378102416, 2350262501837609025, 2950379159588849857].getD i 0

private theorem test : Inspect b 5 1 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    940880*u.right 7 i + 301851*v.right 7 i ≤
    940880*u.left 7 i + 301851*v.left 7 i + r i + 629003524442114357656 := by
  interval_cases i <;> decide +kernel

theorem Waged.scale71 (z : Waged I μ 5 1 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid 5 1) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.cap,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
