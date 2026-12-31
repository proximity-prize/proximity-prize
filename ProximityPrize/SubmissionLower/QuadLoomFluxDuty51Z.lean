import ProximityPrize.SubmissionLower.QuadLoomFluxDuty51W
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
private def u : Frame := ⟨709,243,14366,442,957,0⟩
private def v : Frame := ⟨880,302,14238,550,1187,0⟩
private def b : Wage := ⟨1000012071719789568,0,500000000000000000,228595890410958912,0⟩
private def r (i:ℕ) := [0, 0, 0, 457191780821917824, 957191780821917824, 1500012071719789568, 2185799742952666304].getD i 0

private theorem test : InspectD b mark3 3 1 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤6) :
    34144*u.right 5 i + 0*v.right 5 i ≤
    34144*u.left 5 i + 0*v.left 5 i + r i + 1459924027829906491648 := by
  interval_cases i <;> decide +kernel

theorem Award.duty51Z (z : Award mark3 I μ 3 1 132162 h m)
    (hu : ∀i∈I,μ i≤6) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨709,243,14366,442,957,0⟩ I μ 5 h m)
    (h₂ : Frame.draw ⟨880,302,14238,550,1187,0⟩ I μ 5 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD mark3 3 1) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,mark3,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
