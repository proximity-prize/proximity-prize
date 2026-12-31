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
private def b : Wage := ⟨1000001382556815597,109737596152572032,109737596152572064,0,54868798076286032⟩
private def r (i:ℕ) := [0, 0, 109737596152572064, 274343990381430128, 493819182686574192, 823031971144290384, 1261982355754578544, 2097377344082536045, 2646065324845396365].getD i 0

private theorem test : Inspect b 3 3 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    688199*u.right 7 i + 320148*v.right 7 i ≤
    688199*u.left 7 i + 320148*v.left 7 i + r i + 629394591143436849352 := by
  interval_cases i <;> decide +kernel

theorem Waged.scale73 (z : Waged I μ 3 3 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid 3 3) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.cap,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
