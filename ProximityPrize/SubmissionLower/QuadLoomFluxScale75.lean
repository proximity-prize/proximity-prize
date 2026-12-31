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
private def b : Wage := ⟨909774695107904708,0,64446617357221752,90225264300110416,53705513521895040⟩
private def r (i:ℕ) := [0, 64446617357221752, 182598748236338544, 375938600308003800, 698171687094112560, 1149298008594664640, 1690649594395327320, 2520940129038448508, 3242742243439331836].getD i 0

private theorem test : Inspect b 1 5 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    673608*u.right 7 i + 321204*v.right 7 i ≤
    673608*u.left 7 i + 321204*v.left 7 i + r i + 629076841448650011972 := by
  interval_cases i <;> decide +kernel

theorem Waged.scale75 (z : Waged I μ 1 5 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid 1 5) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.cap,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
