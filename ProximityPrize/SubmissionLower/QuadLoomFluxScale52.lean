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
private def b : Wage := ⟨1000003311700602312,309943650414808896,250000000000000000,0,125000000000000000⟩
private def r (i:ℕ) := [0, 0, 250000000000000000, 625000000000000000, 1244887300829617792, 1869890612530220104, 2619890612530220104].getD i 0

private theorem test : Inspect b 2 2 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤6) :
    4294*u.right 5 i + 479570*v.right 5 i ≤
    4294*u.left 5 i + 479570*v.left 5 i + r i + 567329004440305357432 := by
  interval_cases i <;> decide +kernel

theorem Waged.scale52 (z : Waged I μ 2 2 132162 h m)
    (hu : ∀i∈I,μ i≤6) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨1016,302,14211,740,1323,0⟩ I μ 5 h m)
    (h₂ : Frame.draw ⟨141,74,14737,100,154,25⟩ I μ 5 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid 2 2) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.cap,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
