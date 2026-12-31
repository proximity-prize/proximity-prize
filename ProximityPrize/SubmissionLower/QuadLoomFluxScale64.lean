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
private def u : Frame := ⟨790,302,11804,604,1098,0⟩
private def v : Frame := ⟨103,55,12295,66,173,20⟩
private def b : Wage := ⟨877648612362642311,0,97871423537069184,122339279421336496,78297136507742720⟩
private def r (i:ℕ) := [0, 97871423537069184, 274039983581881088, 567654254193088640, 1057011371878434560, 1668707768985117040, 2443591388955749255, 3299966344905104727].getD i 0

private theorem test : Inspect b 1 4 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    20623*u.right 6 i + 761569*v.right 6 i ≤
    20623*u.left 6 i + 761569*v.left 6 i + r i + 1122334559039341506491 := by
  interval_cases i <;> decide +kernel

theorem Waged.scale64 (z : Waged I μ 1 4 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨790,302,11804,604,1098,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨103,55,12295,66,173,20⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid 1 4) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.cap,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
