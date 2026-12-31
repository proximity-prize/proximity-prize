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
private def u : Frame := ⟨65,59,10522,46,140,18⟩
private def v : Frame := ⟨232,226,10265,168,289,0⟩
private def b : Wage := ⟨909877785778287934,0,64372329811275568,90121261735785760,64372329811275568⟩
private def r (i:ℕ) := [0, 64372329811275568, 193116989433826704, 386233978867653408, 708095627924031248, 1158701936602960048, 1699429507017674784, 2519186031060177134, 3240156124946463214].getD i 0

private theorem test : InspectD b (markOne 7) 1 5 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    807398*u.right 7 i + 311516*v.right 7 i ≤
    807398*u.left 7 i + 311516*v.left 7 i + r i + 628980538347179717644 := by
  interval_cases i <;> decide +kernel

theorem Award.duty75V (z : Award (markOne 7) I μ 1 5 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD (markOne 7) 1 5) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,markOne,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
