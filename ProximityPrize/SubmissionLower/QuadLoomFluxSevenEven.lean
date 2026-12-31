import ProximityPrize.SubmissionLower.QuadLoomFluxSevenOdd
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.Cramer.Flux
open Polynomial Filter Finset Tensor Koala29.Contact.Syl
open scoped Classical
namespace Seven

private def u : Frame := ⟨65,59,10522,46,140,18⟩
private def v : Frame := ⟨232,226,10265,168,289,0⟩
private def b : Bill := ⟨7578789249484959744,11802384167782137856,14592847496653582336,10445130792481923072,2073819170013082965,70814305193320073099,186627245963⟩
private def r (i:ℕ) := [0,0,7578789249484959744,13876203337795220821,60369252578356400128,105429013501200856405,149696252051061437781,247622433067675592587,312215280564329170827].getD i 0

private theorem test : Test b false r := by decide +kernel
private theorem check (i:ℕ) (hi:i≤8) :
    26011132*u.right 7 i + 35114509*v.right 7 i ≤
    26011132*u.left 7 i + 35114509*v.left 7 i + r i + 62943867398022438505172 := by
  interval_cases i <;> decide +kernel

variable {ι:Type} {I:Finset ι} {μ:ι→ℕ} {a:ι→Mark} {x w h m:ℕ}

theorem Ticket.even7 (q:Ticket false I μ 132162 h m a x w)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := q.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid false) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Bill.total,u,v] at ht
  omega

end Seven
end Aster71.Plane.Cramer.Flux
end
