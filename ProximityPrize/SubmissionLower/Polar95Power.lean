import ProximityPrize.SubmissionLower.Jet91Polar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91.Polar95
open Finset Jet91.Polar
noncomputable section

abbrev Pair := ℚ × ℚ

def face (w:Pair) : ℚ := w.1 * w.2^4
def wedge (p q r s t : Pair) : ℚ :=
  24 * (p.1*q.2*r.2*s.2*t.2 + p.2*q.1*r.2*s.2*t.2 +
     p.2*q.2*r.1*s.2*t.2 + p.2*q.2*r.2*s.1*t.2 + p.2*q.2*r.2*s.2*t.1)

theorem power (c : Fin 5 → Pair) (w : Pair) :
    cube c face w univ = wedge (c 0) (c 1) (c 2) (c 3) (c 4) := by
  rw [cube_body]
  simp only [Polar.delta,face,wedge,Prod.fst_add,Prod.snd_add]
  ring

end
end Jet91.Polar95
