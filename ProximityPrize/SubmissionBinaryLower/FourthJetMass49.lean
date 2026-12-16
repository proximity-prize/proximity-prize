import ProximityPrize.SubmissionBinaryLower.FourthJetBase49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

namespace Curve
variable {g:Curve L} {B:ℕ}
namespace Sect

def r (s:g.Sect B):ℕ:=rootMultiplicity 0 (g.h.eval s.P)
def a (g:Curve L) (B:ℕ):ℕ:=ordB B g.a
def b (g:Curve L) (B:ℕ):ℕ:=ordB B g.b
def d (s:g.Sect B):ℕ:=ordB B (g.D s.P)
def e (s:g.Sect B):ℕ:=ordB B (g.E s.P)

def M (s:g.Sect B) (j:ℕ) : ℕ := if j=0 then 0 else
  min s.r (min (a g B+4*j) (min (b g B+2*j) (min (s.e+3*j+1) (s.d+j+1))))
def m (s:g.Sect B) (j:ℕ) : ℕ := s.M (j+1) - s.M j

variable (s:g.Sect B)

@[simp] theorem zero : s.M 0=0:=by simp[M]
theorem rc : s.r≤ B:=s.cap
theorem leR (j:ℕ) : s.M j≤ s.r:=by unfold M;split_ifs <;> omega
theorem ca (j:ℕ) : s.M j≤ a g B+4*j:=by unfold M;split_ifs <;> omega
theorem cb (j:ℕ) : s.M j≤ b g B+2*j:=by unfold M;split_ifs <;> omega
theorem ce (j:ℕ) : s.M j≤ s.e+3*j+1:=by unfold M;split_ifs <;> omega
theorem cd (j:ℕ) : s.M j≤ s.d+j+1:=by unfold M;split_ifs <;> omega
theorem mono (j:ℕ) : s.M j≤ s.M (j+1):=by
  simp only [M,Nat.succ_ne_zero,ite_false] 
  split <;> omega
theorem step (j:ℕ) : s.M j + s.m j=s.M (j+1) := Nat.add_sub_of_le (s.mono j)
theorem full : s.M B=s.r:=by
  have:=s.rc;unfold M;split_ifs <;> omega

theorem conc (j:ℕ) (jp:0< j) : s.m j≤ s.m (j-1) := by
  have h:=s.step j
  have h':=s.step (j-1)
  rw [Nat.sub_add_cancel jp] at h'
  have r:=s.leR (j-1)
  have a:=s.ca (j-1)
  have b:=s.cb (j-1)
  have e:=s.ce (j-1)
  have d:=s.cd (j-1)
  have r':=s.leR (j+1)
  have a':=s.ca (j+1)
  have b':=s.cb (j+1)
  have e':=s.ce (j+1)
  have d':=s.cd (j+1)
  have h0:s.M j = min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))) := ite_eq_right (by omega)
  omega

theorem cutR : cut (g.h.eval s.P) s.r := (cut_ord s.good).mpr le_rfl

theorem same_le (t:g.Sect B) (j:ℕ) (share:cut (s.P+t.P) j) : s.M j≤ t.M j := by
  by_cases z:j=0
  · simp [z]
  have aa:=s.ca j
  have bb:=s.cb j
  have rr:=s.leR j
  have top:=s.rc
  have dp:=s.cd j
  have ep:=s.ce j
  have a0:cut g.a (a g B):=cutB _ _
  have b0:cut g.b (b g B):=cutB _ _
  have T:=s.cutR.down rr
  have R:=((T.add ((a0.mul (share.pow 4)).down aa)).add ((b0.mul (share.pow 2)).down bb))
  rw [←g.h_add,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at R
  have R0:s.M j≤ t.r:=(cut_ord t.good).mp R
  have E:cut (g.E s.P+g.E t.P) (a g B+j-1):=by
    convert (a0.mul share).deriv using 1
    unfold E; rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←derivative_add,←mul_add]
  have D:cut (g.D s.P+g.D t.P) (b g B+j-1):=by
    convert (b0.mul share).deriv using 1
    unfold D; rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←derivative_add,←mul_add]
  have EE:=((cutB _ B).down (show s.M j-(3*j+1)≤ s.e by omega)).add (E.down (by omega))
  have DD:=((cutB _ B).down (show s.M j-(j+1)≤ s.d by omega)).add (D.down (by omega))
  rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add] at EE DD
  have E0:s.M j-(3*j+1)≤ t.e:=EE.toOrd (by omega)
  have D0:s.M j-(j+1)≤ t.d:=DD.toOrd (by omega)
  conv_rhs => unfold M;rw [ite_eq_right z]
  omega

theorem same (t:g.Sect B) (j:ℕ) (share:cut (s.P+t.P) j) : s.M j=t.M j :=
  le_antisymm (s.same_le t j share) (t.same_le s j (by rwa[add_comm]))

end Sect
end Curve

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
