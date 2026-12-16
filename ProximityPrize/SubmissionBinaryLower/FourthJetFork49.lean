import ProximityPrize.SubmissionBinaryLower.FourthJetSplit49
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

namespace Curve.Sect
variable {g:Curve L} {B:ℕ}
variable (s t:g.Sect B) {j:ℕ} (jp:0< j)
    (same:Exact (s.P+t.P) j) (hs:0< s.m j) (ht:0< t.m j)
include jp same hs ht

theorem active :
    (s.M j=a g B+4*j ∧ s.M j=b g B+2*j) ∨
    (s.M j< a g B+4*j ∧ s.M j< b g B+2*j ∧ s.M j=s.e+3*j+1 ∧ s.M j=s.d+j+1) := by
  have r:=s.leR (j+1)
  have st:=s.step j
  have rc:=s.rc
  have a0:=s.ca j;have b0:=s.cb j
  have p:=s.hsquare t same hs ht
  have h:=p.flip
  rw [same.crit (B:=B) (by omega),same.crit (B:=B) (by omega)] at h
  change s.M j+1≤ a g B+4*j ↔ s.M j+1≤ b g B+2*j at h
  by_cases aa: s.M j < a g B+4*j
  · have bb:=h.mp aa
    have pe:=(s.fsquare t same hs ht aa bb).flip
    rw [same.crit (B:=B) (by omega),same.crit (B:=B) (by omega)] at pe
    change s.M j+j≤ s.e+4*j ↔ s.M j+j≤ s.d+2*j at pe
    have h0:s.M j = min s.r (min (Sect.a g B+4*j) (min (Sect.b g B+2*j) (min (s.e+3*j+1) (s.d+j+1)))) :=
      ite_eq_right jp.ne'
    right;omega
  left;omega

theorem fork : s.m j+t.m j≤ s.m (j-1):=by
  have H:=s.same t j same.low
  have ss:=s.step j;have tt:=t.step j;have low:=s.step (j-1)
  rw [Nat.sub_add_cancel jp] at low
  rcases s.active t jp same hs ht with ⟨av,bv⟩|⟨av,bv,ev,dv⟩
  · have la:=s.ca (j-1);have bs:=s.cb (j+1);have bt:=t.cb (j+1)
    omega
  · have sw:Exact (t.P+s.P) j:=by rwa [add_comm]
    have ta:=t.active s jp sw ht hs
    have le:=s.ce (j-1);have ds:=s.cd (j+1);have dt:=t.cd (j+1)
    omega

theorem two (u:g.Sect B) (su:Exact (s.P+u.P) j) (tu:Exact (t.P+u.P) j)
    (hu:0< u.m j):False:=by
  have h:(s.P+t.P)+(s.P+u.P)=t.P+u.P:=by
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
  have third:Exact ((s.P+t.P)+(s.P+u.P)) j:=h.symm ▸ tu
  have rc:=s.rc; have sr:=s.leR j;have st:=s.step j;have sn:=s.leR (j+1)
  rcases s.active t jp same hs ht with ⟨av,bv⟩|⟨av,bv,ev,dv⟩
  · have r:=same.branch su third (B:=B) (by omega) (s.hsquare t same hs ht) (s.hsquare u su hs hu)
    change s.M j+1≤ a g B+4*j at r
    omega
  · have r:=same.branch su third (B:=B) (by omega) (s.fsquare t same hs ht av bv)
      (s.fsquare u su hs hu av bv)
    change s.M j+j≤ s.e+4*j at r
    omega

end Curve.Sect

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
