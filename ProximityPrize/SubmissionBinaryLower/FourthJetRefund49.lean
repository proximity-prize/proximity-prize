import ProximityPrize.SubmissionBinaryLower.Sphere51Credit
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section

open B6407Prefix.Jet49

def refund49 (D:KerD45Data) (r pole:K[X]) (v:L):=
  guarded51 v ((D.gj 2).map jK) ((D.gj 1).map jK) (rootMultiplicity v (D.ResY.map jK))
    (34+11*rootMultiplicity v (Ndom.map jK)+31*(squarePolarAllowance D v).toNat+
      20*rootMultiplicity v (r.map jK)+8*rootMultiplicity v (pole.map jK))
    (9*rootMultiplicity v (pole.map jK))

theorem minRefund51 {d u lead src mode det dir r0 r1 ds:ℤ} {p h a o:ℕ}
    (dm:det=2*d) (dr:dir=det+u-r0) (ln:0≤lead) (sn:0≤src) (b0:0≤mode)
    (ro:(p:ℤ)=11*(h:ℤ)+lead+src+4*dir)
    (rr:r1=0 ∨ r1=lead) (sel:ds=r0-u) :
    8*(d-2*(a:ℤ)-(o:ℤ))-4*(ds+(a:ℤ))+r1-34-31*mode ≤
    ((p-(34+11*h+31*mode.toNat+20*a+8*o):ℕ):ℤ) :=by
  omega

def rebate49 (D:KerD45Data) (r pole:K[X]):=
  ∑v∈(D.ResY.map jK).roots.toFinset,refund49 D r pole v

theorem refund49_sum (D:KerD45Data) (r pole:K[X]) (S:Finset L):
    (∑v∈S,refund49 D r pole v)≤ rebate49 D r pole:=by
  let V:=(D.ResY.map jK).roots.toFinset
  have eq:(∑v∈V∪S,refund49 D r pole v)=rebate49 D r pole:=by
    symm
    apply Finset.sum_subset (show V⊆V∪S from Finset.subset_union_left)
    intro z _ h
    have e:rootMultiplicity z (D.ResY.map jK)=0:=by
      rw [←count_roots]
      exact Multiset.count_eq_zero.mpr fun m=>h (Multiset.mem_toFinset.mpr m)
    unfold refund49
    rw [e]
    rw [guarded51,(cash_cap51).2 (by omega)]
    omega
  exact (Finset.sum_le_sum_of_subset Finset.subset_union_right).trans_eq eq

def back49 (D:KerD45Data) (r t u:K[X]):=
  rebate49 D r (t^2*u) - (u.natDegree+9*t.natDegree)

end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
