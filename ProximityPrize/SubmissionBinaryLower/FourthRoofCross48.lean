import ProximityPrize.SubmissionBinaryLower.FourthRoofSolve48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
namespace Roof47

variable (v:p.Reduced)

theorem triangle48 (z y x:K) :
    p.r y*v.t*v.u z x+v.u z y*(p.r x*v.t)=p.r z*v.t*v.u y x := by
  have t:=show gap (q:=q) z y*p.r x+gap (q:=q) z x*p.r y=gap (q:=q) y x*p.r z by
    unfold gap LinearJet.Pencil.r
    linear_combination (LinearJet.x q z*p.r₀+LinearJet.x q y*LinearJet.x q x*p.r₁)*
      CharTwo.two_eq_zero (R:=K[X])
  unfold gap at t
  unfold LinearJet.Pencil.Reduced.u
  linear_combination v.V*v.t*t

variable {v}
theorem corner48 (u:v.Equiv w) {y:K} (hy:y=u.z ∨ y∈u.V) (x:K) :
    (j.h u.z^2*(p.r u.z*v.t)^6)*p.con w y (v.u y x) (p.r x*v.t)=
    (p.xh u.z*v.t^6*p.con w u.z (v.u u.z x) (p.r x*v.t))*(p.xh y*p.r y^4) := by
  rcases hy with rfl|hy
  · unfold LinearJet.Pencil.xh
    ring
  have h:=u.pull y hy (v.u u.z x) (p.r x*v.t)
  rw [triangle48,p.con_mul] at h
  linear_combination h

theorem crossing48 (u:v.Equiv w) {y x:K} (hy:y=u.z ∨ y∈u.V) (hx:x∈u.V) :
    (p.xh x*p.r x^4)*p.con w y (v.u y x) (p.r x*v.t)=
    (p.xh y*p.r y^4)*((p.r x*v.t)^6*w.M0 x) := by
  have q:=(corner48 u hy x)
  have r:=(corner48 u (Or.inr hx) x)
  have xx:v.u x x=0:=by
    unfold LinearJet.Pencil.Reduced.u
    rw [CharTwo.add_self_eq_zero, zero_mul]
  have z:p.con w x (v.u x x) (p.r x*v.t)=(p.r x*v.t)^6*w.M0 x := by
    simp [xx,LinearJet.Pencil.con]
  rw [z] at r
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (j.hn u.z u.hz.mem))
    (pow_ne_zero 6 (mul_ne_zero u.hz.rn v.tn)))
  linear_combination (p.xh x*p.r x^4)*q-(p.xh y*p.r y^4)*r

theorem crossing_cap48 (u:v.Equiv w) {y x:K} (hy:y=u.z ∨ y∈u.V) (hx:x∈u.V)
    (yn:p.Good y) (sm:(p.r y).natDegree=(p.r x).natDegree)
    (hh:(j.h y).natDegree≤(j.h x).natDegree) (W:ℕ) (d:(w.M0 x).natDegree≤ W) :
    (p.con w y (v.u y x) (p.r x*v.t)).natDegree ≤
      6*((p.r x).natDegree+v.t.natDegree)+W := by
  by_cases n:p.con w y (v.u y x) (p.r x*v.t)=0
  · simp [n]
  have h:=congrArg natDegree (crossing48 u hy hx)
  have rn:=(u.good x hx).rn
  have hn:=j.hn _ (u.good x hx).mem
  have xx:p.xh x≠0:=mul_ne_zero hn rn
  have L:=h.le.trans (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
  rw [natDegree_mul (mul_ne_zero xx (pow_ne_zero 4 rn)) n,natDegree_mul xx (pow_ne_zero 4 rn),
    natDegree_pow,natDegree_pow,natDegree_pow,LinearJet.Pencil.xh,LinearJet.Pencil.xh,
    natDegree_mul hn rn,natDegree_mul (j.hn y yn.mem) yn.rn,natDegree_mul rn v.tn] at L
  lia


end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
