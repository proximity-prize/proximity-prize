import ProximityPrize.SubmissionBinaryLower.BlockDarbouxBrightAll51
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
variable {L:Type} [Field L] [CharP L 2]
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.Sect
open Forest
variable (s:g.Sect B)
/-- After a double value the increments along the same section are all at most two.
This keeps three units of the distance past the first level available. -/
theorem weightedDouble63 (two:s.m 0=2) (k n:ℕ) (z:ℝ):
  s.wfee51 k n z≤5*s.fee n z+2*max 0 (min (n:ℝ) z-k):=by
 induction n with
 | zero=>simp[wfee51,fee]
 | succ j ih=>
  have h:s.wfee51 k (j+1) z=s.wfee51 k j z+(pay51 k j:ℝ)*((s.m j:ℝ)*frac j z):=
   Finset.sum_range_succ _ _
  rw[h,s.fee_step]
  by_cases q:j< k
  ·have h:min ((j+1:ℕ):ℝ) z≤ k:=(min_le_left _ _).trans (by exact_mod_cast q:((j+1:ℕ):ℝ)≤ k)
   have i:min (j:ℝ) z≤ k:=(min_le_left _ _).trans (by exact_mod_cast q.le)
   rw[max_eq_left (sub_nonpos.mpr i)] at ih
   rw[pay51,ite_eq_left q,max_eq_left (sub_nonpos.mpr h)]
   norm_num
   linarith
  have e:(k:ℝ)≤ j:=by exact_mod_cast (not_lt.mp q)
  rw[pay51,ite_eq_right q]
  rcases le_total z (k:ℝ) with lo|hi
  ·rw[min_eq_right (lo.trans e)] at ih
   rw[frac_eq (lo.trans e),min_eq_right (lo.trans (e.trans (by norm_num:(j:ℝ)≤((j+1:ℕ):ℝ))))]
   simpa using ih
  have h₀:=le_min e hi
  have h₁:=le_min (e.trans (by norm_num:(j:ℝ)≤((j+1:ℕ):ℝ))) hi
  rw[max_eq_right (sub_nonneg.mpr h₀)] at ih
  rw[max_eq_right (sub_nonneg.mpr h₁)]
  have lim (l:ℕ):s.m l≤2:=by
   induction l with
   | zero=>omega
   | succ l ih=>simpa using (s.conc (l+1) (Nat.succ_pos l)).trans (by simpa)
  have net:=mul_le_mul_of_nonneg_right (by exact_mod_cast lim j:(s.m j:ℝ)≤2) (frac_nn j z)
  norm_num
  unfold frac at *
  push_cast at *
  linarith
end Curve.Sect
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
/-- Repetition at the first slope forces equality at the value layer. -/
theorem doubleMass63 [Infinite L] (two:s.m 0=2) (slope:2≤s.m 1):
  2≤∑i,frac 1 (m.dist s.P (f.θ i)):=by
 have eq:f.gap s 1=0:=by
  apply (f.nonneg s 1).eq_or_lt.elim Eq.symm
  intro pos
  have bound:=Layer.extra51 f (j:=0) {s}
    (by simp;omega) (by simp) s (fun u _=>u.early51) pos
  simp only [Nat.zero_add] at bound
  have mem:s∈Layer.children 0 ({s}:Finset (g.Sect B)) s:=Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,rfl⟩
  have low:=Finset.single_le_sum (f:=fun v:g.Sect B=>v.m 1) (fun _ _=>Nat.zero_le _) mem
  omega
 have h:=local_eq f s 1
 have nn:=f.nonneg s 2
 have h2:s.m 1=2:=le_antisymm (by simpa [two] using s.conc 1 (by decide)) slope
 rw[eq,h2] at h
 simp only[Factors.H,Nat.succ_ne_zero,ite_false,add_sub_add_left_eq_sub,
  ←Finset.sum_sub_distrib,mul_zero,add_zero] at h
 unfold frac
 norm_num at h ⊢
 linarith
theorem partDouble63 (hp:g.Prim) (two:s.m 0=2) (sas:s∈p.all51) (i:Fin 4):
 (∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+3*frac 1 (m.dist s.P (f.θ i))≤5*f.F i:=by
 obtain ⟨t,_,best,bnd⟩:=p.best51 f 1 i ⟨s,sas⟩
 let z:=m.dist t.P (f.θ i)
 have ord:m.dist s.P (f.θ i)≤z:=best s sas
 by_cases lo:m.dist s.P (f.θ i)≤1
 ·rw[frac_eq (by simpa using lo : m.dist s.P (f.θ i)≤((1:ℕ):ℝ)),mul_zero,add_zero]
  exact bnd.trans (f.basic51 t hp i)
 have pos:1<z:=(lt_of_not_ge lo).trans_le ord
 have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr
   (m.dist_share (θ:=f.θ i) (j:=0) (by norm_num;linarith) (by norm_num;change 0<z;linarith))
 have t2:t.m 0=2:=(s.same_m t key).symm.trans two
 have h:=t.weightedDouble63 t2 1 B z
 have v:max 0 (min (B:ℝ) z-1)≤z-1:=max_le (by linarith) (sub_le_sub_right (min_le_right _ _) _)
 have q:t.fee B z+z-1≤ f.F i:=f.gain t i (by change 0<z;linarith)
 have ff:frac 1 (m.dist s.P (f.θ i))≤z-1:=by
  unfold frac
  rw[min_eq_left (by norm_num;linarith : ((1:ℕ):ℝ)≤m.dist s.P (f.θ i))]
  push_cast
  linarith [min_le_right (2:ℝ) (m.dist s.P (f.θ i))]
 rw[Nat.cast_one] at h
 change _≤ t.wfee51 1 B z at bnd
 linarith
include f in
theorem double63 [Infinite L] (two:s.m 0=2) (slope:2≤s.m 1) (sas:s∈p.all51) (bn:0<B):
  6+(∑j∈Finset.range B,pay51 1 j*∑u∈p.S j,(u.m j)^2)≤5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 have vert:(∑u∈p.S 0,(u.m 0:ℝ))≤5:=by
  have h:(∑u∈p.S 0,u.m 0)≤5:=by
   have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
   unfold firstCap at u;split_ifs at u<;>omega
  exact_mod_cast h
 have h:=p.flow51 f 1 p.unmarked51
 rw[p.base51 f 1 (by decide),ite_eq_left bn,←Finset.sum_mul] at h
 have v:=mul_le_mul_of_nonneg_right vert f.zero
 have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.partDouble63 f s p.hp two sas i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at q
 have extra:=doubleMass63 f s two slope
 have t:6+(∑j∈Finset.range B,pay51 1 j*p.E j)≤5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
  rw[f.many]
  unfold Factors.F at q
  linarith
 unfold E at t
 exact_mod_cast t
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
