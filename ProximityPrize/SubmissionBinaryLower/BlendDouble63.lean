import ProximityPrize.SubmissionBinaryLower.BlockDarbouxBrightAll51

set_option Elab.async false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Curve.Sect
theorem lowWeight63 (s:g.Sect B) (head:s.m 0≤2) (x:ℝ) (hx:1≤x) (n:ℕ) (hn:1≤n):
 s.wfee51 1 n x ≤ 5*s.fee n x+2*(min (n:ℝ) x-1):=by
 have cap (j:ℕ):s.m j≤2:=by
  induction j with
  | zero=>exact head
  | succ j ih=>exact (s.conc (j+1) (by omega)).trans ih
 induction n,hn using Nat.le_induction with
 | base=>
    simp only[wfee51,fee,Finset.sum_range_one,Forest.pay51,show (0:ℕ)<1 by decide,ite_true,
     Nat.cast_one,min_eq_left hx]
    norm_num
 | succ j ge ih=>
    have h:s.wfee51 1 (j+1) x=s.wfee51 1 j x+(Forest.pay51 1 j:ℝ)*((s.m j:ℝ)*frac j x):=
      Finset.sum_range_succ _ _
    have cp:=mul_le_mul_of_nonneg_right (show (s.m j:ℝ)≤2 by exact_mod_cast cap j) (frac_nn j x)
    rw[h,s.fee_step,Forest.pay51,ite_eq_right (not_lt.mpr ge)]
    norm_num only[Nat.cast_ofNat]
    unfold frac at *
    linarith only[cp,ih]
end Curve.Sect

namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
include f in
theorem secondMass63 [Infinite L] (head:s.m 0=2) (step1:s.m 1=2):
 2≤∑i,frac 1 (m.dist s.P (f.θ i)):=by
 have zg:f.gap s 1≤0:=by
  by_contra! pos
  have pos0:∀t∈({s}:Finset (g.Sect B)),0<t.m (0+1):=by
   intro t ht;rw[Finset.mem_singleton.mp ht];change 0<s.m 1;omega
  have q:=Layer.extra51 f (j:=0) {s} pos0 (by simp) s (fun t _=>t.early51) pos
  have a:s∈Layer.children 0 {s} s:=Finset.mem_filter.mpr ⟨Finset.mem_singleton_self s,rfl⟩
  have b:=Finset.single_le_sum (f:=fun t:g.Sect B=>t.m (0+1)) (fun _ _=>Nat.zero_le _) a
  change s.m 1≤_ at b
  omega
 have pos:=f.nonneg s 2
 have step:s.M 1+s.m 1=s.M 2:=s.step 1
 have eq:s.M 1+2=s.M 2:=by rw[step1] at step;exact step
 have real:(s.M 1:ℝ)+2=s.M 2:=by exact_mod_cast eq
 simp only[Factors.gap,Factors.H,show (1:ℕ)≠0 by decide,show (2:ℕ)≠0 by decide,ite_false] at zg pos
 rw[show (2:ℕ)=1+1 by decide] at pos real
 simp only[frac,Finset.sum_sub_distrib]
 linarith only[zg,pos,real]

include f in
theorem doubleRoot63 [Infinite L] (head:s.m 0=2) (hs:s∈p.S 1) (bn:1<B) (i:Fin 4):
 (∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+3*frac 1 (m.dist s.P (f.θ i))≤5*f.F i:=by
 have hall:s∈p.all51:=Finset.mem_biUnion.mpr ⟨1,Finset.mem_range.mpr bn,hs⟩
 obtain ⟨t,_,best,bnd⟩:=p.best51 f 1 i ⟨s,hall⟩
 have bt:=best s hall
 rcases le_or_gt (m.dist s.P (f.θ i)) 1 with lo|hi
 ·rw[frac_eq (show m.dist s.P (f.θ i)≤((1:ℕ):ℝ) by simpa using lo),mul_zero,add_zero]
  exact bnd.trans (f.basic51 t p.hp i)
 have lo0:((0:ℕ):ℝ)<m.dist s.P (f.θ i):=by norm_num;linarith only[hi]
 have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr (m.dist_share lo0 (lo0.trans_le bt))
 have cap:t.m 0≤2:=by rw[←s.same_m t key,head]
 have hb:(1:ℝ)≤m.dist t.P (f.θ i):=hi.le.trans bt
 have weight:=t.lowWeight63 cap _ hb B (by omega)
 have gain:=f.gain t i (by linarith only[hb])
 have y:min (((1+1:ℕ)):ℝ) (m.dist s.P (f.θ i))≤min (B:ℝ) (m.dist t.P (f.θ i)):=
  min_le_min (by exact_mod_cast (show 1+1≤B by omega)) bt
 unfold frac
 rw[Nat.cast_one,min_eq_left hi.le]
 linarith only[weight,bnd,gain,y,min_le_right (B:ℝ) (m.dist t.P (f.θ i))]

include f in
theorem doubleLayer63 [Infinite L] (head:s.m 0=2) (step1:s.m 1=2) (hs:s∈p.S 1) (bn:1<B):
 6+(∑j∈Finset.range B,pay51 1 j*∑u∈p.S j,(u.m j)^2)≤5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 have vert:(∑u∈p.S 0,(u.m 0:ℝ))≤5:=by
  have h:(∑u∈p.S 0,u.m 0)≤5:=by
   have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
   unfold firstCap at u;split_ifs at u<;>omega
  exact_mod_cast h
 have h:=p.flow51 f 1 p.unmarked51
 rw[p.base51 f 1 (by decide),←Finset.sum_mul] at h
 have v:=mul_le_mul_of_nonneg_right vert f.zero
 have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.doubleRoot63 f s head hs bn i)
 rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at q
 have u:=secondMass63 f s head step1
 have t:6+(∑j∈Finset.range B,pay51 1 j*p.E j)≤5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
  rw[f.many]
  unfold Factors.F at q
  split_ifs at h<;>linarith [f.zero]
 unfold E at t
 exact_mod_cast t
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end

