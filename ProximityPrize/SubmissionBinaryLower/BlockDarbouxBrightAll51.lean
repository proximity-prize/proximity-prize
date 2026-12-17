import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNearBill51
set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Curve.Sect

theorem marked51.stable {s t:g.Sect B} (q:s.marked51) (e:s.key 0=t.key 0):t.marked51:=by
  have l:cut (s.P+t.P) 1:=(s.keyeq t 0).mp e
  have b1:cut g.b 1:=(cutB _ B).down q.bds.2.1
  have v:cut (g.D s.P+g.D t.P) 2:=by
    obtain ⟨p,hp⟩:=b1.mul l
    unfold Curve.D
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←derivative_add,←mul_add,hp]
    rw [show 1+1=2 by decide,sq,derivative_mul,derivative_mul,derivative_X,one_mul,mul_one,
      CharTwo.add_self_eq_zero,zero_mul,zero_add]
    rw [cut,sq];exact dvd_mul_right (X*X) p.derivative
  have K:2≤ B:=by have:=s.rc;have:=q.bds.1;omega
  exact ⟨(s.same t 1 l).symm.trans q.1,(v.flip.mp ((cutB _ B).down q.2)).toOrd K⟩
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)

theorem exact51 [Infinite L] (q:s.marked51):
    f.gap s 1=0∧f.gap s 2=0:=by
  obtain ⟨eq,d⟩:=q
  have eq':s.M 1= min s.r (min (Curve.Sect.a g B+4*1) (min (Curve.Sect.b g B+2*1)
    (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
  have eq'':s.M 2= min s.r (min (Curve.Sect.a g B+4*2) (min (Curve.Sect.b g B+2*2)
    (min (s.e+3*2+1) (s.d+2+1)))):=ite_eq_right (by decide)
  constructor
  · symm;apply (f.nonneg s 1).eq_of_not_lt
    intro pos
    have:=f.slack51 s (show 0<1 by decide) pos
    omega
  symm;apply (f.nonneg s 2).eq_of_not_lt
  intro pos
  have:=f.slack51 s (show 0<2 by decide) pos
  omega
end Factors

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)

def cohort51:=Layer.children 0 (p.S 1) s
def refund51 (i:Fin 4):= ∑t∈p.cohort51 s,(t.m 1:ℝ)*frac 1 (m.dist t.P (f.θ i))

theorem refundAll51 [Infinite L] (q:s.marked51):
    (∑i,p.refund51 f s i)=∑t∈p.cohort51 s,(t.m 1:ℝ)^2:=by
  unfold refund51
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have e:=q.stable (Finset.mem_filter.mp ht).2.symm
  obtain ⟨eq1,eq2⟩:=f.exact51 t e
  have c:=local_eq f t 1
  rw [eq1,eq2] at c
  rw [←Finset.mul_sum]
  simp only [Factors.H,Nat.succ_ne_zero,ite_false,add_sub_add_left_eq_sub,
    ←Finset.sum_sub_distrib,mul_zero,add_zero] at c
  exact c.symm

theorem refundNN51 (i:Fin 4):0≤ p.refund51 f s i:=
  Finset.sum_nonneg fun _ _=>mul_nonneg (by positivity) (frac_nn _ _)

theorem refundLimit51 (i:Fin 4) (t:g.Sect B) (e:t.key 0=s.key 0):
    (t.m 1:ℝ)*frac 1 (m.dist t.P (f.θ i))≤ p.refund51 f s i:=by
  by_cases z:t.m 1=0
  · rw [z,Nat.cast_zero,zero_mul];exact p.refundNN51 f s i
  obtain ⟨u,hu,eq⟩:=(p.row 1).cover t (Nat.pos_of_ne_zero z)
  have cut2:cut (u.P+t.P) 2:=(u.keyeq t 1).mp eq
  have us:u.key 0=s.key 0:=((u.keyeq t 0).mpr (cut2.down (by omega))).trans e
  have sub:u∈p.cohort51 s:=Finset.mem_filter.mpr ⟨hu,us⟩
  apply le_trans _ (Finset.single_le_sum (f:=fun a:g.Sect B=>
    (a.m 1:ℝ)*frac 1 (m.dist a.P (f.θ i)))
      (fun a _=>mul_nonneg (by positivity) (frac_nn _ _)) sub)
  rw [u.same_m t eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a:=m.dist_symm cut2 _ (f.away u i)
  have b:=m.dist_symm (show cut (t.P+u.P) 1 from
    (by rw [add_comm];exact cut2.down (by omega))) _ (f.away t i)
  unfold frac
  exact sub_le_sub (le_min (min_le_left _ _) a) (le_min (min_le_left _ _) b)

end Curve.Forest

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Factors
variable (f:Factors g m) (s:g.Sect B)

theorem valBound51 [Infinite L] (q:s.marked51) (be:Exact g.b 1):f.V≤1:=by
  by_contra! h
  have K:3≤ B:=le_trans q.bds.1 s.rc
  have sq (z:L[X]):cut (g.a*z^4+g.b*z^2) 2:=by
    have d:cut (g.h.eval (s.P+z)) 2:=by
      by_cases pn:g.h.eval (s.P+z)=0
      · rw [pn];exact dvd_zero _
      have hi:(1:ℝ)<((g.h.eval (s.P+z)).rootMultiplicity 0:ℝ):=by
        rw [f.val _ pn]
        exact h.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>le_max_left _ _))
      exact (cut_ord pn).mpr (Nat.succ_le_of_lt (by exact_mod_cast hi:
        1<(g.h.eval (s.P+z)).rootMultiplicity 0))
    rw [g.h_add,add_assoc] at d
    exact d.flip.mp (s.cutR.down (by have:=q.bds.1;omega))
  have ex (c:L) (w:c≠0):Exact (C c) 0:=by
    refine ⟨by simp [cut],fun h=>?_⟩
    have e:=(cut_ord (C_ne_zero.mpr w)).mp h
    simp at e
  obtain ⟨c,hc⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
  have z:=ex 1 one_ne_zero
  have v:=ex c hc.1
  have e:=ex (1+c) (by rw [←CharTwo.sub_eq_add,sub_ne_zero,ne_comm];exact hc.2)
  rw [map_add] at e
  have a:=z.branch v e (B:=B) (by omega) (sq _) (sq _)
  have eq:=(sq (C 1)).flip
  rw [z.crit (B:=B) (by omega),z.crit (B:=B) (by omega)] at eq
  have l:=eq.mp a
  exact be.strict ((cutB _ B).down (by omega))

theorem far51 (q:s.marked51) (ac:cut g.a 1) (be:Exact g.b 1) (i:Fin 4)
    (a:0< m.dist s.P (f.θ i)):1≤ m.dist s.P (f.θ i):=by
  by_contra! h
  let t:=m.dist s.P (f.θ i)
  let z:=emb L s.P+f.θ i
  have tn:0< t:=a
  have tl:t<1:=h
  have val:m.val z=t:=(max_eq_right ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le).symm
  have zn:z≠0:=f.away s i
  have r:=f.root i
  have v:emb L s.P+z=f.θ i:=by unfold z;rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [←v] at r
  have eq:emb L (g.h.eval s.P)+emb L g.a*z^4+emb L g.b*z^2=0:=by
    simp only [Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
      eval_mul,eval_add,eval_C,eval_X,eval_pow] at r
    rw [show (emb L s.P+z)^4=(emb L s.P)^4+z^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq] at r
    rw [g.h_eval]
    simp only [map_add,map_mul,map_pow]
    linear_combination r
  have s1:=eq_neg_of_add_eq_zero_left eq
  rw [CharTwo.neg_eq] at s1
  have l:m.low z t:=Or.inr val.ge
  have H:m.low (emb L (g.h.eval s.P)+emb L g.a*z^4) (min 3 (1+4*t)):=by
    refine Measure.low.plus ?_ ?_
    · apply (m.low_poly (s.cutR.down q.bds.1)).weaken
      norm_num
    apply ((m.low_poly ac).mul (l.pow 4)).weaken
    norm_num
  rw [s1] at H
  have bn:emb L g.b≠0:=fun v=>be.ne (Measure.injective (by rwa [map_zero]))
  have h:=H.bound (mul_ne_zero bn (pow_ne_zero _ zn))
  rw [m.prod bn (pow_ne_zero _ zn),m.pol be.ne,be.order,sq,m.prod zn zn,val] at h
  norm_num at h
  rcases h with lo|hi <;> linarith
end Factors

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)

section
theorem part51 (q:s.marked51) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
    (low:x≤2*min 1 (m.dist s.P (f.θ i))-1∨(x=0∧m.dist s.P (f.θ i)=0)):
    (∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+5*x≤5*f.F i+p.refund51 f s i:=by
  have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
  have sa:s∈p.all51:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
  obtain ⟨t,_,best,bnd⟩:=p.best51 f 1 i ⟨s,sa⟩
  apply (add_le_add bnd le_rfl).trans
  by_cases z:x≤0
  · linarith [f.basic51 t p.hp i,p.refundNN51 f s i]
  obtain lo|⟨zx,_⟩:=low
  · have d:0< m.dist s.P (f.θ i):=by linarith [min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
    have e:0< m.dist t.P (f.θ i):=d.trans_le (best s sa)
    have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr (m.dist_share (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
    have r:=f.save51 t p.hp i (q.stable key)
    have h:=min_le_min (le_refl (1:ℝ)) (best s sa)
    linarith [p.refundLimit51 f s i t key.symm]
  linarith

include f in
theorem offset51 [Infinite L] (q:s.marked51) (a:s∈p.S 0) (x:Fin 4→ℝ)
    (low:∀i,x i≤2*min 1 (m.dist s.P (f.θ i))-1∨(x i=0∧m.dist s.P (f.θ i)=0))
    (ok:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V≤5*f.V+∑i,x i):
    10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
    5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
  have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
  have h:=p.flow51 f 1 p.unmarked51
  rw [p.base51 f 1 (by decide),ite_eq_left K,←Finset.sum_mul] at h
  have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.part51 f s q a i (x i) (low i))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,p.refundAll51 f s q] at r
  have t:10+(∑j∈Finset.range B,pay51 1 j*p.E j) ≤
      5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.cohort51 s,(t.m 1:ℝ)^2:=by
    rw [f.many]
    unfold Factors.F at r
    linarith
  unfold E at t
  exact_mod_cast t

end
section
include f in
theorem marked51 [Infinite L] (q:s.marked51) (a:s∈p.S 0)
    (alone:(∑t∈p.S 0,t.m 0)≤3∨(cut g.a 1∧Exact g.b 1)):
    10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
    5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
  have H:=f.nonneg s 1
  simp only [Factors.gap,Factors.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
  rcases alone with le|⟨ac,bc⟩
  · refine p.offset51 f s q a (fun i=>2*min 1 (m.dist s.P (f.θ i))-1) (fun _=>Or.inl le_rfl) ?_
    have h:(∑t∈p.S 0,(t.m 0:ℝ))≤3:=by exact_mod_cast le
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const]
    norm_num
    linarith [mul_le_mul_of_nonneg_right h f.zero]
  refine p.offset51 f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) ?_ ?_
  · intro i
    rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
    · exact Or.inr ⟨by rw [←z];norm_num,z.symm⟩
    rw [min_eq_left (f.far51 s q ac bc i pos)]
    exact Or.inl (by norm_num)
  have h:(∑t∈p.S 0,(t.m 0:ℝ))≤5:=by
    have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
    have v:(∑t∈p.S 0,t.m 0)≤5:=by unfold firstCap at u;split_ifs at u <;> omega
    exact_mod_cast v
  linarith [f.valBound51 s q bc,mul_le_mul_of_nonneg_right h f.zero]

end
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Curve
variable (p:Forest g B) (s:g.Sect B)

theorem Forest.alone51 (q:s.marked51) (a:s∈p.S 0) (fit:s.P.eval 0=0)
    (fo:OrdinaryOrder g.f 3) (ho:OrdinaryOrder g.h 3)
     :
    ((∑t∈p.S 0,t.m 0)≤3∨(cut g.a 1∧Exact g.b 1))∨(Exact g.a 1∧cut g.b 2):=by
  by_cases z:cut g.a 1∧Exact g.b 1
  · exact Or.inl (Or.inr z)
  by_cases zz:Exact g.a 1∧cut g.b 2
  · exact Or.inr zz
  left;left
  have c:g.c.eval 0=0:=by
    simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_zero_eq_eval_zero] using ho 0 0 (by decide)
  have b:g.b.eval 0=0:=by
    simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero_eq_eval_zero] using ho 0 2 (by decide)
  have Rh:residue g.h=C (g.a.eval 0)*X^4:=by simp [residue,Curve.h,b,c]
  have force (t:g.Sect B) (ht:t∈p.S 0):t.P.eval 0=0:=by
    have low:0< t.m 0:=(p.row 0).pos t ht
    have ev (A:L[X]) (low:(X-C (t.P.eval 0))^t.m 0∣A):A.eval (t.P.eval 0)=0:=by
      obtain ⟨r,rfl⟩:=low
      simp [zero_pow (show t.m 0≠0 by omega)]
    by_contra v
    have ag:g.a.eval 0=0:=by
      have h:=ev _ t.first_h
      rw [Rh,eval_mul,eval_C,eval_pow,eval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ v)
    have bc:cut g.b 1:=(cutB _ B).down q.bds.2.1
    have ac:cut g.a 1:=by rw [cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact ag
    have be:cut g.b 2:=by
      by_contra e
      exact z ⟨ac,bc,e⟩
    have bd:g.b.derivative.eval 0=0:=by
      obtain ⟨r,h⟩:=be.deriv
      rw [h,eval_mul,eval_pow,eval_X]
      norm_num
    have ae:cut g.a 2:=by
      by_contra e
      exact zz ⟨⟨ac,e⟩,be⟩
    have ad:g.a.derivative.eval 0=0:=by
      obtain ⟨r,h⟩:=ae.deriv
      rw [h,eval_mul,eval_pow,eval_X]
      norm_num
    have w0:g.w.eval 0=0:=by
      simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_zero_eq_eval_zero] using fo 0 0 (by decide)
    have v0:g.v.eval 0=0:=by
      simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_zero_eq_eval_zero] using fo 0 2 (by decide)
    have cd:g.c.derivative.eval 0=0:=by
      simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_zero_eq_eval_zero] using fo 0 1 (by decide)
    have Rf:residue g.f=C (g.u.eval 0)*X^4:=by
      simp [residue,Curve.f,bd,w0,v0,cd,ad]
    have h:=ev _ t.first_f
    rw [Rf,eval_mul,eval_C,eval_pow,eval_X] at h
    have ud:=(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ v)
    rcases p.hp with fp|hp
    · exact fp (by simp [Rf,ud])
    exact hp (by simp [Rh,ag])
  have single:p.S 0={s}:=by
    ext t
    rw [Finset.mem_singleton]
    exact ⟨fun ht=>(p.row 0).inj ht a (by simp [Sect.key0,force t ht,fit]),fun h=>h.symm ▸ a⟩
  rw [single,Finset.sum_singleton]
  simpa [Sect.m] using q.1.le

end Curve

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Factors
variable (f:Factors g m) (s:g.Sect B)

theorem bright51 (q:s.marked51) (ac:cut g.a 1) (i:Fin 4) (a:0< m.dist s.P (f.θ i)) (b:m.dist s.P (f.θ i)≤1):
    4*m.dist s.P (f.θ i)≤f.F i:=by
  let t:=m.dist s.P (f.θ i)
  let z:=emb L s.P+f.θ i
  have zt:m.low z t:=by
    right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
  have tt:t≤1:=b
  have tn:0≤ t:=a.le
  have xn:emb L X≠0:=fun v=>X_ne_zero (Measure.injective (by rwa [map_zero]))
  have h:m.low (emb L X*(g.f.map (emb L)).eval (f.θ i)) (1+4*t):=by
    rw [f.lateral51 s i z rfl]
    obtain ⟨qr,qb,_⟩:=q.bds
    have H:cut (horiz51 (g.h.eval s.P)) (max 4 (s.M 2)):=by
      rcases le_total (s.M 2) 4 with le|ge
      · rw [max_eq_left le];exact xr51 (s.cutR.down qr) (by omega)
      rw [max_eq_right ge]
      exact horizCut51 (s.cutR.down (s.leR 2))
    have X1:cut (X:L[X]) 1:=by simp [cut]
    apply Measure.low.plus
    · apply Measure.low.plus
      · apply Measure.low.plus
        · apply Measure.low.plus
          · exact ((m.low_poly H).mul zt).weaken (by
            have u:(4:ℝ)≤(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
            linarith)
          have di:cut (g.D s.P) 2:=(cutB _ B).down q.2
          exact ((m.low_poly (X1.mul di)).mul (zt.pow 2)).weaken (by norm_num;linarith)
        have bi:cut g.b 1:=(cutB _ B).down qb
        exact ((m.low_poly (xr51 bi (by omega))).mul (zt.pow 3)).weaken (by norm_num;linarith)
      have ei:cut (X*g.E s.P) 1:=by simp [cut]
      exact ((m.low_poly ei).mul (zt.pow 4)).weaken (by norm_num)
    exact ((m.low_poly (horizCut51 ac)).mul (zt.pow 5)).weaken (by norm_num;linarith)
  have lim:=h.bound (mul_ne_zero xn (f.fn i))
  rw [m.prod xn (f.fn i),m.pol X_ne_zero] at lim
  rw [show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L))),Nat.cast_one] at lim
  rw [F]
  linarith [min_le_left (0:ℝ) (m.val (f.θ i))]

end Factors

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)

section
theorem brightpart51 (q:s.marked51) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
    (low:x=min 1 (m.dist s.P (f.θ i))) (ac:cut g.a 1):
    (∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+5*x≤5*f.F i+p.refund51 f s i:=by
  have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
  have sa:s∈p.all51:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
  obtain ⟨t,_,best,bnd⟩:=p.best51 f 1 i ⟨s,sa⟩
  apply (add_le_add bnd le_rfl).trans
  by_cases z:x≤0
  · linarith [f.basic51 t p.hp i,p.refundNN51 f s i]
  have d:0< m.dist s.P (f.θ i):=by linarith [min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
  have e:0< m.dist t.P (f.θ i):=d.trans_le (best s sa)
  have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr (m.dist_share (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
  have qt:=q.stable key
  have h:=min_le_min (le_refl (1:ℝ)) (best s sa)
  rcases le_total 1 (m.dist t.P (f.θ i)) with hi|lo
  · have r:=f.save51 t p.hp i qt
    rw [min_eq_left hi] at r h
    linarith [p.refundLimit51 f s i t key.symm]
  apply le_trans _ (le_add_of_nonneg_right (p.refundNN51 f s i))
  apply (add_le_add (t.weighted51 p.hp 1 B _) le_rfl).trans
  have cut:min (B:ℝ) (m.dist t.P (f.θ i))≤1:=(min_le_right _ _).trans lo
  rw [t.low51 (show 1≤ B by omega) (by simpa using lo:m.dist t.P (f.θ i)≤((1:ℕ):ℝ)),
    Nat.cast_one,max_eq_left (sub_nonpos.mpr cut)]
  rw [t.fee_step,frac,Nat.cast_zero,min_eq_left e.le,Nat.cast_one,min_eq_right lo]
  simp [Sect.fee,Sect.m,qt.1]
  linarith [f.bright51 t qt ac i e lo,min_le_right (1:ℝ) (m.dist s.P (f.θ i)),best s sa]

include f in
theorem brightoffset51 [Infinite L] (q:s.marked51) (a:s∈p.S 0) (x:Fin 4→ℝ)
    (low:∀i,x i=min 1 (m.dist s.P (f.θ i))) (ac:cut g.a 1)
    (ok:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V≤5*f.V+∑i,x i):
    10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
    5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
  have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
  have h:=p.flow51 f 1 p.unmarked51
  rw [p.base51 f 1 (by decide),ite_eq_left K,←Finset.sum_mul] at h
  have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.brightpart51 f s q a i (x i) (low i) ac)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,p.refundAll51 f s q] at r
  have t:10+(∑j∈Finset.range B,pay51 1 j*p.E j) ≤
      5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.cohort51 s,(t.m 1:ℝ)^2:=by
    rw [f.many]
    unfold Factors.F at r
    linarith
  unfold E at t
  exact_mod_cast t

end
section
include f in
theorem correct51 [Infinite L] (q:s.marked51) (a:s∈p.S 0)
    (fit:s.P.eval 0=0)
    (fo:OrdinaryOrder g.f 3) (ho:OrdinaryOrder g.h 3):
    10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
    5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
  have H:=f.nonneg s 1
  simp only [Factors.gap,Factors.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
  rcases p.alone51 s q a fit fo ho with alt|⟨ac,_⟩
  · exact p.marked51 f s q a alt
  refine p.brightoffset51 f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) (fun _=>rfl) ac.low ?_
  have h:(∑t∈p.S 0,(t.m 0:ℝ))≤5:=by
    have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
    have v:(∑t∈p.S 0,t.m 0)≤5:=by unfold firstCap at u;split_ifs at u <;> omega
    exact_mod_cast v
  have lim:=f.cap
  rw [ite_eq_right ac.ne,ac.order,Nat.cast_one] at lim
  linarith [mul_le_mul_of_nonneg_right h f.zero]

end
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
