import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51

set_option linter.all false
set_option Elab.async false

section UnitAuxTransfer63
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L

/-- Test the projected mass against a second form. The second form may have
higher order at the sample points. Symmetry of the kernel lets us transfer
the bound to any test path by projecting the path itself. -/
theorem Paths.transfer63 {Γ I A:Type} [Fintype I] [Fintype A] (p:Paths Γ)
 (y:I→Γ) (r:I→ℝ) (b:ℝ) (bn:0≤b) (α:A→Γ)
 (bd:∀i,p.run y r (y i)≤b+∑j,p.d (y i) (α j)) (s:Γ):
 p.run y r s≤b+∑j,p.d s (α j):=by
 obtain ⟨w,wn,we,wu,wt⟩:=p.root y s
 have dual:p.run y r s=∑i,p.run y r (y i)*w i:=by
  simp only[Paths.run,Finset.sum_mul]
  rw[Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  rw[p.sym s,←we i]
  simp only[Paths.run,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw[p.sym (y i)];ring
 rw[dual]
 apply le_trans (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (bd i) (wn i)))
 simp only[add_mul,Finset.sum_add_distrib,←Finset.mul_sum]
 apply add_le_add (mul_le_of_le_one_right bn wt)
 simp only[Finset.sum_mul]
 rw[Finset.sum_comm]
 apply Finset.sum_le_sum
 intro j _
 apply le_trans _ ((wu (α j)).trans_eq (p.sym _ _))
 apply Finset.sum_le_sum
 intro i _
 rw[p.sym (y i)]

namespace Inputs
variable {I:Type} [Fintype I] {g B f:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
 {a p k M:I→ℕ} {w:ℕ}
theorem testVia64 [Infinite L] {a₁:I→ℕ} {w₁:ℕ} (v:Inputs g B d e P Q a k M)
 (m:Measure L) (pos:∀i,0< M i)
 {R:ℝ} (rp:0<R) (mr:∀i,(M i:ℝ)≤R)
 (fd:f.natDegree≤5) (pay:∀i,X^(a₁ i)∣form f 5 (P i) (Q i))
 (tr:Trial f 5 P Q p w₁) (cash:∀i,a₁ i≤M i)
 {r:I→ℝ} (rn:∀i,0≤r i) (rv:∀i,(Point.paths m).run (v.tag m pos) r (v.tag m pos i)=(a₁ i:ℝ)):
 ∑i,r i*p i≤(w₁:ℝ):=by
 rcases tr with zero|⟨T,tn,td,eq⟩
 ·simp[zero]
 obtain ⟨F⟩:=fac_any m (show f≠0 by intro z;apply tn;rw[form_one _ _ _ fd,z,eval_zero]) fd
 let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
   Or.inr (normalized m (by simp))⟩,1,one_pos⟩
 have ns:form (f.map ι) 5 s.pt.x s.pt.y≠0:=by
  change form (f.map ι) 5 (ι T) (ι 1)≠0
  rw[←form_map];exact inj0 tn
 have q:m.val F.z+∑j,s.depth (F.points R rp j)≤(w₁:ℝ):=by
  apply (F.upper _ _ rp ns).trans
  change m.val (form (f.map ι) 5 (ι T) (ι 1))≤_
  rw[←form_map,m.pol tn];exact_mod_cast td
 have aux (i:I):(Point.paths m).run (v.tag m pos) r (v.tag m pos i)≤
     m.val F.z+∑j,(Point.paths m).d (v.tag m pos i) (F.points R rp j):=by
  rw[rv]
  have cap:(a₁ i:ℝ)≤(M i:ℝ):=by exact_mod_cast cash i
  apply F.lower (v.tag m pos i) (inj0 (v.qn i)) _ rp cap (cap.trans (mr i))
  have r0:=atLeast m (pay i)
  rw[form_map] at r0
  exact r0
 apply le_trans _ (((Point.paths m).transfer63 (v.tag m pos) r (m.val F.z) F.nn (F.points R rp) aux s).trans q)
 apply Finset.sum_le_sum
 intro i _
 rw[mul_comm,eq]
 apply mul_le_mul_of_nonneg_right _ (rn i)
 split
 case isFalse=>simpa using (Point.paths m).nn s (v.tag m pos i)
 rename_i e
 have one:(1:ℝ)≤(M i:ℝ):=by exact_mod_cast pos i
 rw[Nat.cast_one]
 apply (Point.spec _ _ _).mpr
 refine ⟨le_rfl,one,?_⟩
 change richV m (ι T*ι (Q i)-ι 1*ι (P i)) 1
 rw[←map_mul,←map_mul,←map_sub]
 have dvd:X^1∣T*Q i-1*P i:=by
  rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
  exact sub_eq_zero.mpr e.symm
 simpa using atLeast m dvd

theorem dualPos63 [Infinite L] (v:Inputs g B d e P Q a a M) (pos:∀i,0< M i)
 (pm:∀i,2*p i≤M i) (sh:fan54 P Q p 1)
 (trial:Trial g d P Q p w) (fd:f.natDegree≤5) (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
 (tr:Trial f 5 P Q p 2) (η z:ℝ) (le:0≤6*η):
 6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-3*η^2*((1:ℝ)/2)+(0-6*η)*2≤
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=v.exacts m pos h rp mr i
 obtain ⟨l,ln,lv,_,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(a i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (v.chargeVert m pos h rp mr)
 have cov:=cover54 trial v.pq pm sh (.inl rfl) η
 norm_num only [Nat.cast_one] at cov
 rw[eq] at cov ⊢
 refine tangent54 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (by simpa using v.testVia64 m pos rp mr fd pay tr (fun i=>by have:=v.cap i;omega) ln lv) ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem dual63 [Infinite L] (v:Inputs g B d e P Q a a M)
 (pm:∀i,2*p i≤M i) (sh:fan54 P Q p 1)
 (trial:Trial g d P Q p w) (fd:f.natDegree≤5) (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
 (tr:Trial f 5 P Q p 2) (η z:ℝ) (le:0≤6*η):
 6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-3*η^2*((1:ℝ)/2)+(0-6*η)*2≤
   ((resultant g B d e).rootMultiplicity 0:ℝ)+3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)=0:=by
  have hc:=v.cap i
  rw[zero i hi] at hc
  simp[show a i=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).dualPos63 (fun i=>i.property) (fun i=>pm i) (sh.restrict r)
  (trial.restrict r) fd (fun i=>pay i) (tr.restrict r) η z le
end Inputs
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end UnitAuxTransfer63
