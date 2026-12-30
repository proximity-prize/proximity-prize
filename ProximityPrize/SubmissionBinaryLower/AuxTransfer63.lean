import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
theorem Cc5.uDjY {Γ I A:Type} [Fintype I] [Fintype A] (p:Cc5 Γ)
 (y:I->Γ) (r:I->ℝ) (b:ℝ) (bn:0<=b) (α:A->Γ)
 (bd:∀i,p.run y r (y i)<=b+∑j,p.d (y i) (α j)) (s:Γ):
 p.run y r s<=b+∑j,p.d s (α j):=by
 obtain ⟨w,wn,we,wu,wt⟩:=p.root y s
 have dual:p.run y r s=∑i,p.run y r (y i)*w i:=by
  simp only[Cc5.run,Finset.sum_mul]
  rw[Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  rw[p.sym s,<-we i]
  simp only[Cc5.run,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw[p.sym (y i)];ring
 rw[dual]
 apply le_trans (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (bd i) (wn i)))
 simp only[add_mul,Finset.sum_add_distrib,<-Finset.mul_sum]
 apply add_le_add (mul_le_of_le_one_right bn wt)
 simp only[Finset.sum_mul]
 rw[Finset.sum_comm]
 apply Finset.sum_le_sum
 intro j _
 apply le_trans _ ((wu (α j)).trans_eq (p.sym _ _))
 apply Finset.sum_le_sum
 intro i _
 rw[p.sym (y i)]
namespace AqX
variable {I:Type} [Fintype I] {g B f:L[X][X]} {d e:ℕ} {P Q:I->L[X]}
 {a p k M:I->ℕ} {w:ℕ}
theorem IEq [Infinite L] {jS:I->ℕ} {AzK:ℕ} (v:AqX g B d e P Q a k M)
 (m:Measure L) (pos:∀i,0<M i)
 {R:ℝ} (rp:0<R) (mr:∀i,(M i:ℝ)<=R)
 (fd:f.natDegree<=5) (KX:∀i,X^(jS i)∣form f 5 (P i) (Q i))
 (tr:ABt f 5 P Q p AzK) (O7:∀i,jS i<=M i)
 {r:I->ℝ} (rn:∀i,0<=r i) (rv:∀i,(AOX.AaP m).run (v.tag m pos) r (v.tag m pos i)=(jS i:ℝ)):
 ∑i,r i*p i<=(AzK:ℝ):=by
 rcases tr with zero|⟨T,tn,td,eq⟩
 .simp[zero]
 obtain ⟨F⟩:=Eq2 m (show f≠0 by intro z;apply tn;rw[Dm3 _ _ _ fd,z,eval_zero]) fd
 let s:AOX m:=⟨⟨ι T,ι 1,Aeo.OJ m _,Aeo.OJ m _,
   Or.inr (normalized m (by simp))⟩,1,one_pos⟩
 have ns:form (f.map ι) 5 s.pt.x s.pt.y≠0:=by
  change form (f.map ι) 5 (ι T) (ι 1)≠0
  rw[<-B1A];exact Clk tn
 have q:m.val F.z+∑j,s.depth (F.points R rp j)<=(AzK:ℝ):=by
  apply (F.upper _ _ rp ns).trans
  change m.val (form (f.map ι) 5 (ι T) (ι 1))<=_
  rw[<-B1A,m.OJ tn];exact_mod_cast td
 have aux (i:I):(AOX.AaP m).run (v.tag m pos) r (v.tag m pos i)<=
     m.val F.z+∑j,(AOX.AaP m).d (v.tag m pos i) (F.points R rp j):=by
  rw[rv]
  have Kw:(jS i:ℝ)<=(M i:ℝ):=by exact_mod_cast O7 i
  apply F.lower (v.tag m pos i) (Clk (v.qn i)) _ rp Kw (Kw.trans (mr i))
  have r0:=DnU m (KX i)
  rw[B1A] at r0
  exact r0
 apply le_trans _ (((AOX.AaP m).uDjY (v.tag m pos) r (m.val F.z) F.nn (F.points R rp) aux s).trans q)
 apply Finset.sum_le_sum
 intro i _
 rw[mul_comm,eq]
 apply mul_le_mul_of_nonneg_right _ (rn i)
 split
 case isFalse=>simpa using (AOX.AaP m).nn s (v.tag m pos i)
 rename_i e
 have one:(1:ℝ)<=(M i:ℝ):=by exact_mod_cast pos i
 rw[Nat.cast_one]
 apply (AOX.spec _ _ _).mpr
 refine ⟨le_rfl,one,?_⟩
 change Aeo m (ι T*ι (Q i)-ι 1*ι (P i)) 1
 rw[<-map_mul,<-map_mul,<-map_sub]
 have dvd:X^1∣T*Q i-1*P i:=by
  rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
  exact sub_eq_zero.mpr e.symm
 simpa using DnU m dvd
end AqX
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
