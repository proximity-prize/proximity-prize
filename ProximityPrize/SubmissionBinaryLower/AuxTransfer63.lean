import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
lemma aXj.mMs{Γ I A:Type} [Fintype I] [Fintype A](p:aXj Γ)
 (y:I→Γ)(r:I->ℝ)(b:ℝ)(c:0<=b)(α:A→Γ)
 (bd:∀i,p.run y r (y i)<=b+∑j,p.d (y i) (α j))(s:Γ):
 p.run y r s<=b+∑j,p.d s (α j):=by
 obtain⟨w,wn,we,wu,wt⟩:=p.root y s
 have a:p.run y r s=∑i,p.run y r (y i)*w i:=by
  simp only[aXj.run,Finset.sum_mul]
  rw[Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  rw[p.sym s,<-we i]
  simp only[aXj.run,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw[p.sym (y i)];ring
 rw[a]
 apply le_trans (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (bd i) (wn i)))
 simp only[add_mul,Finset.sum_add_distrib,<-Finset.mul_sum]
 apply add_le_add (mul_le_of_le_one_right c wt)
 simp only[Finset.sum_mul]
 rw[Finset.sum_comm]
 apply Finset.sum_le_sum
 intro j _
 apply le_trans _ ((wu (α j)).trans_eq (p.sym _ _))
 apply Finset.sum_le_sum
 intro i _
 rw[p.sym (y i)]
namespace aiO
variable {I:Type} [Fintype I]{g B f:L[X][X]}{d e:ℕ}{P Q:I->L[X]}
 {a p k M:I->ℕ}{w:ℕ}
lemma ei4[Infinite L]{c:I->ℕ}{h:ℕ}(v:aiO g B d e P Q a k M)
 (m:Measure L)(b:∀i,0< M i)
 {R:ℝ}(n:0<R)(G:∀i,(M i:ℝ)<=R)
 (A:f.natDegree<=5)(pay:∀i,X^(c i)∣form f 5 (P i) (Q i))
 (O:KO f 5 P Q p h)(cash:∀i,c i<=M i)
 {r:I->ℝ}(J:∀i,0<=r i)(K:∀i,(aaY.aeH m).run (v.tag m b) r (v.tag m b i)=(c i:ℝ)):
 ∑i,r i*p i<=(h:ℝ):=by
 rcases O with zero|⟨T,w,N,D⟩
 ·simp[zero]
 obtain⟨F⟩:=b05 m (show f≠0 by intro z;apply w;rw[bro _ _ _ A,z,eval_zero]) A
 let s:aaY m:=⟨⟨ι T,ι 1,af2.Bk m _,af2.Bk m _,
   Or.inr (normalized m (by simp))⟩,1,one_pos⟩
 have H:form (f.map ι) 5 s.pt.x s.pt.y≠0:=by
  change form (f.map ι) 5 (ι T) (ι 1)≠0
  rw[<-aGb];exact a0H w
 have q:m.val F.z+∑j,s.depth (F.points R n j)<=(h:ℝ):=by
  apply(F.upper _ _ n H).trans
  change m.val (form (f.map ι) 5 (ι T) (ι 1))<=_
  rw[<-aGb,m.Bk w];exact_mod_cast N
 have o (i:I):(aaY.aeH m).run (v.tag m b) r (v.tag m b i)<=
    m.val F.z+∑j,(aaY.aeH m).d (v.tag m b i) (F.points R n j):=by
  rw[K]
  have l:(c i:ℝ)<=(M i:ℝ):=by exact_mod_cast cash i
  apply F.lower (v.tag m b i) (a0H (v.qn i)) _ n l (l.trans (G i))
  have C:=bzW m (pay i)
  rw[aGb] at C
  exact C
 apply le_trans _ (((aaY.aeH m).mMs (v.tag m b) r (m.val F.z) F.nn (F.points R n) o s).trans q)
 apply Finset.sum_le_sum
 intro i _
 rw[mul_comm,D]
 apply mul_le_mul_of_nonneg_right _ (J i)
 split
 case isFalse=>simpa using (aaY.aeH m).nn s (v.tag m b i)
 rename_i e
 have u:(1:ℝ)<=(M i:ℝ):=by exact_mod_cast b i
 rw[Nat.cast_one]
 apply(aaY.spec _ _ _).mpr
 refine⟨le_rfl,u,?_⟩
 change af2 m (ι T*ι (Q i)-ι 1*ι (P i)) 1
 rw[<-map_mul,<-map_mul,<-map_sub]
 have t:X^1∣T*Q i-1*P i:=by
  rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
  exact sub_eq_zero.mpr e.symm
 simpa using bzW m t
