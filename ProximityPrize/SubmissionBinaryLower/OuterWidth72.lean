import ProximityPrize.SubmissionBinaryLower.OuterReduce72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.Outer72
open Polynomial B6401ContactKerD B6402SeedCoordinates B6402MixedDegree
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
def Box (a:B) (j w L N:ℕ):Prop:=∀ i,a.coeff i≠0→i+j*w≤L∧(a.coeff i).natDegree≤N
def Fits (f:P) (w L N:ℕ):Prop:=∀r y,Box (cf f r y) y w L N
theorem fits_of {f:P} {w L q N:ℕ} (hw:wdeg w f≤L) (hm:mixed q f≤N):Fits f w L N:=by
 intro r y i hi
 exact ⟨(Nat.le_add_right _ _).trans ((wdeg_le_iff ..).mp hw r y i hi),
  (Nat.le_add_right _ _).trans ((mixed_le_iff ..).mp hm r y i hi)⟩
theorem Box.sum {a b:B} {j w L N:ℕ} (p:Box a j w L N) (q:Box b j w L N):
 Box (a+b) j w L N:=by
 intro i hi;rw[coeff_add] at hi ⊢
 by_cases ha:a.coeff i=0
 ·rw[ha,zero_add] at hi ⊢;exact q i hi
 by_cases hb:b.coeff i=0
 ·rw[hb,add_zero] at hi ⊢;exact p i hi
 exact ⟨(p i ha).1,natDegree_add_le_of_degree_le (p i ha).2 (q i hb).2⟩
theorem Box.zero (j w L N:ℕ):Box (0:B) j w L N:=by simp[Box]
theorem Box.mul {a b:B} {j k l w D L H N:ℕ}
 (p:Box a j w (D+5*w) H) (q:Box b k w L N) (h:j+k=l+5):
 Box (a*b) l w (L+D) (N+H):=by
 intro i hi;rw[coeff_mul] at hi ⊢
 have pt (t:ℕ×ℕ) (ht:t∈Finset.antidiagonal i) (hn:a.coeff t.1*b.coeff t.2≠0):
    i+l*w≤L+D∧(a.coeff t.1*b.coeff t.2).natDegree≤N+H:=by
   obtain ⟨pa,qa⟩:=p t.1 (left_ne_zero_of_mul hn)
   obtain ⟨pb,qb⟩:=q t.2 (right_ne_zero_of_mul hn)
   have e:=Finset.mem_antidiagonal.mp ht
   have t:=congrArg (· * w) h;rw[add_mul,add_mul] at t
   exact ⟨by omega,natDegree_mul_le.trans (by omega)⟩
 constructor
 ·obtain ⟨t,ht,hn⟩:=Finset.exists_ne_zero_of_sum_ne_zero hi
  exact (pt t ht hn).1
 ·apply natDegree_sum_le_of_forall_le
  intro t ht
  by_cases h:a.coeff t.1*b.coeff t.2=0
  ·rw[h,natDegree_zero];omega
  exact (pt t ht h).2
theorem fits_step {f g:P} {n w D L H N:ℕ} (hf:Five f) (hp:Fits f w (D+5*w) H) (hq:Fits g w L N):
 Fits (step f g n) w (L+D) (N+H):=by
 intro r y;rw[cf_step hf]
 refine ((hp 0 5).mul (hq r y) (by omega)).sum ?_
 split
 ·exact Box.zero (K:=K) _ _ _ _
 rename_i h
 refine ((hp 0 (y-n)).mul (hq r (n+5)) (by omega)).sum ?_
 split
 ·exact Box.zero (K:=K) _ _ _ _
 exact (hp 1 (y-n)).mul (hq (r-1) (n+5)) (by omega)
theorem fits_rem {f g:P} {w D L H N:ℕ} (hf:Five f) (hp:Fits f w (D+5*w) H) (hq:Fits g w L N) (n:ℕ):
 Fits (reduce f n g) w (L+n*D) (N+n*H):=by
 induction n generalizing g L N with
 | zero=>simpa [reduce] using hq
 | succ n ih=>
  rw[reduce,add_mul,add_mul,one_mul,one_mul,add_comm (n*D),add_comm (n*H),←add_assoc,←add_assoc]
  exact ih (fits_step hf hp hq)
end
end ProximityPrize.SubmissionBinaryLower.Outer72
