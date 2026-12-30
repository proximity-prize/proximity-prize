import ProximityPrize.SubmissionBinaryLower.OuterReduce72
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => Wa (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
def Box (a:B) (j w L N:ℕ):Prop:=∀ i,a.coeff i≠0→i+j*w<=L/\(a.coeff i).natDegree<=N
def ALE (f:P) (w L N:ℕ):Prop:=∀r y,Box (cf f r y) y w L N
theorem HW4 {f:P} {w L q N:ℕ} (hw:AAE w f<=L) (hm:UT q f<=N):ALE f w L N:=by
 intro r y i hi
 exact ⟨(Nat.le_add_right _ _).trans ((ug4 ..).mp hw r y i hi),
  (Nat.le_add_right _ _).trans ((ujW ..).mp hm r y i hi)⟩
theorem Box.sum {a b:B} {j w L N:ℕ} (p:Box a j w L N) (q:Box b j w L N):
 Box (a+b) j w L N:=by
 intro i hi;rw[coeff_add] at hi ⊢
 by_cases ha:a.coeff i=0
 .rw[ha,zero_add] at hi ⊢;exact q i hi
 by_cases hb:b.coeff i=0
 .rw[hb,add_zero] at hi ⊢;exact p i hi
 exact ⟨(p i ha).1,natDegree_add_le_of_degree_le (p i ha).2 (q i hb).2⟩
theorem Box.zero (j w L N:ℕ):Box (0:B) j w L N:=by simp[Box]
theorem Box.mul {a b:B} {j k l w D L H N:ℕ}
 (p:Box a j w (D+5*w) H) (q:Box b k w L N) (h:j+k=l+5):
 Box (a*b) l w (L+D) (N+H):=by
 intro i hi;rw[coeff_mul] at hi ⊢
 have pt (t:ℕ×ℕ) (ht:t∈Finset.antidiagonal i) (hn:a.coeff t.1*b.coeff t.2≠0):
    i+l*w<=L+D/\(a.coeff t.1*b.coeff t.2).natDegree<=N+H:=by
   obtain ⟨pa,qa⟩:=p t.1 (left_ne_zero_of_mul hn)
   obtain ⟨pb,qb⟩:=q t.2 (right_ne_zero_of_mul hn)
   have e:=Finset.mem_antidiagonal.mp ht
   have t:=congrArg (·*w) h;rw[add_mul,add_mul] at t
   exact ⟨by omega,natDegree_mul_le.trans (by omega)⟩
 constructor
 .obtain ⟨t,ht,hn⟩:=Finset.exists_ne_zero_of_sum_ne_zero hi
  exact (pt t ht hn).1
 .apply natDegree_sum_le_of_forall_le
  intro t ht
  by_cases h:a.coeff t.1*b.coeff t.2=0
  .rw[h,natDegree_zero];omega
  exact (pt t ht h).2
theorem Oik {f g:P} {n w D L H N:ℕ} (hf:DQt f) (hp:ALE f w (D+5*w) H) (hq:ALE g w L N):
 ALE (step f g n) w (L+D) (N+H):=by
 intro r y;rw[Eqw hf]
 refine ((hp 0 5).mul (hq r y) (by omega)).sum ?_
 split
 .exact Box.zero (K:=K) _ _ _ _
 rename_i h
 refine ((hp 0 (y-n)).mul (hq r (n+5)) (by omega)).sum ?_
 split
 .exact Box.zero (K:=K) _ _ _ _
 exact (hp 1 (y-n)).mul (hq (r-1) (n+5)) (by omega)
theorem OnX {f g:P} {w D L H N:ℕ} (hf:DQt f) (hp:ALE f w (D+5*w) H) (hq:ALE g w L N) (n:ℕ):
 ALE (reduce f n g) w (L+n*D) (N+n*H):=by
 induction n generalizing g L N with
 | zero=>simpa [reduce] using hq
 | succ n ih=>
  rw[reduce,add_mul,add_mul,one_mul,one_mul,add_comm (n*D),add_comm (n*H),<-add_assoc,<-add_assoc]
  exact ih (Oik hf hp hq)
end
end ProximityPrize.SubmissionBinaryLower.uiU
end
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => Wa (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
abbrev Dcl (K:Type) (M N:ℕ):=Fin M ->Fin N ->K
def scan (M N:ℕ):B→ₗ[K]Dcl K M N where
 toFun:=fun p i j=>(p.coeff (2*i.val)).coeff j.val
 map_add':=by intros;ext;simp
 map_smul':=by intros;ext;simp
def C6G (M N:ℕ):Dcl K M N→ₗ[K]B where
 toFun:=fun v=>∑ i:Fin M,monomial (2*i.val) (((degreeLTEquiv K N).symm (v i)).val)
 map_add':=by intros;simp[Finset.sum_add_distrib]
 map_smul':=by intros;simp only [RingHom.id_apply,Pi.smul_apply,map_smul,Submodule.coe_smul_of_tower,Finset.smul_sum,smul_monomial]
theorem Mu7 {M N:ℕ} (v:Dcl K M N) (i:Fin M):
 (C6G M N v).coeff (2*i.val)=((degreeLTEquiv K N).symm (v i)).val:=by
 simp only[C6G,LinearMap.coe_mk,AddHom.coe_mk,finsetSum_coeff]
 rw[Finset.sum_eq_single i,coeff_monomial_same]
 .intro j _ ji;rw[coeff_monomial,Finsupp.single_eq_of_ne (by omega)]
 simp
theorem LKO {M N:ℕ} (v:Dcl K M N) (k:ℕ) (h:∀ i:Fin M,k≠2*i.val):
 (C6G M N v).coeff k=0:=by
 simp only[C6G,LinearMap.coe_mk,AddHom.coe_mk,finsetSum_coeff]
 apply Finset.sum_eq_zero;intro i _
 rw[coeff_monomial,Finsupp.single_eq_of_ne (h i)]
theorem OfN {M N:ℕ} (v:Dcl K M N):scan M N (C6G M N v)=v:=by
 ext i j
 change ((C6G M N v).coeff (2*i.val)).coeff j.val=_
 rw[Mu7]
 exact congrFun ((degreeLTEquiv K N).apply_symm_apply (v i)) j
theorem Jkx {M N:ℕ} (v:Dcl K M N):derivative (C6G M N v)=0:=by
 apply Polynomial.ext;intro k
 rw[coeff_derivative,coeff_zero]
 by_cases e:∃i:Fin M,k+1=2*i.val
 .obtain ⟨i,hi⟩:=e;rw[<-Nat.cast_add_one,hi,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,mul_zero]
 rw[LKO v _ (not_exists.mp e),zero_mul]
theorem Ogr {M N:ℕ} (v:Dcl K M N) (i:ℕ) (hi:(C6G M N v).coeff i≠0):
 i<2*M/\ ((C6G M N v).coeff i).natDegree<N:=by
 obtain ⟨j,rfl⟩:∃j:Fin M,i=2*j.val:=by
  by_contra! e;exact hi (LKO v _ e)
 rw[Mu7] at hi ⊢
 exact ⟨by omega,(natDegree_lt_iff_degree_lt hi).mpr (mem_degreeLT.mp ((degreeLTEquiv K N).symm (v j)).property)⟩
theorem LKr {p q:B} {M N:ℕ}
 (hp:∀i,p.coeff i≠0→i<2*M/\(p.coeff i).natDegree<N)
 (hq:∀i,q.coeff i≠0→i<2*M/\(q.coeff i).natDegree<N)
 (s:scan M N p=scan M N q) (dp:derivative p=0) (dq:derivative q=0):p=q:=by
 apply Polynomial.ext;intro i
 rcases Nat.even_or_odd i with ⟨i,rfl⟩|⟨i,rfl⟩
 .rw[<-two_mul]
  apply Polynomial.ext;intro j
  by_cases e:i<M/\ j<N
  .exact congrFun (congrFun s ⟨i,e.1⟩) ⟨j,e.2⟩
  have u (p:B) (h:∀k,p.coeff k≠0->k<2*M/\(p.coeff k).natDegree<N):
    (p.coeff (2*i)).coeff j=0:=by
   by_contra hn
   have g:=le_natDegree_of_ne_zero hn
   have l:=h (2*i) (by intro he;rw[he,coeff_zero] at hn;exact hn rfl)
   omega
  rw[u p hp,u q hq]
 .have u (p:B) (h:derivative p=0):p.coeff (2*i+1)=0:=by
   have t:=coeff_derivative p (2*i)
   rw[h,coeff_zero,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,zero_add,mul_one] at t
   exact t.symm
  rw[u p dp,u q dq]
end
end ProximityPrize.SubmissionBinaryLower.uiU
