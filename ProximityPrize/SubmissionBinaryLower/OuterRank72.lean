import ProximityPrize.SubmissionBinaryLower.OuterRect72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi uck ucK
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
def amH(h:B)(H:ℕ):Prop:=∀i,(h.coeff i).natDegree<=H
lemma amH.pow{h:B}{H:ℕ}(a:amH h H)(n:ℕ):amH (h^n) (n*H):=by
 induction n with
 | zero=>intro i;simp[coeff_one];split<;>simp
 | succ n ih=>
  intro i;rw[pow_succ,add_mul,one_mul,coeff_mul]
  apply natDegree_sum_le_of_forall_le
  exact fun t _=>natDegree_mul_le.trans (Nat.add_le_add (ih t.1) (a t.2))
def inside(h:B)(b M N H:ℕ):bo2 K (M-b*h.natDegree) (N-2*b*H)→ₗ[K] bo2 K M N where
 toFun:=fun v=>scan M N (h^(2*b)*a8V _ _ v)
 map_add':=by intros;simp[mul_add]
 map_smul':=by intros;simp[mul_smul_comm]
lemma dzA(h:B)(b:ℕ):derivative (h^(2*b))=0:=by
 rw[derivative_pow,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero];simp
lemma epl{h:B}{H:ℕ}(j:amH h H)(b M N:ℕ)
 (v:bo2 K (M-b*h.natDegree) (N-2*b*H))(i:ℕ)
 (g:(h^(2*b)*a8V _ _ v).coeff i≠0):
 i<2*M/\((h^(2*b)*a8V _ _ v).coeff i).natDegree<N:=by
 rw[coeff_mul] at g ⊢
 have u (t:ℕ×ℕ)(ht:t∈Finset.antidiagonal i)
  (hn:(h^(2*b)).coeff t.1*(a8V _ _ v).coeff t.2≠0):
   i<2*M/\((h^(2*b)).coeff t.1*(a8V _ _ v).coeff t.2).natDegree<N:=by
  obtain⟨a,c⟩:=iDM v t.2 (right_ne_zero_of_mul hn)
  have d:=le_natDegree_of_ne_zero (left_ne_zero_of_mul hn)
  rw[natDegree_pow,mul_assoc] at d
  have e:=Finset.mem_antidiagonal.mp ht
  have f:=j.pow (2*b) t.1
  exact⟨by omega,natDegree_mul_le.trans_lt (by omega)⟩
 obtain⟨t,ht,hn⟩:=Finset.exists_ne_zero_of_sum_ne_zero g
 have l:=u t ht hn
 refine⟨l.1,lt_of_le_of_lt (b:=N-1) ?_ (by omega)⟩
 apply natDegree_sum_le_of_forall_le
 intro x k
 by_cases d:(h^(2*b)).coeff x.1*(a8V _ _ v).coeff x.2=0
 ·rw[d,natDegree_zero];omega
 have:=u x k d;omega
lemma izB{h:B}{H:ℕ}(c:amH h H)(f:h≠0)(b M N:ℕ):
 Function.Injective (inside h b M N H):=by
 intro u v e
 have d:=fTX (epl c b M N u) (epl c b M N v) e
  (by rw[derivative_mul,fo0,dzA];simp) (by rw[derivative_mul,fo0,dzA];simp)
 have a:=mul_left_cancel₀ (pow_ne_zero _ f) d
 simpa only[iA8] using congrArg (scan (M-b*h.natDegree) (N-2*b*H)) a
abbrev acV(h:B)(b M N H:ℕ):=bo2 K M N ⧸ LinearMap.range (inside h b M N H)
def test(h:B)(b M N H:ℕ):B→ₗ[K]acV h b M N H:=
 (LinearMap.range (inside h b M N H)).mkQ.comp (scan M N)
lemma iIu{h:B}{H:ℕ}(c:amH h H)(d:h≠0)(b M N:ℕ):
 Module.finrank K (acV h b M N H)<=b*h.natDegree*N+M*(2*b*H):=by
 have e:=Submodule.finrank_quotient_add_finrank (LinearMap.range (inside h b M N H))
 rw[LinearMap.finrank_range_of_inj (izB c d b M N)] at e
 have a (u v:ℕ):Module.finrank K (bo2 K u v)=u*v:=by simp[bo2,Module.finrank_pi,Module.finrank_pi_fintype]
 rw[a,a] at e
 have u:=Nat.mul_le_mul_right N (show M<=(M-b*h.natDegree)+b*h.natDegree by omega)
 have v:=Nat.mul_le_mul_left (M-b*h.natDegree) (show N<=N-2*b*H+2*b*H by omega)
 have l:=Nat.mul_le_mul_right (2*b*H) (Nat.sub_le M (b*h.natDegree))
 rw[add_mul] at u
 rw[Nat.mul_add] at v
 unfold acV;omega
