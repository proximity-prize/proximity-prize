import ProximityPrize.SubmissionBinaryLower.OuterRect72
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
def peak (h:B) (H:ℕ):Prop:=∀i,(h.coeff i).natDegree≤H
theorem peak.pow {h:B} {H:ℕ} (hh:peak h H) (n:ℕ):peak (h^n) (n*H):=by
 induction n with
 | zero=>intro i;simp [coeff_one];split <;> simp
 | succ n ih=>
  intro i;rw[pow_succ,add_mul,one_mul,coeff_mul]
  apply natDegree_sum_le_of_forall_le
  exact fun t _=> natDegree_mul_le.trans (Nat.add_le_add (ih t.1) (hh t.2))
def inside (h:B) (b M N H:ℕ):Rect K (M-b*h.natDegree) (N-2*b*H)→ₗ[K] Rect K M N where
 toFun:=fun v=>scan M N (h^(2*b)*writeRect _ _ v)
 map_add':=by intros;simp[mul_add]
 map_smul':=by intros;simp[mul_smul_comm]
theorem d_square (h:B) (b:ℕ):derivative (h^(2*b))=0:=by
 rw[derivative_pow,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero];simp
theorem inside_box {h:B} {H:ℕ} (hh:peak h H) (b M N:ℕ)
 (v:Rect K (M-b*h.natDegree) (N-2*b*H)) (i:ℕ)
 (hi:(h^(2*b)*writeRect _ _ v).coeff i≠0):
 i<2*M∧((h^(2*b)*writeRect _ _ v).coeff i).natDegree<N:=by
 rw[coeff_mul] at hi ⊢
 have u (t:ℕ×ℕ) (ht:t∈Finset.antidiagonal i)
   (hn:(h^(2*b)).coeff t.1*(writeRect _ _ v).coeff t.2≠0):
    i<2*M∧((h^(2*b)).coeff t.1*(writeRect _ _ v).coeff t.2).natDegree<N:=by
   obtain ⟨a,c⟩:=box_write v t.2 (right_ne_zero_of_mul hn)
   have d:=le_natDegree_of_ne_zero (left_ne_zero_of_mul hn)
   rw[natDegree_pow,mul_assoc] at d
   have e:=Finset.mem_antidiagonal.mp ht
   have f:=hh.pow (2*b) t.1
   exact ⟨by omega,natDegree_mul_le.trans_lt (by omega)⟩
 obtain ⟨t,ht,hn⟩:=Finset.exists_ne_zero_of_sum_ne_zero hi
 have t0:=u t ht hn
 refine ⟨t0.1,lt_of_le_of_lt (b:=N-1) ?_ (by omega)⟩
 apply natDegree_sum_le_of_forall_le
 intro x hx
 by_cases d:(h^(2*b)).coeff x.1*(writeRect _ _ v).coeff x.2=0
 ·rw[d,natDegree_zero];omega
 have:=u x hx d;omega
theorem inside_inj {h:B} {H:ℕ} (hh:peak h H) (hn:h≠0) (b M N:ℕ):
 Function.Injective (inside h b M N H):=by
 intro u v he
 have eq:=scan_ext (inside_box hh b M N u) (inside_box hh b M N v) he
   (by rw[derivative_mul,derivative_write,d_square];simp) (by rw[derivative_mul,derivative_write,d_square];simp)
 have eq':=mul_left_cancel₀ (pow_ne_zero _ hn) eq
 simpa only[read_write] using congrArg (scan (M-b*h.natDegree) (N-2*b*H)) eq'
abbrev Tests (h:B) (b M N H:ℕ):=Rect K M N ⧸ LinearMap.range (inside h b M N H)
def test (h:B) (b M N H:ℕ):B→ₗ[K]Tests h b M N H :=
 (LinearMap.range (inside h b M N H)).mkQ.comp (scan M N)
theorem test_rank {h:B} {H:ℕ} (hh:peak h H) (hn:h≠0) (b M N:ℕ):
 Module.finrank K (Tests h b M N H)≤b*h.natDegree*N+M*(2*b*H):=by
 have e:=Submodule.finrank_quotient_add_finrank (LinearMap.range (inside h b M N H))
 rw[LinearMap.finrank_range_of_inj (inside_inj hh hn b M N)] at e
 have fd (u v:ℕ):Module.finrank K (Rect K u v)=u*v:=by simp[Rect,Module.finrank_pi,Module.finrank_pi_fintype]
 rw[fd,fd] at e
 have u:=Nat.mul_le_mul_right N (show M≤(M-b*h.natDegree)+b*h.natDegree by omega)
 have v:=Nat.mul_le_mul_left (M-b*h.natDegree) (show N≤N-2*b*H+2*b*H by omega)
 have l:=Nat.mul_le_mul_right (2*b*H) (Nat.sub_le M (b*h.natDegree))
 rw[add_mul] at u
 rw[Nat.mul_add] at v
 unfold Tests;omega
end
end ProximityPrize.SubmissionBinaryLower.Outer72
