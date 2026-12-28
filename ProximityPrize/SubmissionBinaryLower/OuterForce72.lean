import ProximityPrize.SubmissionBinaryLower.OuterRect72
set_option linter.all false
set_option Elab.async false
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
   (by rw[derivative_mul,uAc3,d_square];simp) (by rw[derivative_mul,uAc3,d_square];simp)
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
end ProximityPrize.SubmissionBinaryLower.uiU
end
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
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
def strip (p:B):B:=p+X*derivative p
theorem uAat (p:B) (i:ℕ):
 (strip p).coeff i=p.coeff i*(1+i):=by
 cases i with
 | zero=>simp[strip]
 | succ i=>rw[strip,coeff_add,coeff_X_mul,coeff_derivative,Nat.cast_add_one,mul_add _ (1:A),mul_one]
theorem dstrip (p:B):derivative (strip p)=0:=by
 apply Polynomial.ext;intro i
 rw[coeff_derivative,coeff_zero,uAat,Nat.cast_add_one]
 rcases Nat.even_or_odd i with ⟨i,rfl⟩|⟨i,rfl⟩
 ·rw[Nat.cast_add,(CharTwo.add_self_eq_zero (R:=A)),zero_add,(CharTwo.add_self_eq_zero (R:=A)),mul_zero,zero_mul]
 ·rw[Nat.cast_add_one,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,zero_add,
     CharTwo.add_self_eq_zero,mul_zero]
theorem strip_scan (p:B) (M N:ℕ):scan M N (strip p)=scan M N p:=by
 ext i j
 change ((strip p).coeff (2*i.val)).coeff j.val=(p.coeff (2*i.val)).coeff j.val
 rw[uAat,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,add_zero,mul_one]
theorem force {p h:B} {M N H b j w L T:ℕ}
 (hp:Box p j w L T) (lx:L<2*M) (tz:T<N)
 (hh:peak h H) (hit:test h b M N H p=0) (pd:h^(2*b)∣derivative p):
 h^(2*b)∣p:=by
 have e:scan M N p∈LinearMap.range (inside h b M N H):=(Submodule.Quotient.mk_eq_zero _).mp hit
 obtain ⟨v,vh⟩:=e
 have eq:strip p=h^(2*b)*writeRect _ _ v:=by
  apply scan_ext _ (inside_box hh b M N v) _ (dstrip p)
  ·rw[derivative_mul,d_square,uAc3];simp
  ·intro i hi
   rw[uAat] at hi ⊢
   obtain ⟨x,y⟩:=hp i (left_ne_zero_of_mul hi)
   have z:(1+(i:A)).natDegree=0:=by
    rw[←map_natCast C,←map_one C,←map_add,natDegree_C]
   exact ⟨by omega,natDegree_mul_le.trans_lt (by omega)⟩
  ·rw[strip_scan];exact vh.symm
 exact (dvd_add_left (dvd_mul_of_dvd_right pd X)).mp (show h^(2*b)∣strip p from ⟨_,eq⟩)

def coeffMap (r y:ℕ):P→ₗ[K]B where
 toFun:=fun g=>cf g r y
 map_add':=by intros;simp[cf]
 map_smul':=by intros;simp[cf]
abbrev Batch (h:B) (s b M N H:ℕ):=Fin (s+2*b)→Fin 5→Tests h b M N H
def batch (h:B) (s b M N H:ℕ):P→ₗ[K]Batch h s b M N H :=
 LinearMap.pi (fun i=> LinearMap.pi (fun j=> (test h b M N H).comp (coeffMap i.val j.val)))
theorem batch_rank {h:B} {H:ℕ} (hh:peak h H) (hn:h≠0) (s b M N:ℕ):
 Module.finrank K (Batch h s b M N H)≤(s+2*b)*5*(b*h.natDegree*N+M*(2*b*H)):=by
 simp only [Batch,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,←mul_assoc]
 simpa only [←mul_assoc] using Nat.mul_le_mul_left ((s+2*b)*5) (test_rank hh hn b M N)
theorem force_all {f g:P} {h:B} {H w D L T s b n M N:ℕ}
 (hf:Five f) (hp:Fits f w (D+5*w) H) (hq:Fits g w L T)
 (hh:peak h H) (div:∀y,h∣cf f 1 y) (hs:g.natDegree≤s)
 (hg:Cap g (n+4)) (inv:contactDeriv g=0) (lx:L+n*D<2*M) (tz:T+n*H<N)
 (hit:batch h s b M N H (reduce f n g)=0):
 ∀r y,h^(2*b)∣cf (reduce f n g) r y:=by
 let p:=reduce f n g
 have dc:=reduce_inv hf hg inv
 intro r
 induction r using Nat.strong_induction_on with
 | ind r ih=>
  intro y
  by_cases rh:s+2*b≤r
  ·exact (pow_dvd_pow h (show 2*b≤r-s by omega)).trans (high hf div hs n r y)
  by_cases yh:4<y
  ·rw[reduce_cap hf hg _ _ yh];exact dvd_zero _
  have e:test h b M N H (cf p r y)=0:=congrFun (congrFun hit ⟨r,by omega⟩) ⟨y,by omega⟩
  refine force (fits_rem hf hp hq n _ _) lx tz hh e ?_
  have ee:=congrArg (fun q:P=>(q.coeff r).coeff y) dc
  rw[uhv,coeff_zero,coeff_zero,coeff_add,coeff_dXBi] at ee
  by_cases hr:r=0
  ·rw[if_pos hr,coeff_zero,add_zero] at ee;rw[cf,ee];exact dvd_zero _
  rw[if_neg hr,coeff_derivative] at ee
  have t:=eq_neg_of_add_eq_zero_left ee
  rw[cf,t]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (ih (r-1) (by omega) (y+1)) _)
end
end ProximityPrize.SubmissionBinaryLower.uiU
end
