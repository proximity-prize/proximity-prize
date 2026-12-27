import ProximityPrize.SubmissionBinaryLower.OuterRank72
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
def strip (p:B):B:=p+X*derivative p
theorem coeff_strip (p:B) (i:ℕ):
 (strip p).coeff i=p.coeff i*(1+i):=by
 cases i with
 | zero=>simp[strip]
 | succ i=>rw[strip,coeff_add,coeff_X_mul,coeff_derivative,Nat.cast_add_one,mul_add _ (1:A),mul_one]
theorem dstrip (p:B):derivative (strip p)=0:=by
 apply Polynomial.ext;intro i
 rw[coeff_derivative,coeff_zero,coeff_strip,Nat.cast_add_one]
 rcases Nat.even_or_odd i with ⟨i,rfl⟩|⟨i,rfl⟩
 ·rw[Nat.cast_add,(CharTwo.add_self_eq_zero (R:=A)),zero_add,(CharTwo.add_self_eq_zero (R:=A)),mul_zero,zero_mul]
 ·rw[Nat.cast_add_one,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,zero_add,
     CharTwo.add_self_eq_zero,mul_zero]
theorem strip_scan (p:B) (M N:ℕ):scan M N (strip p)=scan M N p:=by
 ext i j
 change ((strip p).coeff (2*i.val)).coeff j.val=(p.coeff (2*i.val)).coeff j.val
 rw[coeff_strip,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,add_zero,mul_one]
theorem force {p h:B} {M N H b j w L T:ℕ}
 (hp:Box p j w L T) (lx:L<2*M) (tz:T<N)
 (hh:peak h H) (hit:test h b M N H p=0) (pd:h^(2*b)∣derivative p):
 h^(2*b)∣p:=by
 have e:scan M N p∈LinearMap.range (inside h b M N H):=(Submodule.Quotient.mk_eq_zero _).mp hit
 obtain ⟨v,vh⟩:=e
 have eq:strip p=h^(2*b)*writeRect _ _ v:=by
  apply scan_ext _ (inside_box hh b M N v) _ (dstrip p)
  ·rw[derivative_mul,d_square,derivative_write];simp
  ·intro i hi
   rw[coeff_strip] at hi ⊢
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
  rw[coeff_contactDeriv,coeff_zero,coeff_zero,coeff_add,coeff_dXBi] at ee
  by_cases hr:r=0
  ·rw[if_pos hr,coeff_zero,add_zero] at ee;rw[cf,ee];exact dvd_zero _
  rw[if_neg hr,coeff_derivative] at ee
  have t:=eq_neg_of_add_eq_zero_left ee
  rw[cf,t]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (ih (r-1) (by omega) (y+1)) _)
end
end ProximityPrize.SubmissionBinaryLower.Outer72
