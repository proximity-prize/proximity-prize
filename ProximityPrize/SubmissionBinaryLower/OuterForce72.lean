import ProximityPrize.SubmissionBinaryLower.OuterRank72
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
theorem decomp78 (d:B):∃ a:B→ₗ[K]B,∀ p,d∣p → p=d*a p:=by
 by_cases hz:d=0
 ·subst d
  exact ⟨0,fun p h=>by simpa using (zero_dvd_iff.mp h)⟩
 let m:B→ₗ[K]B:=
  {toFun:=fun x=>d*x
   map_add':=fun x y=>mul_add d x y
   map_smul':=fun c x=>mul_smul_comm c d x}
 have inj:Function.Injective m:=fun _ _ h=>mul_left_cancel₀ hz h
 obtain ⟨f,e⟩:=m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
 refine ⟨f,?_⟩
 rintro p ⟨v,rfl⟩
 have a:=LinearMap.congr_fun e v
 change f (d*v)=v at a
 rw[a]
def part78 (d:B):B→ₗ[K]B:=Classical.choose (decomp78 d)
theorem coeff78 (p:B) (a b:ℕ):
 ((Bivariate.swap p).coeff a).coeff b=(p.coeff b).coeff a:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=>simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem quotientBox78 {d q:B} {j w L T:ℕ} (hd:d≠0) (h:Box (d*q) j w L T):
 Box q j w L T:=by
 intro i hi
 have hq:q≠0:=by intro e;apply hi;rw[e,coeff_zero]
 have hn:=mul_ne_zero hd hq
 constructor
 ·have m:=(h (d*q).natDegree (by rw[coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn)).1
  rw[natDegree_mul hd hq] at m
  have := le_natDegree_of_ne_zero hi
  omega
 ·have bound:(Bivariate.swap (d*q)).natDegree≤T:=by
   apply natDegree_le_iff_coeff_eq_zero.mpr
   intro k hk
   ext b
   rw[coeff78,coeff_zero]
   by_cases z:(d*q).coeff b=0
   ·rw[z,coeff_zero]
   exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h b z).2 hk)
  have nz (p:B) (n:p≠0):Bivariate.swap p≠0:=by
   intro z
   apply n
   ext i j
   rw[←coeff78,z,coeff_zero,coeff_zero,coeff_zero,coeff_zero]
  rw[map_mul,natDegree_mul (nz d hd) (nz q hq)] at bound
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw[←coeff78,coeff_eq_zero_of_natDegree_lt (show (Bivariate.swap q).natDegree<k by omega),coeff_zero]
theorem force78 {p h:B} {M N H b j w L T a:ℕ}
 (hp:Box p j w L T) (lx:L<2*M) (tz:T<N)
 (hh:peak h H) (ha:a≤b) (dv:h^(2*a)∣p)
 (hit:test h (b-a) M N H (part78 (h^(2*a)) p)=0) (pd:h^(2*b)∣derivative p):
 h^(2*b)∣p:=by
 let q:=part78 (h^(2*a)) p
 have e:p=h^(2*a)*q:=(Classical.choose_spec (decomp78 (h^(2*a)))) p dv
 by_cases z:h^(2*a)=0
 ·rw[e,z,zero_mul];exact dvd_zero _
 have hb:h^(2*b)=h^(2*a)*h^(2*(b-a)):=by rw[←pow_add,show 2*a+2*(b-a)=2*b by omega]
 have dp:h^(2*(b-a))∣derivative q:=by
  rw[hb,e,derivative_mul,d_square,zero_mul,zero_add] at pd
  exact (mul_dvd_mul_iff_left z).mp pd
 rw[e] at hp ⊢
 rw[hb]
 exact mul_dvd_mul_left _ (force (quotientBox78 z hp) lx tz hh hit dp)
theorem total78 (s b:ℕ):
 (∑ i∈Finset.range (s+2*b), (b-(i-s)/2))=(s+b+1)*b:=by
 have tail (k:ℕ):(∑i∈Finset.range (2*k),(k-i/2))=(k+1)*k:=by
  induction k with
  | zero=>simp
  | succ k ih=>
   rw[show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
   have h:(∑i∈Finset.range (2*k),(k+1-i/2))=∑i∈Finset.range (2*k),(k-i/2+1):=by
    apply Finset.sum_congr rfl
    intro i hi
    have:=Finset.mem_range.mp hi
    omega
   rw[h,Finset.sum_add_distrib,ih,Finset.sum_const,Finset.card_range,smul_eq_mul]
   rw[show k+1-(2*k+1)/2=1 by omega,show k+1-2*k/2=1 by omega]
   ring
 rw[Finset.sum_range_add]
 have h:(∑i∈Finset.range s,(b-(i-s)/2))=∑_i∈Finset.range s,b:=by
  apply Finset.sum_congr rfl
  intro i hi
  have:=Finset.mem_range.mp hi
  omega
 rw[h,Finset.sum_const,Finset.card_range,smul_eq_mul]
 simp only [Nat.add_sub_cancel_left]
 rw[tail];ring
abbrev Batch (h:B) (s b M N H:ℕ):=(i:Fin (s+2*b))→Fin 5→Tests h (b-(i.val-s)/2) M N H
def batch (h:B) (s b M N H:ℕ):P→ₗ[K]Batch h s b M N H :=
 LinearMap.pi (fun i=> LinearMap.pi (fun j=> (test h (b-(i.val-s)/2) M N H).comp
   ((part78 (h^(2*((i.val-s)/2)))).comp (coeffMap i.val j.val))))
theorem batch_rank78 {h:B} {H:ℕ} (hh:peak h H) (hn:h≠0) (s b M N:ℕ):
 Module.finrank K (Batch h s b M N H)≤(s+b+1)*5*(b*h.natDegree*N+M*(2*b*H)):=by
 simp only [Batch,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
 have e: (∑i:Fin (s+2*b), (b-(i.val-s)/2))=(s+b+1)*b:=by
  rw[Fin.sum_univ_eq_sum_range (fun i=>b-(i-s)/2)]
  exact total78 s b
 calc
  _ ≤ ∑ i:Fin (s+2*b), (b-(i.val-s)/2)*(5*(h.natDegree*N+M*(2*H))) := by
   apply Finset.sum_le_sum
   intro i _
   exact (Nat.mul_le_mul_left 5 (test_rank hh hn _ M N)).trans (by apply le_of_eq;ring)
  _ = _ :=by rw[←Finset.sum_mul,e];ring
theorem batch_rank {h:B} {H:ℕ} (hh:peak h H) (hn:h≠0) (s b M N:ℕ):
 Module.finrank K (Batch h s b M N H)≤(s+2*b)*5*(b*h.natDegree*N+M*(2*b*H)):=by
 apply (batch_rank78 hh hn s b M N).trans
 by_cases z:b=0
 ·simp[z]
 exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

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
  have dvd:h^(2*((r-s)/2))∣cf p r y:=
   (pow_dvd_pow h (show 2*((r-s)/2)≤r-s by omega)).trans (high hf div hs n r y)
  have e:test h (b-(r-s)/2) M N H (part78 (h^(2*((r-s)/2))) (cf p r y))=0:=
   congrFun (congrFun hit ⟨r,by omega⟩) ⟨y,by omega⟩
  refine force78 (fits_rem hf hp hq n _ _) lx tz hh (by omega) dvd e ?_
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
