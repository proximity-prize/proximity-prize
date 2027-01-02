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
def strip(p:B):B:=p+X*derivative p
lemma fnV(p:B)(i:ℕ):
 (strip p).coeff i=p.coeff i*(1+i):=by
 cases i with
 | zero=>simp[strip]
 | succ i=>rw[strip,coeff_add,coeff_X_mul,coeff_derivative,Nat.cast_add_one,mul_add _ (1:A),mul_one]
lemma i7U(p:B):derivative (strip p)=0:=by
 apply Polynomial.ext;intro i
 rw[coeff_derivative,coeff_zero,fnV,Nat.cast_add_one]
 rcases Nat.even_or_odd i with ⟨i,rfl⟩|⟨i,rfl⟩
 ·rw[Nat.cast_add,(CharTwo.add_self_eq_zero (R:=A)),zero_add,(CharTwo.add_self_eq_zero (R:=A)),mul_zero,zero_mul]
 ·rw[Nat.cast_add_one,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,zero_add,
     CharTwo.add_self_eq_zero,mul_zero]
lemma iB2(p:B)(M N:ℕ):scan M N (strip p)=scan M N p:=by
 ext i j
 change ((strip p).coeff (2*i.val)).coeff j.val=(p.coeff (2*i.val)).coeff j.val
 rw[fnV,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,add_zero,mul_one]
lemma force{p h:B}{M N H b j w L T:ℕ}
 (g:Box p j w L T)(l:L<2*M)(m:T<N)
 (f:amH h H)(a:test h b M N H p=0)(k:h^(2*b)∣derivative p):
 h^(2*b)∣p:=by
 have e:scan M N p∈LinearMap.range (inside h b M N H):=(Submodule.Quotient.mk_eq_zero _).mp a
 obtain⟨v,vh⟩:=e
 have d:strip p=h^(2*b)*a8V _ _ v:=by
  apply fTX _ (epl f b M N v) _ (i7U p)
  ·rw[derivative_mul,dzA,fo0];simp
  ·intro i c
   rw[fnV] at c ⊢
   obtain⟨x,y⟩:=g i (left_ne_zero_of_mul c)
   have z:(1+(i:A)).natDegree=0:=by
    rw[<-map_natCast C,<-map_one C,<-map_add,natDegree_C]
   exact⟨by omega,natDegree_mul_le.trans_lt (by omega)⟩
  ·rw[iB2];exact vh.symm
 exact(dvd_add_left (dvd_mul_of_dvd_right k X)).mp (show h^(2*b)∣strip p from ⟨_,d⟩)
def iMe(r y:ℕ):P→ₗ[K]B where
 toFun:=fun g=>cf g r y
 map_add':=by intros;simp[cf]
 map_smul':=by intros;simp[cf]
lemma fS0(d:B):∃ a:B→ₗ[K]B,∀ p,d∣p->p=d*a p:=by
 by_cases g:d=0
 ·subst d
  exact⟨0,fun p h=>by simpa using (zero_dvd_iff.mp h)⟩
 let m:B→ₗ[K]B:=
  {toFun:=fun x=>d*x
   map_add':=fun x y=>mul_add d x y
   map_smul':=fun c x=>mul_smul_comm c d x}
 have b:Function.Injective m:=fun _ _ h=>mul_left_cancel₀ g h
 obtain⟨f,e⟩:=m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr b)
 refine⟨f,?_⟩
 rintro p ⟨v,rfl⟩
 have a:=LinearMap.congr_fun e v
 change f (d*v)=v at a
 rw[a]
def dHs(d:B):B→ₗ[K]B:=Classical.choose (fS0 d)
lemma eyd(p:B)(a b:ℕ):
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
lemma imy{d q:B}{j w L T:ℕ}(c:d≠0)(h:Box (d*q) j w L T):
 Box q j w L T:=by
 intro i g
 have f:q≠0:=by intro e;apply g;rw[e,coeff_zero]
 have r:=mul_ne_zero c f
 constructor
 ·have m:=(h (d*q).natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr r)).1
  rw[natDegree_mul c f] at m
  have:=le_natDegree_of_ne_zero g
  omega
 ·have a:(Bivariate.swap (d*q)).natDegree<=T:=by
   apply natDegree_le_iff_coeff_eq_zero.mpr
   intro k l
   ext b
   rw[eyd,coeff_zero]
   by_cases z:(d*q).coeff b=0
   ·rw[z,coeff_zero]
   exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h b z).2 l)
  have o (p:B)(n:p≠0):Bivariate.swap p≠0:=by
   intro z
   apply n
   ext i j
   rw[<-eyd,z,coeff_zero,coeff_zero,coeff_zero,coeff_zero]
  rw[map_mul,natDegree_mul (o d c) (o q f)] at a
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k l
  rw[<-eyd,coeff_eq_zero_of_natDegree_lt (show (Bivariate.swap q).natDegree<k by omega),coeff_zero]
lemma iWk{p h:B}{M N H b j w L T a:ℕ}
 (f:Box p j w L T)(n:L<2*M)(o:T<N)
 (m:amH h H)(r:a<=b)(l:h^(2*a)∣p)
 (c:test h (b-a) M N H (dHs (h^(2*a)) p)=0)(g:h^(2*b)∣derivative p):
 h^(2*b)∣p:=by
 let q:=dHs (h^(2*a)) p
 have e:p=h^(2*a)*q:=(Classical.choose_spec (fS0 (h^(2*a)))) p l
 by_cases z:h^(2*a)=0
 ·rw[e,z,zero_mul];exact dvd_zero _
 have d:h^(2*b)=h^(2*a)*h^(2*(b-a)):=by rw[<-pow_add,show 2*a+2*(b-a)=2*b by omega]
 have k:h^(2*(b-a))∣derivative q:=by
  rw[d,e,derivative_mul,dzA,zero_mul,zero_add] at g
  exact(mul_dvd_mul_iff_left z).mp g
 rw[e] at f ⊢
 rw[d]
 exact mul_dvd_mul_left _ (force (imy z f) n o m c k)
lemma iZc(s b:ℕ):
 (∑ i∈Finset.range (s+2*b),(b-(i-s)/2))=(s+b+1)*b:=by
 have a (k:ℕ):(∑i∈Finset.range (2*k),(k-i/2))=(k+1)*k:=by
  induction k with
  | zero=>simp
  | succ k ih=>
   rw[show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
   have h:(∑i∈Finset.range (2*k),(k+1-i/2))=∑i∈Finset.range (2*k),(k-i/2+1):=by
    apply Finset.sum_congr rfl
    intro i c
    have:=Finset.mem_range.mp c
    omega
   rw[h,Finset.sum_add_distrib,ih,Finset.sum_const,Finset.card_range,smul_eq_mul]
   rw[show k+1-(2*k+1)/2=1 by omega,show k+1-2*k/2=1 by omega]
   ring
 rw[Finset.sum_range_add]
 have h:(∑i∈Finset.range s,(b-(i-s)/2))=∑_i∈Finset.range s,b:=by
  apply Finset.sum_congr rfl
  intro i c
  have:=Finset.mem_range.mp c
  omega
 rw[h,Finset.sum_const,Finset.card_range,smul_eq_mul]
 simp only[Nat.add_sub_cancel_left]
 rw[a];ring
abbrev Batch(h:B)(s b M N H:ℕ):=(i:Fin (s+2*b))->Fin 5->acV h (b-(i.val-s)/2) M N H
def batch(h:B)(s b M N H:ℕ):P→ₗ[K]Batch h s b M N H:=
 LinearMap.pi (fun i=>LinearMap.pi (fun j=>(test h (b-(i.val-s)/2) M N H).comp
   ((dHs (h^(2*((i.val-s)/2)))).comp (iMe i.val j.val))))
lemma bOc{h:B}{H:ℕ}(a:amH h H)(c:h≠0)(s b M N:ℕ):
 Module.finrank K (Batch h s b M N H)<=(s+b+1)*5*(b*h.natDegree*N+M*(2*b*H)):=by
 simp only[Batch,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
 have e:(∑i:Fin (s+2*b),(b-(i.val-s)/2))=(s+b+1)*b:=by
  rw[Fin.sum_univ_eq_sum_range (fun i=>b-(i-s)/2)]
  exact iZc s b
 calc
  _ <= ∑ i:Fin (s+2*b),(b-(i.val-s)/2)*(5*(h.natDegree*N+M*(2*H))):=by
   apply Finset.sum_le_sum
   intro i _
   exact(Nat.mul_le_mul_left 5 (iIu a c _ M N)).trans (by apply le_of_eq;ring)
  _=_:=by rw[<-Finset.sum_mul,e];ring
lemma iva{h:B}{H:ℕ}(a:amH h H)(c:h≠0)(s b M N:ℕ):
 Module.finrank K (Batch h s b M N H)<=(s+2*b)*5*(b*h.natDegree*N+M*(2*b*H)):=by
 apply(bOc a c s b M N).trans
 by_cases z:b=0
 ·simp[z]
 exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
lemma fQy{f g:P}{h:B}{H w D L T s b n M N:ℕ}
 (d:bjg f)(z:SL f w (D+5*w) H)(C:SL g w L T)
 (x:amH h H)(a:∀y,h∣cf f 1 y)(u:g.natDegree<=s)
 (m:Cap g (n+4))(l:contactDeriv g=0)(E:L+n*D<2*M)(G:T+n*H<N)
 (k:batch h s b M N H (reduce f n g)=0):
 ∀r y,h^(2*b)∣cf (reduce f n g) r y:=by
 let p:=reduce f n g
 have v:=iBa d m l
 intro r
 induction r using Nat.strong_induction_on with
 | ind r ih=>
  intro y
  by_cases J:s+2*b<=r
  ·exact(pow_dvd_pow h (show 2*b<=r-s by omega)).trans (high d a u n r y)
  by_cases I:4<y
  ·rw[fOR d m _ _ I];exact dvd_zero _
  have j:h^(2*((r-s)/2))∣cf p r y:=
   (pow_dvd_pow h (show 2*((r-s)/2)<=r-s by omega)).trans (high d a u n r y)
  have e:test h (b-(r-s)/2) M N H (dHs (h^(2*((r-s)/2))) (cf p r y))=0:=
   congrFun (congrFun k ⟨r,by omega⟩) ⟨y,by omega⟩
  refine iWk (iMO d z C n _ _) E G x (by omega) j e ?_
  have c:=congrArg (fun q:P=>(q.coeff r).coeff y) v
  rw[uhv,coeff_zero,coeff_zero,coeff_add,coeff_dXBi] at c
  by_cases o:r=0
  ·rw[if_pos o,coeff_zero,add_zero] at c;rw[cf,c];exact dvd_zero _
  rw[if_neg o,coeff_derivative] at c
  have t:=eq_neg_of_add_eq_zero_left c
  rw[cf,t]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (ih (r-1) (by omega) (y+1)) _)
