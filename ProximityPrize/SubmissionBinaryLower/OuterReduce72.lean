import ProximityPrize.SubmissionBinaryLower.BandInterp70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ubi
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
def cf(g:P)(r y:ℕ):B:=(g.coeff r).coeff y
def head(f:P):B:=cf f 0 5
def cVW(g:P)(n:ℕ):P:=
 ∑ r∈g.support,monomial r (monomial n (cf g r (n+5)))
def step(f g:P)(n:ℕ):P:=
 C (C (head f))*g+f*cVW g n
def reduce(f:P):ℕ->P->P
 | 0,g=>g
 | n+1,g=>reduce f n (step f g n)
def Cap(g:P)(d:ℕ):Prop:=∀r y,d<y->cf g r y=0
structure bjg (f:P):Prop where
 inv:contactDeriv f=0
 sl:f.natDegree<=1
 top:head f≠0
 first:Cap f 5
 last:(f.coeff 1).natDegree<=4
variable {f g:P}{n r y:ℕ}
lemma fUt(g:P)(n r:ℕ):(cVW g n).coeff r=monomial n (cf g r (n+5)):=by
 unfold cVW
 rw[finsetSum_coeff,Finset.sum_eq_single r]
 ·rw[coeff_monomial,Finsupp.single_eq_same]
 ·intro j _ h
  rw[coeff_monomial,Finsupp.single_eq_of_ne h.symm]
 ·intro h
  have z:=notMem_support_iff.mp h
  simp[cf,z]
lemma dHf(F U:P)(a:F.natDegree<=1)(r:ℕ):
  (F*U).coeff r=F.coeff 0*U.coeff r+(if r=0 then 0 else F.coeff 1*U.coeff (r-1)):=by
 have d:F=C (F.coeff 0)+monomial 1 (F.coeff 1):=by
  apply Polynomial.ext;intro i
  rw[coeff_add,coeff_C,coeff_monomial,Finsupp.single_apply]
  by_cases e:i=0
  ·simp[e]
  by_cases o:i=1
  ·simp[o]
  rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  simp[e,o,Ne.symm o]
 conv_lhs=>rw[d,add_mul,coeff_add,coeff_C_mul]
 cases r with
 | zero=>simp[coeff_mul,coeff_monomial]
 | succ r=>rw[coeff_monomial_mul];simp
lemma small{R:Type} [CommRing R]{n y:ℕ}(h:y<n)(G:R[X])(a:R):
 (G*monomial n a).coeff y=0:=by
 rw[coeff_mul];apply Finset.sum_eq_zero
 intro i b
 rw[coeff_monomial,Finsupp.single_eq_of_ne,mul_zero]
 have u:=Finset.mem_antidiagonal.mp b;omega
lemma b00{f:P}(b:bjg f)(g:P)(n r y:ℕ):
 cf (step f g n) r y=head f*cf g r y+
   (if y<n then 0 else cf f 0 (y-n)*cf g r (n+5)+
     (if r=0 then 0 else cf f 1 (y-n)*cf g (r-1) (n+5))):=by
 unfold cf step
 rw[coeff_add,coeff_C_mul,dHf f _ b.sl,coeff_add,coeff_C_mul,fUt]
 by_cases a:r=0
 ·rw[if_pos a,add_zero,if_pos a,add_zero]
  by_cases h:y<n
  ·rw[if_pos h,small h]
  rw[if_neg h]
  conv_lhs=>arg 2;rw[show y=y-n+n by omega,coeff_mul_monomial]
  rfl
 ·rw[if_neg a,if_neg a,fUt,coeff_add]
  by_cases h:y<n
  ·rw[if_pos h,small h,small h,zero_add]
  rw[if_neg h]
  conv_lhs=>arg 2;rw[show y=y-n+n by omega,coeff_mul_monomial,coeff_mul_monomial]
  rfl
lemma iPd{f g:P}(a:bjg f)(b:Cap g (n+5)):Cap (step f g n) (n+4):=by
 intro r y h
 rw[b00 a,if_neg (by omega)]
 have u:cf f 1 (y-n)=0:=coeff_eq_zero_of_natDegree_lt (a.last.trans_lt (by omega))
 simp only[u,zero_mul,ite_self,add_zero]
 rcases eq_or_lt_of_le (show n+5<=y by omega) with e|e
 ·subst y;rw[show n+5-n=5 by omega];exact CharTwo.add_self_eq_zero _
 rw[b r y e,a.first 0 (y-n) (by omega),mul_zero,zero_mul,add_zero]
lemma fOR{f g:P}(b:bjg f)(a:Cap g (n+4)):Cap (reduce f n g) 4:=by
 induction n generalizing g with
 | zero=>exact a
 | succ n ih=>exact ih (iPd b a)
lemma fOS(f g:P)(n:ℕ):
 f∣reduce f n g+(C (C (head f)))^n*g:=by
 induction n generalizing g with
 | zero=>rw[reduce,pow_zero,one_mul,CharTwo.add_self_eq_zero];exact dvd_zero _
 | succ n ih=>
  obtain⟨h,hh⟩:=ih (step f g n)
  refine⟨h+C (C (head f))^n*cVW g n,?_⟩
  rw[reduce,mul_add,<-hh,step,pow_succ]
  linear_combination -(f*C (C (head f))^n*cVW g n)*CharTwo.two_eq_zero (R:=P)
lemma iNd{f:P}(a:bjg f):derivative (head f)=0:=by
 have h:=congrArg (fun p:P=>(p.coeff 0).coeff 5) a.inv
 simpa [uhv,coeff_dXBi,head,cf] using h
lemma iGm{p:B}(a:derivative p=0):
 contactDeriv (C (C p):P)=0:=by
 apply Polynomial.ext;intro r
 apply Polynomial.ext;intro y
 rw[uhv,coeff_add,coeff_dXBi]
 by_cases e:r=0<;>by_cases d:y=0<;>by_cases t:r-1=0<;>simp[coeff_C,a,e,d,t]
lemma iWw{g:P}(a:Cap g 4):Cap (contactDeriv g) 4:=by
 intro r y b
 unfold cf
 rw[uhv,coeff_add,coeff_dXBi]
 have u:=a r y b
 have t:=a (r-1) (y+1) (by omega)
 unfold cf at u t
 split<;>simp[u,coeff_derivative,t]
lemma unique{f g:P}(b:bjg f)(h:f∣g)(e:Cap g 4):g=0:=by
 obtain⟨u,rfl⟩:=h
 suffices u=0 by rw[this,mul_zero]
 have k:5<=(f.coeff 0).natDegree:=le_natDegree_of_ne_zero b.top
 have a: ∀r,(f*u).coeff r=f.coeff 0*u.coeff r->u.coeff r=0:=by
  intro r d
  by_contra j
  have c:((f*u).coeff r).natDegree<=4:=natDegree_le_iff_coeff_eq_zero.mpr (e r)
  rw[d,natDegree_mul (ne_zero_of_natDegree_gt (show 0<(f.coeff 0).natDegree by omega)) j] at c
  omega
 apply Polynomial.ext;intro r;rw[coeff_zero]
 apply a
 rw[dHf f u b.sl]
 suffices ∀i,u.coeff i=0 by simp[this]
 intro i
 induction i with
 | zero=>apply a;simp[dHf f u b.sl]
 | succ i ih=>apply a;simp[dHf f u b.sl,ih]
lemma iBa{f g:P}{n:ℕ}(b:bjg f)(c:Cap g (n+4))(d:contactDeriv g=0):
 contactDeriv (reduce f n g)=0:=by
 apply unique b _ (iWw (fOR b c))
 have e:contactDeriv (C (C (head f))^n*g)=0:=by
  clear c
  induction n with
  | zero=>simpa using d
  | succ n hh=>rw[pow_succ',mul_assoc,urS,hh,iGm (iNd b),zero_mul,mul_zero,add_zero]
 obtain⟨a,ha⟩:=fOS f g n
 apply_fun contactDeriv at ha
 rw[u37,e,add_zero,urS,b.inv,zero_mul,zero_add] at ha
 exact⟨_,ha⟩
lemma f8P{g h:P}(e:∀r y,cf g r y=cf h r y):g=h:=by
 apply Polynomial.ext;intro r;apply Polynomial.ext;intro y;exact e r y
def jbD(f:P)(hf:bjg f)(n:ℕ):P→ₗ[K]P where
 toFun:=reduce f n
 map_add':=by
  intro g h
  induction n generalizing g h with
  | zero=>rfl
  | succ n ih=>
   have e:step f (g+h) n=step f g n+step f h n:=by
    apply f8P;intro r y
    change _=((step f g n+step f h n).coeff r).coeff y
    rw[coeff_add,coeff_add,b00 hf]
    change _=cf (step _ _ _) r y+cf (step _ _ _) r y
    rw[b00 hf,b00 hf]
    unfold cf
    simp only[coeff_add]
    split_ifs<;>ring
   rw[reduce,e,ih];rfl
 map_smul':=by
  intro a g
  simp only[RingHom.id_apply]
  induction n generalizing g with
  | zero=>rfl
  | succ n ih=>
   have e:step f (a • g) n=a • step f g n:=by
    apply f8P;intro r y
    have sm (p:P)(r y:ℕ):cf (a • p) r y=a • cf p r y:=by simp[cf]
    rw[sm,b00 hf,b00 hf]
    simp only[sm,mul_smul_comm,smul_add]
    split_ifs<;>simp
   rw[reduce,e,ih];rfl
lemma high{f g:P}{h:B}{s:ℕ}(d:bjg f)(b:∀y,h∣cf f 1 y)
 (j:g.natDegree<=s)(n r y:ℕ):
 h^(r-s)∣cf (reduce f n g) r y:=by
 have c:∀ (n:ℕ)(g:P),(∀ r y,h^(r-s)∣cf g r y)->∀r y,h^(r-s)∣cf (reduce f n g) r y:=by
  intro n
  induction n with
  | zero=>exact fun g a=>a
  | succ n c=>
   intro g a
   rw[reduce];apply c;intro r y
   by_cases e:r<=s
   ·rw[Nat.sub_eq_zero_of_le e,pow_zero];exact one_dvd _
   rw[b00 d]
   refine dvd_add (dvd_mul_of_dvd_right (a r y) _) ?_
   split
   ·exact dvd_zero _
   rw[if_neg (by omega)]
   refine dvd_add (dvd_mul_of_dvd_right (a _ _) _) ?_
   rw[show r-s=(r-1-s)+1 by omega,pow_succ']
   exact mul_dvd_mul (b _) (a _ _)
 apply c
 intro r y
 obtain e|e:=le_or_gt r s
 ·rw[Nat.sub_eq_zero_of_le e,pow_zero];exact one_dvd _
 simp[cf,coeff_eq_zero_of_natDegree_lt (j.trans_lt e)]
