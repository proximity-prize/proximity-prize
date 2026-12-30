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
local notation "P" => Wa (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
def cf (g:P) (r y:ℕ):B:=(g.coeff r).coeff y
def head (f:P):B:=cf f 0 5
def GZP (g:P) (n:ℕ):P:=
  ∑ r∈g.support,monomial r (monomial n (cf g r (n+5)))
def step (f g:P) (n:ℕ):P:=
  C (C (head f))*g+f*GZP g n
def reduce (f:P):ℕ->P->P
 | 0,g=>g
 | n+1,g=>reduce f n (step f g n)
def Cap (g:P) (d:ℕ):Prop:=∀r y,d<y->cf g r y=0
structure DQt (f:P):Prop where
 inv:ADM f=0
 sl:f.natDegree<=1
 top:head f≠0
 first:Cap f 5
 last:(f.coeff 1).natDegree<=4
variable {f g:P} {n r y:ℕ}
theorem LK6 (g:P) (n r:ℕ):(GZP g n).coeff r=monomial n (cf g r (n+5)):=by
 unfold GZP
 rw[finsetSum_coeff,Finset.sum_eq_single r]
 .rw[coeff_monomial,Finsupp.single_eq_same]
 .intro j _ h
  rw[coeff_monomial,Finsupp.single_eq_of_ne h.symm]
 .intro h
  have z:=notMem_support_iff.mp h
  simp[cf,z]
theorem HaP (F U:P) (sl:F.natDegree<=1) (r:ℕ):
  (F*U).coeff r=F.coeff 0*U.coeff r+(if r=0 then 0 else F.coeff 1*U.coeff (r-1)):=by
 have d:F=C (F.coeff 0)+monomial 1 (F.coeff 1):=by
  apply Polynomial.ext;intro i
  rw[coeff_add,coeff_C,coeff_monomial,Finsupp.single_apply]
  by_cases e:i=0
  .simp [e]
  by_cases o:i=1
  .simp[o]
  rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  simp[e,o,Ne.symm o]
 conv_lhs=>rw[d,add_mul,coeff_add,coeff_C_mul]
 cases r with
 | zero=>simp [coeff_mul,coeff_monomial]
 | succ r=>rw[coeff_monomial_mul];simp
theorem small {R:Type} [CommRing R] {n y:ℕ} (h:y<n) (G:R[X]) (a:R):
 (G*monomial n a).coeff y=0:=by
 rw[coeff_mul];apply Finset.sum_eq_zero
 intro i hi
 rw[coeff_monomial,Finsupp.single_eq_of_ne,mul_zero]
 have u:=Finset.mem_antidiagonal.mp hi;omega
theorem Eqw {f:P} (hf:DQt f) (g:P) (n r y:ℕ):
 cf (step f g n) r y=head f*cf g r y+
   (if y<n then 0 else cf f 0 (y-n)*cf g r (n+5)+
     (if r=0 then 0 else cf f 1 (y-n)*cf g (r-1) (n+5))):=by
 unfold cf step
 rw[coeff_add,coeff_C_mul,HaP f _ hf.sl,coeff_add,coeff_C_mul,LK6]
 by_cases hr:r=0
 .rw[if_pos hr,add_zero,if_pos hr,add_zero]
  by_cases h:y<n
  .rw[if_pos h,small h]
  rw[if_neg h]
  conv_lhs=>arg 2;rw[show y=y-n+n by omega,coeff_mul_monomial]
  rfl
 .rw[if_neg hr,if_neg hr,LK6,coeff_add]
  by_cases h:y<n
  .rw[if_pos h,small h,small h,zero_add]
  rw[if_neg h]
  conv_lhs=>arg 2;rw[show y=y-n+n by omega,coeff_mul_monomial,coeff_mul_monomial]
  rfl
theorem OpE {f g:P} (hf:DQt f) (hg:Cap g (n+5)):Cap (step f g n) (n+4):=by
 intro r y h
 rw[Eqw hf,if_neg (by omega)]
 have u:cf f 1 (y-n)=0:=coeff_eq_zero_of_natDegree_lt (hf.last.trans_lt (by omega))
 simp only[u,zero_mul,ite_self,add_zero]
 rcases eq_or_lt_of_le (show n+5<=y by omega) with e|e
 .subst y;rw[show n+5-n=5 by omega];exact CharTwo.add_self_eq_zero _
 rw[hg r y e,hf.first 0 (y-n) (by omega),mul_zero,zero_mul,add_zero]
theorem LHl {f g:P} (hf:DQt f) (hg:Cap g (n+4)):Cap (reduce f n g) 4:=by
 induction n generalizing g with
 | zero=>exact hg
 | succ n ih=>exact ih (OpE hf hg)
theorem LHm (f g:P) (n:ℕ):
 f∣reduce f n g+(C (C (head f)))^n*g:=by
 induction n generalizing g with
 | zero=>rw[reduce,pow_zero,one_mul,CharTwo.add_self_eq_zero];exact dvd_zero _
 | succ n ih=>
  obtain ⟨h,hh⟩:=ih (step f g n)
  refine ⟨h+C (C (head f))^n*GZP g n,?_⟩
  rw[reduce,mul_add,<-hh,step,pow_succ]
  linear_combination -(f*C (C (head f))^n*GZP g n)*CharTwo.two_eq_zero (R:=P)
theorem Ont {f:P} (hf:DQt f):derivative (head f)=0:=by
 have h:=congrArg (fun p:P=>(p.coeff 0).coeff 5) hf.inv
 simpa [uhv,ATa,head,cf] using h
theorem Oi3 {p:B} (hp:derivative p=0):
 ADM (C (C p):P)=0:=by
 apply Polynomial.ext;intro r
 apply Polynomial.ext;intro y
 rw[uhv,coeff_add,ATa]
 by_cases e:r=0<;>by_cases d:y=0<;>by_cases t:r-1=0<;>simp [coeff_C,hp,e,d,t]
theorem Osm {g:P} (hg:Cap g 4):Cap (ADM g) 4:=by
 intro r y hy
 unfold cf
 rw[uhv,coeff_add,ATa]
 have u:=hg r y hy
 have t:=hg (r-1) (y+1) (by omega)
 unfold cf at u t
 split<;>simp [u,coeff_derivative,t]
theorem unique {f g:P} (hf:DQt f) (h:f∣g) (hg:Cap g 4):g=0:=by
 obtain ⟨u,rfl⟩:=h
 suffices u=0 by rw[this,mul_zero]
 have hl:5<=(f.coeff 0).natDegree:=le_natDegree_of_ne_zero hf.top
 have step:∀r,(f*u).coeff r=f.coeff 0*u.coeff r→u.coeff r=0:=by
  intro r eq
  by_contra hn
  have hle:((f*u).coeff r).natDegree<=4:=natDegree_le_iff_coeff_eq_zero.mpr (hg r)
  rw[eq,natDegree_mul (ne_zero_of_natDegree_gt (show 0<(f.coeff 0).natDegree by omega)) hn] at hle
  omega
 apply Polynomial.ext;intro r;rw[coeff_zero]
 apply step
 rw[HaP f u hf.sl]
 suffices ∀i,u.coeff i=0 by simp[this]
 intro i
 induction i with
 | zero=>apply step;simp[HaP f u hf.sl]
 | succ i ih=>apply step;simp[HaP f u hf.sl,ih]
theorem OfP {f g:P} {n:ℕ} (hf:DQt f) (hg:Cap g (n+4)) (ih:ADM g=0):
 ADM (reduce f n g)=0:=by
 apply unique hf _ (Osm (LHl hf hg))
 have ip:ADM (C (C (head f))^n*g)=0:=by
  clear hg
  induction n with
  | zero=>simpa using ih
  | succ n hh=>rw[pow_succ',mul_assoc,urS,hh,Oi3 (Ont hf),zero_mul,mul_zero,add_zero]
 obtain ⟨a,ha⟩:=LHm f g n
 apply_fun ADM at ha
 rw[u37,ip,add_zero,urS,hf.inv,zero_mul,zero_add] at ha
 exact ⟨_,ha⟩
theorem LWQ {g h:P} (e:∀r y,cf g r y=cf h r y):g=h:=by
 apply Polynomial.ext;intro r;apply Polynomial.ext;intro y;exact e r y
def O3v (f:P) (hf:DQt f) (n:ℕ):P→ₗ[K]P where
 toFun:=reduce f n
 map_add':=by
  intro g h
  induction n generalizing g h with
  | zero=>rfl
  | succ n ih=>
   have e:step f (g+h) n=step f g n+step f h n:=by
    apply LWQ;intro r y
    change _=((step f g n+step f h n).coeff r).coeff y
    rw[coeff_add,coeff_add,Eqw hf]
    change _=cf (step _ _ _) r y+cf (step _ _ _) r y
    rw[Eqw hf,Eqw hf]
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
    apply LWQ;intro r y
    have sm (p:P) (r y:ℕ):cf (a • p) r y=a • cf p r y:=by simp [cf]
    rw[sm,Eqw hf,Eqw hf]
    simp only[sm,mul_smul_comm,smul_add]
    split_ifs<;>simp
   rw[reduce,e,ih];rfl
theorem high {f g:P} {h:B} {s:ℕ} (hf:DQt f) (div:∀y,h∣cf f 1 y)
 (hs:g.natDegree<=s) (n r y:ℕ):
 h^(r-s)∣cf (reduce f n g) r y:=by
 have ih:∀ (n:ℕ) (g:P),(∀ r y,h^(r-s)∣cf g r y)->∀r y,h^(r-s)∣cf (reduce f n g) r y:=by
  intro n
  induction n with
  | zero=>exact fun g hg=>hg
  | succ n ih=>
   intro g hg
   rw[reduce];apply ih;intro r y
   by_cases e:r<=s
   .rw[Nat.sub_eq_zero_of_le e,pow_zero];exact one_dvd _
   rw[Eqw hf]
   refine dvd_add (dvd_mul_of_dvd_right (hg r y) _) ?_
   split
   .exact dvd_zero _
   rw[if_neg (by omega)]
   refine dvd_add (dvd_mul_of_dvd_right (hg _ _) _) ?_
   rw[show r-s=(r-1-s)+1 by omega,pow_succ']
   exact mul_dvd_mul (div _) (hg _ _)
 apply ih
 intro r y
 obtain e|e:=le_or_gt r s
 .rw[Nat.sub_eq_zero_of_le e,pow_zero];exact one_dvd _
 simp [cf,coeff_eq_zero_of_natDegree_lt (hs.trans_lt e)]
end
end ProximityPrize.SubmissionBinaryLower.uiU
