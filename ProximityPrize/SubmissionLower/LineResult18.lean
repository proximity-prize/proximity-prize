import ProximityPrize.SubmissionLower.RidgeSpace18
import ProximityPrize.SubmissionLower.BrView18
import ProximityPrize.SubmissionLower.Prime18
import ProximityPrize.SubmissionLower.HingeEdges
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! Leading coefficients at x=∞ of rational functions with a prescribed degree ceiling. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Crest18
open Finset Polynomial
open scoped Classical
variable{K L:Type} [Field K][Field L][Algebra K L]
 {u v w a b c d:K}{x y z:L}{i j m n:ℕ}
/-- The coefficient at degree n, allowing an arbitrary rational denominator in x. -/
def Top(x:L)(n:ℕ)(z:L)(u:K):Prop:=
 ∃P Q:K[X],Q≠0∧aeval x P=z*aeval x Q ∧
  P.natDegree≤n+Q.natDegree∧P.coeff (n+Q.natDegree)=u*Q.leadingCoeff
theorem Top.poly{P:K[X]}(x:L)(hp:P.natDegree≤n):
  Top x n (aeval x P) (P.coeff n):=
 ⟨P,1,one_ne_zero,by simp,by simpa using hp,by simp⟩
theorem Top.const(x:L)(u:K):Top x 0 (algebraMap K L u) u:=
 ⟨C u,1,one_ne_zero,by simp,by simp,by simp⟩
theorem Top.zero(x:L)(n:ℕ):Top x n 0 (0:K):=
 ⟨0,1,one_ne_zero,by simp,by simp,by simp⟩
theorem Top.one(x:L):Top x 0 1 (1:K):=by
 simpa using (Top.const x (1:K))
theorem Top.unique(hx:Transcendental K x)(h:Top x n z u)(h':Top x n z v):u=v:=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 obtain⟨R,S,hs,hf,hr,hd⟩:=h'
 have hmul:P*S=R*Q:=by
  apply transcendental_iff_injective.mp hx
  rw[map_mul,map_mul,he,hf,mul_right_comm]
 have heq:=congrArg (fun A:K[X]=>A.coeff (n+Q.natDegree+S.natDegree)) hmul
 rw[coeff_mul_add_eq_of_natDegree_le hp le_rfl,add_right_comm n,
  coeff_mul_add_eq_of_natDegree_le hr le_rfl,hc,hd,coeff_natDegree,coeff_natDegree,
  mul_right_comm v] at heq
 exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq)
  (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hs) heq)
theorem Top.add(h:Top x n y u)(h':Top x n z v):Top x n (y+z) (u+v):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 obtain⟨R,S,hs,hf,hr,hd⟩:=h'
 refine⟨P*S+R*Q,Q*S,mul_ne_zero hq hs,?_,?_,?_⟩
 · rw[map_add,map_mul,map_mul,map_mul,he,hf]
   ring
 · rw[natDegree_mul hq hs]
   exact(natDegree_add_le ..).trans (max_le
    (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 · rw[natDegree_mul hq hs,←add_assoc,coeff_add,coeff_mul_add_eq_of_natDegree_le hp le_rfl,
    add_right_comm n Q.natDegree S.natDegree,coeff_mul_add_eq_of_natDegree_le hr le_rfl,hc,hd,
    coeff_natDegree,coeff_natDegree,leadingCoeff_mul]
   ring
theorem Top.neg(h:Top x n z u):Top x n (-z) (-u):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 exact⟨-P,Q,hq,by rw[map_neg,he,neg_mul],by rwa[natDegree_neg],
  by rw[coeff_neg,hc,neg_mul]⟩
theorem Top.sub(h:Top x n y u)(h':Top x n z v):Top x n (y-z) (u-v):=by
 rw[sub_eq_add_neg,sub_eq_add_neg]
 exact h.add h'.neg
theorem Top.mul(h:Top x n y u)(h':Top x m z v):Top x (n+m) (y*z) (u*v):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 obtain⟨R,S,hs,hf,hr,hd⟩:=h'
 refine⟨P*R,Q*S,mul_ne_zero hq hs,?_,?_,?_⟩
 · rw[map_mul,map_mul,he,hf,mul_mul_mul_comm]
 · rw[natDegree_mul hq hs]
   exact natDegree_mul_le.trans (by omega)
 · rw[natDegree_mul hq hs,add_add_add_comm,coeff_mul_add_eq_of_natDegree_le hp hr,hc,hd,
    leadingCoeff_mul]
   ring
theorem Top.pow(h:Top x n z u)(i:ℕ):Top x (i*n) (z^i) (u^i):=by
 induction i with
 | zero=>rw[zero_mul,pow_zero,pow_zero];exact Top.one _
 | succ i ih=>rw[Nat.succ_mul,pow_succ,pow_succ];exact ih.mul h
theorem Top.raise(h:Top x n z u)(hn:n<m):Top x m z (0:K):=by
 obtain⟨P,Q,hq,he,hp,hc⟩:=h
 exact⟨P,Q,hq,he,by omega,by rw[zero_mul];exact coeff_eq_zero_of_natDegree_lt (by omega)⟩
theorem Top.mobius(ha:a≠0)(hc:c≠0)
  (he:z*(algebraMap K L c*x+algebraMap K L d) =
    algebraMap K L a*x+algebraMap K L b):
  Top x 0 z (a/c):=by
 have hq:C c*Polynomial.X+C d≠0:=fun h=>by
  have h':=natDegree_linear (b:=d) hc
  rw[h,natDegree_zero] at h'
  omega
 refine⟨C a*Polynomial.X+C b,C c*Polynomial.X+C d,hq,?_,?_,?_⟩
 · simp only[map_add,map_mul,aeval_C,aeval_X,he]
 · rw[natDegree_linear ha,natDegree_linear hc]
 · rw[natDegree_linear hc,zero_add,←(natDegree_linear (b:=b) ha),
    coeff_natDegree,leadingCoeff_linear ha,leadingCoeff_linear hc,div_mul_cancel₀ _ hc]
theorem Top.sum{ι:Type}{s:Finset ι}{f:ι→ L}{g:ι→K}
  (h:∀i∈s,Top x n (f i) (g i)):
  Top x n (∑i∈s,f i) (∑i∈s,g i):=by
 induction s using Finset.induction_on with
 | empty=>simp only[sum_empty];exact Top.zero ..
 | @insert a s ha ih=>
  rw[sum_insert ha,sum_insert ha]
  exact(h a (mem_insert_self ..)).add (ih (fun i hi=>h _ (mem_insert_of_mem hi)))
end Aster71.Plane.Crest18
end
end
section
/-! Monic division passes to the leading form at a rational pole. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Crest18
open Finset Polynomial
open scoped Classical
variable{K L:Type} [Field K][Field L][Algebra K L]
 {x z:L}{u:K}{d n m:ℕ}{f g h:L[X]}{F G H:K[X]}
def Lift(x:L)(n:ℕ)(h:L[X])(H:K[X]):= ∀i,Top x n (h.coeff i) (H.coeff i)
theorem Lift.exists_of(hh:∀i, ∃u:K,Top x n (h.coeff i) u):
  ∃H:K[X],Lift x n h H:=by
 choose a ha using hh
 refine⟨∑i∈h.support,monomial i (a i),fun j=> ?_⟩
 rw[finsetSum_coeff]
 by_cases hj:j∈h.support
 · simpa only[coeff_monomial_apply,sum_ite_eq',if_pos hj] using ha j
 · rw[notMem_support_iff.mp hj]
   simpa only[coeff_monomial_apply,sum_ite_eq',if_neg hj] using (Top.zero (K:=K) x n)
theorem Lift.monomial(hu:Top x n z u)(i:ℕ):
  Lift x n (Polynomial.monomial i z) (Polynomial.monomial i u):=by
 intro j
 rw[coeff_monomial_apply,coeff_monomial_apply]
 split
 · exact hu
 exact Top.zero ..
theorem Lift.one(x:L):Lift x 0 1 (1:K[X]):=by
 simpa using Lift.monomial (Top.one (K:=K) x) 0
theorem Lift.sub(hf:Lift x n f F)(hg:Lift x n g G):Lift x n (f-g) (F-G):=by
 intro i
 rw[coeff_sub,coeff_sub]
 exact(hf i).sub (hg i)
theorem Lift.mul(hf:Lift x n f F)(hg:Lift x m g G):Lift x (n+m) (f*g) (F*G):=by
 intro i
 rw[coeff_mul,coeff_mul]
 exact Top.sum fun _ _=>(hf _).mul (hg _)
theorem Lift.pow(hf:Lift x 0 f F)(m:ℕ):Lift x 0 (f^m) (F^m):=by
 induction m with
 | zero=>rw[pow_zero,pow_zero];exact Lift.one _
 | succ m ih=>rw[pow_succ,pow_succ];exact ih.mul hf
theorem Lift.dvd_mul(hx:Transcendental K x)(hf:Lift x 0 f F)(hm:f.Monic)
  (h:Lift x n (f*g) H):F∣H:=by
 induction hdg:g.support.card using Nat.strong_induction_on generalizing g H with
 | ind d ih=>
  by_cases hg:g=0
  · have hz:H=0:=by
     ext j
     rw[coeff_zero]
     have ht:=h j
     rw[hg,mul_zero,coeff_zero] at ht
     exact ht.unique hx (Top.zero ..)
    rw[hz]
    exact dvd_zero _
  let a:=H.coeff (f*g).natDegree
  have htop:Top x n g.leadingCoeff a:=by
   have ht:=h (f*g).natDegree
   rw[coeff_natDegree,leadingCoeff_mul,hm.leadingCoeff,one_mul] at ht
   exact ht
  let B:=Polynomial.monomial g.natDegree a
  have hr:=hf.mul (Lift.monomial htop g.natDegree)
  rw[zero_add] at hr
  have hs:=h.sub hr
  rw[←mul_sub,show g-Polynomial.monomial g.natDegree g.leadingCoeff=g.eraseLead
    from sub_eq_iff_eq_add.mpr (eraseLead_add_monomial_natDegree_leadingCoeff g).symm] at hs
  have hd:g.eraseLead.support.card<d:=by
   have:=card_support_eraseLead_add_one hg
   omega
  have hsub:F∣H-F*B:=ih _ hd hs rfl
  exact(dvd_sub_left (dvd_mul_right F B)).mp hsub
theorem Lift.dvd(hx:Transcendental K x)(hf:Lift x 0 f F)(hm:f.Monic)
  (hh:Lift x n h H)(hd:f∣h):F∣H:=by
 obtain⟨g,rfl⟩:=hd
 exact hf.dvd_mul hx hm hh
end Aster71.Plane.Crest18
end
end
section
/-! A rational function in v cannot be a coefficient of a repeated monic
factor to multiplicity larger than the common v-degree ceiling. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Crest18
open Finset Polynomial Cubic18
open scoped Classical Pointwise
variable{F K:Type} [Field F][Field K][Algebra F K]
 {x y z u v:K}{a b c d i j m n k:ℕ}{f g h:K[X]}{S T:Submodule F K}
def Covers(v:K)(k:ℕ)(u:K)(S:Submodule F K):=
 ∀z∈S,Cubic18.Small F v k (u*z)
theorem Covers.span{s:Set K}(hs:∀z∈s,Cubic18.Small F v k (u*z)):
  Covers v k u (Submodule.span F s):=by
 intro z hz
 induction hz using Submodule.span_induction with
 | mem z h=>exact hs z h
 | zero=>rw[mul_zero];exact Cubic18.Small.zero
 | add z t _ _ h g=>rw[mul_add];exact h.add g
 | smul a z _ h=>
  rw[Algebra.smul_def,mul_left_comm]
  simpa using (Cubic18.Small.const a).mul h
theorem Covers.cloud(hv:∀i,Cubic18.Small F v k (u*h.coeff i)):
  Covers v k u (Pool.cloud F h):=by
 apply Covers.span
 rintro _ ⟨i,rfl⟩
 exact hv i
theorem Covers.mul(hs:Covers v a x S)(ht:Covers v b y T):
  Covers v (a+b) (x*y) (S*T):=by
 intro z hz
 refine Submodule.mul_induction_on hz (fun p hp q hq=> ?_) (fun p q hp hq=> ?_)
 · rw[mul_mul_mul_comm]
   exact(hs _ hp).mul (ht _ hq)
 rw[mul_add]
 exact hp.add hq
theorem Covers.pow(hs:Covers v a x S)(n:ℕ):
  Covers v (n*a) (x^n) (S^n):=by
 induction n with
 | zero=>
  rw[zero_mul,pow_zero,pow_zero,Submodule.one_eq_span]
  apply Covers.span
  rintro _ rfl
  simpa using (Cubic18.Small.const (v:=v) (1:F))
 | succ n ih=>
  rw[Nat.succ_mul,pow_succ,pow_succ]
  exact ih.mul hs
theorem common(F:Type)[Field F][Algebra F K]
  (hv:∀r:K,r∈IntermediateField.adjoin F {v}){s:Set K}(hs:s.Finite):
  ∃u k,u≠0∧Cubic18.Small F v k u∧ ∀z∈s,Cubic18.Small F v k (u*z):=by
 induction s,hs using Set.Finite.induction_on with
 | empty=>exact⟨1,0,one_ne_zero,by simpa using (Cubic18.Small.const (v:=v) (1:F)),by simp⟩
 | @insert z s hz hs ih=>
  obtain⟨u,k,hu,hc,h⟩:=ih
  obtain⟨y,t,hy,hg,hw⟩:∃y t,y≠0∧Cubic18.Small F v t y∧Cubic18.Small F v t (y*z):=by
   obtain⟨P,Q,he⟩:=(IntermediateField.mem_adjoin_simple_iff F z).mp (hv z)
   by_cases hn:aeval v Q=0
   · have hz':z=0:=by simpa[hn] using he
     exact⟨1,0,one_ne_zero,by simpa using (Cubic18.Small.const (v:=v) (1:F)),
      by rw[hz',mul_zero];exact Cubic18.Small.zero⟩
   refine⟨aeval v Q,max P.natDegree Q.natDegree,hn,
    ⟨Q,le_max_right ..,rfl⟩,P,le_max_left ..,?_⟩
   rw[he,mul_div_cancel₀ _ hn]
  refine⟨u*y,k+t,mul_ne_zero hu hy,hc.mul hg,?_⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl|hr
  · rw[mul_assoc];exact hc.mul hw
  rw[mul_right_comm]
  exact(h _ hr).mul hg
theorem clear_cloud(F:Type)[Field F][Algebra F K]
  (hv:∀r:K,r∈IntermediateField.adjoin F {v})(f:K[X]):
  ∃u k,u≠0∧Covers v k u (Pool.cloud F f):=by
 obtain⟨u,k,hu,_,hs⟩:=common F hv f.finite_range_coeff
 exact⟨u,k,hu,Covers.span hs⟩
theorem factor_bound(hv:∀r:K,r∈IntermediateField.adjoin F {v})
  (hx:x≠0)(hh:h≠0)(hc:∀i,Cubic18.Small F v k (x*h.coeff i))
  (hf:(1:K)∈Pool.cloud F f)(ht:Transcendental F (f.coeff i))
  (hd:f^m∣h):m≤k:=by
 obtain⟨g,rfl⟩:=hd
 have hg:g.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr
  (right_ne_zero_of_mul hh)
 let S:=(Pool.cloud F f)^m*Pool.cloud F g
 let T:=Pool.cloud F (f^m*g)
 have hr:Pool.Reduces S T:=
  ((Pool.cloud_pow F f m).mul (Pool.Reduces.refl (Pool.cloud F g))).trans (Pool.product F _ _)
 obtain⟨d,hc₀,hclear⟩:=hr.clear (Pool.cloud_coeff F _ (f^m*g).natDegree)
  (leadingCoeff_ne_zero.mpr hh)
 obtain⟨α,a,hα,hf'⟩:=clear_cloud F hv f
 obtain⟨β,b,hβ,hg'⟩:=clear_cloud F hv g
 have hcover:Covers v (d*(m*a+b)) ((α^m*β)^d) (S^d):=
  ((hf'.pow m).mul hg').pow d
 apply natural_coeff (c:=d*(m*a+b))
 intro n
 have hn:=((Covers.cloud hc).pow n).mul hcover
 let u:=x^n*(α^m*β)^d*((f^m*g).leadingCoeff^d*g.leadingCoeff^n)
 have hu:u≠0:=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx)
   (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hα) hβ))) (mul_ne_zero hc₀ (pow_ne_zero n hg))
 refine Cubic18.Small.rays ht hu (v:=v) ?_
 intro j hj
 have hs:g.leadingCoeff^n*f.coeff i^j∈S^n:=by
  unfold S
  rw[mul_pow,←pow_mul,mul_comm m n,mul_comm]
  exact Submodule.mul_mem_mul
   (Submodule.pow_mem_pow _ (Pool.cloud_coeff F g g.natDegree) _)
   (Pool.one_up hf hj (Submodule.pow_mem_pow _ (Pool.cloud_coeff F f i) _))
 have hz:=hn _ (hclear n _ hs)
 simpa only[u,leadingCoeff,mul_assoc] using hz
end Aster71.Plane.Crest18
end
end
section
/-! Above the unmodified rows a single pair of last-axis exponents occurs. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Ridge18
open Finset Module Contact Biv Census Koala73.Geometry Koala73.Loom Plane Plane.Crest18 Plane.Cubic18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {a w k n i j:ℕ}{z y:Φ}{h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
local notation "v" => uv φ 1
local notation "Y" => axis φ 2
local notation "Z" => axis φ 3
def factor(φ:MvPolynomial Coord E →ₐ[E] Φ)(n:ℕ):=
 axis φ 2^(n%3)*axis φ 3^(n/3)
theorem low_zero{L:K}(ht:Top Y 3 Z L)(hz:z∈view φ a w k n):
  Top Y (n+1) z (0:K):=by
 have hx:Top Y 1 Y (1:K):=by
  simpa using Top.poly Y (P:=(Polynomial.X:Polynomial K)) (n:=1) (by simp)
 obtain⟨P,hP,rfl⟩:=hz
 change Top Y (n+1) (φ P) (0:K)
 have hh (ν) (hν:ν∈P.support):
   Top Y (n+1) (φ (MvPolynomial.monomial ν (P.coeff ν))) (0:K):=by
  rw[entry_value]
  have hd:=(strip_mem.mp (box_mem.mp hP ν hν)).2.2.1
  rw[Tilt18.tail_eq] at hd
  exact(((Top.const Y _).mul (hx.pow _)).mul (ht.pow _)).raise (by omega)
 have h:=Top.sum (s:=P.support) (f:=fun ν=>φ (MvPolynomial.monomial ν (P.coeff ν)))
  (g:=fun _=>(0:K)) hh
 rw[←map_sum,←MvPolynomial.as_sum,sum_const_zero] at h
 exact h
theorem split(hk:k<n+1)(hz:z∈view φ a w k (n+1)):
  ∃y∈view φ a w k n, ∃u,Cubic18.Small F v k u∧z=y+κ u*factor φ (n+1):=by
 obtain⟨P,hP,rfl⟩:=hz
 have hs (s:Finset Shape) (hs:s⊆P.support):
   ∃y∈view φ a w k n, ∃u,Cubic18.Small F v k u ∧
    φ (∑ν∈s,MvPolynomial.monomial ν (P.coeff ν))=y+κ u*factor φ (n+1):=by
  induction s using Finset.induction_on with
  | empty=>exact⟨0,zero_mem _,0,Cubic18.Small.zero,by simp⟩
  | @insert ν s hn ih=>
   obtain⟨y,hy,u,hu,he⟩:=ih (fun _ h=>hs (mem_insert_of_mem h))
   have hν:=hs (mem_insert_self ν s)
   obtain⟨ha,hw,ht,hv⟩:=strip_mem.mp (box_mem.mp hP _ hν)
   rw[sum_insert hn,map_add,he]
   by_cases h0:Tilt18.tail ν≤n
   · have hmono:(MvPolynomial.monomial ν (P.coeff ν))∈box E a w k n:=by
      apply box_mem.mpr
      intro x hx
      have heq:=MvPolynomial.support_monomial_subset (a:=P.coeff ν) (s:=ν) hx
      rw[mem_singleton] at heq
      rw[heq]
      exact strip_mem.mpr ⟨ha,hw,h0,hv⟩
     exact⟨_,add_mem (show φ (MvPolynomial.monomial ν (P.coeff ν))∈view φ a w k n from
       ⟨_,hmono,rfl⟩) hy,u,hu,(add_assoc _ _ _).symm⟩
   have hi:ν 2<3∧ν 1≤k:=hv.resolve_left (by omega)
   rw[Tilt18.tail_eq] at h0 ht
   have h₂:ν 2=(n+1)%3:=by omega
   have h₃:ν 3=(n+1)/3:=by omega
   refine⟨y,hy,entry φ (P.coeff ν) ν+u,
    ((entry_small _ _).mono hi.2).add hu,?_⟩
   rw[entry_value,map_add,h₂,h₃,factor]
   ring
 simpa only[←MvPolynomial.as_sum,AlgHom.toLinearMap_apply] using hs P.support (fun _ h=>h)
theorem advance{L:K}(ht:Top Y 3 Z L)(hL:L≠0)(hk:k<n+1)
  (hz:z∈view φ a w k (n+1)):
  ∃u:K,Top Y (n+1) z u∧Cubic18.Small F v k ((L^((n+1)/3))⁻¹*u) ∧
   (u=0→z∈view φ a w k n):=by
 obtain⟨y,hy,u,hu,rfl⟩:=split hk hz
 have hx:Top Y 1 Y (1:K):=by
  simpa using Top.poly Y (P:=(Polynomial.X:Polynomial K)) (n:=1) (by simp)
 have he:=(Top.const Y u).mul ((hx.pow ((n+1)%3)).mul (ht.pow ((n+1)/3)))
 rw[show 0+((n+1)%3*1+(n+1)/3*3)=n+1 by omega,one_pow,one_mul] at he
 have he':=(low_zero ht hy).add he
 rw[zero_add] at he'
 refine⟨_,he',?_,?_⟩
 · rw[mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ hL),mul_one]
   exact hu
 · intro h
   have hu':=(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hL)
   rwa[hu',map_zero,zero_mul,add_zero]
end Aster71.Banner.Ridge18
end
end
section
/-! A factor with nonconstant symbol on the first rational axis. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Crest18
open Finset Polynomial
open scoped Classical
variable{F K L:Type} [Field F][Field K][Field L][Algebra F K][Algebra K L]
 {x:L}{v u c:K}{i d m k:ℕ}{f h:L[X]}{H:K[X]}
theorem bound(hx:Transcendental K x)(hv:∀r:K,r∈IntermediateField.adjoin F {v})
  (hc:c≠0)(hH:H≠0)(hl:Lift x d h H)
  (hs:∀j,Cubic18.Small F v k (c*H.coeff j))
  (hf:f.Monic)(hr:∀j, ∃w:K,Top x 0 (f.coeff j) w)
  (hz:Top x 0 (f.coeff i) u)(ht:Transcendental F u)
  (hd:f^m∣h):m≤k:=by
 obtain⟨G,hG⟩:=Lift.exists_of hr
 have htop:G.coeff f.natDegree=1:=by
  have ha:=hG f.natDegree
  rw[coeff_natDegree,hf.leadingCoeff] at ha
  exact ha.unique hx (Top.one _)
 refine factor_bound hv hc hH hs (f:=G) (i:=i) ?_ ?_
  ((hG.pow m).dvd hx (hf.pow m) hl hd)
 · rw[←htop];exact Pool.cloud_coeff F G _
 · rwa[(hG i).unique hx hz]
end Aster71.Plane.Crest18
end
end
section
/-! Each label either belongs to the old layer or has a nonzero restricted leading form. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Ridge18
open Finset Module Contact Biv Census Koala73.Geometry Koala73.Loom Plane Plane.Crest18 Plane.Cubic18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {a w k n i j:ℕ}{z y:Φ}{h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
local notation "v" => uv φ 1
local notation "Y" => axis φ 2
local notation "Z" => axis φ 3
theorem choice{L:K}(ht:Top Y 3 Z L)(hL:L≠0)(hx:Transcendental K Y)
  (hz:∀i,h.coeff i∈view φ a w k n):
  (∀i,h.coeff i∈Tilt18.tailView φ a w (k+1)) ∨
  ∃(d:ℕ) (c:K) (P:Polynomial K),c≠0∧P≠0∧Lift Y d h P ∧
    ∀i,Cubic18.Small F v k (c*P.coeff i):=by
 induction n with
 | zero=>
  left
  exact fun i=>Tilt18.view_mono φ a w (show 0+1≤k+1 by omega)
   (view_le_tilt _ _ _ _ _ (hz i))
 | succ n ih=>
  by_cases hk:k<n+1
  · have hf:=fun i=>advance ht hL hk (hz i)
    choose u hu hs hzero using hf
    obtain⟨P,hP⟩:=Lift.exists_of (fun i=>⟨u i,hu i⟩)
    have hcoeff (i:ℕ):P.coeff i=u i:=(hP i).unique hx (hu i)
    by_cases hp:P=0
    · exact ih (fun i=>hzero i (by rw[←hcoeff,hp,Polynomial.coeff_zero]))
    refine Or.inr ⟨n+1,_,P,inv_ne_zero (pow_ne_zero ((n+1)/3) hL),hp,hP,fun i=> ?_⟩
    rw[hcoeff];exact hs i
  left
  exact fun i=>Tilt18.view_mono φ a w (show n+1+1≤k+1 by omega)
   (view_le_tilt _ _ _ _ _ (hz i))
end Aster71.Banner.Ridge18
end
end
section
/-! Specialization at the new rows forces a multiplicity bound. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Ridge18
open Plane Plane.Cubic18 Plane.Crest18
open Finset Module Deck Gauge Pool Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {i k W T M a w n m p:ℕ}{z u:Φ}{f h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
private theorem graph_mem(hφ:Fractions φ.toRingHom){Y₃:Polynomial K}
  (hy:Polynomial.aeval (axis φ 2) Y₃=axis φ 3)(z:Φ):z∈roofField φ:=by
 have hi (i:Coord):axis φ i∈roofField φ:=by
  by_cases h:i=3
  · rw[h,←hy]
    apply floor_le
    rw[floorRing,Algebra.adjoin_singleton_eq_range_aeval]
    exact⟨Y₃,rfl⟩
  exact floor_le (floor_axis φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈roofField φ:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hi i)
 obtain⟨P,Q,hq,he⟩:=hφ z
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
open Polynomial in
private theorem pure_simple{F₀ L:Type} [Field F₀][Field L][Algebra F₀ L]
  {v r:L}(hz:Transcendental F₀ v)
  (ha:r∈IntermediateField.adjoin F₀ {v})(hy:IsAlgebraic F₀ r):
  ∃c:F₀,r=algebraMap F₀ L c:=by
 obtain⟨R,hR⟩:=transfer_rat hz
 obtain⟨p,q,he⟩:=(IntermediateField.mem_adjoin_simple_iff F₀ r).mp ha
 let f:=aeval (RatFunc.X:RatFunc F₀) p/aeval (RatFunc.X:RatFunc F₀) q
 have hf:R f=r:=by
  rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have hg:IsAlgebraic F₀ f:=(isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
 have hc:∃c,f=RatFunc.C c:=by
  by_contra h
  exact f.transcendental_of_ne_C h hg
 obtain⟨c,hc⟩:=hc
 refine⟨c,?_⟩
 rw[←hf,hc]
 exact R.commutes c
theorem independent_copy(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(ht:Tilt18.width H=3)
  (hh:h≠0)(hf:f∈parts h)
  (hr:∀j,h.coeff j∈Tilt18.tailView φ a w (n+1))
  (hx:Transcendental K (f.coeff i)){r:ℕ}{s:Fin r→Φ}
  (hi:LinearIndependent (IntermediateField.adjoin K {f.coeff i}) s):
  r*copies h f≤n:=by
 have hc:Cut φ 2 tilt 3:=make_cut (by decide) (by decide) (by decide)
  (cap_equiv.mp ht.le) ((hp H).mpr (dvd_refl _)) hn
 have hs:cloud E h≤sheet φ tilt tilt n n:=by
  refine cloud_le.mpr fun j=> ?_
  obtain⟨P,hP,he⟩:=hr j
  have hw:WeightCap tilt n P:=fun x hx=>
   Nat.le_of_lt_succ (Tilt18.strip_mem.mp (Tilt18.tail_mem.mp hP x hx)).2.2
  exact⟨P,hw,hw,he⟩
 have h:=hc.width_bound hφ (ribbon_factor hφ hh hf hs i) (trans_block hx hi)
 change r*copies _ _*(1*3)≤3*n at h
 omega
theorem symbol(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (ht:Tilt18.width H=3){P:Polynomial K}(hP:P.natDegree=3)
  (he:Polynomial.aeval (axis φ 2) P=axis φ 3)
  (hh:h≠0)(hf:f∈parts h)(hz:δ (f.coeff i)=0)
  (hr:∀j,h.coeff j∈view φ a w k (2*k))(hm:k<copies h f)
  (hx:Transcendental K (f.coeff i)):
  ∃u:K,Top (axis φ 2) 0 (f.coeff i) u∧Transcendental F u:=by
 have hi:=independent hp hn
 have hy:Transcendental K (axis φ 2):=axis_trans hi 2
 have hg:axis φ 2∈IntermediateField.adjoin K {f.coeff i}:=by
  by_contra hbad
  have hi':LinearIndependent (IntermediateField.adjoin K {f.coeff i})
    (fun j:Fin 2=>if j=0 then axis φ 2 else 1):=by
   apply linearIndependent_fin2.mpr
   simp only[one_ne_zero,↓reduceIte]
   refine⟨one_ne_zero,fun b hb=>hbad ?_⟩
   rw[←hb,Algebra.smul_def,mul_one]
   exact b.property
  have:=independent_copy hp hφ hn ht hh hf (fun j=>view_le_tilt _ _ _ _ _ (hr j)) hx hi'
  omega
 obtain⟨D,hD,hDz⟩:=has_flow hd hn
 obtain⟨a,b,c,d,hm',hne⟩:=mobius hy (graph_mem hφ he _) hg
 have hxy:Polynomial.aeval (axis φ 2) P=D (axis φ 2):=by
  rw[hD.next 2 (by decide)]
  exact he
 obtain⟨ha,hc,_,htrans⟩:=generator_data hy hP hxy (base_motion hD)
  (ground_motion hi hD) hx (hDz _ hz) hm' hne
 exact⟨_,Top.mobius ha hc hm',htrans⟩
open Polynomial in
theorem cubic_graph(hp:Banner.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0)
  (ht:WeightCap tilt 3 H)(h:4<Banner.width H):
  ∃Y₃:Polynomial K,Y₃.natDegree=3∧Polynomial.aeval (axis φ 2) Y₃=axis φ 3:=by
 let a:=part φ H 0 1
 let b:=part φ H 3 0
 let c:=part φ H 2 0
 let d:=part φ H 1 0
 let e:=part φ H 0 0
 let Q:Polynomial K:=C b*Polynomial.X^3+C c*Polynomial.X^2+C d*Polynomial.X+C e
 have hb:b≠0:=top_nonzero hp hn ht h
 have hQ:Q.natDegree=3:=natDegree_cubic hb
 have he:κ a*axis φ 3+aeval (axis φ 2) Q=0:=by
  unfold Q
  rw[map_add,map_add,map_add,map_mul,map_mul,map_mul,map_pow,map_pow,
   aeval_X,aeval_C,aeval_C,aeval_C,aeval_C]
  rw[←add_assoc,←add_assoc,←add_assoc]
  exact(part_total (φ:=φ) ht).symm.trans ((hp H).mpr (dvd_refl _))
 have ha:a≠0:=by
  intro ha
  rw[ha,map_zero,zero_mul,zero_add] at he
  have hz:Transcendental K (axis φ 2):=axis_trans (independent hp hn) 2
  have he':Q=0:=transcendental_iff_injective.mp hz (by rw[he,map_zero])
  rw[he',natDegree_zero] at hQ
  omega
 let Y₃:=C (-a⁻¹)*Q
 have hd:Y₃.natDegree=3:=by
  unfold Y₃
  rwa[natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero ha))]
 refine⟨Y₃,hd,?_⟩
 have hne:κ a≠0:=(map_ne_zero_iff _ (algebraMap (base φ 2) Φ).injective).mpr ha
 unfold Y₃
 rw[map_mul,aeval_C,map_neg,map_inv₀,eq_neg_of_add_eq_zero_right he]
 field_simp
theorem guarded[CharP Φ p](hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)
  (ht:Tilt18.width H=3)(hq:4<Banner.width H)
  (hh:h≠0)(hr:∀j,h.coeff j∈view φ a w k (2*k)):Guarded E δ h k:=by
 intro f hf hfix hm i
 have hz (j):δ (f.coeff j)=0:=by rw[←coeffDer_coeff,hfix,Polynomial.coeff_zero]
 have hr₀:h∈Banner.roof φ h.natDegree a w (w+1):=
  mem_palette.mpr ⟨le_rfl,fun j=>view_le _ _ _ _ _ (hr j)⟩
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr₀ i)
  (copies_pos hf) ha ?_ (hz i)
 by_contra hx
 change Transcendental K (f.coeff i) at hx
 obtain⟨P,hP,he⟩:=cubic_graph hp hn (cap_equiv.mp ht.le) hq
 have hy:Transcendental K (axis φ 2):=axis_trans (independent hp hn) 2
 have hL:P.leadingCoeff≠0:=Polynomial.leadingCoeff_ne_zero.mpr
  (fun he=>by rw[he,Polynomial.natDegree_zero] at hP;omega)
 have hs:Top (axis φ 2) 3 (axis φ 3) P.leadingCoeff:=by
  have hg:=Top.poly (axis φ 2) (P:=P) le_rfl
  rwa[he,Polynomial.coeff_natDegree,hP] at hg
 rcases choice hs hL hy hr with low|⟨d,c,A,hc,hA,hl,hsmall⟩
 · obtain⟨s,hi⟩:=single φ δ _ (hz i) hx
   have:=independent_copy hp hφ hn ht hh hf low hx hi
   omega
 obtain⟨u,hu,htrans⟩:=symbol hp hφ hn hd ht hP he hh hf (hz i) hr hm hx
 have hregular (j):∃u:K,Top (axis φ 2) 0 (f.coeff j) u:=by
  by_cases h:IsAlgebraic K (f.coeff j)
  · obtain⟨u,hu⟩:=pure_simple hy (graph_mem hφ he _) h
    exact⟨u,by rw[hu];exact Top.const ..⟩
  obtain⟨u,hu,_⟩:=symbol hp hφ hn hd ht hP he hh hf (hz j) hr hm h
  exact⟨u,hu⟩
 exact hm.not_ge (Crest18.bound hy ground_all hc hA hl hsmall
  (good hh hf).2.1 hregular hu htrans ⟨rest h f,(Pool.join hf).symm⟩)
end Aster71.Banner.Ridge18
end
end
section
/-! Bijection for the additional rows of the (1,3) layer. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Ridge18
open Finset Contact
open scoped Classical
variable{a w k i j m:ℕ}
noncomputable def extraRows(a w k:ℕ):=
 (strip a w k (2*k)).filter (fun x=>k<Tilt18.tail x)
theorem split_rows(a w k:ℕ):
  (strip a w k (2*k)).card=(Tilt18.strip a w (k+1)).card+(extraRows a w k).card:=by
 have he:strip a w k (2*k)=Tilt18.strip a w (k+1) ∪ extraRows a w k:=by
  ext x
  rw[extraRows,mem_union,mem_filter,Tilt18.strip_mem,strip_mem]
  omega
 rw[he,card_union_of_disjoint]
 apply disjoint_left.mpr
 intro x hx hy
 exact(mem_filter.mp hy).2.not_ge (Nat.le_of_lt_succ (Tilt18.strip_mem.mp hx).2.2)
def lo(k i:ℕ):=(k+3-i)/3
def top(w k i:ℕ):=max (lo k i) (min ((2*k+3-i)/3) ((w+3-2*i)/3))
def mid(w k i:ℕ):=min (top w k i) (max (lo k i) ((w+3-2*i-k)/3))
def widthRow(w k i j:ℕ):=min (k+1) (w+1-2*i-3*j)
def lengthRow(a i j m:ℕ):=a+1-i-j-m
abbrev Slots:=(Σ _:ℕ,Σ _:ℕ,Σ _:ℕ,ℕ)
def slots(a w k:ℕ):Finset Slots:=
 (range 3).sigma fun i=>(Ico (lo k i) (top w k i)).sigma fun j=>
  (range (widthRow w k i j)).sigma fun m=>range (lengthRow a i j m)
theorem entries_rows(x:Shape):
  x∈extraRows a w k↔x 0+x 1+x 2+x 3≤a∧x 1+2*x 2+3*x 3≤w ∧
   k<x 2+3*x 3∧x 2+3*x 3≤2*k∧x 2<3∧x 1≤k:=by
 rw[extraRows,mem_filter,strip_mem,Tilt18.tail_eq,deg_eq,ord_eq]
 omega
theorem in_slots(q:Slots):
  q∈slots a w k↔q.1<3∧(lo k q.1≤q.2.1∧q.2.1<top w k q.1) ∧
   q.2.2.1<widthRow w k q.1 q.2.1∧q.2.2.2<lengthRow a q.1 q.2.1 q.2.2.1:=by
 rw[slots,mem_sigma,mem_range,mem_sigma,mem_Ico,mem_sigma,mem_range,mem_range]
private noncomputable def make(q:Slots):Shape:=
 Finsupp.equivFunOnFinite.symm ![q.2.2.2,q.2.2.1,q.1,q.2.1]
theorem row_count(a w k:ℕ):
  (extraRows a w k).card= ∑i∈range 3, ∑j∈Ico (lo k i) (top w k i),
   ∑m∈range (widthRow w k i j),lengthRow a i j m:=by
 have he:(extraRows a w k).card=(slots a w k).card:=by
  refine card_nbij' (fun x=>⟨x 2,x 3,x 1,x 0⟩) make ?_ ?_ ?_ ?_
  · intro x hx
    have hx':=(entries_rows x).mp hx
    apply(in_slots _).mpr
    dsimp only[lo,top,widthRow,lengthRow]
    omega
  · intro q hq
    have ht:=(in_slots _).mp hq
    unfold top lo widthRow lengthRow at ht
    apply(entries_rows _).mpr
    change q.2.2.2+q.2.2.1+q.1+q.2.1≤a∧q.2.2.1+2*q.1+3*q.2.1≤w ∧
     k<q.1+3*q.2.1∧q.1+3*q.2.1≤2*k∧q.1<3∧q.2.2.1≤k
    omega
  · intro x _
    ext i
    fin_cases i<;>rfl
  · intro q _
    rfl
 rw[he,slots,card_sigma]
 simp only[card_sigma,card_range]
theorem twice_row(ha:w≤a)(hj:j∈Ico (lo k i) (top w k i)):
  2*(∑m∈range (widthRow w k i j),(lengthRow a i j m:ℤ)) =
   widthRow w k i j*(2*(a:ℤ)+3-2*i-2*j-widthRow w k i j):=by
 have hu:widthRow w k i j≤a+1-i-j:=by
  rw[mem_Ico] at hj
  unfold top widthRow at *
  omega
 have hh (n:ℕ) (hn:n≤a+1-i-j) (hp:i+j≤a+1):
   2*(∑m∈range n,(lengthRow a i j m:ℤ)) =
    n*(2*(a:ℤ)+3-2*i-2*j-n):=by
  induction n with
  | zero=>simp
  | succ n ih=>
   have he:(lengthRow a i j n:ℤ)=a+1-(i:ℤ)-j-n:=by unfold lengthRow;omega
   rw[sum_range_succ,mul_add,ih (by omega),he]
   push_cast
   ring
 exact hh _ hu (by rw[mem_Ico] at hj;unfold top at hj;omega)
end Aster71.Banner.Ridge18
end
section
/-! Exact arithmetic for the added monomials. The count uses two quadratic
pieces in the third exponent and rational summation with denominator 24. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Ridge18
open Finset Contact
open scoped Classical
variable{a w k i j m n:ℕ}
def item(a i c d j:ℤ):=
 (c-d*j)*(2*a+3-2*i-2*j-(c-d*j))
def sequenceSum(a i c d n:ℤ):=
 let z:=2*a+3-2*i-c
 Slope18.polynomialSum (c*z) (c*(d-2)-d*z) (-(d*(d-2))) 0 n
def group(a w k i:ℕ):ℤ:=
 let s:=lo k i
 let t:=top w k i
 let r:=mid w k i
 let c:ℤ:=(w:ℤ)+1-2*i
 sequenceSum a i (k+1) 0 r-sequenceSum a i (k+1) 0 s +
  (sequenceSum a i c 3 t-sequenceSum a i c 3 r)
def extra(a w k:ℕ):=
 (group a w k 0+group a w k 1+group a w k 2).toNat/24
theorem partial_eq(a i c d:ℤ)(n:ℕ):
  sequenceSum a i c d n=12 * ∑j∈range n,item a i c d j:=by
 induction n with
 | zero=>simp[sequenceSum,Slope18.polynomialSum]
 | succ n ih=>
  rw[sum_range_succ,mul_add,←ih]
  unfold sequenceSum
  dsimp only
  rw[Nat.cast_succ,Slope18.polynomialSum_succ]
  unfold item
  ring
theorem partial_sub(a i c d:ℤ)(h:m≤n):
  sequenceSum a i c d n-sequenceSum a i c d m =
    12 * ∑j∈Ico m n,item a i c d j:=by
 rw[partial_eq,partial_eq,←mul_sub,←sum_Ico_eq_sub _ h]
theorem group_eq(ha:w≤a)(k i:ℕ):
  group a w k i=24 * ∑j∈Ico (lo k i) (top w k i),
   ∑m∈range (widthRow w k i j),(lengthRow a i j m:ℤ):=by
 have hmid:lo k i≤ mid w k i:=by unfold mid top;omega
 have htop:mid w k i≤top w k i:=min_le_left ..
 rw[←sum_Ico_consecutive _ hmid htop,mul_add]
 unfold group
 dsimp only
 rw[partial_sub _ _ _ _ hmid,partial_sub _ _ _ _ htop]
 congr 1
 · rw[mul_sum,mul_sum]
   apply sum_congr rfl
   intro j hj
   have hj':j∈Ico (lo k i) (top w k i):=
    mem_Ico.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.trans_le htop⟩
   have he:widthRow w k i j=k+1:=by
    rw[mem_Ico] at hj
    unfold mid at hj
    unfold widthRow
    omega
   rw[show(24:ℤ)=12*2 by decide,mul_assoc,twice_row ha hj',he]
   unfold item
   push_cast
   ring
 · rw[mul_sum,mul_sum]
   apply sum_congr rfl
   intro j hj
   have hj':j∈Ico (lo k i) (top w k i):=
    mem_Ico.mpr ⟨hmid.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩
   have he:(widthRow w k i j:ℤ)=(w:ℤ)+1-2*i-3*j:=by
    rw[mem_Ico] at hj
    unfold mid top at hj
    unfold widthRow
    omega
   rw[show(24:ℤ)=12*2 by decide,mul_assoc,twice_row ha hj',he]
   rfl
theorem extra_eq(ha:w≤a)(k:ℕ):(extraRows a w k).card=extra a w k:=by
 have h:24*((extraRows a w k).card:ℤ) =
   group a w k 0+group a w k 1+group a w k 2:=by
  rw[row_count]
  push_cast
  rw[mul_sum]
  simp only[←group_eq ha,sum_range_succ,sum_range_zero,zero_add]
 unfold extra
 omega
def quota(a w b u k:ℕ):=
 Tilt18.prefix a w (k+1)+extra a w k-Tilt18.prefix (a-b) (w-u) (k+1-3)
def left(a w b u l k:ℕ):=
 (l-k)*(Biv.massFast a w-Biv.massFast (a-b) (w-u)-quota a w b u k)
open Module Census MvPolynomial in
theorem rank_eq{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
  (hp:Banner.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:Tilt18.width H=3)(hq:4<Banner.width H)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)(k:ℕ):
  finrank E (view φ a w k (2*k))=quota a w H.totalDegree (idx H) k:=by
 have hc:=rank_sum hp hh hb hu ht hq k
 rw[split_rows,Tilt18.prefix_eq ha,Tilt18.prefix_eq hr,extra_eq ha] at hc
 unfold quota
 omega
end Aster71.Banner.Ridge18
end
section
/-! Three rank bounds for the degree-one branch with full boxes. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Ridge18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a w n i p l k r:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
theorem flat_width(hn:pderiv 3 H≠0)(ht:Tilt18.width H=3)
  (hq:Banner.width H≤4):Angle18.width H=2:=by
 refine le_antisymm (Finset.sup_le fun ν hν=> ?_) (Angle18.width_lower hn)
 have h₁:Banner.tail ν≤4:=(highest Banner.scale H _ hν).trans hq
 have h₂:Tilt18.tail ν≤3:=(highest Tilt18.scale H _ hν).trans ht.le
 rw[Banner.tail_eq] at h₁
 rw[Tilt18.tail_eq] at h₂
 change Angle18.tail ν≤2
 rw[Angle18.tail_eq]
 omega
theorem tilt_le(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w n:ℕ):
  Tilt18.tailView φ a w n≤Banner.tailView φ a w (w+1):=by
 apply Submodule.map_mono
 intro F hF
 refine Banner.tail_mem.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,_⟩:=Tilt18.strip_mem.mp (Tilt18.tail_mem.mp hF x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,by rw[Banner.tail_eq];rw[ord_eq] at hw;omega⟩
theorem as_tilt(hr:h∈Banner.roof φ l a w (w+1)):
  ∀j,h.coeff j∈Tilt18.tailView φ a w (w+1):=by
 intro j
 obtain⟨P,hP,he⟩:=(mem_palette.mp hr).2 j
 refine⟨P,Tilt18.tail_mem.mpr (fun x hx=> ?_),he⟩
 obtain⟨ha,hw,_⟩:=Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)
 exact Tilt18.strip_mem.mpr ⟨ha,hw,by rw[Tilt18.tail_eq];rw[ord_eq] at hw;omega⟩
theorem as_angle(hr:h∈Banner.roof φ l a w (w+1)):
  h∈Angle18.roof φ l a w (2*w/3+1):=by
 refine mem_palette.mpr ⟨(mem_palette.mp hr).1,fun j=> ?_⟩
 obtain⟨P,hP,he⟩:=(mem_palette.mp hr).2 j
 refine⟨P,Angle18.tail_mem.mpr (fun x hx=> ?_),he⟩
 obtain⟨ha,hw,_⟩:=Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)
 exact Angle18.strip_mem.mpr ⟨ha,hw,by rw[Angle18.tail_eq];rw[ord_eq] at hw;omega⟩
theorem tilt_guard[CharP Φ p](hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)(ht:Tilt18.width H=3)
  (hh:h≠0)(hr:∀j,h.coeff j∈Tilt18.tailView φ a w (k+1)):
  Guarded E δ h k:=by
 intro f hf he hm i
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 have h₀:h∈Banner.roof φ h.natDegree a w (w+1):=
  mem_palette.mpr ⟨le_rfl,fun j=>tilt_le _ _ _ _ (hr j)⟩
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf h₀ i)
  (copies_pos hf) ha ?_ hz
 by_contra htr
 obtain⟨x,hx⟩:=single φ δ _ hz htr
 have:=independent_copy hp hφ hn ht hh hf hr htr hx
 omega
variable[Infinite E][CharP Φ p]
theorem narrow_guard(hk:0<k)(hl:l<p)
  (hv:V≤Banner.roof φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬Guarded E δ P k)
  {U:Submodule E Φ}(hu:U≤Banner.tailView φ a w (w+1))
  (ht:∀P:Polynomial Φ,P≠0→(∀i,P.coeff i∈U)→Guarded E δ P k):
  finrank E V≤(l-k)*(finrank E (Banner.tailView φ a w (w+1))-finrank E U):=by
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 refine Divisor18.narrow hu hk hl (fun _ h=>(mem_palette.mp (hv h)).1)
  (fun _ h=>(mem_palette.mp (hv h)).2) ?_
 intro P hP hne
 have hb:=hbad P hP hne
 unfold Guarded at hb
 push Not at hb
 obtain⟨f,hf,he,hm,i,hi⟩:=hb
 refine⟨f,hf,hm,?_⟩
 intro R hR hmem hf'
 exact le_of_not_gt (fun hg=>hi (ht R hR hmem f hf' he hg i))
theorem ridge(hk:0<k)(hl:l<p)
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(hc:H.totalDegree*a<p)
  (ht:Tilt18.width H=3)(hq:4<Banner.width H)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)
  (hs:V≤Banner.roof φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬Guarded E δ P k):
  finrank E V≤left a w H.totalDegree (idx H) l k:=by
 unfold left
 rw[←Angle18.rank_main hp hh hb hu ha hr,←rank_eq hp hh hb hu ht hq ha hr]
 exact narrow_guard hk hl hs hbad (view_le ..)
  (fun _=>guarded hp hφ hn hd hv hc ht hq)
def tiltLeft(a w b u l k:ℕ):=
 (l-k)*(massFast a w-massFast (a-b) (w-u)-
  (Tilt18.prefix a w (k+1)-Tilt18.prefix (a-b) (w-u) (k+1-3)))
theorem tilt_pay(hk:0<k)(hl:l<p)
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(hc:H.totalDegree*a<p)
  (ht:Tilt18.width H=3)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)
  (hs:V≤Banner.roof φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬Guarded E δ P k):
  finrank E V≤tiltLeft a w H.totalDegree (idx H) l k:=by
 have hx:=Tilt18.tail_rank_sum hp hh hb hu (k+1)
 rw[ht,Tilt18.prefix_eq ha,Tilt18.prefix_eq hr] at hx
 unfold tiltLeft
 rw[←Angle18.rank_main hp hh hb hu ha hr,←hx,Nat.add_sub_cancel]
 exact narrow_guard hk hl hs hbad (tilt_le ..)
  (fun _=>tilt_guard hp hφ hn hd hv hc ht)
theorem flat_pay(hk:0<k)(hl:l<p)
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(hc:H.totalDegree*a<p)
  (ht:Tilt18.width H=3)(hq:Banner.width H≤4)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ha:w≤a)(hr:w-idx H≤a-H.totalDegree)
  (hs:V≤Banner.roof φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬Guarded E δ P k):
  finrank E V≤Angle18.left a w H.totalDegree (idx H) 2 1 l k:=by
 have hq':=flat_width (show pderiv 3 H≠0 from fun h=>hn (by rw[h,map_zero])) ht hq
 rw[←hq']
 exact Divisor18.angle hk hl (by decide) hp hφ hn hh hb hu ha hr hs
  (fun _ hP hne=>Divisor18.witness hp hφ hn hd hv hc (single φ δ) hne (hs hP) (hbad _ hP hne))
end Aster71.Banner.Ridge18
end
section
/-! Rank arithmetic and archive interpolation for the three linear paths. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Direct18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:Tiers}{row:Lane18}
def initial(a w b u l:ℕ):=(l+1)*(massFast a w-massFast (a-b) (w-u))
def last(d w:ℕ):=if d=4 then 2*w/3 else w
def limit(d a w b u l k:ℕ):=
 if d=4 then Angle18.left a w b u 2 1 l k
 else if d=6 then Ridge18.left a w b u l k
 else Ridge18.tiltLeft a w b u l k
def test(o:Tiers)(row:Lane18)(d b u a w l e p:ℕ):Bool:=
 decide (0<e∧b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Lane18.nodeTest row b u a w l e p)
  (limit d a w b u l) (initial a w b u l) l (last d w)
def Fits(d:ℕ)(H:MvPolynomial Coord E):Prop:=
 d=3∨(d=4∧width H≤4)∨(d=6∧4<width H)
theorem endpoint[CharP Φ 2130706433]
  (hp:principal φ P₀)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 P₀)≠0)
  (hd:Follows φ P₀ d₀ δ₀)(hv:P₀.totalDegree<2130706433)
  (hc:P₀.totalDegree*a<2130706433)(ht:Tilt18.width P₀=3)(hf:Fits d P₀)
  (hr:h∈roof φ l a w (w+1))(hh:h≠0):Guarded E δ₀ h (last d w):=by
 unfold last
 split
 · rename_i he
   have hq:width P₀≤4:=by unfold Fits at hf;omega
   have hi:=Ridge18.flat_width
    (show pderiv 3 P₀≠0 from fun h=>hn (by rw[h,map_zero])) ht hq
   exact Angle18.guarded hp hφ hn hd hv hc (single φ δ₀) (by rw[hi];omega) hh
    (Ridge18.as_angle hr)
 exact Ridge18.tilt_guard hp hφ hn hd hv hc ht hh (Ridge18.as_tilt hr)
theorem rank[Infinite E][CharP Φ 2130706433]
  (hp:principal φ P₀)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 P₀)≠0)
  (hd:Follows φ P₀ d₀ δ₀)(hv:P₀.totalDegree<2130706433)
  (hc:P₀.totalDegree*a<2130706433)(ht:Tilt18.width P₀=3)(hf:Fits d P₀)
  (hh:P₀≠0)(hb:P₀.totalDegree≤a)(hu:idx P₀≤w)
  (ha:w≤a)(hr:w-idx P₀≤a-P₀.totalDegree)
  (hl:l<2130706433)(hi:0< i)
  (hs:V≤roof φ l a w (w+1))(hbad:∀P∈V,P≠0→ ¬Guarded E δ₀ P i):
  finrank E V≤limit d a w P₀.totalDegree (idx P₀) l i:=by
 rcases hf with rfl|⟨rfl,hq⟩|⟨rfl,hq⟩
 · exact Ridge18.tilt_pay hi hl hp hφ hn hd hv hc ht hh hb hu ha hr hs hbad
 · exact Ridge18.flat_pay hi hl hp hφ hn hd hv hc ht hq hh hb hu ha hr hs hbad
 exact Ridge18.ridge hi hl hp hφ hn hd hv hc ht hq hh hb hu ha hr hs hbad
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:Form k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem interpolate(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)(ht:Tilt18.width (toE H)=3)
  (hfit:Fits d (toE H))(hcheck:test o row d H.totalDegree (Raw.index H) a w l e p=true)
  (hM:Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):
  ∃i y,Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have h₁:=archive_surplus hh hD hM.large hM.small hM.labels hp hf hc hM.meter hM.whole hM.extra
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.meter.size
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.meter.width
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[base_degree,base_index];exact hM.small
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 refine Ledger18.sieve (Q:=roof φ l a w (w+1)) (P:=fun i h=>Guarded E δ₀ h i)
  (project_faithful hφ hh) archive_le (fun P hP=>project_cap φ (physically_le (archive_le hP)))
  ?_ hcheck ?_ (fun _=>endpoint hφ hr hn hd hv hsm ht hfit) h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hM.large h₄,base_degree,base_index]
   exact le_rfl
 intro i y hnode S hs hbad
 have hi:0< i:=by
  simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at hnode
  exact hnode.1.1.1
 have hx:=rank hφ hr hn hd hv hsm ht hfit hne h₂ h₃ hM.large h₄ (hl.trans (by decide)) hi hs hbad
 rwa[base_degree,base_index] at hx
end Aster71.Swell.Direct18
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
open Plane
namespace Direct18
open Lane18
variable{row:Lane18}{ρ:K →+* k₀}
theorem reject
  (hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (run:Runs18 H g.d J I₀ row.s row.t)(ok:Lane18.Allowed b u₁ row)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)
  (hd:Follows φ H g.d δ)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hr:h∈Banner.roof φ l a w (w+1))(h₀:h≠0)(hg:Guarded E δ h k)
  (he':0<e)(hl:l<4000000)
  (hnode:Lane18.nodeTest row b u₁ a w l e p k n=true)(hd':d≤1074)
  (hsl:∀z∈I₀,∀i' j':ℕ,47224*j'+d*i'≤n →
   row.hazard*j'≤e→h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)):
  False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨e₀,m,c,hc⟩:=ok.ticket
 obtain⟨B,v,hB,hSet⟩:=nb1o hh g hφ hf ok.positive ok.spacing he ht₀ ht hR
  ok.maximum ok.speed run hc
 obtain⟨μ,τ,κ,hμ,hk₀,hk',hτ,hκ,hx,hb,hc',htoll⟩:=Lane18.node_sound hnode he' hl ok
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hslant:∀z∈I₀,slanted φ (J z) μ τ (algebraMap E Φ (ζ z)) h:=by
  intro z hz i' j' hij
  have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
  have h₂:(d:ℚ)≤κ*μ:=by rw[hx];exact_mod_cast hd'
  have h₃:κ*(μ*τ)<n+1:=hb.trans_lt (by linarith)
  obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
   h₂ hμ.le h₃ hc' hij
  exact hsl z hz i' j' h₅ h₆
 have hsum:=hSet.siftedJet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by have:=hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ
  (one_ne_zero:(1:Polynomial E)≠0) (fun z hzi _ f hfx hder hcopies hne=>
   (hSet.points z hzi).no_gain (isAlgebraic_algebraMap _) hμ (good h₀ hfx).1.ne_zero hne
    (hg f hfx hder hcopies)) hslant
 rw[Lane18.ticket_pair row hB,Lane18.ticket_pair row hB,Polynomial.natDegree_one,Nat.cast_zero,zero_add] at hsum
 exact hcost.not_ge (hsum.trans htoll)
end Direct18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace Direct18
def passes(d b u p i:ℕ)(row:Lane18)(z:Window18):Bool:=
 decide (z.a≤z.l) && z.block.na2k b u z.a z.w z.l z.tier.cap i &&
  test z.tier row d b u z.a z.w z.l z.block.scale p
def ready(d b u p j:ℕ)(row:Lane18):ℕ→ List Window18→Bool
 | i,[]=>decide (j< i)
 | i,z::zs=>passes d b u p i row z && ready d b u p j row (z.block.top+1) zs
structure Fund(d b u p i j:ℕ) (row:Lane18):Prop where
 get:∀L h,953≤h→h≤1074→i≤L→ L≤j→(131071+h)*b≤L →
  ∃(a w l m e δ:ℕ) (o:Tiers),test o row d b u a w l e p=true ∧
   Biv.allowed (131071+h) L m e∧Funding b u L h l a w m e δ o.cap
theorem ready_sound{zs:List Window18}(h:ready d b u p j row i zs=true):
  Fund d b u p i j row:=by
 induction zs generalizing i with
 | nil=>
  rw[ready,decide_eq_true_eq] at h
  exact⟨fun L _ _ _ hi hj=>by omega⟩
 | cons z zs ih=>
  simp only[ready,passes,Bool.and_eq_true,decide_eq_true_eq] at h
  refine⟨fun L h₀ hf hg hi hj hd=> ?_⟩
  by_cases he:L≤z.block.top
  · obtain⟨ha,hm⟩:=coupon18 h.1.1.1 h.1.1.2 hf hg hi he hd
    exact⟨_,_,_,_,_,_,_,h.1.2,ha,hm⟩
  exact(ih h.2).get L h₀ hf hg (Nat.lt_of_not_ge he) hj hd
structure Supply(d b u n L:ℕ) (row:Lane18):Prop where
 ok:Lane18.Allowed b u row
 proof:∃p,Grant18 b u n p 0∧Fund d b u p (132024*b) L row
def Linear(d b u n L:ℕ):Prop:=
 ∃row:Lane18,Supply d b u n L row ∧
  row.hazard=1∧b-1≤row.s∧u-3+1≤row.t
/-- A single (1,3) plan or the separate quadratic and cubic graphs. -/
def Plans(b u n L:ℕ):Prop:=
 Linear 3 b u n L∨(Linear 4 b u n L∧Linear 6 b u n L)
end Direct18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace Direct18
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
theorem forbid
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:(toE H).degreeOf 3≤1)(hhz:row.hazard=1)
  (hd₀:Tilt18.width (toE H)=3)(hfit:Direct18.Fits d (toE H))
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row d H.totalDegree (Raw.index H) a w l e p=true)
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hf₀:Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=Direct18.interpolate hA τ.positive (S.stable (l:=l))
  hμ IRSProfile.card_index hφ hf hsep hd hb hd₀ hfit hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine reject (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
 intro z hz i' j' h1 h2
 have hvis:z∈visible (toE H) (toE (1:Form k)) jets (hits fam jets H):=by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hz,he z hz⟩,by simp⟩
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact τ.naK2 (.inl ⟨hhz,hdg⟩) hμ (fun i=>naL1 _ _) hφ
  (by rw[hx,add_zero];exact ha) (by rw[hx,add_zero])
  (by simp only[add_zero];exact le_rfl) hP hvis h1 h2
theorem Plans.choose{P:MvPolynomial Coord E}(hp:Plans b u n j):
  ∃d,Direct18.Fits d P∧Linear d b u n j:=by
 rcases hp with h|⟨h₄,h₆⟩
 · exact⟨3,.inl rfl,h⟩
 rcases le_or_gt (width P) 4 with hq|hq
 · exact⟨4,.inr (.inl ⟨rfl,hq⟩),h₄⟩
 exact⟨6,.inr (.inr ⟨rfl,hq⟩),h₆⟩
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
theorem solo
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3≤1)(hm:¬Plane.Multiplicity φ δ₀ 2)
  (hplans:Plans H.totalDegree (Raw.index H) n j)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨d,hfit,row,hp,hz,hb,hu⟩:=hplans.choose (P:=toE H)
 obtain⟨p,hc,hr⟩:=hp.proof
 have hv:=hc.regular hh.full g.toMidSetup hh.large
 have ht:=hc.large.trans_lt hv
 have hs:activeSites⊆hits fam jets H:=filter_subset ..
 have h':=hh.full.restrict hs (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈activeSites,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp hz).2
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h'.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have htt:Tilt18.width (toE H)=3:=Tilt18.width_three h'.derivative (fun ν hν=>
  (Plane.support_of_not_multiplicity hφ hsep hd hm ν hν).trans (by omega))
 have h3:pderiv 3 (pderiv 3 (toE H))=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 (toE H);omega)
 have hw:WeightCap Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=⟨h'.degree.le,hw,fun i _=>by omega⟩
 have hrun:Runs18 (toE H) g.d jets activeSites row.s row.t:=
  Runs18.linear (g.jets_at h'.inside) h'.vanishes he hl (hp.ok.positive.trans hp.ok.spacing) hb hu h3
 have hdeg:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 132024≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨a,w,l,m,e,δ,o,htest,ha,hpay⟩:=hr.get _ _ τ.floor τ.tight (hd₀.trans hdeg) hh₁ hdeg
 rw[zero_add] at hv
 exact forbid τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz htt hfit hp.ok (by exact_mod_cast hv)
  htest ha hpay
end Direct18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18 Plane Deck
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
namespace Direct18
theorem straight_of_single
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hp:Plans H.totalDegree (Raw.index H) n j)
  (hm:∀δ,Follows φ (toE H) g.d δ→ ¬Plane.Multiplicity φ δ 2):
  2≤(toE H).degreeOf 3:=by
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 by_contra hdg
 exact Direct18.solo τ hh g hφ hf hd (by omega) (hm _ hd) hp hl.bound (hl.low hh g hH τ)
theorem straight[IsAlgClosed k]
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hfix:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hu:Raw.index H≤17)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (h₀:Plans H.totalDegree (Raw.index H) n j)
  (h₁:Reach18.Linear H.totalDegree (Raw.index H) n j (Raw.index H) 2):
  2≤(toE H).degreeOf 3:=by
 by_contra hdg'
 have hdg:(toE H).degreeOf 3≤1:=by omega
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 by_cases hm:Plane.Multiplicity φ δ 2
 · have hc:=Reach18.supply_clear (E:=E) (ρ:=ρ) (H:=H) (Classical.choose_spec h₁).1 hh g
   have hw:WeightCap Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp hc.index.le
   have hlaw:Law (toE H) 3 H.totalDegree (Raw.index H):=⟨hc.degree.le,hw,fun i _=>by omega⟩
   have h₃:pderiv 3 (pderiv 3 (toE H))=0:=
    pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 (toE H);omega)
   obtain⟨row,hp,hq,hmul,hz,hs,ht⟩:=h₁
   have hr:Guide φ (toE H) g.d jets activeSites row 0:=
    ⟨⟨δ,hd,.inl (by rw[hmul];exact hm)⟩,
     (width_bound _).trans (hc.index.le.trans hq.ge),.inl ⟨hz,hdg⟩,
     Runs18.linear (g.jets_at hc.inside) hc.vanishes (fun z hz=>(mem_filter.mp hz).2)
      hlaw (hp.ok.positive.trans hp.ok.spacing) hs ht h₃⟩
   exact τ.solo hh g hfix hφ hf hr hp hl.bound (hl.low hh g hH τ)
 exact Direct18.solo τ hh g hφ hf hd hdg hm h₀ hl.bound (hl.low hh g hH τ)
end Direct18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{H G:Form k}{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{n b u q j:ℕ}
open Banner Deck Plane in
theorem ndk4[IsAlgClosed k]
  (hl:Reach18.High b u (unit18*q) j)
  (h₀:Direct18.Plans b u (unit18*q) j)
  (h₁:Reach18.Linear b u (unit18*q) j u 2)
  (hu:u≤17)
  (p:Packet18 E ρ fam F env)
  (r:Raw.Rich fam jets F H (unit18*q))(hb:H.totalDegree=b)(hi:Raw.index H=u):
  2≤(toE H).degreeOf 3:=by
 subst b u
 obtain⟨_,_,_,_,_,c,h₂,h₃⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₂ h₃
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 exact Direct18.straight hτ r env c.fixed (p.widebox r.toAtom) hl hu hφ hf h₀ h₁
theorem nb2Z(hl:Reach18.High b 5 (unit18*q) j)
  (h₀:Direct18.Plans b 5 (unit18*q) j)
  (h₁:Reach18.Linear b 5 (unit18*q) j 5 2):Bound18 b 5 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 have hh:=ndk4 hl h₀ h₁ (by decide) p r hb hi
 have hw:WeightCap Fin.val (Raw.index H) (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H):=Finset.sup_le_iff.mp r.full.index.le
 have he:(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3≤1:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have ho:Contact.ord x≤Raw.index H:=hw x hx
  rw[Contact.ord_eq] at ho
  omega
 omega
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact
open MvPolynomial Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell
open scoped Classical Pointwise
/-- The packet and payment preclude a linear graph over the last coordinate. -/
def LineResult18(b u q:ℕ):Prop:=
 ∀{k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
  [IsAlgClosed k]{ρ:K →+* k}{fam:Family}{F H:Form k}
  {g:MidConcrete k fam (fieldJet E ρ fam)},Packet18 E ρ fam F g →
  Raw.Rich fam (fieldJet E ρ fam) F H (unit18*q) →
  H.totalDegree=b→Raw.index H=u →
  2≤(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3
theorem naA9{b u q j:ℕ}(hl:Reach18.High b u (unit18*q) j)
  (h₀:Direct18.Plans b u (unit18*q) j)
  (h₁:Reach18.Linear b u (unit18*q) j u 2)(hu:u≤17):LineResult18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 exact ndk4 hl h₀ h₁ hu p r hb hi
end Aster71.Contact
end
