import ProximityPrize.SubmissionLower.RevisedCompressedBasis
import ProximityPrize.SubmissionLower.RevisedLegacyPart173
import ProximityPrize.SubmissionLower.JoinBound20
import ProximityPrize.SubmissionLower.LegacyPart174
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
/-!
Interpolation using a set of decoders of minimum total overlap.
For m+1 selected decoders, Cauchy–Schwarz bounds the sum of pairwise
overlaps from below. Exchanging a selected decoder with any outside
decoder cannot decrease that sum. This forces a large common divisor
in the evaluations of the Lagrange basis at every outside decoder.
On the selected decoders the evaluations have only one nonzero entry.
In either case dividing by the common factor leaves a short family.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace bd8.gfi.rRN
open bd8.bd9 (bec)
open Polynomial Finset
open scoped Polynomial Classical
variable{L α:Type*} [Field L]
local notation "F" => dVZ L
local notation "U" => bdH L
local notation "ι" => algebraMap L[X] (dVZ L)
local notation "Y" => (MvPolynomial.X (0:Fin 4) : bdH L)
abbrev nOV:=Finset (Fin 262144)
def shared(A:α→nOV)(x y:α):=(A x ∩ A y).card
def load(A:α→nOV)(s:Finset α)(x:α):= ∑y∈s,shared A x y
def energy(A:α→nOV)(s:Finset α):= ∑x∈s,load A s x
variable{A:α→nOV}{s Γ:Finset α}{x:α}{m:ℕ}
theorem nPc(A:α→nOV)(x y:α):shared A x y=shared A y x:=by
 rw[shared,shared,inter_comm]
theorem nO5(hx:x∉s)(h:(A x).card=178276):
  energy A (insert x s)=178276+2*load A s x+energy A s:=by
 unfold energy load
 rw[sum_insert hx,sum_insert hx]
 have hs:shared A x x=178276:=by simp[shared,h]
 simp_rw [sum_insert hx]
 rw[sum_add_distrib,hs]
 have hsym: ∑y∈s,shared A y x= ∑y∈s,shared A x y:=
  sum_congr rfl fun y _=>nPc A y x
 rw[hsym]
 ring
theorem nO6(h:∀i∈s,(A i).card=178276):
  s.card*(s.card*121239)≤energy A s:=by
 let f (i:α) (j:Fin 262144):=if j∈A i then (1:ℕ) else 0
 let g (j:Fin 262144):= ∑i∈s,f i j
 have ha: ∑j,g j=s.card*178276:=by
  unfold g
  rw[sum_comm]
  have he (i) (hi:i∈s): ∑j,f i j=178276:=by simp[f,h i hi]
  rw[sum_congr rfl he,sum_const,smul_eq_mul]
 have hb: ∑j,g j^2=energy A s:=by
  simp only[sq,g,sum_mul,mul_sum]
  rw[sum_comm]
  refine sum_congr rfl fun i hi=> ?_
  rw[sum_comm]
  refine sum_congr rfl fun l hl=> ?_
  have he (j):f l j*f i j=if j∈A i ∩ A l then 1 else 0:=by
   by_cases hj:j∈A i<;>simp[f,hj]
  rw[sum_congr rfl (fun j _=>he j),sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter]
  rfl
 have hc:=sum_mul_sq_le_sq_mul_sq univ (fun _:Fin 262144=>(1:ℕ)) g
 simp only[one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin,ha,hb] at hc
 apply le_of_mul_le_mul_left _ (show(0:ℕ)<262144 by decide)
 nlinarith only[hc,sq_nonneg s.card]
/-- At minimum energy no exchange reduces the overlap. -/
theorem nOX(A:α→nOV)(h:∀i∈Γ,(A i).card=178276)
  (hs:m+1≤Γ.card):
  ∃s⊆Γ,s.card=m+1∧ ∀z∈Γ,z∉s →
   s.card*121239≤83868+load A s z ∧
   s.card*121239≤(if 10≤ m then 63963 else 83868)+load A s z:=by
 obtain⟨s,hs,hmin⟩:=exists_min_image _ (energy A) (powersetCard_nonempty.mpr hs)
 obtain⟨hsub,hc⟩:=mem_powersetCard.mp hs
 refine⟨s,hsub,hc,fun z hz hzs=> ?_⟩
 have hle (i) (hi:i∈s):load A s i+shared A z i≤178276+load A s z:=by
  have hn:z∉s.erase i:=fun e=>hzs (mem_of_mem_erase e)
  have h₀:=hmin (insert z (s.erase i)) (mem_powersetCard.mpr
   ⟨insert_subset hz ((erase_subset i s).trans hsub),by
    rw[card_insert_of_notMem hn,card_erase_of_mem hi,hc];omega⟩)
  have h₁:=nO5 (s:=s.erase i) (notMem_erase i s) (h i (hsub hi))
  rw[insert_erase hi] at h₁
  rw[h₁,nO5 hn (h z hz)] at h₀
  have e (x):load A (s.erase i) x+shared A x i=load A s x:=
   sum_erase_add _ _ hi
  have e':shared A i i=178276:=by simp[shared,h i (hsub hi)]
  have:=e i
  have:=e z
  omega
 constructor
 · have hb (i) (hi:i∈s):load A s i≤83868+load A s z:=by
    have hj:(A z ∪ A i).card≤262144:=by
     simpa only[Fintype.card_fin] using card_le_univ (A z ∪ A i)
    have hk:=card_union_add_card_inter (A z) (A i)
    rw[h z hz,h i (hsub hi)] at hk
    change (A z ∪ A i).card+shared A z i=_ at hk
    have:=hle i hi
    omega
   have ht:=(nO6 (A:=A) fun i hi=>h i (hsub hi)).trans
    (sum_le_card_nsmul s _ _ hb)
   rw[smul_eq_mul] at ht
   exact le_of_mul_le_mul_left ht (by omega)
 have hu:=sum_le_sum hle
 rw[sum_add_distrib,sum_const,smul_eq_mul] at hu
 change energy A s+load A s z≤ s.card*(178276+load A s z) at hu
 have he:=nO6 (A:=A) (s:=s) fun i hi=>h i (hsub hi)
 have hl:s.card*(s.card*121239)+load A s z≤ s.card*(178276+load A s z):=
  (Nat.add_le_add_right he _).trans hu
 split
 · apply le_of_mul_le_mul_left _ (show 0< m by omega)
   rw[hc] at hl ⊢
   nlinarith only[hl,show 10≤ m by assumption]
 have hb (i) (hi:i∈s):load A s i≤83868+load A s z:=by
  have hj:(A z ∪ A i).card≤262144:=by
   simpa only[Fintype.card_fin] using card_le_univ (A z ∪ A i)
  have hk:=card_union_add_card_inter (A z) (A i)
  rw[h z hz,h i (hsub hi)] at hk
  change (A z ∪ A i).card+shared A z i=_ at hk
  have:=hle i hi
  omega
 have ht:=(nO6 (A:=A) fun i hi=>h i (hsub hi)).trans
  (sum_le_card_nsmul s _ _ hb)
 rw[smul_eq_mul] at ht
 exact le_of_mul_le_mul_left ht (by omega)
def nO0(v:α→F)(s:Finset α)(i:α):U:=
 ∏j∈s.erase i,(Y-MvPolynomial.C (v j))
theorem nO1(v:α→F)(s:Finset α):
  (∏j∈s,(Y-MvPolynomial.C (v j)))∈Submodule.span F (powers L s.card):=by
 induction s using Finset.induction_on with
 | empty=>exact Submodule.subset_span ⟨0,by simp,by simp⟩
 | @insert i t hi ih=>
  rw[prod_insert hi,card_insert_of_notMem hi]
  let V:=Submodule.span F (powers L (t.card+1))
  have step {p:U} (hp:p∈Submodule.span F (powers L t.card)):
    (Y-MvPolynomial.C (v i))*p∈V:=by
   induction hp using Submodule.span_induction with
   | mem p hp=>
    obtain⟨j,hj,rfl⟩:=hp
    rw[sub_mul,←pow_succ',←MvPolynomial.smul_eq_C_mul]
    exact V.sub_mem (Submodule.subset_span ⟨j+1,by omega,rfl⟩)
     (V.smul_mem _ (Submodule.subset_span ⟨j,by omega,rfl⟩))
   | zero=>simp
   | add x y _ _ hx hy=>rw[mul_add];exact V.add_mem hx hy
   | smul a x _ hx=>rw[mul_smul_comm];exact V.smul_mem a hx
  exact step ih
theorem nO2{v:α→F}(hv:Set.InjOn v s)(hc:s.card=m+1):
  Submodule.span F (s.image (nO0 v s):Set U)=Submodule.span F (powers L m):=by
 refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
 · intro p hp
   obtain⟨i,hi,rfl⟩:=mem_image.mp hp
   simpa[nO0,card_erase_of_mem hi,hc] using nO1 v (s.erase i)
 rintro p ⟨i,hi,rfl⟩
 have hd:(Polynomial.X^i:Polynomial F).degree<(s.card:WithBot ℕ):=by
  rw[degree_X_pow,hc]
  exact_mod_cast (show i<m+1 by omega)
 let φ:Polynomial F →ₐ[F] U:=Polynomial.aeval Y
 have hv':(Y:U)^i=φ (Polynomial.X^i):=by simp[φ]
 rw[hv',Lagrange.eq_interpolate hv hd,Lagrange.interpolate_apply,map_sum]
 apply Submodule.sum_mem
 intro j hj
 rw[map_mul,Lagrange.basis,map_prod]
 simp only[Lagrange.basisDivisor,map_mul,map_sub,prod_mul_distrib]
 rw[←mul_assoc]
 simp only[φ,Polynomial.aeval_C,Polynomial.aeval_X,MvPolynomial.algebraMap_eq]
 rw[←map_prod,←map_mul,←MvPolynomial.smul_eq_C_mul]
 exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem (nO0 v s) hj))
variable{k:ℕ}
theorem nO3{D W:L[X]}(hd:D≠0)(hw:W≠0)(h:D.natDegree=178276)
  (hh:(m+1)*121239≤(if 10≤ m then 63963 else 83868)+W.natDegree):
  ∃g:L[X], ∀p:L[X],W∣D*p→p.natDegree≤ m*k →
   ∃q,p=g*q∧q.natDegree≤(k-121239)*m+bec m:=by
 let c:=GCDMonoid.gcd W D
 obtain⟨g,hg⟩:c∣W:=gcd_dvd_left W D
 have hn:c≠0:=left_ne_zero_of_mul (hg ▸ hw)
 have hn':g≠0:=right_ne_zero_of_mul (hg ▸ hw)
 have hcg:W.natDegree=c.natDegree+g.natDegree:=by rw[hg,natDegree_mul hn hn']
 have hc:c.natDegree≤178276:=(natDegree_le_of_dvd (gcd_dvd_right W D) hd).trans h.le
 refine⟨g,fun p hp he=> ?_⟩
 have hq:W∣c*p:=dvd_gcd_mul_iff_dvd_mul.mpr hp
 rw[hg] at hq
 obtain⟨q,hq⟩:=(mul_dvd_mul_iff_left hn).mp hq
 refine⟨q,hq,?_⟩
 by_cases hq':q=0
 · simp[hq']
 rw[hq,natDegree_mul hn' hq'] at he
 have hr:m*k≤(k-121239)*m+121239*m:=by
  rw[←add_mul,mul_comm m]
  exact Nat.mul_le_mul_right m (by omega)
 unfold bec
 split_ifs at hh ⊢<;>omega
theorem nO7(v:α→ L[X])(i:α)(s:Finset α)(f:L[X])(z:F):
  jet f z (nO0 (fun i=>ι (v i)) s i)=ι (∏j∈s.erase i,(f-v j)):=by
 simp[jet,nO0]
theorem nO9(v:α→ L[X]){i:α}(hi:i∈s)(z:F):
  ∃g:L[X], ∀j∈s, ∃q:L[X],
   jet (v i) z (nO0 (fun i=>ι (v i)) s j)=ι (g*q)∧q.natDegree≤0:=by
 refine⟨∏l∈s.erase i,(v i-v l),fun j hj=> ?_⟩
 rw[nO7]
 by_cases h:i=j
 · subst j
   exact⟨1,by simp⟩
 refine⟨0,?_,by simp⟩
 rw[prod_eq_zero (mem_erase.mpr ⟨h,hi⟩) (sub_self _),mul_zero]
variable{v:α→ L[X]}{node word:Fin 262144→ L}
theorem nPd(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178276)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hk:∀i∈Γ,(v i).natDegree≤k)
  (hs:s⊆Γ)(hc:s.card=m+1){i:α}(hi:i∈Γ)
  (hu:s.card*121239≤(if 10≤ m then 63963 else 83868)+load A s i)(z:F):
  ∃g:L[X], ∀j∈s, ∃q:L[X],
   jet (v i) z (nO0 (fun i=>ι (v i)) s j)=ι (g*q) ∧
    q.natDegree≤(k-121239)*m+bec m:=by
 let D:=ggf node (A i)
 let f (j:α):=ggf node (A i ∩ A j)
 let W:= ∏j∈s,f j
 have hf (j:α) (_:j∈s):f j≠0:=k1n _ _
 have dw:W.natDegree=load A s i:=by
  unfold W
  rw[natDegree_prod s f hf]
  simp only[f,k1m,load,shared]
 have dd:D.natDegree=178276:=by simp only[D,k1m,hA i hi]
 obtain⟨g,hg⟩:=nO3 (k:=k) (m:=m) (show D≠0 from k1n _ _)
  (show W≠0 from prod_ne_zero_iff.mpr hf) dd (by rw[dw,←hc];exact hu)
 have hd (j) (hj:j∈s):f j∣v i-v j:=by
  refine k1k hn fun l hl=> ?_
  rw[Polynomial.eval_sub,he i hi l (mem_inter.mp hl).1,he j (hs hj) l (mem_inter.mp hl).2,sub_self]
 refine⟨g,fun j hj=> ?_⟩
 have hvg:f j∣D:=by
  unfold f D ggf
  exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_left
 have hw:W∣D * ∏l∈s.erase j,(v i-v l):=by
  unfold W
  rw[←mul_prod_erase s f hj]
  exact mul_dvd_mul hvg (prod_dvd_prod_of_dvd _ _ fun l hl=>hd l (mem_of_mem_erase hl))
 have hl:(∏l∈s.erase j,(v i-v l)).natDegree≤ m*k:=by
  apply(natDegree_prod_le _ _).trans
  have hu:=sum_le_card_nsmul (s.erase j) (fun l=>(v i-v l).natDegree) k
   (fun l hl=>natDegree_sub_le _ _ |>.trans
    (max_le (hk i hi) (hk l (hs (mem_of_mem_erase hl)))))
  rwa[card_erase_of_mem hj,hc,smul_eq_mul,Nat.add_sub_cancel] at hu
 obtain⟨q,hq,hq'⟩:=hg _ hw hl
 exact⟨q,by rw[nO7,hq],hq'⟩
/-- Each basis element omits one of the selected polynomials. On an outside
label all products share the overlap factors, up to one copy of its locator.
At a selected label only one of the products can be nonzero. -/
theorem nOY(m:ℕ)(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178276)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U)=Submodule.span F (powers L m)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121239)*m+bec m:=by
 have ht:=IsFractionRing.injective L[X] F
 by_cases h:m+1≤Γ.card
 · obtain⟨s,hs,hc,hgood⟩:=nOX A hA h
   have hin:Set.InjOn (fun i=>ι (v i)) s:=
    fun i hi j hj hij=>hv (hs hi) (hs hj) (ht hij)
   refine⟨_,nO2 hin hc,fun i hi z=> ?_⟩
   by_cases hi':i∈s
   · obtain⟨g,hg⟩:=nO9 v hi' z
     refine⟨g,fun p hp=> ?_⟩
     obtain⟨j,hj,rfl⟩:=mem_image.mp hp
     obtain⟨q,hq,hl⟩:=hg j hj
     exact⟨q,hq,le_trans hl (Nat.zero_le _)⟩
   obtain⟨g,hg⟩:=nPd hn hA he hk hs hc hi (hgood i hi hi').2 z
   refine⟨g,fun p hp=> ?_⟩
   obtain⟨j,hj,rfl⟩:=mem_image.mp hp
   exact hg j hj
 obtain⟨s,hs,hc⟩:=Infinite.exists_superset_card_eq (Γ.image v) (m+1)
  (card_image_le.trans (by omega))
 have hin:Set.InjOn (fun x:L[X]=>ι x) s:=ht.injOn
 refine⟨_,nO2 hin hc,fun i hi z=> ?_⟩
 obtain⟨g,hg⟩:=nO9 (fun x:L[X]=>x) (hs (mem_image_of_mem v hi)) z
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨j,hj,rfl⟩:=mem_image.mp hp
 obtain⟨q,hq,hl⟩:=hg j hj
 exact⟨q,hq,le_trans hl (Nat.zero_le _)⟩
theorem rWF{d t u w:ℕ}(htd:t≤d)
  (hn:Function.Injective node)(hA:∀i∈Γ,178276≤(A i).card)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' gfj d t u w 0)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121239)*(d-t)+bd8.bd9.bec (d-t)+k*t:=by
 choose! A' hs hc using fun i hi=>exists_subset_card_eq (hA i hi)
 obtain⟨B,hB,huse⟩:=nOY (d-t) hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 refine⟨_,nPa (u:=u) (w:=w) htd hB,fun i hi z=> ?_⟩
 obtain⟨g,hg⟩:=huse i hi z
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_image₂.mp hp
 obtain⟨q,hq,h₀⟩:=hg a ha
 obtain⟨r,hr,h₁⟩:=nPi _ hb _ (hk i hi) z
 refine⟨q*r,?_,natDegree_mul_le.trans (Nat.add_le_add h₀ h₁)⟩
 rw[map_mul,hq,hr,←map_mul,mul_assoc]
end bd8.gfi.rRN
end
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000
noncomputable section
namespace bd8.gfi.rRN
open Polynomial Finset
open scoped Polynomial Classical
variable{L α:Type*} [Field L]
local notation "F" => dVZ L
local notation "U" => bdH L
local notation "ι" => algebraMap L[X] (dVZ L)
local notation "Y" => (MvPolynomial.X (0:Fin 4) : bdH L)
section LiftTail
variable{Γ:Finset α}{v:α→ L[X]}{k:ℕ}
private theorem rWK{t u w:ℕ}{p:U}:
  p∈nPj L t u w↔ ∃a b c:ℕ,a+b+c≤t∧b+2*c≤w∧c≤u ∧
   p=Y^a*MvPolynomial.X 1^b*MvPolynomial.X 2^c:=by
 constructor
 · intro hp
   obtain⟨⟨i,a,b,c⟩,hi,rfl⟩:=Finset.mem_image.mp hp
   obtain⟨hi,hd,hw,hc⟩:=gfN.mp hi
   change i≤t-t at hi
   have:i=0:=by omega
   subst i
   exact⟨a,b,c,hd,hw,hc,by simp[gf9]⟩
 rintro ⟨a,b,c,hd,hw,hc,rfl⟩
 exact Finset.mem_image.mpr ⟨(0,a,b,c),gfN.mpr
  ⟨Nat.zero_le _,hd,hw,hc⟩,by simp[gf9]⟩
private theorem rWL{t u w:ℕ}{p:U}:
  p∈nPj L t u w↔ ∃r∈Finset.range (w+1),
   ∃q∈nPj L (t-u) 0 r, ∃h∈nPj L (min t u) u (w-r),q*h=p:=by
 constructor
 · intro hp
   obtain⟨a,b,c,hd,hw,hc,rfl⟩:=rWK.mp hp
   let j:=min b (t-u)
   let i:=min a (t-u-j)
   have hj:j≤b:=min_le_left _ _
   have hi:i≤a:=min_le_left _ _
   have hs:i+j≤t-u:=by unfold i j;omega
   have hr:(a-i)+(b-j)+c≤ min t u:=by unfold i j;omega
   refine⟨j,Finset.mem_range.mpr (by omega),
    _,rWK.mpr ⟨i,j,0,by omega,by omega,le_rfl,rfl⟩,
    _,rWK.mpr ⟨a-i,b-j,c,hr,by omega,hc,rfl⟩,?_⟩
   conv_rhs=>rw[←Nat.add_sub_of_le hi,←Nat.add_sub_of_le hj]
   simp only[pow_add,pow_zero]
   ring
 rintro ⟨r,hr,q,hq,h,hh,rfl⟩
 obtain⟨a,b,c,hd,hw,hc,rfl⟩:=rWK.mp hq
 obtain⟨e,f,g,hD,hW,hg,rfl⟩:=rWK.mp hh
 have:=Finset.mem_range.mp hr
 exact rWK.mpr ⟨a+e,b+f,c+g,by omega,by omega,by omega,by
  simp only[pow_add];ring⟩
theorem rXi{t u w R:ℕ}{B:ℕ→Finset U}
  (hB:∀r:ℕ,Submodule.span F (B r:Set U) =
   Submodule.span F (nPj L (t-u) 0 r:Set U))
  (hk:∀i∈Γ,(v i).natDegree≤k)
  (huse:∀i∈Γ, ∀z:F, ∃g:L[X], ∀r:ℕ, ∀p∈B r, ∃q:L[X],
   jet (v i) z p=ι (g*q)∧q.natDegree≤R):
  ∃E:Finset U,Submodule.span F (E:Set U) =
   Submodule.span F (nPj L t u w:Set U) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈E, ∃q:L[X],
    jet (v i) z p=ι (g*q)∧q.natDegree≤R+k*min t u:=by
 let E:=(Finset.range (w+1)).biUnion fun r=>
  Finset.image₂ (· * ·) (B r) (nPj L (min t u) u (w-r))
 refine⟨E,?_,?_⟩
 · apply le_antisymm<;>apply Submodule.span_le.mpr
   · intro p hp
     obtain⟨r,hr,hm⟩:=Finset.mem_biUnion.mp hp
     obtain⟨q,hq,h,hh,rfl⟩:=Finset.mem_image₂.mp hm
     have hq':q∈Submodule.span F (nPj L (t-u) 0 r:Set U):=by
      rw[←hB r]
      exact Submodule.subset_span hq
     refine nPg _ _ ?_ _ hq'
     exact fun z hz=>Submodule.subset_span
      (rWL.mpr ⟨r,hr,z,hz,h,hh,rfl⟩)
   intro p hp
   obtain⟨r,hr,q,hq,h,hh,rfl⟩:=rWL.mp hp
   have hq':q∈Submodule.span F (B r:Set U):=by
    rw[hB r]
    exact Submodule.subset_span hq
   refine nPg _ _ ?_ _ hq'
   exact fun z hz=>Submodule.subset_span (Finset.mem_biUnion.mpr
    ⟨r,hr,Finset.mem_image₂.mpr ⟨z,hz,h,hh,rfl⟩⟩)
 intro i hi z
 obtain⟨g,hg⟩:=huse i hi z
 refine⟨g,?_⟩
 intro p hp
 obtain⟨r,_,hm⟩:=Finset.mem_biUnion.mp hp
 obtain⟨q,hq,h,hh,rfl⟩:=Finset.mem_image₂.mp hm
 obtain⟨a,ha,hd⟩:=hg r q hq
 obtain⟨b,hb,hD⟩:=nPi _ hh _ (hk i hi) z
 refine⟨a*b,?_,natDegree_mul_le.trans (Nat.add_le_add hd hD)⟩
 rw[map_mul,ha,hb,←map_mul,mul_assoc]
end LiftTail
section TwoRows
local notation "Z" => (MvPolynomial.X (1:Fin 4) : bdH L)
variable{β:Type*}{P v:β→ L[X]}{m r k:ℕ}
variable{s B T:Finset β}{i j:β}
def rXl(p a f:L[X])(b:Bool):L[X]:=
 if b then p*(f-a).derivative-p.derivative*(f-a) else p*(f-a)
def rXj(p a:L[X])(b:Bool):U:=
 if b then MvPolynomial.C (ι p)*(Z-MvPolynomial.C (ι a.derivative)) -
  MvPolynomial.C (ι p.derivative)*(Y-MvPolynomial.C (ι a))
 else MvPolynomial.C (ι p)*(Y-MvPolynomial.C (ι a))
def rX2(P v:β→ L[X])(B T:Finset β):U:=
 ∏j∈B,rXj (P j) (v j) (decide (j∈T))
def rYe(P v:β→ L[X])(B T:Finset β)(f:L[X]):L[X]:=
 ∏j∈B,rXl (P j) (v j) f (decide (j∈T))
theorem rXg(p a f:L[X])(z:F)(b:Bool):
  jet f z (rXj p a b)=ι (rXl p a f b):=by
 cases b<;>simp[jet,rXj,rXl]
theorem rXh(P v:β→ L[X])(B T:Finset β)(f:L[X])(z:F):
  jet f z (rX2 P v B T)=ι (rYe P v B T f):=by
 simp only[rX2,rYe,map_prod,rXg]
theorem rXm{p a f D:L[X]}(hp:D∣p)(hf:D∣f-a)(b:Bool):
  D^2∣rXl p a f b:=by
 obtain⟨p,rfl⟩:=hp
 obtain⟨q,hq⟩:=hf
 cases b
 · exact⟨p*q,by simp[rXl,hq];ring⟩
 exact⟨p*q.derivative-p.derivative*q,by simp[rXl,hq,derivative_mul];ring⟩
theorem rXn{p a f:L[X]}(hp:p.natDegree≤178276)
  (ha:a.natDegree≤k)(hf:f.natDegree≤k)(b:Bool):
  (rXl p a f b).natDegree≤k+178276:=by
 have h:=(natDegree_sub_le f a).trans (max_le hf ha)
 have hh:=natDegree_derivative_le (f-a)
 have hh':=natDegree_derivative_le p
 unfold rXl
 split
 · exact(natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 exact natDegree_mul_le.trans (by omega)
theorem rXp(p a:L[X])(b:Bool):rXl p a a b=0:=by
 simp[rXl]
theorem rYg(P v:β→ L[X])(B T:Finset β){a:β}(ha:a∈B):
  rYe P v B T (v a)=0:=prod_eq_zero ha (rXp _ _ _)
theorem rYf(P v:β→ L[X])(B T:Finset β)(f:L[X])
  {j:β}(hj:j∈B)(hj':j∈T):
  rXl (P j) (v j) f false*rYe P v B T f =
   rXl (P j) (v j) f true*rYe P v B (T.erase j) f:=by
 have h:(∏a∈B.erase j,rXl (P a) (v a) f (decide (a∈T))) =
   ∏a∈B.erase j,rXl (P a) (v a) f (decide (a∈T.erase j)):=by
  apply prod_congr rfl
  intro a ha
  simp[(mem_erase.mp ha).1]
 unfold rYe
 rw[←mul_prod_erase _ _ hj, ←mul_prod_erase B
  (fun a=>rXl (P a) (v a) f (decide (a∈T.erase j))) hj,h]
 simp[hj',mul_left_comm]
theorem rXo(hp:∀j∈s,P j≠0)(hv:Set.InjOn v (s:Set β))
  (hi:i∈s)(hj:j∈s.erase i):
  rXl (P j) (v j) (v i) false≠0:=by
 exact mul_ne_zero (hp j (mem_of_mem_erase hj))
  (sub_ne_zero.mpr (fun h=>(mem_erase.mp hj).1 (hv (mem_of_mem_erase hj) hi h.symm)))
theorem rX3(P v:β→ L[X])(hj:j∉B)(ht:T⊆B):
  rX2 P v (insert j B) T=rXj (P j) (v j) false*rX2 P v B T:=by
 have hn:j∉T:=fun h=>hj (ht h)
 simp[rX2,prod_insert hj,hn]
theorem rX4(P v:β→ L[X])(hj:j∉B)(ht:j∉T):
  rX2 P v (insert j B) (insert j T) =
   rXj (P j) (v j) true*rX2 P v B T:=by
 unfold rX2
 rw[prod_insert hj]
 simp only[mem_insert,eq_self_iff_true,true_or,decide_true]
 congr 1
 refine prod_congr rfl ?_
 intro a ha
 simp[show a≠j from fun e=>hj (e ▸ ha)]
def rXc(L:Type*)[Field L](m r:ℕ):=
 Submodule.span (dVZ L) (nPj L m 0 r:Set (bdH L))
theorem rXe{a b:ℕ}(hd:a+b≤ m)(hr:b≤r):
  (Y:U)^a*Z^b∈rXc L m r:=by
 exact Submodule.subset_span (Finset.mem_coe.mpr (rWK.mpr
  ⟨a,b,0,by omega,by omega,le_rfl,by simp⟩))
theorem rXd{p:U}:
  p∈nPj L m 0 r↔ ∃a b:ℕ,a+b≤ m∧b≤r∧p=Y^a*Z^b:=by
 rw[rWK]
 constructor
 · rintro ⟨a,b,c,hd,hr,hc,rfl⟩
   have h:c=0:=by omega
   exact⟨a,b,by omega,by omega,by simp[h]⟩
 rintro ⟨a,b,hd,hr,rfl⟩
 exact⟨a,b,0,by omega,by omega,le_rfl,by simp⟩
theorem rXf{a f:L[X]}{p:U}(hp:p∈rXc L m r)
  (b:Bool){t:ℕ}(hr:r≤t)(hr':b=true→ r+1≤t):
  p*rXj a f b∈rXc L (m+1) t:=by
 refine nPg (rXc L (m+1) t) _ ?_ p hp
 intro q hq
 obtain⟨i,j,hd,hj,rfl⟩:=rXd.mp hq
 let V:=rXc L (m+1) t
 have h₀:(Y:U)^i*Z^j∈V:=rXe (by omega) (by omega)
 have h₁:(Y:U)^i*Z^j*Y∈V:=by
  rw[mul_right_comm,←pow_succ]
  exact rXe (by omega) (by omega)
 have aux (c:F) (x:U) (hx:x∈V):MvPolynomial.C c*x∈V:=by
  rw[←MvPolynomial.smul_eq_C_mul]
  exact V.smul_mem _ hx
 have hY:(Y:U)^i*Z^j*(Y-MvPolynomial.C (ι f))∈V:=by
  rw[mul_sub,mul_comm _ (MvPolynomial.C _)]
  exact V.sub_mem h₁ (aux _ _ h₀)
 cases b
 · simp only[rXj,Bool.false_eq_true,ite_false]
   rw[mul_left_comm]
   exact aux _ _ hY
 have h₂:(Y:U)^i*Z^j*Z∈V:=by
  rw[mul_assoc,←pow_succ]
  exact rXe (by omega) (by have:=hr' rfl;omega)
 have hZ:(Y:U)^i*Z^j*(Z-MvPolynomial.C (ι f.derivative))∈V:=by
  rw[mul_sub,mul_comm _ (MvPolynomial.C _)]
  exact V.sub_mem h₂ (aux _ _ h₀)
 simp only[rXj,ite_true,mul_sub (Y^i*Z^j)]
 rw[mul_left_comm (Y^i*Z^j) (MvPolynomial.C (ι a)),
   mul_left_comm (Y^i*Z^j) (MvPolynomial.C (ι a.derivative))]
 exact V.sub_mem (aux _ _ hZ) (aux _ _ hY)
theorem rX5(P v:β→ L[X])(ht:T⊆B)(hr:T.card≤r):
  rX2 P v B T∈rXc L B.card r:=by
 induction B using Finset.induction_on generalizing T r with
 | empty=>
  simpa[rX2] using rXe (L:=L) (m:=0) (r:=r) (a:=0) (b:=0)
   (by omega) (by omega)
 | @insert j B hj ih=>
  rw[card_insert_of_notMem hj]
  by_cases h:j∈T
  · have ht':T.erase j⊆B:=by
     intro a ha
     exact(mem_insert.mp (ht (mem_of_mem_erase ha))).resolve_left (mem_erase.mp ha).1
    have hp:=ih ht' (le_refl _)
    rw[←insert_erase h,rX4 P v hj (notMem_erase j T),mul_comm]
    rw[←insert_erase h,card_insert_of_notMem (notMem_erase j T)] at hr
    exact rXf hp true (by omega) (fun _=>hr)
  have ht':T⊆B:=by
   intro a ha
   exact(mem_insert.mp (ht ha)).resolve_left (by rintro rfl;contradiction)
  rw[rX3 P v hj ht',mul_comm]
  exact rXf (ih ht' hr) false le_rfl (by simp)
theorem rX6(M:Submodule F U){x:U}{a:L[X]}(ha:a≠0)
  (h:MvPolynomial.C (ι a)*x∈M):x∈M:=by
 have hz:ι a≠0:=(map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr ha
 rw[←MvPolynomial.smul_eq_C_mul] at h
 simpa only[smul_smul,inv_mul_cancel₀ hz,one_smul] using M.smul_mem (ι a)⁻¹ h
theorem rYa(M:Submodule F U){x:U}(hx:x∈M)(a:L[X]):
  MvPolynomial.C (ι a)*x∈M:=by
 rw[←MvPolynomial.smul_eq_C_mul]
 exact M.smul_mem _ hx
theorem rX9(M:Submodule F U){p:U}{a b c d:L[X]}
  (ha:a≠0)(hc:c≠0)(hbd:b≠d)
  (hi:p*rXj a b false∈M)(hj:p*rXj c d false∈M):
  p∈M∧p*Y∈M∧(p*rXj a b true∈M→p*Z∈M):=by
 have u:p*Y-MvPolynomial.C (ι b)*p∈M:=by
  apply rX6 M ha
  convert hi using 1
  simp only[rXj,Bool.false_eq_true,ite_false]
  ring
 have v:p*Y-MvPolynomial.C (ι d)*p∈M:=by
  apply rX6 M hc
  convert hj using 1
  simp only[rXj,Bool.false_eq_true,ite_false]
  ring
 have h:p∈M:=by
  apply rX6 M (sub_ne_zero.mpr hbd)
  rw[map_sub,map_sub,sub_mul]
  convert M.sub_mem v u using 1
  abel
 have hy:p*Y∈M:=by
  simpa only[sub_add_cancel] using M.add_mem u (rYa M h b)
 refine⟨h,hy,fun hz=> ?_⟩
 apply rX6 M ha
 convert M.add_mem (M.add_mem hz (rYa M u a.derivative))
  (rYa M (rYa M h b.derivative) a) using 1
 simp only[rXj,ite_true]
 ring
theorem rX7(M:Submodule F U)(hv:Set.InjOn v (s:Set β))
  (hp:∀j∈s,P j≠0)(hs:s.card=m+1)
  {p:U}
  (h:∀B⊆s,B.card=m→ ∀T⊆B,T.card≤r→p*rX2 P v B T∈M)
  {a b:ℕ}(hd:a+b≤ m)(hb:b≤r):
  p*(Y^a*Z^b)∈M:=by
 induction m generalizing s p a b r with
 | zero=>
  have ha:a=0:=by omega
  have hb:b=0:=by omega
  simpa[ha,hb,rX2] using h ∅ (empty_subset _) rfl ∅ (empty_subset _) (by simp)
 | succ m ih=>
  have hh {j:β} (hj:j∈s) {a' b':ℕ} (hd':a'+b'≤ m) (hb':b'≤r):
    p*(Y^a'*Z^b')*rXj (P j) (v j) false∈M:=by
   rw[mul_right_comm]
   refine ih (s:=s.erase j) (hv.mono (erase_subset j s)) (fun q hq=>hp q (mem_of_mem_erase hq))
    (by rw[card_erase_of_mem hj,hs];omega) ?_ hd' hb'
   intro B hB hcard T hT hTcard
   have hjB:j∉B:=fun u=>notMem_erase j s (hB u)
   have hsub:=insert_subset hj (hB.trans (erase_subset j s))
   have z:=h _ hsub (by rw[card_insert_of_notMem hjB,hcard]) T
    (hT.trans (subset_insert ..)) hTcard
   rwa[rX3 P v hjB hT,←mul_assoc] at z
  have hz {j:β} (hj:j∈s) {a' b':ℕ} (hd':a'+b'≤ m) (hb':b'+1≤r):
    p*(Y^a'*Z^b')*rXj (P j) (v j) true∈M:=by
   rw[mul_right_comm]
   refine ih (s:=s.erase j) (r:=r-1) (hv.mono (erase_subset j s))
    (fun q hq=>hp q (mem_of_mem_erase hq))
    (by rw[card_erase_of_mem hj,hs];omega) ?_ hd' (by omega)
   intro B hB hcard T hT hTcard
   have hjB:j∉B:=fun u=>notMem_erase j s (hB u)
   have hjT:j∉T:=fun u=>hjB (hT u)
   have hsub:=insert_subset hj (hB.trans (erase_subset j s))
   have z:=h _ hsub (by rw[card_insert_of_notMem hjB,hcard]) _ (insert_subset_insert j hT)
    (by rw[card_insert_of_notMem hjT];omega)
   rwa[rX4 P v hjB hjT,←mul_assoc] at z
  obtain⟨i,hi⟩:=card_pos.mp (show 0<s.card by omega)
  obtain⟨j,hj,hij⟩:=exists_mem_ne (show 1<s.card by omega) i
  have hne:v i≠v j:=fun e=>hij (hv hi hj e).symm
  have combine {a' b':ℕ} (hd':a'+b'≤ m) (hb':b'≤r):=
   rX9 M (hp i hi) (hp j hj) hne (hh hi hd' hb') (hh hj hd' hb')
  cases b with
  | succ b=>
   rw[pow_succ,←mul_assoc (Y^a:U),←mul_assoc]
   exact(combine (show a+b≤ m by omega) (by omega)).2.2 (hz hi (by omega) hb)
  | zero=>
   cases a with
   | zero=>exact(combine (show 0+0≤ m by omega) hb).1
   | succ a=>
    rw[pow_succ,mul_right_comm (Y^a:U),←mul_assoc]
    exact(combine (show a+0≤ m by omega) hb).2.1
local notation "S₂" => (MvPolynomial.X (2:Fin 4) : bdH L)
def nR3(p a:L[X]):U:=
 (Y-MvPolynomial.C (ι a)) *
  (MvPolynomial.C (ι (p^2))*(S₂-MvPolynomial.C (ι (hasseDeriv 2 a))) -
   MvPolynomial.C (ι (p*p.derivative))*(Z-MvPolynomial.C (ι a.derivative)) +
   MvPolynomial.C (ι (p.derivative^2-p*hasseDeriv 2 p))*(Y-MvPolynomial.C (ι a)))
def rXw(P v:β→ L[X])(s A:Finset β)(i j:β)(T T':Finset β):U:=
 (∏l∈A,nR3 (P l) (v l)) *
  rX2 P v ((s \ A).erase i) T*rX2 P v ((s \ A).erase j) T'
def rXq(L:Type*)[Field L](m:ℕ):=
 Submodule.span (dVZ L) (nPj L (2*m) m (2*m):Set (bdH L))
/-- In the pair row the coefficient of the second derivative is the
first value row up to a scalar. The remaining terms use no second jet. -/
theorem rXO(M:Submodule F U)(r f:L[X]){p:U}
  (h₀:p∈M)(h₁:p*Y∈M)(h₂:p*Z∈M)
  (h₃:p*Y*Y∈M)(h₄:p*Y*Z∈M):
  p*nR3 r f∈M↔
   MvPolynomial.C (ι (r^2))*(p*S₂*(Y-MvPolynomial.C (ι f)))∈M:=by
 let q:=p*(Y-MvPolynomial.C (ι f))
 have hq:q∈M:=by
  unfold q
  rw[mul_sub,mul_comm p (MvPolynomial.C _)]
  exact M.sub_mem h₁ (rYa M h₀ f)
 have hr:q*(Y-MvPolynomial.C (ι f))∈M:=by
  have hy:q*Y∈M:=by
   unfold q
   rw[mul_right_comm,mul_sub,mul_comm _ (MvPolynomial.C _)]
   exact M.sub_mem h₃ (rYa M h₁ f)
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem hy (rYa M hq f)
 have ht:q*(Z-MvPolynomial.C (ι f.derivative))∈M:=by
  have hz:q*Z∈M:=by
   unfold q
   rw[mul_right_comm,mul_sub,mul_comm _ (MvPolynomial.C _)]
   exact M.sub_mem (by rwa[mul_right_comm]) (rYa M h₂ f)
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem hz (rYa M hq f.derivative)
 have eq:p*nR3 r f =
   MvPolynomial.C (ι (r^2))*(p*S₂*(Y-MvPolynomial.C (ι f))) +
   (MvPolynomial.C (ι (r.derivative^2-r*hasseDeriv 2 r)) *
     (q*(Y-MvPolynomial.C (ι f))) -
    MvPolynomial.C (ι (r*r.derivative))*(q*(Z-MvPolynomial.C (ι f.derivative))) -
    MvPolynomial.C (ι (r^2))*(MvPolynomial.C (ι (hasseDeriv 2 f))*q)):=by
  unfold nR3 q
  ring
 rw[eq]
 exact M.add_mem_iff_left (M.sub_mem (M.sub_mem (rYa _ hr _) (rYa _ ht _))
   (rYa _ (rYa _ hq _) _))
def rXr(L:Type*)[Field L](a b c:ℕ):bdH L:=
 MvPolynomial.X (0:Fin 4)^a*MvPolynomial.X (1:Fin 4)^b*MvPolynomial.X (2:Fin 4)^c
theorem rXu(a b c:ℕ):rXr L a b c*Y=rXr L (a+1) b c:=by
 unfold rXr
 rw[pow_succ];ring
theorem rXv(a b c:ℕ):rXr L a b c*Z=rXr L a (b+1) c:=by
 unfold rXr
 rw[pow_succ];ring
theorem rXt(a b c:ℕ):rXr L a b c*S₂=rXr L a b (c+1):=by
 unfold rXr
 rw[pow_succ,mul_assoc]
theorem rXs{a b c:ℕ}(ha:a+b+c≤2*m)(hb:b+2*c≤2*m)
  (hc:c≤ m):rXr L a b c∈rXq L m:=
 Submodule.subset_span (mem_coe.mpr (rWK.mpr ⟨a,b,c,ha,hb,hc,rfl⟩))
theorem rXA(d f:L[X]){p:U}(h:p∈rXq L m):
  p*nR3 d f∈rXq L (m+1):=by
 refine nPg _ _ ?_ _ h
 intro x hx
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=rWK.mp hx
 change rXr L a b c*nR3 d f∈rXq L (m+1)
 have gen {u v e:ℕ} (ha:u+v+e≤2*(m+1)) (hb:v+2*e≤2*(m+1))
   (he:e≤ m+1):=rXs (L:=L) ha hb he
 apply(rXO (rXq L (m+1)) d f (p:=rXr L a b c) (gen (by omega) (by omega) (by omega))
  (by rw[rXu];exact gen (by omega) (by omega) (by omega))
  (by rw[rXv];exact gen (by omega) (by omega) (by omega))
  (by rw[rXu,rXu];exact gen (by omega) (by omega) (by omega))
  (by rw[rXu,rXv];exact gen (by omega) (by omega) (by omega))).mpr
 apply rYa
 rw[mul_sub,mul_comm _ (MvPolynomial.C _),rXt,rXu]
 exact(rXq _ _).sub_mem (gen (by omega) (by omega) (by omega))
  (rYa _ (gen (by omega) (by omega) (by omega)) _)
theorem rXG(P v:β→ L[X])(hs:s.card=m+1)(hi:i∈s)
  (T:Finset β):rX2 P v (s.erase i) T∈rXc L m m:=by
 have e:(s.erase i).card=m:=by rw[card_erase_of_mem hi,hs];omega
 have eq:rX2 P v (s.erase i) T=rX2 P v (s.erase i) (T ∩ s.erase i):=by
  apply prod_congr rfl
  intro j hj
  simp[hj]
 rw[eq]
 have h:=rX5 P v (show T ∩ s.erase i⊆s.erase i from inter_subset_right)
  (card_le_card inter_subset_right)
 rwa[e] at h
theorem rXH{p q:U}(hp:p∈rXc L m m)(hq:q∈rXc L m m):
  p*q∈rXq L m:=by
 refine nPg _ _ ?_ _ hp
 intro x hx
 obtain⟨a,b,hd,_,rfl⟩:=rXd.mp hx
 rw[mul_comm]
 refine nPg _ _ ?_ _ hq
 intro y hy
 obtain⟨a',b',hd',_,rfl⟩:=rXd.mp hy
 rw[mul_mul_mul_comm,←pow_add,←pow_add]
 simpa only[rXr,pow_zero,mul_one] using
  rXs (L:=L) (a:=a'+a) (b:=b'+b) (c:=0) (m:=m) (by omega) (by omega) (by omega)
theorem rXP(s A:Finset β)(i:β):
  s \ insert i A=(s.erase i) \ A:=by
 ext j
 simp only[mem_sdiff,mem_insert,mem_erase]
 tauto
theorem rXM(P v:β→ L[X]){A:Finset β}{l:β}(hl:l∉A)
  (i j:β)(T T':Finset β):
  rXw P v s (insert l A) i j T T' =
   nR3 (P l) (v l)*rXw P v (s.erase l) A i j T T':=by
 simp only[rXw,prod_insert hl,rXP,mul_assoc]
theorem rXy(P v:β→ L[X])(hs:s.card=m+1){A:Finset β}
  (ha:A⊆s)(hi:i∈s \ A)(hj:j∈s \ A)(T T':Finset β):
  rXw P v s A i j T T'∈rXq L m:=by
 induction A using Finset.induction_on generalizing s m with
 | empty=>
  rw[sdiff_empty] at hi hj
  simpa[rXw] using rXH (rXG P v hs hi T)
   (rXG P v hs hj T')
 | @insert l A hl ih=>
  obtain⟨hl',ha⟩:=insert_subset_iff.mp ha
  rw[rXP] at hi hj
  have hsub:A⊆s.erase l:=fun j hj=>
   mem_erase.mpr ⟨fun e=>hl (e ▸ hj),ha hj⟩
  have he:(s.erase l).card=m:=by rw[card_erase_of_mem hl',hs];omega
  have hm:=card_pos.mpr (show(s.erase l).Nonempty from ⟨i,(mem_sdiff.mp hi).1⟩)
  cases m with
  | zero=>omega
  | succ m=>
   rw[rXM P v hl,mul_comm]
   exact rXA _ _ (ih he hsub hi hj)
theorem rX8(M:Submodule F U)(hv:Set.InjOn v (s:Set β))
  (hp:∀j∈s,P j≠0)(hs:s.card=m+1)
  {p:U}(h:∀i∈s, ∀T:Finset β,p*rX2 P v (s.erase i) T∈M)
  {a b:ℕ}(hd:a+b≤ m):p*(Y^a*Z^b)∈M:=by
 refine rX7 M hv hp hs (r:=b) ?_ hd le_rfl
 intro B hB hc T ht hr
 have he:∃i∈s,i∉B:=by
  by_contra! hn
  have hsub:s⊆B:=fun i hi=>hn i hi
  have:=card_le_card hsub
  omega
 obtain⟨i,hi,hn⟩:=he
 have eq:B=s.erase i:=by
  refine eq_of_subset_of_card_le ?_ (by rw[card_erase_of_mem hi,hs,hc];omega)
  exact fun j hj=>mem_erase.mpr ⟨fun e=>hn (e ▸ hj),hB hj⟩
 subst B
 exact h i hi T
theorem rXL(M:Submodule F U)(hv:Set.InjOn v (s:Set β))
  (hp:∀j∈s,P j≠0)(hs:s.card=m+1)
  {p:U}
  (h:∀A⊆s, ∀i∈s \ A, ∀j∈s \ A, ∀T T':Finset β,p*rXw P v s A i j T T'∈M)
  {a b:ℕ}(hd:a+b≤2*m):
  p*rXr L a b 0∈M:=by
 let i:=min a m
 let j:=min b (m-i)
 have hi:i≤a:=min_le_left _ _
 have hj:j≤b:=min_le_left _ _
 have h₁:i+j≤ m:=by unfold j i;omega
 have h₂:a-i+(b-j)≤ m:=by unfold j i;omega
 have eq:rXr L a b 0=(Y^i*Z^j)*(Y^(a-i)*Z^(b-j)):=by
  unfold rXr
  rw[pow_zero,mul_one,mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]
 rw[eq,←mul_assoc]
 refine rX8 M hv hp hs ?_ h₂
 intro l hl T
 rw[mul_right_comm]
 refine rX8 M hv hp hs ?_ h₁
 intro k hk T'
 simpa only[rXw,prod_empty,one_mul,sdiff_empty,mul_assoc] using
  h ∅ (empty_subset _) l (by simpa using hl) k (by simpa using hk) T T'
theorem rXK(M:Submodule F U)(hv:Set.InjOn v (s:Set β))
  (hp:∀j∈s,P j≠0)(hs:s.card=m+1)
  {p:U}
  (h:∀A⊆s, ∀i∈s \ A, ∀j∈s \ A, ∀T T':Finset β,p*rXw P v s A i j T T'∈M)
  {a b c:ℕ}(ha:a+b+c≤2*m)(hb:b+2*c≤2*m)(hc:c≤ m):
  p*rXr L a b c∈M:=by
 induction c generalizing s p a b m with
 | zero=>exact rXL M hv hp hs h (by omega)
 | succ c ih=>
  cases m with
  | zero=>omega
  | succ m=>
   let u:=a-1
   let q:=p*rXr L u b c
   have hu:u+b+c≤2*m:=by unfold u;omega
   have h₀:q∈M:=ih hv hp hs h (by omega) (by omega) (by omega)
   have h₁:q*Y∈M:=by
    unfold q
    rw[mul_assoc p,rXu]
    exact ih hv hp hs h (by omega) (by omega) (by omega)
   have h₂:q*Z∈M:=by
    unfold q
    rw[mul_assoc p,rXv]
    exact ih hv hp hs h (by omega) (by omega) (by omega)
   have h₃:q*Y*Y∈M:=by
    unfold q
    rw[mul_assoc p,rXu,mul_assoc,rXu]
    exact ih hv hp hs h (by omega) (by omega) (by omega)
   have h₄:q*Y*Z∈M:=by
    unfold q
    rw[mul_assoc p,rXu,mul_assoc,rXv]
    exact ih hv hp hs h (by omega) (by omega) (by omega)
   have part {l:β} (hl:l∈s):q*S₂*rXj 1 (v l) false∈M:=by
    simp only[rXj,Bool.false_eq_true,ite_false,map_one,one_mul]
    apply rX6 M (pow_ne_zero 2 (hp _ hl))
    apply(rXO M (P l) (v l) h₀ h₁ h₂ h₃ h₄).mp
    unfold q
    rw[mul_right_comm]
    refine ih (s:=s.erase l) (hv.mono (erase_subset l s))
     (fun i hi=>hp i (mem_of_mem_erase hi))
     (by rw[card_erase_of_mem hl,hs];omega) ?_ hu (by omega) (by omega)
    intro A ha' i hi j hj T T'
    have hn:l∉A:=fun t=>notMem_erase l s (ha' t)
    have he:=h (insert l A) (insert_subset hl (ha'.trans (erase_subset l s)))
     i (by rwa[rXP]) j (by rwa[rXP]) T T'
    rwa[rXM P v hn,←mul_assoc] at he
   obtain⟨i,hi⟩:=card_pos.mp (show 0<s.card by omega)
   obtain⟨j,hj,hij⟩:=exists_mem_ne (show 1<s.card by omega) i
   have hne:v i≠v j:=fun e=>hij (hv hi hj e).symm
   have hr:=rX9 M one_ne_zero one_ne_zero hne (part hi) (part hj)
   by_cases hpos:a=0
   · have he:u=a:=by unfold u;omega
     have hz:=hr.1
     unfold q at hz
     rwa[mul_assoc p,rXt,he] at hz
   have he:u+1=a:=by unfold u;omega
   have hz:=hr.2.1
   unfold q at hz
   rwa[mul_assoc p,rXt,mul_assoc,rXu,he] at hz
theorem rXJ(M:Submodule F U)
  (hv:Set.InjOn v (s:Set β))(hp:∀j∈s,P j≠0)
  (hs:s.card=m+1)
  (h:∀A⊆s, ∀i∈s \ A, ∀j∈s \ A, ∀T T':Finset β,rXw P v s A i j T T'∈M):
  (nPj L (2*m) m (2*m):Set U)⊆M:=by
 intro p hp'
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=rWK.mp hp'
 have g:=rXK M hv hp hs (p:=1)
  (fun A hA i hi j hj T T'=>by simpa only[one_mul] using h A hA i hi j hj T T') ha hb hc
 rw[one_mul] at g
 exact g
def rXR(p a f:L[X]):L[X]:=
 (f-a)*(p^2*hasseDeriv 2 (f-a)-(p*p.derivative)*(f-a).derivative +
  (p.derivative^2-p*hasseDeriv 2 p)*(f-a))
theorem rXz(p a f:L[X])(z:F):
  jet f z (nR3 p a)=ι (rXR p a f):=by
 simp[jet,nR3,rXR]
theorem rXU(p a:L[X]):rXR p a a=0:=by
 simp[rXR]
theorem rXS{p a f D:L[X]}(hp:D∣p)(hf:D∣f-a):
  D^4∣rXR p a f:=by
 have hm (b c:L[X]):hasseDeriv 2 (b*c) =
   b*hasseDeriv 2 c+b.derivative*c.derivative+hasseDeriv 2 b*c:=by
  rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only[sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,
   hasseDeriv_zero,hasseDeriv_one,LinearMap.id_apply]
 obtain⟨p,rfl⟩:=hp
 obtain⟨u,hu⟩:=hf
 refine⟨u*(p^2*hasseDeriv 2 u-p*p.derivative*u.derivative +
  (p.derivative^2-p*hasseDeriv 2 p)*u),?_⟩
 simp only[rXR,hu,hm,derivative_mul]
 ring
theorem rXT{p a f:L[X]}(hp:p.natDegree≤178276)
  (ha:a.natDegree≤k)(hf:f.natDegree≤k):
  (rXR p a f).natDegree≤2*(k+178276):=by
 have h₀:=(natDegree_sub_le f a).trans (max_le hf ha)
 have h₁:=natDegree_derivative_le (f-a)
 have h₂:=natDegree_hasseDeriv_le (f-a) 2
 have g₁:=natDegree_derivative_le p
 have g₂:=natDegree_hasseDeriv_le p 2
 have h₃:(p^2).natDegree≤356552:=by rw[natDegree_pow];omega
 have g₃:(p.derivative^2).natDegree≤356552:=by rw[natDegree_pow];omega
 have g₄:(p*p.derivative).natDegree≤356552:=natDegree_mul_le.trans (by omega)
 have g₅:(p.derivative^2-p*hasseDeriv 2 p).natDegree≤356552:=
  (natDegree_sub_le ..).trans (max_le g₃ (natDegree_mul_le.trans (by omega)))
 refine natDegree_mul_le.trans ?_
 have h₄:(p^2*hasseDeriv 2 (f-a)-(p*p.derivative)*(f-a).derivative +
   (p.derivative^2-p*hasseDeriv 2 p)*(f-a)).natDegree≤356552+k:=by
  refine(natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)
  all_goals exact natDegree_mul_le.trans (by omega)
 omega
def rXB(P v:β→ L[X])(s A:Finset β)(i j:β)(T T':Finset β)(f:L[X]):L[X]:=
 (∏l∈A,rXR (P l) (v l) f) *
  rYe P v ((s \ A).erase i) T f*rYe P v ((s \ A).erase j) T' f
theorem rXx(P v:β→ L[X])(s A:Finset β)(i j:β)(T T':Finset β)
  (f:L[X])(z:F):
  jet f z (rXw P v s A i j T T')=ι (rXB P v s A i j T T' f):=by
 simp only[rXw,rXB,map_prod,map_mul,rXz,rXh]
theorem rXE{A:Finset β}{a:β}(ha:a∈s)(hne:a≠i∨a≠j)
  (P v:β→ L[X])(T T':Finset β):
  rXB P v s A i j T T' (v a)=0:=by
 unfold rXB
 by_cases h:a∈A
 · rw[prod_eq_zero h (rXU _ _),zero_mul,zero_mul]
 have hu:=mem_sdiff.mpr ⟨ha,h⟩
 rcases hne with hi|hj
 · rw[rYg _ _ _ _ (mem_erase.mpr ⟨hi,hu⟩),mul_zero,zero_mul]
 rw[rYg _ _ _ _ (mem_erase.mpr ⟨hj,hu⟩),mul_zero]
theorem rXC{A:Finset β}{f D:L[X]}{b:β→ L[X]}
  (ha:A⊆s)(hi:i∈s \ A)(hj:j∈s \ A)
  (h₀:∀l∈s,b l∣D)(h₁:∀l∈s,b l∣P l)
  (h₂:∀l∈s,b l∣f-v l)(T T':Finset β):
  (∏l∈s,b l)^4∣D^4*rXB P v s A i j T T' f:=by
 have hs {l:β} (hl:l∈s \ A):=(mem_sdiff.mp hl).1
 have hc {a:β} (h:a∈s \ A) (R:Finset β):
   (∏l∈s \ A,b l)^2∣D^2*rYe P v ((s \ A).erase a) R f:=by
  unfold rYe
  rw[←mul_prod_erase _ b h,mul_pow,←Finset.prod_pow]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (h₀ a (hs h)) 2)
   (prod_dvd_prod_of_dvd _ _ fun l hl=>rXm (h₁ l (hs (mem_of_mem_erase hl)))
    (h₂ l (hs (mem_of_mem_erase hl))) _)
 have hd:(∏l∈A,b l)^4∣ ∏l∈A,rXR (P l) (v l) f:=by
  rw[←Finset.prod_pow]
  exact prod_dvd_prod_of_dvd _ _ fun l hl=>rXS (h₁ l (ha hl)) (h₂ l (ha hl))
 have h:=mul_dvd_mul (mul_dvd_mul (hc hi T) (hc hj T')) hd
 refine dvd_trans ?_ (dvd_trans h ?_)
 · rw[←prod_sdiff ha,mul_pow,show(4:ℕ)=2+2 from rfl,pow_add]
 unfold rXB
 exact dvd_of_eq (by ring)
theorem rXD{A:Finset β}{f:L[X]}(ha:A⊆s)
  (hi:i∈s \ A)(hj:j∈s \ A)(hc:s.card=m+1)
  (hp:∀l∈s,(P l).natDegree≤178276)(hv:∀l∈s,(v l).natDegree≤k)
  (hf:f.natDegree≤k)(T T':Finset β):
  (rXB P v s A i j T T' f).natDegree≤2*m*(k+178276):=by
 have hs {l:β} (hl:l∈s \ A):=(mem_sdiff.mp hl).1
 have he {a:β} (hu:a∈s \ A) (R:Finset β):
   (rYe P v ((s \ A).erase a) R f).natDegree≤(m-A.card)*(k+178276):=by
  unfold rYe
  apply(natDegree_prod_le _ _).trans
  have h:=sum_le_card_nsmul ((s \ A).erase a)
   (fun l=>(rXl (P l) (v l) f (decide (l∈R))).natDegree)
   (k+178276) (fun l hl=>rXn (hp l (hs (mem_of_mem_erase hl)))
    (hv l (hs (mem_of_mem_erase hl))) hf _)
  rwa[card_erase_of_mem hu,card_sdiff_of_subset ha,hc,
   show m+1-A.card-1=m-A.card by omega,smul_eq_mul] at h
 have hd:(∏l∈A,rXR (P l) (v l) f).natDegree≤A.card*(2*(k+178276)):=by
  apply(natDegree_prod_le _ _).trans
  simpa only[smul_eq_mul] using sum_le_card_nsmul A
   (fun l=>(rXR (P l) (v l) f).natDegree)
   (2*(k+178276)) (fun l hl=>rXT (hp l (ha hl)) (hv l (ha hl)) hf)
 have hu:0<(s \ A).card:=card_pos.mpr ⟨i,hi⟩
 rw[card_sdiff_of_subset ha,hc] at hu
 refine natDegree_mul_le.trans ((Nat.add_le_add
  (natDegree_mul_le.trans (Nat.add_le_add hd (he hi T))) (he hj T')).trans ?_)
 have heq:A.card+(m-A.card)=m:=by omega
 nlinarith only[congrArg (fun n=>n*(k+178276)) heq]
/-- The first and third coefficients obtained after clearing denominators in h/P. -/
def rX0(a:L[X]):U:=Y-MvPolynomial.C (ι a)
def rW9(p a:L[X]):U:=
 MvPolynomial.C (ι (p^2))*(S₂-MvPolynomial.C (ι (hasseDeriv 2 a))) -
  MvPolynomial.C (ι (p*p.derivative))*(Z-MvPolynomial.C (ι a.derivative)) +
  MvPolynomial.C (ι (p.derivative^2-p*hasseDeriv 2 p))*(Y-MvPolynomial.C (ι a))
theorem rXa(M:Submodule F U)(p a:L[X]){q:U}
  (h₀:q∈M)(h₁:q*Y∈M)(h₂:q*Z∈M):
  q*rW9 p a∈M↔MvPolynomial.C (ι (p^2))*(q*S₂)∈M:=by
 have hy:q*(Y-MvPolynomial.C (ι a))∈M:=by
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem h₁ (rYa M h₀ _)
 have hz:q*(Z-MvPolynomial.C (ι a.derivative))∈M:=by
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem h₂ (rYa M h₀ _)
 have he:q*rW9 p a =
   MvPolynomial.C (ι (p^2))*(q*S₂) +
   (MvPolynomial.C (ι (p.derivative^2-p*hasseDeriv 2 p)) *
     (q*(Y-MvPolynomial.C (ι a))) -
    MvPolynomial.C (ι (p*p.derivative))*(q*(Z-MvPolynomial.C (ι a.derivative))) -
    MvPolynomial.C (ι (p^2))*(MvPolynomial.C (ι (hasseDeriv 2 a))*q)):=by
  unfold rW9
  ring
 rw[he]
 exact M.add_mem_iff_left (M.sub_mem (M.sub_mem (rYa _ hy _) (rYa _ hz _))
   (rYa _ (rYa _ h₀ _) _))
theorem rXk(M:Submodule F U)(p a:L[X]){q:U}
  (h₀:q∈M)(h₁:q*Y∈M)(h₂:q*Z∈M)(b:Bool):
  q*rXj p a b∈M:=by
 have hy:q*(Y-MvPolynomial.C (ι a))∈M:=by
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem h₁ (rYa M h₀ _)
 have hz:q*(Z-MvPolynomial.C (ι a.derivative))∈M:=by
  rw[mul_sub,mul_comm q (MvPolynomial.C _)]
  exact M.sub_mem h₂ (rYa M h₀ _)
 cases b
 · convert rYa M hy p using 1
   simp only[rXj,Bool.false_eq_true,ite_false]
   ring
 convert M.sub_mem (rYa M hz p) (rYa M hy p.derivative) using 1
 simp only[rXj,ite_true]
 ring
/-- A product at one centre is generated by its value representative and
products meeting a second centre. All scalar operations here are in the span. -/
theorem rW8(M:Submodule F U){q:U}{p a r b:L[X]}
  (hp:p≠0)(hr:r≠0)(hab:a≠b)
  (h₀:q*rXj p a false*rXj p a false∈M)
  (h₂:∀u v:Bool,q*rXj p a u*rXj r b v∈M)
  (h₃:q*rX0 a*rW9 r b∈M):
  (∀u v:Bool,q*rXj p a u*rXj p a v∈M)∧q*nR3 p a∈M:=by
 have aux {u:Bool} (h:q*rXj p a u*rXj p a false∈M):=
  rX9 M hr hp hab.symm (h₂ u false) h
 obtain⟨ht,hY,hZ⟩:=aux h₀
 have hd (u:Bool):q*rXj p a u*rXj p a false∈M:=by
  rw[mul_right_comm]
  exact rXk M _ _ ht hY (hZ (h₂ false true)) u
 constructor
 · intro u v
   obtain⟨hx,hy,hz⟩:=aux (hd u)
   exact rXk M _ _ hx hy (hz (h₂ u true)) v
 let t:=q*rX0 a
 have eq:MvPolynomial.C (ι p)*t=q*rXj p a false:=by
  simp only[t,rX0,rXj,Bool.false_eq_true,ite_false]
  ring
 have h₄:t∈M:=rX6 M hp (eq.symm ▸ ht)
 have h₅:t*Y∈M:=rX6 M hp (by rw[←mul_assoc,eq];exact hY)
 have h₆:t*Z∈M:=rX6 M hp (by rw[←mul_assoc,eq];exact hZ (h₂ false true))
 have h₇:=rX6 M (pow_ne_zero 2 hr) ((rXa M r b h₄ h₅ h₆).mp h₃)
 change q*(rX0 a*rW9 p a)∈M
 rw[←mul_assoc]
 exact(rXa M p a h₄ h₅ h₆).mpr (rYa M h₇ _)
theorem rW6(p a:L[X])(b:Bool):
  rXj p a b∈rXc L 1 1:=by
 have h:=rXk (rXc L 1 1) p a (q:=1)
  (by simpa using (rXe (L:=L) (m:=1) (r:=1) (a:=0) (b:=0) Dp Dp))
  (by simpa using (rXe (L:=L) (m:=1) (r:=1) (a:=1) (b:=0) Dp Dp))
  (by simpa using (rXe (L:=L) (m:=1) (r:=1) (a:=0) (b:=1) Dp Dp)) b
 rwa[one_mul] at h
theorem rW4(a r b:L[X]):rX0 a*rW9 r b∈rXq L 1:=by
 have gen {i j k:ℕ} (h:i+j+k≤2) (h':j+2*k≤2):
   rXr L i j k∈rXq L 1:=
  rXs h h' (by omega)
 have hm {i j k:ℕ} (h:i+j+k≤1) (h':j+2*k≤2):
   rX0 a*rXr L i j k∈rXq L 1:=by
  rw[rX0,sub_mul,mul_comm (Y:U),rXu]
  exact(rXq L 1).sub_mem (gen (by omega) h') (rYa _ (gen (by omega) h') _)
 apply(rXa _ _ _
  (by simpa[rXr] using hm (i:=0) (j:=0) (k:=0) Dp Dp)
  (by simpa[rXr] using hm (i:=1) (j:=0) (k:=0) Dp Dp)
  (by simpa[rXr] using hm (i:=0) (j:=1) (k:=0) Dp Dp)).mpr
 apply rYa
 simpa[rXr] using hm (i:=0) (j:=0) (k:=1) Dp Dp
theorem rW5{p q:U}(hp:p∈rXq L m)(hq:q∈rXq L 1):
  p*q∈rXq L (m+1):=by
 refine nPg _ _ ?_ _ hp
 intro x hx
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=rWK.mp hx
 rw[mul_comm]
 refine nPg _ _ ?_ _ hq
 intro y hy
 obtain⟨e,f,g,he,hf,hg,rfl⟩:=rWK.mp hy
 refine Submodule.subset_span (rWK.mpr
  ⟨e+a,f+b,g+c,by omega,by omega,by omega,by simp only[pow_add];ring⟩)
theorem rXb{D p a f:L[X]}(hp:D∣p)(hf:D∣f-a):
  D^3∣p^2*hasseDeriv 2 (f-a)-p*p.derivative*(f-a).derivative +
   (p.derivative^2-p*hasseDeriv 2 p)*(f-a):=by
 have hm (b c:L[X]):hasseDeriv 2 (b*c) =
   b*hasseDeriv 2 c+b.derivative*c.derivative+hasseDeriv 2 b*c:=by
  rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only[sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,
   hasseDeriv_zero,hasseDeriv_one,LinearMap.id_apply]
 obtain⟨p,rfl⟩:=hp
 obtain⟨u,hu⟩:=hf
 refine⟨p^2*hasseDeriv 2 u-p*p.derivative*u.derivative +
  (p.derivative^2-p*hasseDeriv 2 p)*u,?_⟩
 simp only[hu,hm,derivative_mul]
 ring
/-- Multiplicity one at the first centre and three at the second, or two at each. -/
def rWR(p a r b:L[X]):Option (Bool×Bool)→U
 | none=>rX0 a*rW9 r b
 | some (u,v)=>rXj p a u*rXj r b v
def rWX(p a r b f:L[X]):Option (Bool×Bool)→ L[X]
 | none=>(f-a)*(r^2*hasseDeriv 2 (f-b)-r*r.derivative*(f-b).derivative +
  (r.derivative^2-r*hasseDeriv 2 r)*(f-b))
 | some (u,v)=>rXl p a f u*rXl r b f v
theorem rWT(p a r b f:L[X])(z:F)(t:Option (Bool×Bool)):
  jet f z (rWR p a r b t)=ι (rWX p a r b f t):=by
 rcases t with _|⟨u,v⟩
 · simp[jet,rWR,rWX,rW9,rX0]
 simp only[rWR,rWX,map_mul,rXg]
theorem rWS(p a r b:L[X])(t:Option (Bool×Bool)):
  rWR p a r b t∈rXq L 1:=by
 rcases t with _|⟨u,v⟩
 · exact rW4 a r b
 exact rXH (rW6 _ _ _) (rW6 _ _ _)
theorem rW1(p a r b:L[X])(t:Option (Bool×Bool)):
  rWX p a r b a t=0:=by
 rcases t with _|⟨u,v⟩<;>simp[rWX,rXp]
theorem rW2(p a r b:L[X])(t:Option (Bool×Bool)):
  rWX p a r b b t=0:=by
 rcases t with _|⟨u,v⟩<;>simp[rWX,rXp]
theorem rW0{p a r b f:L[X]}
  (hp:p.natDegree≤178276)(ha:a.natDegree≤k)
  (hr:r.natDegree≤178276)(hb:b.natDegree≤k)(hf:f.natDegree≤k)
  (t:Option (Bool×Bool)):
  (rWX p a r b f t).natDegree≤2*(k+178276):=by
 rcases t with _|⟨u,v⟩
 · have h₀:=(natDegree_sub_le f b).trans (max_le hf hb)
   have h₁:=natDegree_derivative_le (f-b)
   have h₂:=natDegree_hasseDeriv_le (f-b) 2
   have g₁:=natDegree_derivative_le r
   have g₂:=natDegree_hasseDeriv_le r 2
   have h₃:(r^2).natDegree≤356552:=by rw[natDegree_pow];omega
   have g₃:(r.derivative^2).natDegree≤356552:=by rw[natDegree_pow];omega
   have g₄:(r*r.derivative).natDegree≤356552:=natDegree_mul_le.trans (by omega)
   have g₅:(r.derivative^2-r*hasseDeriv 2 r).natDegree≤356552:=
    (natDegree_sub_le ..).trans (max_le g₃ (natDegree_mul_le.trans (by omega)))
   have h₄:(r^2*hasseDeriv 2 (f-b)-r*r.derivative*(f-b).derivative +
     (r.derivative^2-r*hasseDeriv 2 r)*(f-b)).natDegree≤356552+k:=by
    refine(natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_)
    all_goals exact natDegree_mul_le.trans (by omega)
   rw[rWX]
   have h₅:=(natDegree_sub_le f a).trans (max_le hf ha)
   exact natDegree_mul_le.trans (by omega)
 rw[rWX,two_mul]
 exact natDegree_mul_le.trans (Nat.add_le_add
  (rXn hp ha hf u) (rXn hr hb hf v))
theorem rWZ{D p a f:L[X]}(hp:D∣p)(ha:D∣f-a)
  (t:Option (Bool×Bool)):D^4∣rWX p a p a f t:=by
 rcases t with _|⟨u,v⟩
 · exact rXS hp ha
 rw[rWX,show(4:ℕ)=2+2 from rfl,pow_add]
 exact mul_dvd_mul (rXm hp ha u) (rXm hp ha v)
theorem rWY{B D V p a r b f:L[X]}(hp:B∣p)(ha:B∣f-a)
  (hr:V∣r)(hb:V∣f-b)(h₀:B∣D)(h₁:V∣D)
  (t:Option (Bool×Bool)):(B*V)^4∣D^4*rWX p a r b f t:=by
 rcases t with _|⟨u,v⟩
 · have he:=mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₀ 3) h₁)
    (mul_dvd_mul ha (rXb hr hb))
   rw[rWX,show(B*V)^4=(B^3*V)*(B*V^3) by ring,show D^4=D^3*D by ring]
   exact he
 have he:=mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₀ 2) (pow_dvd_pow_of_dvd h₁ 2))
  (mul_dvd_mul (rXm hp ha u) (rXm hr hb v))
 rw[rWX,show(B*V)^4=(B^2*V^2)*(B^2*V^2) by ring,show D^4=D^2*D^2 by ring]
 exact he
def rXV(P v:β→ L[X])(B:Finset β)(u:β→Option (Bool×Bool)):U:=
 ∏l∈B,rWR (P l) (v l) (P l) (v l) (u l)
theorem rXW(P v:β→ L[X])(B:Finset β)(u:β→Option (Bool×Bool)):
  rXV P v B u∈rXq L B.card:=by
 induction B using Finset.induction_on with
 | empty=>
  simpa[rXr,rXV] using
   (rXs (L:=L) (m:=0) (a:=0) (b:=0) (c:=0) Dp Dp Dp)
 | @insert l B hl ih=>
  rw[rXV,prod_insert hl,mul_comm,card_insert_of_notMem hl]
  exact rW5 ih (rWS _ _ _ _ _)
theorem rXX(P v:β→ L[X]){A:Finset β}(ha:A⊆s)(hi:i∈s \ A)
  (T T':Finset β):
  rXw P v s A i i T T' =
   rXV P v (s.erase i) (fun l=>
    if l∈A then none else some (decide (l∈T),decide (l∈T'))):=by
 have hsub:A⊆s.erase i:=by
  intro l hl
  exact mem_erase.mpr ⟨by rintro rfl;exact(mem_sdiff.mp hi).2 hl,ha hl⟩
 have he:(s.erase i) \ A=(s \ A).erase i:=by ext;simp[and_assoc]
 rw[rXV,←prod_sdiff hsub,he]
 unfold rXw rX2
 rw[mul_assoc,←Finset.prod_mul_distrib,mul_comm]
 refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
 · intro l hl
   simp only[if_neg (mem_sdiff.mp (mem_of_mem_erase hl)).2,rWR]
 intro l hl
 rw[if_pos hl]
 rfl
theorem rXZ(P v:β→ L[X])(B:Finset β)(u:β→Option (Bool×Bool))
  {a:β}(ha:a∈B)(z:F):jet (v a) z (rXV P v B u)=0:=by
 rw[rXV,map_prod]
 exact prod_eq_zero ha (by rw[rWT,rW1,map_zero])
theorem rXY{f:L[X]}{b:β→ L[X]}
  (hp:∀j∈B,(P j).natDegree≤178276)(hv:∀j∈B,(v j).natDegree≤k)
  (hf:f.natDegree≤k)(h₁:∀l∈B,b l∣P l)(h₂:∀l∈B,b l∣f-v l)
  (u:β→Option (Bool×Bool))(z:F):
  ∃q:L[X],jet f z (rXV P v B u)=ι q∧(∏l∈B,b l)^4∣q ∧
   q.natDegree≤B.card*(2*(k+178276)):=by
 let c l:=rWX (P l) (v l) (P l) (v l) f (u l)
 refine⟨∏l∈B,c l,?_,?_,?_⟩
 · simp only[rXV,c,map_prod,rWT]
 · rw[←Finset.prod_pow]
   exact prod_dvd_prod_of_dvd _ _ fun l hl=>rWZ (h₁ l hl) (h₂ l hl) _
 apply(natDegree_prod_le _ _).trans
 simpa only[smul_eq_mul] using sum_le_card_nsmul B (fun l=>(c l).natDegree)
  (2*(k+178276)) (fun l hl=>rW0 (hp l hl) (hv l hl) (hp l hl) (hv l hl) hf _)
section CrossSupport
variable{R:ℕ}{f g:L[X]}{v₀ g₀:α→ L[X]}{Γ:Finset α}
/-- A site is either a centre or comes with its locator and the full family of
common divisors. The latter are uniform over all admissible cross products. -/
def rWU(P v:β→ L[X])(s:Finset β)(m R k:ℕ)(f g:L[X]):Prop:=
 (∃a∈s,f=v a∧g=rXB P v s ∅ a a ∅ ∅ f) ∨
 ((∀l∈s,(P l).natDegree≤178276)∧(∀l∈s,(v l).natDegree≤k) ∧
  f.natDegree≤k∧ ∃(D:L[X]) (b:β→ L[X]),
   (∀l∈s,b l∣D)∧(∀l∈s,b l∣P l)∧(∀l∈s,b l∣f-v l) ∧
   ∀p:L[X],(∏l∈s,b l)^4∣D^4*p→p.natDegree≤2*m*(k+178276) →
    ∃q,p=g*q∧q.natDegree≤R)
theorem rWV(h:rWU P v s m R k f g)(hs:s.card=m+1)
  {A:Finset β}(ha:A⊆s)(hi:i∈s \ A)(hj:j∈s \ A)
  (T T':Finset β)(he:i≠j∨(A=∅ ∧ T=∅ ∧ T'=∅)):
  ∃q,rXB P v s A i j T T' f=g*q∧q.natDegree≤R:=by
 rcases h with ⟨a,ha',rfl,rfl⟩|⟨hp,hv,hf,D,b,h₀,h₁,h₂,hg⟩
 · by_cases e:a≠i∨a≠j
   · exact⟨0,by rw[rXE ha' e,mul_zero];simp⟩
   push Not at e
   obtain⟨rfl,rfl⟩:=e
   obtain⟨rfl,rfl,rfl⟩:=he.resolve_left (not_not.mpr rfl)
   exact⟨1,by simp⟩
 exact hg _ (rXC ha hi hj h₀ h₁ h₂ _ _)
  (rXD ha hi hj hs hp hv hf _ _)
theorem rWW(h:rWU P v s m R k f g)(hs:s.card=m+1)
  (hi:i∈s)(hl:j∈s.erase i)(u:β→Option (Bool×Bool))
  (t:Option (Bool×Bool))(z:F):
  ∃q:L[X],jet f z (rXV P v ((s.erase i).erase j) u *
   rWR (P j) (v j) (P i) (v i) t)=ι (g*q)∧q.natDegree≤R:=by
 rw[map_mul,rWT]
 rcases h with ⟨a,ha,rfl,rfl⟩|⟨hp,hv,hf,D,b,h₀,h₁,h₂,hg⟩
 · refine⟨0,?_,by simp⟩
   by_cases h:a=i
   · subst a
     rw[rW2,map_zero,mul_zero,mul_zero,map_zero]
   by_cases e:a=j
   · subst a
     rw[rW1,map_zero,mul_zero,mul_zero,map_zero]
   rw[rXZ P v _ u (mem_erase.mpr ⟨e,mem_erase.mpr ⟨h,ha⟩⟩),
    zero_mul,mul_zero,map_zero]
 have hin:=mem_of_mem_erase hl
 have he:=(erase_subset j (s.erase i)).trans (erase_subset i s)
 obtain⟨q,hq,hb,hd⟩:=rXY
  (fun l hl=>hp l (he hl)) (fun l hl=>hv l (he hl)) hf
  (fun l hl=>h₁ l (he hl)) (fun l hl=>h₂ l (he hl)) u z
 let c:=rWX (P j) (v j) (P i) (v i) f t
 have hw:(∏l∈s,b l)^4∣D^4*(q*c):=by
  have h₃:=rWY (h₁ j hin) (h₂ j hin) (h₁ i hi) (h₂ i hi) (h₀ j hin) (h₀ i hi) t
  have h₄:=mul_dvd_mul h₃ hb
  rw[←mul_prod_erase s b hi,←mul_prod_erase (s.erase i) b hl,
   ←mul_assoc,mul_comm (b i),mul_pow]
  convert h₄ using 1
  unfold c
  ring
 have hd':(q*c).natDegree≤2*m*(k+178276):=by
  have hh:0<(s.erase i).card:=card_pos.mpr ⟨j,hl⟩
  have hc:c.natDegree≤2*(k+178276):=
   rW0 (hp j hin) (hv j hin) (hp i hi) (hv i hi) hf t
  have e:((s.erase i).erase j).card+1=m:=by
   rw[card_erase_of_mem hl]
   rw[card_erase_of_mem hi,hs] at hh ⊢
   omega
  refine natDegree_mul_le.trans ((Nat.add_le_add hd hc).trans ?_)
  rw[←Nat.succ_mul,Nat.succ_eq_add_one,e]
  exact le_of_eq (by ring)
 obtain⟨p,he',hl'⟩:=hg _ hw hd'
 refine⟨p,?_,hl'⟩
 rw[hq,←map_mul,←he']
def rWQ(v₀ g₀:α→ L[X])(Γ:Finset α)(m b:ℕ):Set U:=
 {p | p∈rXq L m∧ ∀a∈Γ, ∀z:F, ∃q:L[X],
  jet (v₀ a) z p=ι (g₀ a*q)∧q.natDegree≤b}
theorem rW7(hv:Set.InjOn v (s:Set β))(hp:∀j∈s,P j≠0)
  (hs:s.card=m+1)
  (hcov:∀a∈Γ,rWU P v s m R k (v₀ a) (g₀ a)):
  (nPj L (2*m) m (2*m):Set U) ⊆
   Submodule.span F (rWQ v₀ g₀ Γ m R):=by
 let M:=Submodule.span F (rWQ v₀ g₀ Γ m R)
 have hraw {A:Finset β} (ha:A⊆s) {i j:β} (hi:i∈s \ A) (hj:j∈s \ A)
   (T T':Finset β)(he:i≠j∨(A=∅ ∧ T=∅ ∧ T'=∅)):
   rXw P v s A i j T T'∈M:=by
  refine Submodule.subset_span ⟨rXy P v hs ha hi hj T T',?_⟩
  intro a ha' z
  obtain⟨q,hq,hd⟩:=rWV (hcov a ha') hs ha hi hj T T' he
  exact⟨q,by rw[rXx,hq],hd⟩
 refine rXJ M hv hp hs ?_
 intro A ha i hi j hj T T'
 by_cases hn:i=j
 swap
 · exact hraw ha hi hj T T' (Or.inl hn)
 subst j
 rw[rXX P v ha hi T T']
 have hi':=(mem_sdiff.mp hi).1
 have horig:rXV P v (s.erase i) (fun _=>some (false,false))∈M:=by
  have he:i∈s \ (∅ : Finset β):=by simpa using hi'
  have h:=hraw (empty_subset _) he he ∅ ∅ (Or.inr ⟨rfl,rfl,rfl⟩)
  rw[rXX P v (empty_subset _) he] at h
  simpa using h
 have hgen (Xset:Finset β) (hx:Xset⊆s.erase i) (u:β→Option (Bool×Bool))
   (hu:∀l∈s.erase i,l∉Xset→u l=some (false,false)):
   rXV P v (s.erase i) u∈M:=by
  induction Xset using Finset.induction_on generalizing u with
  | empty=>
   suffices h:rXV P v (s.erase i) u =
     rXV P v (s.erase i) (fun _=>some (false,false)) by rwa[h]
   exact prod_congr rfl fun l hl=>by rw[hu l hl (notMem_empty _)]
  | @insert l Xset hl ih=>
   obtain⟨hl',hx'⟩:=insert_subset_iff.mp hx
   let B:=(s.erase i).erase l
   let q:=rXV P v B u
   have hs':B.card+1=m:=by
    have hh:=card_pos.mpr (show(s.erase i).Nonempty from ⟨l,hl'⟩)
    unfold B
    rw[card_erase_of_mem hl']
    rw[card_erase_of_mem hi',hs] at hh ⊢
    omega
   have hsplit (t:Option (Bool×Bool)):q*rWR (P l) (v l) (P i) (v i) t∈M:=by
    refine Submodule.subset_span ⟨?_,fun a h z=>rWW (hcov a h) hs hi' hl' u t z⟩
    have hh:=rW5 (rXW P v B u) (rWS (P l) (v l) (P i) (v i) t)
    rw[hs'] at hh
    exact hh
   let u':=fun j=>if j=l then some (false,false) else u j
   have hb:=ih hx' u' (by
    intro j hj hh
    unfold u'
    split
    · rfl
    next hn=>exact hu _ hj (by simp[hn,hh]))
   have hEq:rXV P v B u'=q:=by
    refine prod_congr rfl fun j hj=> ?_
    have hn:j≠l:=(mem_erase.mp hj).1
    simp[u',hn]
   have he (t:β→Option (Bool×Bool)):
     rXV P v (s.erase i) t=rXV P v B t *
      rWR (P l) (v l) (P l) (v l) (t l):=by
    rw[rXV,←mul_prod_erase _ _ hl',mul_comm]
    rfl
   rw[he,hEq,show u' l=some (false,false) by simp[u'],rWR,←mul_assoc] at hb
   have hl'':=mem_of_mem_erase hl'
   have hne:v l≠v i:=fun e=>(mem_erase.mp hl').1 (hv hl'' hi' e)
   obtain⟨h₂,h₃⟩:=rW8 M (hp _ hl'') (hp _ hi') hne hb
    (fun c d=>by simpa only[rWR,mul_assoc] using hsplit (some (c,d)))
    (by simpa only[rWR,mul_assoc] using hsplit none)
   rw[he]
   rcases u l with _|⟨a,b⟩
   · exact h₃
   rw[rWR,←mul_assoc]
   exact h₂ a b
 exact hgen _ (Subset.refl _) _ (fun _ h h'=>False.elim (h' h))
theorem rW3(hv:Set.InjOn v (s:Set β))(hp:∀j∈s,P j≠0)
  (hs:s.card=m+1)(hcov:∀a∈Γ, ∃g,rWU P v s m R k (v₀ a) g):
  ∃E:Finset U,Submodule.span F (E:Set U)=rXq L m ∧
   ∀a∈Γ, ∀z:F, ∃g:L[X], ∀p∈E, ∃q:L[X],
    jet (v₀ a) z p=ι (g*q)∧q.natDegree≤R:=by
 choose! g hg using hcov
 obtain⟨E,hE,ht⟩:=
  Submodule.subset_span_finite_of_subset_span (rW7 hv hp hs hg)
 refine⟨E,le_antisymm (Submodule.span_le.mpr (fun _ h=>(hE h).1))
    (Submodule.span_le.mpr ht),?_⟩
 exact fun a ha z=>⟨g a,fun p hp=>(hE hp).2 a ha z⟩
end CrossSupport
variable{R:ℕ}{f g:L[X]}
def rWN(P v:β→ L[X])(s:Finset β)(R k:ℕ)(f g:L[X]):=
 (∃a∈s,f=v a∧g=rYe P v (s.erase a) ∅ f) ∨
 ((∀a∈s, ∀j∈s, ∀b,
   (rXl (P j) (v j) (v a) b).natDegree≤k+178276) ∧
  ∀a∈s, ∀T:Finset β, ∃q,rYe P v (s.erase a) T f=g*q ∧
    q.natDegree≤R)
theorem rWO(h:rWN P v s R k f g)(hi:i∈s):
  ∃q,rYe P v (s.erase i) ∅ f=g*q∧q.natDegree≤R+(k+178276):=by
 rcases h with ⟨a,ha,rfl,rfl⟩|⟨_,h⟩
 · by_cases hi':a=i
   · subst i
     exact⟨1,by simp⟩
   exact⟨0,by rw[rYg P v _ _ (mem_erase.mpr ⟨hi',ha⟩),mul_zero];simp⟩
 obtain⟨q,hq,hd⟩:=h i hi ∅
 exact⟨q,hq,by omega⟩
def rX1(P v:β→ L[X])(s T:Finset β)(i j:β):=
 MvPolynomial.C (ι (rXl (P j) (v j) (v i) false))*rX2 P v (s.erase i) T -
 MvPolynomial.C (ι (rXl (P j) (v j) (v i) true))*rX2 P v (s.erase i) (T.erase j)
theorem rWP(h:rWN P v s R k f g)(hi:i∈s)
  (hj:j∈s.erase i)(ht:j∈T)(z:F):
  ∃q,jet f z (rX1 P v s T i j)=ι (g*q)∧q.natDegree≤R+(k+178276):=by
 simp only[rX1,map_sub,map_mul,rXh]
 simp only[jet,MvPolynomial.aeval_C,
  Algebra.algebraMap_self,RingHom.id_apply]
 rcases h with ⟨a,ha,rfl,rfl⟩|⟨hb,h⟩
 · refine⟨0,?_,by simp⟩
   by_cases hi':a=i
   · subst i
     rw[←map_mul,←map_mul,rYf P v _ _ _ hj ht,sub_self,map_zero,mul_zero]
   rw[rYg P v _ T (mem_erase.mpr ⟨hi',ha⟩),
     rYg P v _ (T.erase j) (mem_erase.mpr ⟨hi',ha⟩)]
   simp
 obtain⟨q,hq,hd⟩:=h i hi T
 obtain⟨q',hq',hd'⟩:=h i hi (T.erase j)
 refine⟨q*rXl (P j) (v j) (v i) false-q'*rXl (P j) (v j) (v i) true,?_,?_⟩
 · rw[hq,hq']
   simp only[map_mul,map_sub]
   ring
 exact(natDegree_sub_le ..).trans (max_le
  (natDegree_mul_le.trans (Nat.add_le_add hd (hb i hi j (mem_of_mem_erase hj) false)))
  (natDegree_mul_le.trans (Nat.add_le_add hd' (hb i hi j (mem_of_mem_erase hj) true))))
variable{v₀ g₀:α→ L[X]}{Γ:Finset α}
def rYd(v₀ g₀:α→ L[X])(Γ:Finset α)(m r b:ℕ):Set U:=
 {p | p∈rXc L m r∧ ∀a∈Γ, ∀z:F, ∃q:L[X],
  jet (v₀ a) z p=ι (g₀ a*q)∧q.natDegree≤b}
theorem rYc(hv:Set.InjOn v (s:Set β))(hp:∀j∈s,P j≠0)
  (hs:s.card=m+1)
  (hcov:∀a∈Γ,rWN P v s R k (v₀ a) (g₀ a))(r:ℕ):
  (nPj L m 0 r:Set U) ⊆
   Submodule.span F (rYd v₀ g₀ Γ m r (R+(k+178276))):=by
 let M:=Submodule.span F (rYd v₀ g₀ Γ m r (R+(k+178276)))
 have hraw {i:β} (hi:i∈s) {T:Finset β} (hT:T⊆s.erase i)
   (hr:T.card≤r):rX2 P v (s.erase i) T∈rXc L m r:=by
  have e:(s.erase i).card=m:=by rw[card_erase_of_mem hi,hs];omega
  simpa only[e] using rX5 P v hT hr
 have hgen {i:β} (hi:i∈s) {T:Finset β} (hT:T⊆s.erase i)
   (hr:T.card≤r):rX2 P v (s.erase i) T∈M:=by
  induction T using Finset.induction_on with
  | empty=>
   refine Submodule.subset_span ⟨hraw hi hT hr,?_⟩
   intro a ha z
   rw[rXh]
   obtain⟨q,hq,hd⟩:=rWO (hcov a ha) hi
   exact⟨q,congrArg ι hq,hd⟩
  | @insert j T hj ih=>
   obtain⟨hj',ht⟩:=insert_subset_iff.mp hT
   have hr':T.card≤r:=by rw[card_insert_of_notMem hj] at hr;omega
   have he:rX1 P v s (insert j T) i j∈M:=by
    refine Submodule.subset_span ⟨?_,fun a ha=>rWP (hcov a ha) hi hj' (mem_insert_self ..)⟩
    rw[rX1,erase_insert hj]
    exact(rXc L m r).sub_mem (rYa _ (hraw hi hT hr) _) (rYa _ (hraw hi ht hr') _)
   apply rX6 M (rXo hp hv hi hj')
   rw[rX1,erase_insert hj] at he
   simpa only[sub_add_cancel] using M.add_mem he
    (rYa _ (ih ht hr') (rXl (P j) (v j) (v i) true))
 intro p hp'
 obtain⟨a,b,h₁,h₂,rfl⟩:=rXd.mp hp'
 rw[←one_mul ((Y:U)^a*Z^b)]
 refine rX7 M hv hp hs ?_ h₁ h₂
 intro B hB hc T ht hr
 have he:∃i∈s,i∉B:=by
  by_contra! hn
  have hsub:s⊆B:=fun i hi=>hn i hi
  have:=card_le_card hsub
  omega
 obtain⟨i,hi,hn⟩:=he
 have eq:B=s.erase i:=by
  refine eq_of_subset_of_card_le ?_ (by rw[card_erase_of_mem hi,hs,hc];omega)
  exact fun j hj=>mem_erase.mpr ⟨fun e=>hn (e ▸ hj),hB hj⟩
 subst B
 rw[one_mul]
 exact hgen hi ht hr
theorem rWH(hv:Set.InjOn v (s:Set β))(hp:∀j∈s,P j≠0)
  (hs:s.card=m+1)
  (hcov:∀a∈Γ, ∃g,rWN P v s R k (v₀ a) g):
  ∃B:ℕ→Finset U,
   (∀r,Submodule.span F (B r:Set U)=rXc L m r) ∧
   ∀a∈Γ, ∀z:F, ∃g:L[X], ∀r:ℕ, ∀p∈B r, ∃q:L[X],
    jet (v₀ a) z p=ι (g*q)∧q.natDegree≤R+(k+178276):=by
 choose! g hg using hcov
 have hs' (r:ℕ):=
  Submodule.subset_span_finite_of_subset_span (rYc hv hp hs hg r)
 choose B hB ht using hs'
 refine⟨B,fun r=>le_antisymm (Submodule.span_le.mpr (fun _ h=>(hB r h).1))
    (Submodule.span_le.mpr (ht r)),?_⟩
 exact fun a ha z=>⟨g a,fun r p hp=>(hB r hp).2 a ha z⟩
theorem rWM{D W:L[X]}(hd:D≠0)(hw:W≠0)(h:D.natDegree=178276)
  (hh:(m+1)*121239≤83868+W.natDegree):
  ∃g:L[X], ∀p:L[X],W^2∣D^2*p→p.natDegree≤ m*(k+178276) →
   ∃q,p=g*q∧q.natDegree≤(k+178276-2*121239)*m+2*140905:=by
 let c:=GCDMonoid.gcd (W^2) (D^2)
 obtain⟨g,hg⟩:c∣W^2:=gcd_dvd_left _ _
 have hww:=pow_ne_zero 2 hw
 have hn:c≠0:=left_ne_zero_of_mul (hg ▸ hww)
 have hn':g≠0:=right_ne_zero_of_mul (hg ▸ hww)
 have hcg:(W^2).natDegree=c.natDegree+g.natDegree:=by rw[hg,natDegree_mul hn hn']
 have hc:c.natDegree≤(D^2).natDegree:=
  natDegree_le_of_dvd (gcd_dvd_right (W^2) (D^2)) (pow_ne_zero 2 hd)
 rw[natDegree_pow] at hcg hc
 refine⟨g,fun p hp he=> ?_⟩
 have hq:W^2∣c*p:=dvd_gcd_mul_iff_dvd_mul.mpr hp
 rw[hg] at hq
 obtain⟨q,hq⟩:=(mul_dvd_mul_iff_left hn).mp hq
 refine⟨q,hq,?_⟩
 by_cases hq':q=0
 · simp[hq']
 rw[hq,natDegree_mul hn' hq'] at he
 have hr:m*(k+178276)≤(k+178276-2*121239)*m+(2*121239)*m:=by
  rw[←add_mul,mul_comm m]
  exact Nat.mul_le_mul_right m (by omega)
 omega
end TwoRows
variable{A:α→nOV}{s Γ:Finset α}{m k:ℕ}
variable{v:α→ L[X]}{node word:Fin 262144→ L}
def rWG(node:Fin 262144→ L)(A:α→nOV)(j:α):L[X]:=
 ggf node (A j)
theorem rWJ(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178276)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hk:∀i∈Γ,(v i).natDegree≤k)
  (hs:s⊆Γ)(hc:s.card=m+1){i:α}(hi:i∈Γ)
  (hu:s.card*121239≤83868+load A s i):
  ∃g,rWN (rWG node A) v s ((k+178276-2*121239)*m+2*140905) k (v i) g:=by
 let D:=ggf node (A i)
 let f (j:α):=ggf node (A i ∩ A j)
 let W:= ∏j∈s,f j
 have hf (j:α) (_:j∈s):f j≠0:=k1n _ _
 have dw:W.natDegree=load A s i:=by
  unfold W
  rw[natDegree_prod s f hf]
  simp only[f,k1m,load,shared]
 have dd:D.natDegree=178276:=by simp only[D,k1m,hA i hi]
 obtain⟨g,hg⟩:=rWM (k:=k) (m:=m) (show D≠0 from k1n _ _)
  (show W≠0 from prod_ne_zero_iff.mpr hf) dd (by rwa[dw,←hc])
 have hd (j) (hj:j∈s):f j∣v i-v j:=by
  refine k1k hn fun l hl=> ?_
  rw[Polynomial.eval_sub,he i hi l (mem_inter.mp hl).1,he j (hs hj) l (mem_inter.mp hl).2,sub_self]
 have hdeg (j) (hj:j∈s):(rWG node A j).natDegree≤178276:=by
  simp only[rWG,k1m,hA j (hs hj),le_refl]
 refine⟨g,Or.inr ⟨fun a ha j hj=>rXn (hdeg j hj) (hk j (hs hj)) (hk a (hs ha)),?_⟩⟩
 intro j hj T
 apply hg
 · have hvg:f j∣D:=by
    unfold f D ggf
    exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_left
   have hfg (l):f l∣rWG node A l:=by
    unfold f rWG ggf
    exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_right
   unfold W rYe
   rw[←mul_prod_erase s f hj,mul_pow,←Finset.prod_pow]
   exact mul_dvd_mul (pow_dvd_pow_of_dvd hvg 2)
    (prod_dvd_prod_of_dvd _ _ fun l hl=>rXm (hfg l) (hd l (mem_of_mem_erase hl)) _)
 unfold rYe
 apply(natDegree_prod_le _ _).trans
 have ht:=sum_le_card_nsmul (s.erase j)
  (fun l=>(rXl (rWG node A l) (v l) (v i) (decide (l∈T))).natDegree)
  (k+178276) (fun l hl=>rXn (hdeg l (mem_of_mem_erase hl))
   (hk l (hs (mem_of_mem_erase hl))) (hk i hi) _)
 rwa[card_erase_of_mem hj,hc,smul_eq_mul,Nat.add_sub_cancel] at ht
theorem rWI(m:ℕ)(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178276)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:ℕ→Finset U,
   (∀r,Submodule.span F (B r:Set U)=rXc L m r) ∧
   ∀a∈Γ, ∀z:F, ∃g:L[X], ∀r:ℕ, ∀p∈B r, ∃q:L[X],
    jet (v a) z p=ι (g*q) ∧
     q.natDegree≤(k+178276-2*121239)*m+2*140905+(k+178276):=by
 by_cases h:m+1≤Γ.card
 · obtain⟨s,hs,hc,hgood⟩:=nOX A hA h
   refine rWH (P:=rWG node A) (hv.mono hs)
    (fun j hj=>k1n _ _) hc ?_
   intro i hi
   by_cases hi':i∈s
   · exact⟨_,Or.inl ⟨i,hi',rfl,rfl⟩⟩
   exact rWJ hn hA he hk hs hc hi (hgood i hi hi').1
 obtain⟨s,hs,hc⟩:=Infinite.exists_superset_card_eq (Γ.image v) (m+1)
  (card_image_le.trans (by omega))
 refine rWH (v:=id) (P:=fun _=>1) (Function.injective_id.injOn)
  (fun _ _=>one_ne_zero) hc ?_
 exact fun i hi=>⟨_,Or.inl ⟨v i,hs (mem_image_of_mem v hi),rfl,rfl⟩⟩
theorem rXF{D W:L[X]}(hd:D≠0)(hw:W≠0)(h:D.natDegree=178276)
  (hh:(m+1)*121239≤83868+W.natDegree):
  ∃g:L[X], ∀p:L[X],W^4∣D^4*p→p.natDegree≤2*m*(k+178276) →
   ∃q,p=g*q∧q.natDegree≤(k+178276-2*121239)*(2*m)+4*140905:=by
 let c:=GCDMonoid.gcd (W^4) (D^4)
 obtain⟨g,hg⟩:c∣W^4:=gcd_dvd_left _ _
 have hww:=pow_ne_zero 4 hw
 have hn:c≠0:=left_ne_zero_of_mul (hg ▸ hww)
 have hn':g≠0:=right_ne_zero_of_mul (hg ▸ hww)
 have hcg:(W^4).natDegree=c.natDegree+g.natDegree:=by rw[hg,natDegree_mul hn hn']
 have hc:c.natDegree≤(D^4).natDegree:=
  natDegree_le_of_dvd (gcd_dvd_right (W^4) (D^4)) (pow_ne_zero 4 hd)
 rw[natDegree_pow] at hcg hc
 refine⟨g,fun p hp he=> ?_⟩
 have hq:W^4∣c*p:=dvd_gcd_mul_iff_dvd_mul.mpr hp
 rw[hg] at hq
 obtain⟨q,hq⟩:=(mul_dvd_mul_iff_left hn).mp hq
 refine⟨q,hq,?_⟩
 by_cases hq':q=0
 · simp[hq']
 rw[hq,natDegree_mul hn' hq'] at he
 have hr:2*m*(k+178276)≤(k+178276-2*121239)*(2*m)+(2*121239)*(2*m):=by
  rw[←add_mul,mul_comm (2*m)]
  exact Nat.mul_le_mul_right (2*m) (by omega)
 omega
theorem rXN(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178276)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hk:∀i∈Γ,(v i).natDegree≤k)
  (hs:s⊆Γ)(hc:s.card=m+1){i:α}(hi:i∈Γ)
  (hu:s.card*121239≤83868+load A s i):
  ∃g,rWU (rWG node A) v s m ((k+178276-2*121239)*(2*m)+4*140905) k (v i) g:=by
 let D:=ggf node (A i)
 let f (j:α):=ggf node (A i ∩ A j)
 let W:= ∏j∈s,f j
 have hf (j:α) (_:j∈s):f j≠0:=k1n _ _
 have dw:W.natDegree=load A s i:=by
  unfold W
  rw[natDegree_prod s f hf]
  simp only[f,k1m,load,shared]
 have dd:D.natDegree=178276:=by simp only[D,k1m,hA i hi]
 obtain⟨g,hg⟩:=rXF (k:=k) (m:=m) (show D≠0 from k1n _ _)
  (show W≠0 from prod_ne_zero_iff.mpr hf) dd (by rwa[dw,←hc])
 have hd (j) (hj:j∈s):f j∣v i-v j:=by
  refine k1k hn fun l hl=> ?_
  rw[Polynomial.eval_sub,he i hi l (mem_inter.mp hl).1,he j (hs hj) l (mem_inter.mp hl).2,sub_self]
 have hdeg (j) (hj:j∈s):(rWG node A j).natDegree≤178276:=by
  simp only[rWG,k1m,hA j (hs hj),le_refl]
 have hv (j) (hj:j∈s):=hk j (hs hj)
 have hvg (j) (_:j∈s):f j∣D:=by
  unfold f D ggf
  exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_left
 have hfg (j) (_:j∈s):f j∣rWG node A j:=by
  unfold f rWG ggf
  exact Finset.prod_dvd_prod_of_subset _ _ _ inter_subset_right
 exact⟨g,Or.inr ⟨hdeg,hv,hk i hi,D,f,hvg,hfg,hd,hg⟩⟩
theorem rXI(m:ℕ)(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178276)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃E:Finset U,Submodule.span F (E:Set U)=rXq L m ∧
   ∀a∈Γ, ∀z:F, ∃g:L[X], ∀p∈E, ∃q:L[X],
    jet (v a) z p=ι (g*q) ∧
     q.natDegree≤(k+178276-2*121239)*(2*m)+4*140905:=by
 by_cases h:m+1≤Γ.card
 · obtain⟨s,hs,hc,hgood⟩:=nOX A hA h
   refine rW3 (k:=k) (P:=rWG node A) (hv.mono hs)
    (fun j hj=>k1n _ _) hc ?_
   intro i hi
   by_cases hi':i∈s
   · exact⟨_,Or.inl ⟨i,hi',rfl,rfl⟩⟩
   exact rXN hn hA he hk hs hc hi (hgood i hi hi').1
 obtain⟨s,hs,hc⟩:=Infinite.exists_superset_card_eq (Γ.image v) (m+1)
  (card_image_le.trans (by omega))
 refine rW3 (k:=k) (v:=id) (P:=fun _=>1) (Function.injective_id.injOn)
  (fun _ _=>one_ne_zero) hc ?_
 exact fun i hi=>⟨_,Or.inl ⟨v i,hs (mem_image_of_mem v hi),rfl,rfl⟩⟩
theorem rYb{B E H:Finset U}
  (h:Submodule.span F (E:Set U)=Submodule.span F (H:Set U)):
  Submodule.span F (Finset.image₂ (· * ·) B E:Set U) =
   Submodule.span F (Finset.image₂ (· * ·) B H:Set U):=by
 have mono (V W:Finset U) (e:Submodule.span F (V:Set U)=Submodule.span F (W:Set U)):
   Submodule.span F (Finset.image₂ (· * ·) B V:Set U) ≤
   Submodule.span F (Finset.image₂ (· * ·) B W:Set U):=by
  apply Submodule.span_le.mpr
  intro p hp
  obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_image₂.mp hp
  have hb':b∈Submodule.span F (W:Set U):=e ▸ Submodule.subset_span hb
  rw[mul_comm]
  refine nPg _ _ ?_ _ hb'
  intro q hq
  rw[mul_comm]
  exact Submodule.subset_span (Finset.mem_image₂.mpr ⟨a,ha,q,hq,rfl⟩)
 exact le_antisymm (mono _ _ h) (mono _ _ h.symm)
/-- Choose the shorter of the direct tail and the basis built from
products of the two contact rows. The common factor for the latter
is independent of the derivative budget. -/
theorem rWD{d t u w:ℕ}(htd:t≤d)
  (hn:Function.Injective node)(hA:∀i∈Γ,178276≤(A i).card)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' gfj d t u w 0)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121239)*(d-t)+bd8.bd9.bec (d-t) +
     min (k*t) ((k+178276-2*121239)*(t-u)+2*140905+(k+178276)+k*min t u):=by
 by_cases cmp:k*t≤(k+178276-2*121239)*(t-u)+2*140905+(k+178276)+k*min t u
 · rw[min_eq_left cmp]
   exact rWF htd hn hA he hv hk
 rw[min_eq_right (le_of_not_ge cmp)]
 choose! A' hs hc using fun i hi=>exists_subset_card_eq (hA i hi)
 obtain⟨B,hB,huse⟩:=nOY (d-t) hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 obtain⟨H,hH,huse'⟩:=rWI (t-u) hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 obtain⟨E,hE,huse''⟩:=rXi (t:=t) (u:=u) (w:=w) hH hk huse'
 refine⟨Finset.image₂ (· * ·) B E,(rYb hE).trans (nPa htd hB),?_⟩
 intro i hi z
 obtain⟨g,hg⟩:=huse i hi z
 obtain⟨g',hg'⟩:=huse'' i hi z
 refine⟨g*g',fun p hp=> ?_⟩
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_image₂.mp hp
 obtain⟨q,hq,h₀⟩:=hg a ha
 obtain⟨r,hr,h₁⟩:=hg' b hb
 refine⟨q*r,?_,natDegree_mul_le.trans (Nat.add_le_add h₀ h₁)⟩
 rw[map_mul,hq,hr,←map_mul,mul_mul_mul_comm]
theorem rXQ{t u:ℕ}(ht:2*u≤t):
  Finset.image₂ (· * ·) (nPj L (t-2*u) 0 (t-2*u)) (nPj L (2*u) u (2*u)) =
   nPj L t u t:=by
 ext p
 constructor
 · intro hp
   obtain⟨x,hx,y,hy,rfl⟩:=Finset.mem_image₂.mp hp
   obtain⟨a,b,ha,hb,rfl⟩:=rXd.mp hx
   obtain⟨i,j,c,hi,hj,hc,rfl⟩:=rWK.mp hy
   refine rWK.mpr ⟨a+i,b+j,c,by omega,by omega,hc,?_⟩
   rw[pow_add,pow_add]
   ring
 intro hp
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=rWK.mp hp
 let j:=min b (2*u-2*c)
 let i:=min a (2*u-c-j)
 have hj:j≤b:=min_le_left _ _
 have hi:i≤a:=min_le_left _ _
 have he:a-i+(b-j)≤t-2*u:=by unfold i j;omega
 refine Finset.mem_image₂.mpr ⟨_,rXd.mpr ⟨a-i,b-j,he,by omega,rfl⟩,
  _,rWK.mpr ⟨i,j,c,by unfold i j;omega,by unfold j;omega,hc,rfl⟩,?_⟩
 rw[←mul_assoc,mul_mul_mul_comm,←pow_add,←pow_add,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]
theorem rWE{d t u:ℕ}(htd:t≤d)(ht:2*u≤t)
  (hn:Function.Injective node)(hA:∀i∈Γ,178276≤(A i).card)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' gfj d t u t 0)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121239)*(d-t)+bd8.bd9.bec (d-t) +
     ((k+178276-2*121239)*(2*u)+4*140905+k*(t-2*u)):=by
 choose! A' hs hc using fun i hi=>exists_subset_card_eq (hA i hi)
 obtain⟨B,hB,huse⟩:=nOY (d-t) hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 obtain⟨E,hE,huse'⟩:=rXI u hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 unfold rXq at hE
 let H:=Finset.image₂ (· * ·) (nPj L (t-2*u) 0 (t-2*u)) E
 have hH:Submodule.span F (H:Set U)=Submodule.span F (nPj L t u t:Set U):=by
  unfold H
  rw[rYb hE,rXQ ht]
 refine⟨Finset.image₂ (· * ·) B H,(rYb hH).trans (nPa htd hB),?_⟩
 intro i hi z
 obtain⟨g,hg⟩:=huse i hi z
 obtain⟨g',hg'⟩:=huse' i hi z
 refine⟨g*g',fun p hp=> ?_⟩
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_image₂.mp hp
 obtain⟨e,he',f,hf,rfl⟩:=Finset.mem_image₂.mp hb
 obtain⟨q,hq,h₀⟩:=hg a ha
 obtain⟨r,hr,h₁⟩:=hg' f hf
 obtain⟨l,hl,h₂⟩:=nPi _ he' _ (hk i hi) z
 refine⟨q*(r*l),?_,natDegree_mul_le.trans (Nat.add_le_add h₀
  (natDegree_mul_le.trans (Nat.add_le_add h₁ h₂)))⟩
 rw[map_mul,map_mul,hq,hr,hl,←map_mul,←map_mul]
 congr 1
 ring
theorem balanced{d t u w:ℕ}(htd:t≤d)
  (hn:Function.Injective node)(hA:∀i∈Γ,178276≤(A i).card)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' gfj d t u w 0)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121239)*(d-t)+bd8.bd9.bec (d-t) +
     (let b:=min (k*t) ((k+178276-2*121239)*(t-u)+2*140905+(k+178276)+k*min t u)
      if w=t∧2*u≤t∧t≤2*u+1 then
       min b ((k+178276-2*121239)*(2*u)+4*140905+k*(t-2*u))
      else b):=by
 by_cases h:w=t∧2*u≤t∧t≤2*u+1
 · simp only[if_pos h]
   by_cases cmp:min (k*t) ((k+178276-2*121239)*(t-u)+2*140905+(k+178276)+k*min t u) ≤
     (k+178276-2*121239)*(2*u)+4*140905+k*(t-2*u)
   · rw[min_eq_left cmp]
     exact rWD htd hn hA he hv hk
   rw[min_eq_right (le_of_not_ge cmp),h.1]
   exact rWE htd h.2.1 hn hA he hv hk
 simp only[if_neg h]
 exact rWD htd hn hA he hv hk
end bd8.gfi.rRN
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- QuartzBase -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
abbrev a6N:=RatFunc L
abbrev Law:=MvPolynomial (Fin 4) a6N
def jetDegree:Law→ℕ:=weightedTotalDegree ![1,1,0,0]
def awu(H:Polynomial K):a6N:=algebraMap (Polynomial L) a6N (a7X H)
def seed(z:K):a6N:=RatFunc.C (algebraMap K L z)
def point(g:a5j)(z:K):Fin 4→a6N:=
 ![awu (g z),awu (Polynomial.derivative (g z)),seed z,seed (σ z)]
theorem sjt:Function.Injective awu:=by
 intro f g h
 apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
 exact RatFunc.algebraMap_injective L h
theorem npV:Function.Injective seed:=by
 intro x y h
 exact(algebraMap K L).injective (RatFunc.C.injective h)
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
structure Input(r:I→K) (g:a5j) (t:Finset K) (B V:Polynomial K)
  (F:a5j)(a:ℕ)(w:K):Prop extends Chord r g t B V F a w where
 akt:∀z∈t,178276≤(marks r (g z)).card
 lower:a+891≤B.natDegree∧(1145≤B.natDegree+a∨a+1097≤B.natDegree)
 upper:B.natDegree≤a+5588
theorem Input.nuT(h:Input r g t B V F a w){z:K}(hz:z∈t):
  (g z).natDegree≤136659:=by
 have h₀:=h.degree z hz
 have h₁:=h.upper
 omega
theorem Input.sjr(h:Input r g t B V F a w){z:K}(hz:z∈t):
  (a7X (g z)).map (frobenius L K1.p)=a7X (g z):=by
 rw[←a6C.lGk]
 exact congrArg a7X (h.fixed z hz)
theorem Input.sjz(h:Input r g t B V F a w):
  Set.InjOn (fun z=>point g z 0) t:=by
 intro x hx y hy he
 exact h.inj hx hy (sjt he)
def sju(x b:ℕ):=(6*(9*b+1)*(2*x-1)+b-1)/b+4
def sjx(x A b:ℕ):ℕ:=
 sju x b^3*b*A*(A+b)+2130706433*(A+b)*(2*b+1) +
  10^12+8*200200^2*x*b
inductive Fee:ℕ→ℕ→ℕ→ℕ→ Prop
| cubic {x a b:ℕ} (hx:x≤3) (ha:a≤500) (hb:b≤18):
  Fee x a b (397*10^12)
| cubic20 {x a b:ℕ} (hx:x≤3) (ha:a≤500) (hb:b≤20):
  Fee x a b (401*10^12)
| cubic30 {x a b:ℕ} (hx:x≤3) (ha:a≤750) (hb:b≤30):
  Fee x a b (1055*10^12)
| quartic {a b:ℕ} (ha:a≤500) (hb:b≤5):
  Fee 4 a b (1476*10^12)
| quartic20 {a b:ℕ} (ha:a≤500) (hb:b≤20):
  Fee 4 a b (9737*10^12)
| quartic30 {a b:ℕ} (ha:a≤750) (hb:b≤30):
  Fee 4 a b (23663*10^12)
| uneven {x a b A B:ℕ} (hx:3≤x) (hX:x≤6) (ha:a≤A)
  (hA:A≤30000)(hb:b≤B)(hB:B≤30)(hne:B<a):
  Fee x a b (sjx x A B)
def a6y(g:a5j)(Γ:Finset K)(H:Law):Prop:=
 ∀z∈Γ,eval (point g z) H=0
def gjw:Prop:=
 ∀{r:I→K} {g:a5j} {t:Finset K} {B V:Polynomial K} {F:a5j}
  {a:ℕ}{w:K}{Γ:Finset K}{H:Law}{N:ℕ},
  Input r g t B V F a w→Γ⊆t→Irreducible H→degreeOf 1 H=1 →
  0<degreeOf 2 H→0<degreeOf 3 H →
  Fee (jetDegree H) (degreeOf 2 H) (degreeOf 3 H) N→a6y g Γ H→Γ.card≤N
end
/- QuartzNodes -/
section
open Finset
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def kbQ(r:I→K)(g:a5j)(Γ:Finset K)(e:ℕ):Prop:=
 ∀i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card≤e ∨
  (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card≤e
theorem Input.sjs(h:Input r g t B V F a w)
  {z y:K}(hz:z∈t)(hy:y∈t)(hne:z≠y):
  41617≤(marks r (g z) \ marks r (g y)).card:=by
 have hp:(marks r (g z) ∩ marks r (g y)).card≤(g z-g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (fun he=>hne (h.inj hz hy he))) P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
   (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
 have hdeg:=hp.trans ((Polynomial.natDegree_sub_le ..).trans
  (max_le (h.nuT hz) (h.nuT hy)))
 have ha:=h.akt z hz
 have hs:=card_sdiff_add_card_inter (marks r (g z)) (marks r (g y))
 omega
theorem sjq(r:I→K)(g:a5j)(Γ:Finset K):
  ∑z∈Γ, ∑y∈Γ,(marks r (g z) \ marks r (g y)).card =
   ∑i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card *
    (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card:=by
 let s (i:I) (z:K):Prop:=Polynomial.eval (P1.node i) (g z)=r i
 have hs (z y:K):(marks r (g z) \ marks r (g y)).card =
   ∑i:I,if s i z∧ ¬ s i y then 1 else 0:=by
  rw[←card_filter]
  exact congrArg Finset.card (by ext i;simp only[marks,mem_sdiff,mem_filter,mem_univ,true_and,s])
 simp_rw [hs]
 conv_lhs=>
  enter [2,z]
  rw[sum_comm]
 rw[sum_comm]
 apply sum_congr rfl
 intro i _
 have hm (z:K):(∑y∈Γ,if s i z∧ ¬ s i y then 1 else 0) =
   if s i z then (Γ.filter fun y=> ¬ s i y).card else 0:=by
  by_cases h:s i z
  · simp only[h,true_and,↓reduceIte,←card_filter]
  · simp[h]
 simp_rw [hm]
 rw[sum_ite,sum_const_zero,add_zero,sum_const,smul_eq_mul]
theorem Input.sjp(h:Input r g t B V F a w)(hΓ:Γ⊆t){e:ℕ}
  (he:2*e≤Γ.card)(hd:kbQ r g Γ e):
  41617*(Γ.card*(Γ.card-1))≤262144*(e*(Γ.card-e)):=by
 have hlo:41617*(Γ.card*(Γ.card-1)) ≤
   ∑z∈Γ, ∑y∈Γ,(marks r (g z) \ marks r (g y)).card:=by
  calc
   _= ∑z∈Γ, ∑_y∈Γ.erase z,41617:=by
    have h1:∀z∈Γ, ∑_y∈Γ.erase z,41617=(Γ.card-1)*41617:=by
     intro z hz
     rw[sum_const,card_erase_of_mem hz,smul_eq_mul]
    rw[sum_congr rfl h1,sum_const,smul_eq_mul]
    ring
   _≤_:=by
    refine sum_le_sum fun z hz=> ?_
    refine le_trans ?_ (sum_le_sum_of_subset (erase_subset z Γ))
    refine sum_le_sum fun y hy=> ?_
    exact h.sjs (hΓ hz) (hΓ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
 rw[sjq] at hlo
 have hhi: ∑i:I,(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card *
   (Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card ≤
   262144*(e*(Γ.card-e)):=by
  calc
   _≤ ∑_:I,e*(Γ.card-e):=by
    refine sum_le_sum fun i _=> ?_
    let c:=(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)=r i).card
    let d:=(Γ.filter fun z=>Polynomial.eval (P1.node i) (g z)≠r i).card
    have hsum:c+d=Γ.card:=card_filter_add_card_filter_not _
    have hquad:∀x y:ℕ,x+y=Γ.card→x≤e→x*y≤e*(Γ.card-e):=by
     intro x y hxy hxe
     have hy:y=Γ.card-x:=by omega
     rw[hy]
     zify [show x≤Γ.card by omega,show e≤Γ.card by omega]
     nlinarith
    rcases hd i with h1|h2
    · exact hquad c d hsum h1
    · rw[mul_comm]
      exact hquad d c (by omega) h2
   _=_:=by rw[sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
 exact hlo.trans hhi
theorem Input.npP(h:Input r g t B V F a w)(hΓ:Γ⊆t){e:ℕ}(he:1≤e)
  (hd:kbQ r g Γ e):Γ.card<7*e:=by
 by_contra! abw
 have hcmp:7*e*(Γ.card-e)≤Γ.card*(Γ.card-1):=Nat.mul_le_mul abw (by omega)
 have hpos:0<e*(Γ.card-e):=Nat.mul_pos he (by omega)
 have hval:=(Nat.mul_le_mul_left 41617 hcmp).trans (h.sjp hΓ (by omega) hd)
 rw[mul_assoc 7] at hval
 omega
end
/- QuartzPacket -/
section
open Polynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
namespace Curve
open dRo.dTh (bb9 dVZ bdH)
open dZX.dZY (hasse2)
open bd8.dTf (dTg)
open bd8.gfi (gf9)
structure Model where
 word:I→K
 gfZ:ℤ
 shift:K
def Model.label(M:Model)(z:K):=z-M.shift
structure sjm where
 support:Finset I
 lGs:178276≤ support.card
structure bF7(M:Model) (S:Polynomial K) where
 bad:sjm
 ggZ:S=0∨(S.natDegree:ℤ)≤(131072:ℤ)-1+M.gfZ
 gg0:∀i∈bad.support,S.eval (P1.node i)=M.word i
structure Family(M:Model) (Γ:Finset K) where
 scalar:a5j
 aqL:∀z∈Γ,bF7 M (scalar z)
 distinct:Set.InjOn scalar Γ
def model(r:I→K)(h:ℕ):Model:=⟨r,h,0⟩
def npK(h:Input r g t B V F a w):Family (model r (B.natDegree-a)) t where
 scalar:=g
 aqL z hz:=
  { bad:=⟨marks r (g z),h.akt z hz⟩
    ggZ:=by
     right
     have h₀:=h.degree z hz
     have h₁:=h.lower
     simp only[model]
     omega
    gg0:=fun i hi=>(Finset.mem_filter.mp hi).2 }
 distinct:=h.inj
structure ggT where
 first:Bool
 second:Bool
def full:ggT:=⟨true,true⟩
def first:ggT:=⟨true,false⟩
def value:ggT:=⟨false,false⟩
def Admissible(keep:ggT)(L0:dTg):Prop:=
 (keep.first=true∨L0.2.1=0)∧(keep.second=true∨L0.2.2.1=0)
def gg1(keep:ggT)(M:Model){Γ:Finset K}
  (F:Family M Γ)(γ:K):Fin 4→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (F.scalar γ)
 ![ι sL,if keep.first then ι sL.derivative else 0,if keep.second then ι (hasse2 sL) else 0,
  ι (Polynomial.C (algebraMap K L (M.label γ)))]
def mge(M:Model){Γ:Finset K}(F:Family M Γ)(γ:K):=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (F.scalar γ)
 ![ι sL,ι sL.derivative,ι (hasse2 sL),ι (Polynomial.C (algebraMap K L (M.label γ)))]
theorem r5J(keep:ggT)(M:Model)
  {Γ:Finset K}(F:Family M Γ)(γ:K)(a b:L[X]×L[X])(d t:ℕ)
  (idx:ℕ×ℕ×ℕ×ℕ)(hc:(keep.first=true∨idx.2.2.1=0) ∧
   (keep.second=true∨idx.2.2.2=0)):
  MvPolynomial.aeval (gg1 keep M F γ) (gf9 a b d t idx) =
   MvPolynomial.aeval (mge M F γ) (gf9 a b d t idx):=by
 rcases hc with ⟨h₁|h₁,h₂|h₂⟩ <;>
  simp[gg1,mge,gf9,bd8.gfi.k1f,h₁,h₂]
end Curve
end
end a6I
end
/- QuartzZero -/
/- Adapted from ZeroVertDiff7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
namespace a6I.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open a6C (L a7X)
open ge2 ge3 ge0 gfs
open mAa (mAZ)
open gfh
open dRo.dTh (bdH dVZ)
open bd8.dTf (dTg gfj gfl)
open bd8.bd9 (ge8)
lemma r5Y {ι : Type*} (Γ_C : Finset ι) (s_of : ι → L[X])
    (hs_inj : Set.InjOn s_of Γ_C)
    (hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 136659)
    (d0b : P1.I → L) (hnode_inj : Function.Injective d0b)
    (wordL : P1.I → L)
    (hagree : ∀ γ ∈ Γ_C,
      178276 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (d0b i) = wordL i).card)
    (a : ℕ) (ha_pos : 1 ≤ a)
    (hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (d0b i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card ≤ a) :
    Γ_C.card < 7 * a := by
  by_contra hge; push Not at hge
  let N : ℕ := Γ_C.card
  let A : ι → Finset P1.I := fun γ =>
    Finset.univ.filter fun i : P1.I => (s_of γ).eval (d0b i) = wordL i
  let S : P1.I → Finset ι := fun i =>
    Γ_C.filter fun γ => (s_of γ).eval (d0b i) = wordL i
  have hdiff_ge : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C, γ₁ ≠ γ₂ → 41617 ≤ (A γ₁ \ A γ₂).card := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    let dPoly : L[X] := s_of γ₁ - s_of γ₂
    have hd_ne : dPoly ≠ 0 := sub_ne_zero.mpr fun h => hne (hs_inj hγ₁ hγ₂ h)
    have hd_deg : dPoly.natDegree ≤ 136659 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hs_deg γ₁ hγ₁) (hs_deg γ₂ hγ₂))
    have hinter_le : (A γ₁ ∩ A γ₂).card ≤ 136659 := by
      have hroots_sub : (A γ₁ ∩ A γ₂).image d0b ⊆ dPoly.roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
        have h1 : (s_of γ₁).eval (d0b i) = wordL i := (Finset.mem_filter.mp hi₁).2
        have h2 : (s_of γ₂).eval (d0b i) = wordL i := (Finset.mem_filter.mp hi₂).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hd_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, h1, h2, sub_self]
      calc (A γ₁ ∩ A γ₂).card
          = ((A γ₁ ∩ A γ₂).image d0b).card := (Finset.card_image_of_injective _ hnode_inj).symm
        _ ≤ dPoly.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ dPoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ dPoly.natDegree := Polynomial.card_roots' dPoly
        _ ≤ 136659 := hd_deg
    have hsplit : (A γ₁ \ A γ₂).card + (A γ₁ ∩ A γ₂).card = (A γ₁).card :=
      Finset.card_sdiff_add_card_inter (A γ₁) (A γ₂)
    have hA1 : 178276 ≤ (A γ₁).card := hagree γ₁ hγ₁
    omega
  have hdouble : ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card =
      ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card := by
    have hLHS : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C.erase γ₁,
        (A γ₁ \ A γ₂).card = ∑ i : P1.I,
          if (s_of γ₁).eval (d0b i) = wordL i ∧ (s_of γ₂).eval (d0b i) ≠ wordL i then 1 else 0 := by
      intro γ₁ _ γ₂ _
      rw [← Finset.card_filter]
      exact congr_arg Finset.card (by
        ext i; simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and])
    calc ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card
        = ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, ∑ i : P1.I,
            if (s_of γ₁).eval (d0b i) = wordL i ∧ (s_of γ₂).eval (d0b i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun γ₁ hγ₁ => Finset.sum_congr rfl fun γ₂ hγ₂ => hLHS γ₁ hγ₁ γ₂ hγ₂
      _ = ∑ γ₁ ∈ Γ_C, ∑ i : P1.I, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (d0b i) = wordL i ∧ (s_of γ₂).eval (d0b i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : P1.I, ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (d0b i) = wordL i ∧ (s_of γ₂).eval (d0b i) ≠ wordL i then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : P1.I, (S i).card *
            (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hinner : ∀ γ₁ ∈ Γ_C,
              (∑ γ₂ ∈ Γ_C.erase γ₁,
                if (s_of γ₁).eval (d0b i) = wordL i ∧ (s_of γ₂).eval (d0b i) ≠ wordL i
                then 1 else 0) =
              if (s_of γ₁).eval (d0b i) = wordL i then
                (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card else 0 := by
            intro γ₁ _
            split_ifs with h1
            · simp only [h1, true_and, ← Finset.card_filter]
              congr 1; ext γ₂
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hmem⟩, hne⟩; exact ⟨hmem, hne⟩
              · rintro ⟨hmem, hne⟩
                refine ⟨⟨fun hEq => hne (hEq ▸ h1), hmem⟩, hne⟩
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
  have hlo : 41617 * (N * (N - 1)) ≤
      ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card := by
    calc 41617 * (N * (N - 1))
        = ∑ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41617 := by
          have h1 : ∀ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41617 = (N - 1) * 41617 := fun γ₁ hγ₁ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem hγ₁, smul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card :=
          Finset.sum_le_sum fun γ₁ hγ₁ => Finset.sum_le_sum fun γ₂ hγ₂ =>
            hdiff_ge γ₁ hγ₁ γ₂ (Finset.mem_erase.mp hγ₂).2 (Finset.mem_erase.mp hγ₂).1.symm
  have hhi : ∑ i : P1.I, (S i).card *
        (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card ≤
      262144 * (a * (N - a)) := by
    have hcard_I : Fintype.card P1.I = 262144 := by
      rw [show Fintype.card P1.I = Fintype.card (Fin (2 ^ 18)) from rfl, Fintype.card_fin]
      norm_num
    have hterm : ∀ i : P1.I,
        (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card ≤ a * (N - a) := by
      intro i
      let c := (S i).card
      let c' := (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card
      have hsum : c + c' = N := Finset.card_filter_add_card_filter_not _
      have hquad : ∀ x y : ℕ, x + y = N → x ≤ a → x * y ≤ a * (N - a) := fun x y hxy hxa => by
        have hy : y = N - x := by omega
        rw [hy]
        zify [show x ≤ N by omega, show a ≤ N by omega]
        nlinarith
      rcases hdich i with h1 | h2
      · exact hquad c c' hsum h1
      · rw [mul_comm]; exact hquad c' c (by omega) h2
    calc ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (d0b i) ≠ wordL i).card
        ≤ ∑ _i : P1.I, a * (N - a) := Finset.sum_le_sum fun i _ => hterm i
      _ = Fintype.card P1.I * (a * (N - a)) := by simp
      _ = 262144 * (a * (N - a)) := by rw [hcard_I]
  have hcmp : 7 * a * (N - a) ≤ N * (N - 1) :=
    Nat.mul_le_mul hge (by omega)
  have hpos_prod : 1 ≤ a * (N - a) := by
    have : 1 ≤ N - a := by omega
    nlinarith
  have hfinal : 41617 * (7 * a * (N - a)) ≤ 262144 * (a * (N - a)) :=
    (Nat.mul_le_mul_left 41617 hcmp).trans (hlo.trans (hdouble.le.trans hhi))
  have hrew : 41617 * (7 * a * (N - a)) = 291319 * (a * (N - a)) := by ring
  rw [hrew] at hfinal
  nlinarith
theorem r5Q
  (M:Model){Γ:Finset K}
  (F:Family M Γ)
  (hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5588)
  {L0:dTg}{C:Ideal bdH}
  (hC:ge8 178276 (131071+M.gfZ.toNat) L0 C)
  (hG0:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC)))=0)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (v_of:K→ Place (RatFunc L) (ge4 L (ge1 C hC)))
  (hv_z:∀γ∈Γ_C,
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
    (gfC hC (MvPolynomial.X (3:Fin 4)) -
     algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (RatFunc.C (algebraMap K L (M.label γ))))<1)
  (hv_Y:∀γ∈Γ_C,
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
    (gfC hC (MvPolynomial.X (0:Fin 4)) -
     algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (algebraMap (Polynomial L) (RatFunc L) (a7X (F.scalar γ))))<1):
  (Γ_C.card:ℚ) ≤
   (89/10:ℚ)*(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=by
 let Yk:ge4 L (ge1 C hC):=gfC hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.myI Polynomial.X Polynomial.X_ne_zero (by
   rw[←mzS hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have:=hC.myF;simp[gfj];omega
 have hpoleY_le:lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk≤ mzX hC:=fun v=>by
  rw[lyB hYk_ne v,mzX,mz0]
  have hm:=(gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
    (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:dVZ) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):=
  mzV hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 have hdegY_le_a:Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
   (lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk)≤(a:ℤ):=by
  rw[ha_cast];exact Divisor.k1V _ _ hpoleY_le
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_C:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let s_of:K→ L[X]:=fun γ=>a7X (F.scalar γ)
 have hs_inj:Set.InjOn s_of Γ_C:=fun γ₁ hγ₁ γ₂ hγ₂ h=>
  F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
   (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
 have hs_deg:∀γ∈Γ_C,(s_of γ).natDegree≤136659:=fun γ hγ=>by
  dsimp only[s_of,a7X]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.aqL γ (hΓ_sub hγ)).ggZ with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.gfZ at hle
    omega
 let d0b:P1.I→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective d0b:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:P1.I→ L:=fun i=>algebraMap K L (M.word i)
 have hagree:∀γ∈Γ_C,
   178276≤(Finset.univ.filter fun i:P1.I=>(s_of γ).eval (d0b i)=wordL i).card:=by
  intro γ hγ
  let B:=(F.aqL γ (hΓ_sub hγ)).bad
  have hsub:B.support ⊆
    Finset.univ.filter fun i:P1.I=>(s_of γ).eval (d0b i)=wordL i:=by
   intro i hi
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
   dsimp only[s_of,a7X,d0b,wordL]
   rw[Polynomial.eval_map_apply,(F.aqL γ (hΓ_sub hγ)).gg0 i hi]
  exact le_trans B.lGs (Finset.card_le_card hsub)
 have hdich:∀i:P1.I,
   (Γ_C.filter fun γ=>(s_of γ).eval (d0b i)=wordL i).card≤a ∨
   (Γ_C.filter fun γ=>(s_of γ).eval (d0b i)≠wordL i).card≤a:=by
  intro i
  have hv_z':∀γ∈Γ_C,
    Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
     (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)))<1:=
   fun γ hγ=>by rw[←gfD hC];exact hv_z γ hγ
  rcases mAZ (ge1.ggg C hC) hG0 Yk hYk_ne
    Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (d0b i) (wordL i) with h1 | h2
  · left
    have:((Γ_C.filter fun γ=>(s_of γ).eval (d0b i)=wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h1 hdegY_le_a
    omega
  · right
    have:((Γ_C.filter fun γ=>(s_of γ).eval (d0b i)≠wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h2 hdegY_le_a
    omega
 have hlt:Γ_C.card<7*a:=
  r5Y Γ_C s_of hs_inj hs_deg d0b hnode_inj wordL hagree a ha_pos
   hdich
 rw[←ha_cast]
 have hq:(Γ_C.card:ℚ)≤7*(a:ℚ):=by
  have hnat:Γ_C.card≤7*a:=le_of_lt hlt
  exact_mod_cast hnat
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 push_cast
 linarith
end
end a6I.Curve
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzLifts -/
namespace a6I.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open bd8.bd9 (ge8 dTi ge9 myN)
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
lemma gfG{E₁ E₂:Type*} [Field E₁][Field E₂](f:E₁ →+* E₂):
  Function.Injective f:=fun a b h=>by
 by_contra hne
 have h1:=congr_arg f (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
 rw[map_mul,map_sub,map_one,h,sub_self,zero_mul] at h1
 exact zero_ne_one h1
lemma ggU{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C)
  (pt:Fin 4→dVZ)
  (hpt_vanish:∀f∈C,MvPolynomial.aeval pt f=0)
  (zL:L)(hpt3:pt 3=algebraMap (Polynomial L) dVZ (Polynomial.C zL)):
  ∃v:IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))),
   v.asIdeal.under (RatFunc L)[X] =
    Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]) ∧
   (∀p:bdH,v.valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1) ∧
   (∀p:bdH,v.valuation (ge4 L (ge1 C hC))
    (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
     (gft (MvPolynomial.aeval pt p)))<1):=by
 let ev:bdH →+* dVZ:=(MvPolynomial.aeval pt).toRingHom
 have hev_congr:∀p q:bdH,gfC hC p=gfC hC q→ev p=ev q:=fun p q hEq=>by
  have hsub:p-q∈C:=by
   rw[←mzS hC,RingHom.mem_ker,map_sub,hEq,sub_self]
  have h0:ev (p-q)=0:=hpt_vanish (p-q) hsub
  rw[map_sub] at h0
  exact sub_eq_zero.mp h0
 let A:Subring (ge4 L (ge1 C hC)):=(gfC hC).range
 let φ_pt:A →+* dVZ:=
  { toFun:=fun x=>ev x.2.choose
    map_one':=by
     have hEq:gfC hC (1:A).2.choose=gfC hC 1:=by
      rw[(1:A).2.choose_spec,map_one];rfl
     rw[hev_congr _ 1 hEq,map_one]
    map_mul':=fun x y=>by
     have hEq:gfC hC (x*y).2.choose=gfC hC (x.2.choose*y.2.choose):=by
      rw[(x*y).2.choose_spec,map_mul,x.2.choose_spec,y.2.choose_spec];rfl
     rw[hev_congr _ _ hEq,map_mul]
    map_zero':=by
     have hEq:gfC hC (0:A).2.choose=gfC hC 0:=by
      rw[(0:A).2.choose_spec,map_zero];rfl
     rw[hev_congr _ 0 hEq,map_zero]
    map_add':=fun x y=>by
     have hEq:gfC hC (x+y).2.choose=gfC hC (x.2.choose+y.2.choose):=by
      rw[(x+y).2.choose_spec,map_add,x.2.choose_spec,y.2.choose_spec];rfl
     rw[hev_congr _ _ hEq,map_add] }
 have hφ_eval:∀p:bdH,φ_pt ⟨gfC hC p,⟨p,rfl⟩⟩=ev p:=fun p=>
  hev_congr _ p (⟨p,rfl⟩:∃q,gfC hC q=gfC hC p).choose_spec
 let I:Ideal A:=RingHom.ker φ_pt
 have hI_ne_top:I≠ ⊤ := fun htop=>by
  have h1:(1:A)∈I:=by rw[htop];trivial
  rw[RingHom.mem_ker,map_one] at h1
  exact one_ne_zero h1
 obtain⟨V,hA_le_V,hI_nonunits⟩:=
  Ideal.image_subset_nonunits_valuationSubring (K:=ge4 L (ge1 C hC)) I hI_ne_top
 have hPoly4_V:∀p:bdH,gfC hC p∈V:=fun p=>hA_le_V ⟨p,rfl⟩
 have hRF_V:∀r:RatFunc L,algebraMap (RatFunc L) (ge4 L (ge1 C hC)) r∈V:=
  fun r=>by
   have hEq:algebraMap (RatFunc L) (ge4 L (ge1 C hC)) r =
     gfC hC (MvPolynomial.C (gft.symm r)):=by
    rw[mzv,AlgEquiv.apply_symm_apply]
   rw[hEq];exact hPoly4_V _
 have hsub_nonunits:∀p:bdH,
   gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
     (gft (MvPolynomial.aeval pt p))∈V.nonunits:=fun p=>by
  let q:bdH:=p-MvPolynomial.C (MvPolynomial.aeval pt p)
  have hq_eq:gfC hC q =
    gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
     (gft (MvPolynomial.aeval pt p)):=by
   dsimp only[q];rw[map_sub,mzv]
  rw[←hq_eq]
  refine hI_nonunits ⟨⟨gfC hC q,⟨q,rfl⟩⟩, ?_,rfl⟩
  show φ_pt ⟨gfC hC q,⟨q,rfl⟩⟩=0
  rw[hφ_eval q]
  change MvPolynomial.aeval pt (p-MvPolynomial.C (MvPolynomial.aeval pt p))=0
  rw[map_sub,MvPolynomial.aeval_C,Algebra.algebraMap_self,RingHom.id_apply,sub_self]
 have hbase_zL:gft (pt 3)=RatFunc.C zL:=by
  rw[hpt3,gfu];rfl
 have hz_nonunits:
   algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
   algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL)∈V.nonunits:=by
  have h:=hsub_nonunits (MvPolynomial.X (3:Fin 4))
  rwa[gfD hC,MvPolynomial.aeval_X,hbase_zL] at h
 have hz_diff_ne:
   algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) (RatFunc.X:RatFunc (RatFunc L)) -
   algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL)≠0:=by
  have hrew:
    algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) (RatFunc.X:RatFunc (RatFunc L)) -
    algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL) =
    algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
     (RatFunc.X-RatFunc.C (RatFunc.C zL)):=by
   rw[map_sub];congr 1
  rw[hrew]
  refine(map_ne_zero_iff _
   (gfG (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))))).mpr ?_
  rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
  exact(map_ne_zero_iff _ (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
   (Polynomial.X_sub_C_ne_zero (RatFunc.C zL))
 have hV_ne_top:V≠ ⊤ := fun htop=>by
  have hlt1:V.valuation (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL))<1:=hz_nonunits
  have hinvV:(algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL))⁻¹∈V:=by
   rw[htop];trivial
  have hinv_le1:V.valuation
    (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
     algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL))⁻¹≤1:=
   V.valuation_le_one ⟨_,hinvV⟩
  have hmul:=mul_le_mul' (le_refl (V.valuation
   (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
    algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL)))) hinv_le1
  rw[←map_mul,mul_inv_cancel₀ hz_diff_ne,map_one,mul_one] at hmul
  exact not_le_of_gt hlt1 hmul
 obtain⟨P,hP_eq,_⟩:=
  gfq.lal (C:=RatFunc L)
   (L:=ge4 L (ge1 C hC)) V hRF_V hV_ne_top
 cases hP_case:P with
 | inr w=>
  exfalso
  have hz_in_V:
    algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
     (RatFunc.X:RatFunc (RatFunc L))∈V:=by
   rw[←gfD hC];exact hPoly4_V (MvPolynomial.X 3)
  rw[←hP_eq,hP_case,Valuation.mem_valuationSubring_iff] at hz_in_V
  have hX0:
    algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
     (RatFunc.X:RatFunc (RatFunc L))≠0:=
   (map_ne_zero_iff _
    (gfG (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))))).mpr
    RatFunc.X_ne_zero
  have hp:=congr_arg (fun D:Divisor (RatFunc L) (ge4 L (ge1 C hC))=>D (Sum.inr w))
   (lyA (F:=RatFunc L) (K:=ge4 L (ge1 C hC)))
  rw[lyB hX0,k3C] at hp
  have hram:=Place.ramificationIdx_pos (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inr w)
  change 1≤w.asIdeal.ramificationIdx (k1y (RatFunc L)) at hram
  have hord_neg:Place.ord (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inr w)
    (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X)<0:=by omega
  rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inr w) hX0,
   ←WithZero.exp_zero,WithZero.exp_le_exp] at hz_in_V
  omega
 | inl v=>
  rw[hP_case] at hP_eq
  have hval_le_iff:
    ∀x:ge4 L (ge1 C hC),v.valuation (ge4 L (ge1 C hC)) x≤1↔x∈V:=
   fun x=>by rw[←hP_eq];exact(Valuation.mem_valuationSubring_iff _ x).symm
  have hval_lt_of_nonunits:∀x:ge4 L (ge1 C hC),
    x∈V.nonunits→v.valuation (ge4 L (ge1 C hC)) x<1:=fun x hx=>by
   have hxV:x∈V:=V.nonunits_subset hx
   have hle:v.valuation (ge4 L (ge1 C hC)) x≤1:=(hval_le_iff x).mpr hxV
   refine lt_of_le_of_ne hle fun heq=> ?_
   have hx0:x≠0:=fun h0=>by rw[h0,map_zero] at heq;exact zero_ne_one heq
   have hinvV:x⁻¹∈V:=(hval_le_iff x⁻¹).mp (by rw[map_inv₀,heq,inv_one])
   have hlt1:V.valuation x<1:=hx
   have hinv_le1:V.valuation x⁻¹≤1:=V.valuation_le_one ⟨x⁻¹,hinvV⟩
   have hmul:=mul_le_mul' (le_refl (V.valuation x)) hinv_le1
   rw[←map_mul,mul_inv_cancel₀ hx0,map_one,mul_one] at hmul
   exact not_le_of_gt hlt1 hmul
  have hunder:v.asIdeal.under (RatFunc L)[X] =
    Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]):=by
   have hirr:Irreducible (Polynomial.X-Polynomial.C (RatFunc.C zL):(RatFunc L)[X]):=
    Polynomial.irreducible_X_sub_C (RatFunc.C zL)
   have hmax:(Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:
     Set (RatFunc L)[X])).IsMaximal:=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
   have hmem:Polynomial.X-Polynomial.C (RatFunc.C zL)∈v.asIdeal.under (RatFunc L)[X]:=by
    rw[Ideal.mem_comap, ←v.intValuation_lt_one_iff_mem,
     ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap
      (K:=ge4 L (ge1 C hC))]
    change v.valuation (ge4 L (ge1 C hC))
     (algebraMap (gfb (RatFunc L) (ge4 L (ge1 C hC))) (ge4 L (ge1 C hC))
      (algebraMap (RatFunc L)[X] (gfb (RatFunc L) (ge4 L (ge1 C hC)))
       (Polynomial.X-Polynomial.C (RatFunc.C zL))))<1
    rw[←IsScalarTower.algebraMap_apply (RatFunc L)[X]
     (gfb (RatFunc L) (ge4 L (ge1 C hC))) (ge4 L (ge1 C hC)),map_sub]
    have hXeq:algebraMap (RatFunc L)[X] (ge4 L (ge1 C hC)) Polynomial.X =
      algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X:=by
     rw[IsScalarTower.algebraMap_apply (RatFunc L)[X] (RatFunc (RatFunc L))
      (ge4 L (ge1 C hC))]
     rfl
    have hCeq:
      algebraMap (RatFunc L)[X] (ge4 L (ge1 C hC)) (Polynomial.C (RatFunc.C zL)) =
      algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C zL):=
     (IsScalarTower.algebraMap_apply (RatFunc L) (RatFunc L)[X]
      (ge4 L (ge1 C hC)) (RatFunc.C zL)).symm
    rw[hXeq,hCeq]
    exact hval_lt_of_nonunits _ hz_nonunits
   have hle:Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C zL)}:Set (RatFunc L)[X]) ≤
     v.asIdeal.under (RatFunc L)[X]:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
   have hne_top:v.asIdeal.under (RatFunc L)[X]≠ ⊤ := fun htop=>
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal
     (show(1:gfb (RatFunc L) (ge4 L (ge1 C hC)))∈v.asIdeal from by
      have h1:(1:(RatFunc L)[X])∈v.asIdeal.under (RatFunc L)[X]:=by
       rw[htop];trivial
      simpa using h1) isUnit_one)
   exact(hmax.eq_of_le hne_top hle).symm
  exact⟨v,hunder,fun p=>(hval_le_iff _).mpr (hPoly4_V p),
   fun p=>hval_lt_of_nonunits _ (hsub_nonunits p)⟩
lemma toFX_aeval_Xk{K':Type*} [Field K'][Algebra L K']
  [Algebra (k74 L) K'][IsScalarTower L (k74 L) K'](p:Polynomial L):
  toFX L K' (Polynomial.aeval (R:=L) (Xk L K') p) =
   algebraMap (RatFunc L) (ge4 L K') (algebraMap (Polynomial L) (RatFunc L) p):=by
 induction p using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,map_add,hf,hg]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,
   Polynomial.aeval_X,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
   RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  congr 1
  · rw[IsScalarTower.algebraMap_apply L (k74 L) K'];rfl
lemma gf6{K':Type*} [Field K'][Algebra L K']
  [Algebra (k74 L) K'][IsScalarTower L (k74 L) K']
  [FiniteDimensional (k74 L) K'][Algebra.IsSeparable (k74 L) K']
  (S:k6J L K')(hnoX:lgd S (Xk L K'))
  (D:{ D:S.toProjModel.gfg // ge6 S D })
  (x:K')(p:Polynomial L)
  (hx_le:Place.val (RatFunc L) (ge4 L K') (gfJ S hnoX D) (toFX L K' x)≤1)
  (hlt:Place.val (RatFunc L) (ge4 L K') (gfJ S hnoX D)
   (toFX L K' x-algebraMap (RatFunc L) (ge4 L K') (algebraMap L[X] (RatFunc L) p))<1):
  ∃(hxD:x∈D.1.1) (hXD:Xk L K'∈D.1.1),
   IsLocalRing.residue D.1.1 ⟨x,hxD⟩ =
    Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K',hXD⟩) p:=by
 have hxD:x∈D.1.1:=by
  have hsub:=liY S hnoX D
  have hm:x∈k69 D.1.1:=by rw[hsub];exact hx_le
  exact hm
 have hXD:Xk L K'∈D.1.1:=by
  have h:=D.2 (RatFunc.X:RatFunc L)
  rwa[lix] at h
 refine⟨hxD,hXD, ?_⟩
 let aX:D.1.1:=⟨Xk L K',hXD⟩
 have haeval_val:(Polynomial.aeval (R:=L) aX p).1=Polynomial.aeval (R:=L) (Xk L K') p:=
  (Polynomial.aeval_algHom_apply D.1.1.val aX p).symm
 have hdiff_in_D:x-Polynomial.aeval (R:=L) (Xk L K') p∈D.1.1:=by
  rw[←haeval_val];exact D.1.1.sub_mem hxD (Polynomial.aeval aX p).2
 have hdiff_max:
   (⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1)∈IsLocalRing.maximalIdeal D.1.1:=by
  by_cases h0:x-Polynomial.aeval (R:=L) (Xk L K') p=0
  · have hsub0:(⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1)=0:=
     Subtype.ext (by change x-(Polynomial.aeval (R:=L) aX p).1=0;rw[haeval_val];exact h0)
    rw[hsub0];exact(IsLocalRing.maximalIdeal D.1.1).zero_mem
  · have hord_pos:0<S.k7P D.1 (x-Polynomial.aeval (R:=L) (Xk L K') p):=by
     rw[gfK S hnoX D]
     have hfx0:toFX L K' (x-Polynomial.aeval (R:=L) (Xk L K') p)≠0:=
      (map_ne_zero_iff (toFX L K') (toFX L K').injective).mpr h0
     have hlt':Place.val (RatFunc L) (ge4 L K') (gfJ S hnoX D)
       (toFX L K' (x-Polynomial.aeval (R:=L) (Xk L K') p))<1:=by
      rw[map_sub,toFX_aeval_Xk];exact hlt
     rw[Place.ggk (RatFunc L) (ge4 L K') _ hfx0,
      ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt'
     omega
    have hmem_m:=((k67 D.1.1 h0).mp hord_pos).2
    have hEq_sub:(⟨x,hxD⟩-Polynomial.aeval (R:=L) aX p:D.1.1) =
      ⟨x-Polynomial.aeval (R:=L) (Xk L K') p,hdiff_in_D⟩:=
     Subtype.ext (by change x-(Polynomial.aeval (R:=L) aX p).1=_;rw[haeval_val])
    rwa[hEq_sub]
 rw[←sub_eq_zero]
 have hres_aeval:∀q:Polynomial L,
   Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
    IsLocalRing.residue D.1.1 (Polynomial.aeval (R:=L) aX q):=fun q=>by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_X,
    map_mul,map_pow]
   rfl
 rw[hres_aeval p, ←map_sub]
 exact(IsLocalRing.residue_eq_zero_iff _).mpr hdiff_max
lemma gf5{K':Type*} [Field K'][Algebra L K']
  [Algebra (k74 L) K'][IsScalarTower L (k74 L) K']
  [FiniteDimensional (k74 L) K'][Algebra.IsSeparable (k74 L) K']
  (S:k6J L K')
  (D:{ D:S.toProjModel.gfg // ge6 S D })
  (p:Polynomial L)(hp:p≠0)(hXD:Xk L K'∈D.1.1):
  Polynomial.aeval (IsLocalRing.residue D.1.1 ⟨Xk L K',hXD⟩) p≠0:=by
 let r:RatFunc L:=algebraMap L[X] (RatFunc L) p
 have hr0:r≠0:=(map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hp
 have hmem_r:liv L K' r∈D.1.1:=D.2 r
 have hmem_rinv:liv L K' r⁻¹∈D.1.1:=D.2 r⁻¹
 have hprod:(⟨liv L K' r,hmem_r⟩:D.1.1)*⟨liv L K' r⁻¹,hmem_rinv⟩=1:=by
  apply Subtype.ext
  change liv L K' r*liv L K' r⁻¹=1
  rw[←map_mul,mul_inv_cancel₀ hr0,map_one]
 have hres_ne:IsLocalRing.residue D.1.1 ⟨liv L K' r,hmem_r⟩≠0:=fun h0=>by
  have h1:=congr_arg (IsLocalRing.residue D.1.1) hprod
  rw[map_mul,map_one,h0,zero_mul] at h1
  exact zero_ne_one h1
 let aX:D.1.1:=⟨Xk L K',hXD⟩
 have hres_aeval:∀q:Polynomial L,
   Polynomial.aeval (IsLocalRing.residue D.1.1 aX) q =
    IsLocalRing.residue D.1.1 (Polynomial.aeval (R:=L) aX q):=fun q=>by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_X,
    map_mul,map_pow]
   rfl
 have haeval_eq:Polynomial.aeval (R:=L) aX p=⟨liv L K' r,hmem_r⟩:=by
  apply Subtype.ext
  change D.1.1.val (Polynomial.aeval (R:=L) aX p)=liv L K' (algebraMap L[X] (RatFunc L) p)
  rw[←Polynomial.aeval_algHom_apply D.1.1.val aX p,liy]
  rfl
 rw[hres_aeval p,haeval_eq]
 exact hres_ne
def rcq{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C):Finset (ge1 C hC):=
 (((gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset).image
  fun m=>ge1.gfI C hC (MvPolynomial.monomial m (1:dVZ))).filter (· ≠ 0)
lemma rcj{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){x:ge1 C hC}(hx:x∈rcq hC):
  ∃e∈gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
   x=ge1.gfI C hC (MvPolynomial.monomial e (1:dVZ)):=by
 obtain⟨e,he,hEq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
 exact⟨e,(gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp he,hEq.symm⟩
lemma rcs{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C):
  Submodule.span (RatFunc (RatFunc L))
   (((rcq hC).image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
    Set (ge4 L (ge1 C hC)))= ⊤ := by
 rw[eq_top_iff, ←mz6 hC]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 dsimp only
 by_cases hm0:ge1.gfI C hC (MvPolynomial.monomial (bcS m) (1:dVZ))=0
 · rw[hm0,map_zero]
   exact Submodule.zero_mem _
 · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
   refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨bcS m, ?_,rfl⟩,hm0⟩
   refine(gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr ?_
   simpa[gfj,gfk,bcS] using hm
lemma r5K(keep:ggT)
  (M:Model){Γ:Finset K}(F:Family M Γ)
  {T k:ℕ}{L0:dTg}{C:Ideal bdH}(hC:ge8 T k L0 C)
  (Γ_C:Finset K)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (gg1 keep M F γ) p)))<1):
  let Γ_miss:=Γ_C.filter fun γ=>
   Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
  2*(Γ_miss.card:ℤ) +
   Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
    (gfz (RatFunc L) (ge4 L (ge1 C hC))) ≤
   2*Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):=by
 dsimp only
 let S_fin:=rcq hC
 have hS_rr_FX:((S_fin.image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
   Set (ge4 L (ge1 C hC))) ⊆
   (k3Y (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):
    Set (ge4 L (ge1 C hC))):=by
  rintro _ hy
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain⟨e,he,rfl⟩:=rcj hC hx
  exact mzU hC he
 have htame_FX:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))<ringChar (RatFunc L):=by
  rw[ge4.lg8 L,ge4.finrank_eq]
  exact ge1.ggg C hC
 let Γ_miss:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
 obtain⟨b,hb_sub,lar,hb_li⟩:=
  exists_linearIndependent (RatFunc (RatFunc L))
   ((S_fin.image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
    Set (ge4 L (ge1 C hC)))
 let b_basis:Module.Basis b (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)):=
  Module.Basis.mk hb_li
   (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,lar,rcs hC])
 have:Finite b:=Module.Finite.finite_basis b_basis
 let:Fintype b:=Fintype.ofFinite b
 have hcard:Fintype.card b=Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)):=
  (Module.finrank_eq_card_basis b_basis).symm
 let e_b:Fin (Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))) ≃ b:=
  (Fintype.equivFinOfCardEq hcard).symm
 let s:Fin (Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))) →
   ge4 L (ge1 C hC):=
  fun i=>(e_b i:ge4 L (ge1 C hC))
 have hs_exp:∀i, ∃e∈gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
   s i=gfC hC (MvPolynomial.monomial e (1:dVZ)):=fun i=>by
  have hmem:s i∈S_fin.image (toFX L (ge1 C hC)):=Finset.mem_coe.mp (hb_sub (e_b i).2)
  obtain⟨x,hx,hEq⟩:=Finset.mem_image.mp hmem
  obtain⟨e,he,rfl⟩:=rcj hC hx
  exact⟨e,he,hEq.symm⟩
 let mkZ:K→RatFunc L:=fun γ=>RatFunc.C (algebraMap K L (M.label γ))
 have hmkZ_inj:Function.Injective mkZ:=fun γ₁ γ₂ h=>by
  have h1:Polynomial.C (algebraMap K L (M.label γ₁)) =
    Polynomial.C (algebraMap K L (M.label γ₂)):=
   IsFractionRing.injective L[X] (RatFunc L) h
  have h2:M.label γ₁=M.label γ₂:=(algebraMap K L).injective (Polynomial.C_injective h1)
  unfold Model.label at h2
  exact sub_left_inj.mp h2
 let T_miss:Finset (RatFunc L):=Γ_miss.image mkZ
 have hT_card:T_miss.card=Γ_miss.card:=Finset.card_image_of_injective _ hmkZ_inj
 have hs_indep:LinearIndependent (RatFunc (RatFunc L)) s:=hb_li.comp e_b e_b.injective
 have hbound:=lx4.lyu (RatFunc L) (ge4 L (ge1 C hC))
  htame_FX hs_indep (fun i=>hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
   intro t₀ ht₀
   obtain⟨γ,hγm,rfl⟩:=Finset.mem_image.mp ht₀
   have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγm).1
   have hdeg_ne1:Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1:=
    (Finset.mem_filter.mp hγm).2
   refine⟨v_of γ,hv_under γ hγC, ?_⟩
   have hΔ_nn:0≤ mzX hC (Sum.inl (v_of γ)):=mz2 hC _ _
   by_cases hΔ0:mzX hC (Sum.inl (v_of γ))=0
   · right
     refine⟨hΔ0, ?_,fun i=> ?_⟩
     · have:=Place.deg_pos (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ));omega
     · obtain⟨e,_,hs_eq⟩:=hs_exp i
       refine⟨gft
        (MvPolynomial.aeval (gg1 keep M F γ) (MvPolynomial.monomial e (1:dVZ))), ?_⟩
       rw[hs_eq];exact hv_lt γ hγC (MvPolynomial.monomial e 1)
   · left
     intro i
     obtain⟨e,_,hs_eq⟩:=hs_exp i
     rw[hs_eq]
     exact(hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
      (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega))
 rwa[hT_card] at hbound
end
/- QuartzMobile -/
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
abbrev rb1(L0:dTg) (Q:Finset bdH):Prop:=
 Submodule.span dVZ (Q:Set bdH) =
  Submodule.span dVZ ((fun m=>MvPolynomial.monomial m (1:dVZ)) ''
   bd8.gfi.gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0)
lemma rb1.one{L0:dTg}{Q:Finset bdH}(h:rb1 L0 Q):
  (1:bdH)∈Submodule.span dVZ (Q:Set bdH):=by
 rw[h]
 refine Submodule.subset_span ⟨0, ?_, ?_⟩
 · simp[bd8.gfi.gfj]
 · exact(congr_fun (MvPolynomial.monomial_zero' (R:=dVZ) (σ:=Fin 4)) 1).trans
    (map_one MvPolynomial.C)
lemma rb1.rck{L0:dTg}{Q:Finset bdH}(h:rb1 L0 Q)
  (x:Fin 4→dVZ):
  ∃P∈Q,MvPolynomial.aeval x P≠0:=by
 by_contra! h0
 have hh:MvPolynomial.aeval x (1:bdH)=0:=by
  refine Submodule.span_induction (p:=fun p _=>MvPolynomial.aeval x p=0)
   (fun p hp=>h0 p hp) (map_zero _)
   (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,add_zero])
   (fun c p _ hp=>by rw[map_smul,hp,smul_zero]) h.one
 exact one_ne_zero ((map_one _).symm.trans hh)
lemma rb1.ahE{L0:dTg}{Q:Finset bdH}(h:rb1 L0 Q)
  (htd:L0.2.1≤L0.1){keep:ggT}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:Family M Γ)(γ:K)
  (P:bdH)(hP:P∈Q):
  MvPolynomial.aeval (gg1 keep M F γ) P=MvPolynomial.aeval (mge M F γ) P:=by
 have hm:P∈Submodule.span dVZ (Q:Set bdH):=Submodule.subset_span hP
 rw[h,←ggb (a:=((1,0):L[X]×L[X]))
  (b:=(0,1)) (by simp) htd] at hm
 refine Submodule.span_induction (p:=fun p _=>MvPolynomial.aeval (gg1 keep M F γ) p =
  MvPolynomial.aeval (mge M F γ) p) ?_ (by simp)
  (fun _ _ _ _ hx hy=>by rw[map_add,map_add,hx,hy])
  (fun c p _ hp=>by rw[map_smul,map_smul,hp]) hm
 intro p hp
 obtain⟨idx,hidx,rfl⟩:=Finset.mem_image.mp hp
 obtain⟨_,hjl,_,hl⟩:=gfN.mp hidx
 exact r5J keep M F γ _ _ _ _ _
  ⟨hk.1.imp_right (fun h=>by omega),hk.2.imp_right (fun h=>by omega)⟩
lemma rb1.r5O{L0:dTg}{Q:Finset bdH}
  {E Γ₀:Type*} [Field E][Algebra dVZ E][LinearOrderedCommGroupWithZero Γ₀]
  (v:Valuation E Γ₀)(hv_const:∀c:dVZ,c≠0→v (algebraMap dVZ E c)=1)
  (φ:bdH →ₐ[dVZ] E)(h:rb1 L0 Q):
  Q.sup (fun p=>v (φ p)) =
   ((bd8.gfi.k1p L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
    (fun m=>MvPolynomial.monomial m (1:dVZ))).sup (fun p=>v (φ p)):=by
 apply bd8.gfi.k1o v hv_const φ
 rw[h,Finset.coe_image,Set.Finite.coe_toFinset]
theorem r5N{h:ℕ}
  {d0b wordL:Fin (2^18)→ L}(hnode:Function.Injective d0b)
  {L0:dTg}(htd:L0.2.1≤L0.1){keep:ggT}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:Family M Γ){Γ_C:Finset K}(hs:Γ_C⊆Γ)
  (hd:∀γ∈Γ_C,(a7X (F.scalar γ)).natDegree≤131071+h)
  (he:∀(γ:K)(hγ:γ∈Γ_C),
   let S:Finset (Fin (2^18)):=(F.aqL γ (hs hγ)).bad.support
   178276≤S.card∧ ∀i∈S,(a7X (F.scalar γ)).eval (d0b i)=wordL i):
  ∃Q:Finset bdH,rb1 L0 Q ∧
   ∀γ∈Γ_C, ∃g:L[X], ∀p∈Q, ∃q:L[X],
    q.natDegree≤bd8.bd9.gf4 178276 (131071+h) L0 ∧
    MvPolynomial.aeval (gg1 keep M F γ) p=algebraMap L[X] dVZ (g*q):=by
 let A (γ:K):Finset (Fin 262144):=
  if hγ:γ∈Γ_C then (F.aqL γ (hs hγ)).bad.support else ∅
 have ha (γ:K) (hγ:γ∈Γ_C):178276≤(A γ).card:=by
  rw[show A γ=_ from dif_pos hγ]
  exact(he γ hγ).1
 have hv:Set.InjOn (fun γ=>a7X (F.scalar γ)) Γ_C:=by
  intro x hx y hy e
  exact F.distinct (hs hx) (hs hy) (Polynomial.map_injective (algebraMap K L)
   (algebraMap K L).injective e)
 have he' (γ:K) (hγ:γ∈Γ_C):
   ∀i∈A γ,(a7X (F.scalar γ)).eval (d0b i)=wordL i:=by
  rw[show A γ=_ from dif_pos hγ]
  exact(he γ hγ).2
 obtain⟨Q,hQ,huse⟩:=bd8.gfi.rRN.balanced
  (u:=L0.2.2.1) (w:=L0.2.2.2) htd hnode ha he' hv hd
 refine⟨Q,hQ,fun γ hγ=> ?_⟩
 obtain⟨g,hg⟩:=huse γ hγ
  (algebraMap L[X] dVZ (Polynomial.C (algebraMap K L (M.label γ))))
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨q,hq,hq'⟩:=hg p hp
 refine⟨q,hq',?_⟩
 rw[rb1.ahE (L0:=L0) hQ htd hk M F γ p hp]
 exact hq
def rcG{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C)(Q:Finset bdH):Finset (ge1 C hC):=
 ((Q).image (ge1.gfI C hC)).filter (· ≠ 0)
lemma rcH{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C)(Q:Finset bdH){x:ge1 C hC}
  (hx:x∈rcG hC Q):x≠0:=
 (Finset.mem_filter.mp hx).2
lemma rcI{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){Q:Finset bdH}
  (amJ:rb1 L0 Q):
  (rcG hC Q).Nonempty:=by
 by_contra hemp
 rw[Finset.not_nonempty_iff_eq_empty] at hemp
 have hall0:∀p∈Q,ge1.gfI C hC p=0:=by
  intro p hp
  by_contra hne
  have hmem:ge1.gfI C hC p∈rcG hC Q:=
   Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hne⟩
  rw[hemp] at hmem
  exact Finset.notMem_empty _ hmem
 have h1_mem:(1:bdH)∈Submodule.span dVZ (Q:Set bdH):=
  rb1.one amJ
 have h1_zero:ge1.gfI C hC (1:bdH)=0:=by
  refine Submodule.span_induction
   (p:=fun q _=>ge1.gfI C hC q=0) ?_ (map_zero _)
   (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,add_zero])
   (fun c q _ hq=>by
    rw[MvPolynomial.smul_eq_C_mul,map_mul,hq,mul_zero]) h1_mem
  intro q hq
  exact hall0 q (Finset.mem_coe.mp hq)
 rw[map_one] at h1_zero
 exact one_ne_zero h1_zero
lemma rct{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){Q:Finset bdH}
  (amJ:rb1 L0 Q):
  let S_fin:=rcG hC Q
  let hne:(S_fin.image (toFX L (ge1 C hC))).Nonempty:=
   (rcI hC amJ).image _
  gfQ (RatFunc L) (ge4 L (ge1 C hC))
   (S_fin.image (toFX L (ge1 C hC))) hne=mzX hC:=by
 dsimp only
 let S_fin:=rcG hC Q
 have hneS:S_fin.Nonempty:=rcI hC amJ
 let hne:(S_fin.image (toFX L (ge1 C hC))).Nonempty:=hneS.image _
 let:Algebra dVZ (ge4 L (ge1 C hC)):=
  ((algebraMap (RatFunc L) (ge4 L (ge1 C hC))).comp gft.toRingHom).toAlgebra
 let φ:bdH →ₐ[dVZ] ge4 L (ge1 C hC):=
  { toRingHom:=gfC hC
    commutes':=fun r=>mzv hC r }
 ext v
 have hv_const:∀c:dVZ,c≠0 →
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
    (algebraMap dVZ (ge4 L (ge1 C hC)) c)=1:=fun c hc=>by
  change Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
   (algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (gft c))=1
  exact Place.k4h (RatFunc L) (ge4 L (ge1 C hC)) v
   ((map_ne_zero_iff gft gft.injective).mpr hc)
 have hsup_eq:=rb1.r5O
  (Place.val (RatFunc L) (ge4 L (ge1 C hC)) v) hv_const φ amJ
 let dL:ℤ:=gfQ (RatFunc L) (ge4 L (ge1 C hC))
  (S_fin.image (toFX L (ge1 C hC))) hne v
 let dR:ℤ:=mzX hC v
 have hLHS:(Q).sup
   (fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p)) =
   WithZero.exp dL:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    by_cases hp0:ge1.gfI C hC p=0
    · have hev0:gfC hC p=0:=by
       change toFX L (ge1 C hC) (ge1.gfI C hC p)=0
       rw[hp0,map_zero]
      rw[hev0,map_zero];exact zero_le
    · have hmem:gfC hC p∈S_fin.image (toFX L (ge1 C hC)):=
       Finset.mem_image.mpr ⟨ge1.gfI C hC p,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hp0⟩,rfl⟩
      have hev_ne:gfC hC p≠0:=
       (map_ne_zero_iff (toFX L (ge1 C hC)) (toFX L (ge1 C hC)).injective).mpr hp0
      rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hev_ne,
       WithZero.exp_le_exp]
      exact Finset.le_sup' (f:=fun y=> -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v y)
       hmem
  · obtain⟨y,hy_mem,hy_eq⟩:=Finset.exists_mem_eq_sup' hne
     (fun y=> -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v y)
    obtain⟨x,hx_S,rfl⟩:=Finset.mem_image.mp hy_mem
    have hx0:x≠0:=rcH hC Q hx_S
    obtain⟨p,hp_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
    have hev_ne:gfC hC p≠0:=
     (map_ne_zero_iff (toFX L (ge1 C hC)) (toFX L (ge1 C hC)).injective).mpr hx0
    have hdL_eq:dL= -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p):=hy_eq
    rw[hdL_eq, ←Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hev_ne]
    exact Finset.le_sup (f:=fun q=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
     (gfC hC q)) hp_poly
 have hRHS:((bd8.gfi.k1p L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
   (fun m=>MvPolynomial.monomial m (1:dVZ))).sup
   (fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p)) =
   WithZero.exp dR:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hp
    have hm_sh:=(bd8.gfi.k1p L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mp hm
    have hm_bz:m∈gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=
     ⟨hm_sh.2.2.2.2,hm_sh.2.2.1,hm_sh.2.1,hm_sh.2.2.2.1,hm_sh.1⟩
    exact mzU hC hm_bz v
  · by_cases hd0:dR=0
    · rw[hd0,WithZero.exp_zero]
      have h0_mem:MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ) ∈
        (bd8.gfi.k1p L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
         (fun m=>MvPolynomial.monomial m (1:dVZ)):=
       Finset.mem_image.mpr ⟨0,
        (bd8.gfi.k1p _ _ _ _ _).mem_toFinset.mpr
         (by simp[bd8.gfi.gfj]),rfl⟩
      have h1:Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ)))=1:=by
       have:gfC hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ))=1:=by simp
       rw[this,map_one]
      rw[←h1]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
       (gfC hC p)) h0_mem
    · have hnn:0≤dR:=mz2 hC _ v
      have hpos:0<(gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m=>
        (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
         (gfC hC (MvPolynomial.monomial m 1)))).toNat):=by
       dsimp only[dR] at hd0 hnn;rw[mzX,mz0] at hd0 hnn;omega
      have hneM:(gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.Nonempty:=
       ⟨0,(gfl _ _ _ _ _).mem_toFinset.mpr (ggl _ _ _ _ _)⟩
      obtain⟨m,hm_fin,hmax⟩:=Finset.exists_max_image
       (gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset
       (fun m'=>(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hneM
      have hm_eq:(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m 1)))).toNat =
        (gfl L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.sup (fun m'=>
         (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
          (gfC hC (MvPolynomial.monomial m' 1)))).toNat):=
       le_antisymm
        (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
         (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
        (Finset.sup_le hmax)
      have hm_ne:gfC hC (MvPolynomial.monomial m (1:dVZ))≠0:=fun h0=>by
       have hord0:Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v 0=0:=by simp[Place.ord]
       rw[h0,hord0] at hm_eq;simp at hm_eq;omega
      have hdR_eq:dR= -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m 1)):=by
       dsimp only[dR];rw[mzX,mz0, ←hm_eq];omega
      have hm_bz:=(gfl _ _ _ _ _).mem_toFinset.mp hm_fin
      have hm_sh:m∈bd8.gfi.gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=
       ⟨hm_bz.2.2.2.2,hm_bz.2.2.1,hm_bz.2.1,hm_bz.2.2.2.1,hm_bz.1⟩
      have hmem_img:MvPolynomial.monomial m (1:dVZ) ∈
        (bd8.gfi.k1p L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).toFinset.image
         (fun m'=>MvPolynomial.monomial m' (1:dVZ)):=
       Finset.mem_image.mpr ⟨m,
        (bd8.gfi.k1p _ _ _ _ _).mem_toFinset.mpr hm_sh,rfl⟩
      rw[hdR_eq, ←Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hm_ne]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
       (gfC hC p)) hmem_img
 have hexp_eq:WithZero.exp dL=WithZero.exp dR:=by
  rw[←hLHS, ←hRHS]
  exact hsup_eq
 exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)
lemma r5L{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){Q:Finset bdH}
  (amJ:rb1 L0 Q):
  Submodule.span (RatFunc (RatFunc L))
   (((rcG hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC)))= ⊤ := by
 rw[eq_top_iff, ←mz6 hC]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 have hm_sh:bcS m∈bd8.gfi.gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have h1:=hm.1;have h2:=hm.2.1;have h3:=hm.2.2.1;have h4:=hm.2.2.2
  refine⟨?_, ?_, ?_, ?_, ?_⟩<;>simp[bcS]
  · exact h4
  · exact h2
  · exact h1
  · exact h3
 have hmem_span:MvPolynomial.monomial (bcS m) (1:dVZ) ∈
   Submodule.span dVZ (Q:Set bdH):=by
  rw[amJ]
  exact Submodule.subset_span ⟨bcS m,hm_sh,rfl⟩
 change gfC hC (MvPolynomial.monomial (bcS m) (1:dVZ))∈_
 refine Submodule.span_induction
  (p:=fun q _=>gfC hC q∈Submodule.span (RatFunc (RatFunc L))
   (((rcG hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC))))
  ?_ (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ hx hy=>by rw[map_add];exact Submodule.add_mem _ hx hy)
  (fun c q _ hq=>by
   rw[MvPolynomial.smul_eq_C_mul,map_mul,mzv]
   let cRF:RatFunc (RatFunc L):=algebraMap (RatFunc L) (RatFunc (RatFunc L))
    (gft c)
   have hsm:algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (gft c) *
     gfC hC q=cRF•gfC hC q:=by
    rw[Algebra.smul_def]
    congr 1
   rw[hsm]
   exact Submodule.smul_mem _ cRF hq) hmem_span
 intro q hq
 by_cases hq0:ge1.gfI C hC q=0
 · change toFX L (ge1 C hC) (ge1.gfI C hC q)∈_
   rw[hq0,map_zero];exact Submodule.zero_mem _
 · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨ge1.gfI C hC q,
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq),hq0⟩,rfl⟩))
lemma r5M{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){Q:Finset bdH}
  (amJ:rb1 L0 Q):
  let S_fin_sw:Finset (gfr L (ge1 C hC)):=rcG hC Q
  Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (gfr L (ge1 C hC))):Finset (ge5 L (ge1 C hC))):
    Set (ge5 L (ge1 C hC)))= ⊤ := by
 dsimp only
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=rcG hC Q
 let eXZ:ge4 L (ge1 C hC) ≃+* ge5 L (ge1 C hC):=RingEquiv.refl (ge1 C hC)
 rw[eq_top_iff]
 intro y _
 have hy_mem:eXZ.symm y∈Submodule.span (RatFunc (RatFunc L))
   (((rcG hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC))):=by
  rw[r5L hC amJ];trivial
 have hmem:=Submodule.span_induction
  (p:=fun z _=>eXZ z∈Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (gfr L (ge1 C hC))):Finset (ge5 L (ge1 C hC))):
    Set (ge5 L (ge1 C hC))))
  (fun z hz=>by
   obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
   exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
  (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add];exact Submodule.add_mem _ ha hb)
  (fun (r:RatFunc (RatFunc L)) z _ hz=>by
   let r':RatFunc (RatFunc L):=
    k74.k8k L (lg9 L ((k74.k8k L).symm r))
   have hsmul:eXZ (r•z)=r'•eXZ z:=by
    let zK:ge1 C hC:=(toFX L (ge1 C hC)).symm z
    let r0:k74 L:=(k74.k8k L).symm r
    have hr':(k74.k8k L).symm r'=lg9 L r0:=AlgEquiv.symm_apply_apply _ _
    change algebraMap (k74 L) (ge1 C hC) r0*zK =
     algebraMap (k74 L) (ge1 C hC) (lg9 L ((k74.k8k L).symm r'))*zK
    rw[hr',lhc]
   rw[hsmul]
   exact Submodule.smul_mem _ r' hz) hy_mem
 rwa[eXZ.apply_symm_apply] at hmem
lemma rcJ{T k:ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C){Q:Finset bdH}
  (amJ:rb1 L0 Q):
  let S_fin_sw:Finset (gfr L (ge1 C hC)):=rcG hC Q
  let hneZ:(S_fin_sw.image (toFX L (gfr L (ge1 C hC)))).Nonempty:=
   (rcI hC amJ).image _
  let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC))
   (S_fin_sw.image (toFX L (gfr L (ge1 C hC)))) hneZ
  0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z ∧
  Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))) ≤
   2*Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=by
 dsimp only
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=rcG hC Q
 have hneS:(rcG hC Q).Nonempty:=rcI hC amJ
 let S_Z:Finset (ge5 L (ge1 C hC)):=S_fin_sw.image (toFX L (gfr L (ge1 C hC)))
 have hneZ:S_Z.Nonempty:=hneS.image _
 let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC)) S_Z hneZ
 obtain⟨m₀,hm₀⟩:=hneS
 have hm₀_ne:m₀≠0:=rcH hC Q hm₀
 let y₀:ge5 L (ge1 C hC):=toFX L (gfr L (ge1 C hC)) m₀
 have hy₀_mem:y₀∈S_Z:=Finset.mem_image_of_mem _ hm₀
 have hy₀_ne:y₀≠0:=
  (map_ne_zero_iff (toFX L (gfr L (ge1 C hC)))
   (toFX L (gfr L (ge1 C hC))).injective).mpr hm₀_ne
 have hS_Z_ne:∀y∈S_Z,y≠0:=fun y hy=>by
  obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hy
  exact(map_ne_zero_iff (toFX L (gfr L (ge1 C hC)))
   (toFX L (gfr L (ge1 C hC))).injective).mpr (rcH hC Q hm)
 let S_div:Finset (ge5 L (ge1 C hC)):=S_Z.image (· / y₀)
 have h1_div:(1:ge5 L (ge1 C hC))∈S_div:=
  Finset.mem_image.mpr ⟨y₀,hy₀_mem,div_self hy₀_ne⟩
 have hne_div:S_div.Nonempty:=⟨1,h1_div⟩
 let Δ_Z':=lw0 (RatFunc L) (ge5 L (ge1 C hC)) S_div hne_div
 have hΔ_shift:Δ_Z+k3D (RatFunc L) (ge5 L (ge1 C hC)) y₀=Δ_Z':=by
  ext v
  dsimp only[Δ_Z,Δ_Z']
  rw[Finsupp.add_apply,lxj,k3E _ _ hy₀_ne v,
   lw1]
  have hord_div:∀y∈S_Z,
    -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v (y/y₀) =
     -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v y +
     Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v y₀:=fun y hy=>by
   rw[Place.ord_div (RatFunc L) (ge5 L (ge1 C hC)) v (hS_Z_ne y hy) hy₀_ne];ring
  apply le_antisymm
  · rw[←le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun y hy=> ?_
    have hmem:y/y₀∈S_div:=Finset.mem_image_of_mem _ hy
    have hle:=Finset.le_sup' (f:=fun u=>
     max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v u)) hmem
    have hmax:=le_max_right (0:ℤ)
     (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v (y/y₀))
    have hd:=hord_div y hy
    omega
  · refine Finset.sup'_le _ _ fun u hu=> ?_
    obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
    rw[hord_div y hy]
    refine max_le ?_ ?_
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v x) hy₀_mem
      omega
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v x) hy
      omega
 have hdeg_eq:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z =
   Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z':=by
  have h:=congr_arg (Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))) hΔ_shift
  rw[Divisor.deg_add,k1X (RatFunc L) (ge5 L (ge1 C hC)) hy₀_ne,
   add_zero] at h
  exact h
 have hΔ_Z'_nn:0≤Δ_Z':=fun v=>by
  dsimp only[Δ_Z'];rw[lw1]
  exact le_trans (le_max_left 0 _)
   (Finset.le_sup' (f:=fun m=>
    max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v m)) h1_div)
 have hdeg_nn:0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=by
  rw[hdeg_eq]
  have h:=Divisor.k1V (RatFunc L) (ge5 L (ge1 C hC)) hΔ_Z'_nn
  rwa[Divisor.deg_zero] at h
 have hS_div_rr:(S_div:Set (ge5 L (ge1 C hC))) ⊆
   (k3Y (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z':Set (ge5 L (ge1 C hC))):=by
  intro u hu v
  have hu_fin:u∈S_div:=Finset.mem_coe.mp hu
  by_cases hu0:u=0
  · rw[hu0,map_zero];exact bot_le
  · rw[Place.k4j (RatFunc L) (ge5 L (ge1 C hC)) v hu0]
    dsimp only[Δ_Z'];rw[lw1]
    have hle:=Finset.le_sup' (f:=fun z=>
     max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v z)) hu_fin
    omega
 have hS_div_spans:Submodule.span (RatFunc (RatFunc L))
   (S_div:Set (ge5 L (ge1 C hC)))= ⊤ := by
  rw[eq_top_iff]
  intro z _
  have hzy₀:z*y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_Z:Set (ge5 L (ge1 C hC))):=by
   rw[r5M hC amJ];trivial
  have hdiv_mem:(z*y₀)/y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_div:Set (ge5 L (ge1 C hC))):=by
   refine Submodule.span_induction
    (p:=fun w _=>w/y₀∈Submodule.span (RatFunc (RatFunc L))
     (S_div:Set (ge5 L (ge1 C hC))))
    (fun w hw=>Submodule.subset_span (Finset.mem_coe.mpr
     (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))))
    (by rw[zero_div];exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb=>by rw[add_div];exact Submodule.add_mem _ ha hb)
    (fun r w _ hw=>by
     rw[Algebra.smul_def,mul_div_assoc, ←Algebra.smul_def]
     exact Submodule.smul_mem _ r hw) hzy₀
  rwa[mul_div_cancel_right₀ z hy₀_ne] at hdiv_mem
 have htame_FZ:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (ge5 L (ge1 C hC))<ringChar (RatFunc L):=by
  rw[ge4.lg8 L]
  change ringChar L=0∨Module.finrank (k74 L) (gfr L (ge1 C hC))<ringChar L
  rw[(gfr.finrank_eq L (ge1 C hC)).2]
  exact ge1.ggg C hC
 have hG_le:=lx4.lyb
  (RatFunc L) (ge5 L (ge1 C hC)) htame_FZ hS_div_rr hS_div_spans
 rw[←hdeg_eq] at hG_le
 exact⟨hdeg_nn,hG_le⟩
end
end
end a6I.Curve
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCurve -/
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
namespace a6I.Curve
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open bd8.bd9 (ge8 dTi ge9 myN)
lemma r5U(keep:ggT)
  (M:Model){Γ:Finset K}(F:Family M Γ)
  (hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5588)
  {L0:dTg}{C:Ideal bdH}
  (hC:ge8 178276 (131071+M.gfZ.toNat) L0 C)
  (hkeep:Admissible keep L0)
  (hG_pos:0<Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))))
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (gg1 keep M F γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (gg1 keep M F γ) p)))<1):
  let k_deg:ℕ:=131071+M.gfZ.toNat
  let ε:ℚ:=1-(1000*(dTi 178276 k_deg L0:ℚ))/(129*(bb9:ℚ))
  (Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=by
 dsimp only
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let ε:ℚ:=1-(1000*(dTi 178276 k_deg L0:ℚ))/(129*(bb9:ℚ))
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):=
  mzV hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 let d0b:Fin (2^18)→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective d0b:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:Fin (2^18)→ L:=fun i=>algebraMap K L (M.word i)
 have hsL_deg:∀γ∈Γ_C,(a7X (F.scalar γ)).natDegree≤k_deg:=fun γ hγ=>by
  dsimp only[a7X,k_deg]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.aqL γ (hΓ_sub hγ)).ggZ with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.gfZ at hle
    omega
 have hsL_match:∀(γ:K) (hγ:γ∈Γ_C),
   let S_γ:Finset (Fin (2^18)):=(F.aqL γ (hΓ_sub hγ)).bad.support
   178276≤S_γ.card∧ ∀i∈S_γ,(a7X (F.scalar γ)).eval (d0b i)=wordL i:=by
  intro γ hγ
  refine⟨(F.aqL γ (hΓ_sub hγ)).bad.lGs,fun i hi=> ?_⟩
  dsimp only[a7X,d0b,wordL]
  rw[Polynomial.eval_map_apply,(F.aqL γ (hΓ_sub hγ)).gg0 i hi]
 · obtain⟨Q,amJ,hB_factor⟩:=r5N (h:=M.gfZ.toNat)
    hnode_inj hC.myG.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
   let S_fin:=rcG hC Q
   have hne_S:S_fin.Nonempty:=rcI hC amJ
   have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>rcH hC Q hm
   have hmiss_bound:=r5K keep M F hC Γ_C v_of hv_under hv_le hv_lt
   obtain⟨hb0_nn,hG_le⟩:=rcJ hC amJ
   let S_fin_sw:Finset (gfr L (ge1 C hC)):=S_fin
   let hneZ:(S_fin_sw.image (toFX L (gfr L (ge1 C hC)))).Nonempty:=hne_S.image _
   let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC))
    (S_fin_sw.image (toFX L (gfr L (ge1 C hC)))) hneZ
   let b_0:ℕ:=(Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z).toNat
   have hb0_cast:(b_0:ℤ)=Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=
    Int.toNat_of_nonneg hb0_nn
   let Γ_rat:Finset K:=Γ_C.filter fun γ=>
    Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1
   let Γ_miss:Finset K:=Γ_C.filter fun γ=>
    Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
   have hcard_split:Γ_rat.card+Γ_miss.card=Γ_C.card:=
    Finset.card_filter_add_card_filter_not _
   obtain⟨S,_,hnef,hAA,hBB,hAB_eq,_,_,hRA_eq,hRB_eq,hnoX,hnoZ⟩:=
    gfE (C:=L) (K:=ge1 C hC) (ge1.ggg C hC)
   have hAB_pos:0< inter S (gfo.gf0 S) (gfo.gf1 S):=by
    rw[hAB_eq,ge1.gfH C hC];have:=hC.deg_pos;omega
   have hG_S_pos:0< inter S (gfB S) (gfo.gf1 S):=by
    rw[hRB_eq];exact hG_pos
   have hDA_le:inter S (gfP S S_fin hne_S) (gfo.gf0 S)≤(a:ℤ):=by
    rw[gfR S hnoX S_fin hne_S,
     rct hC amJ,ha_cast]
   have hDB_eq:inter S (gfP S S_fin hne_S) (gfo.gf1 S)=(b_0:ℤ):=by
    rw[gfS S hnoZ S_fin hne_S];exact hb0_cast.symm
   have hG_S_le:inter S (gfB S) (gfo.gf1 S)≤2*(b_0:ℤ):=by
    rw[hRB_eq,hb0_cast];exact hG_le
   have hmiss_S:2*(Γ_miss.card:ℤ) +
     inter S (gfB S) (gfo.gf0 S)≤2*(a:ℤ):=by
    rw[hRA_eq,ha_cast];exact hmiss_bound
   let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
   have hz_inj:Set.InjOn z_of Γ_rat:=fun γ₁ _ γ₂ _ h=>by
    have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
    unfold Model.label at hlbl
    exact sub_left_inj.mp hlbl
   let C_pair:K→{ D:S.toProjModel.gfg // ge6 S D }:=fun γ=>
    (gfJ S hnoX).symm (Sum.inl (v_of γ))
   let C_i:K→ S.toProjModel.gfg:=fun γ=>(C_pair γ).1
   have hG_lift:∀γ∈Γ_rat,ge7 S (z_of γ) (C_i γ):=fun γ hγ=>by
    have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
    have hdeg1:Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1:=
     (Finset.mem_filter.mp hγ).2
    constructor
    · rw[gfK S hnoX (C_pair γ),Equiv.apply_symm_apply]
      have hfx_eq:
        toFX L (ge1 C hC) (zk L (ge1 C hC)-algebraMap L (ge1 C hC) (z_of γ)) =
        gfC hC (MvPolynomial.X (3:Fin 4)) -
         algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)):=by
       rw[map_sub,gfD hC];rfl
      rw[hfx_eq]
      have hlt:=hv_lt γ hγC (MvPolynomial.X (3:Fin 4))
      have h3:gft
        (MvPolynomial.aeval (gg1 keep M F γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
        RatFunc.C (z_of γ):=by
       rw[MvPolynomial.aeval_X]
       change gft
        (algebraMap (Polynomial L) dVZ (Polynomial.C (z_of γ)))=RatFunc.C (z_of γ)
       rw[gfu];rfl
      rw[h3] at hlt
      have hne:gfC hC (MvPolynomial.X (3:Fin 4)) -
        algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ))≠0:=by
       rw[gfD hC]
       have hrew:
         algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
          (RatFunc.X:RatFunc (RatFunc L)) -
         algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)) =
         algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
          (RatFunc.X-RatFunc.C (RatFunc.C (z_of γ))):=by
        rw[map_sub];congr 1
       rw[hrew]
       refine(map_ne_zero_iff _
        (gfG (algebraMap (RatFunc (RatFunc L))
         (ge4 L (ge1 C hC))))).mpr ?_
       rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
       exact(map_ne_zero_iff _
        (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
        (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
      change Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) _<1 at hlt
      rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) hne,
       ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt
      omega
    · rw[gfL S hnoX (C_i γ) (C_pair γ).2,
       Equiv.apply_symm_apply,hdeg1];rfl
   have hpoly_lift:∀γ∈Γ_rat, ∃g:L[X],
     (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i γ).1,IsLocalRing.residue (C_i γ).1 ⟨m₀,hm₀⟩≠0) ∧
     (∀m∈S_fin, ∃(q:L[X])(hmC:m∈(C_i γ).1)(hXC:Xk L (ge1 C hC)∈(C_i γ).1),
      q.natDegree≤bd8.bd9.gf4 178276 k_deg L0 ∧
      IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
       Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (ge1 C hC),hXC⟩)
        (g*q)):=by
    intro γ hγ
    have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
    obtain⟨g,factors⟩:=hB_factor γ hγC
    refine⟨g, ?_, ?_⟩
    · obtain⟨P_idx,hidx,hp'⟩:=rb1.rck amJ (gg1 keep M F γ)
      obtain⟨q,_,hev_eq⟩:=factors P_idx hidx
      let p:=g*q
      have hp_ne:p≠0:=by
       intro h0
       apply hp'
       exact hev_eq.trans ((congrArg (algebraMap L[X] dVZ) h0).trans (map_zero _))
      let m₀:ge1 C hC:=ge1.gfI C hC P_idx
      have hm₀_ne:m₀≠0:=by
       intro h0
       have hmemC:P_idx∈C:=by
        rw[←ge1.gfM C hC,RingHom.mem_ker];exact h0
       have hev0:MvPolynomial.aeval (gg1 keep M F γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
       rw[hev_eq] at hev0
       exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] dVZ)).mp hev0)
      have hm₀_S:m₀∈S_fin:=
       Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx,hm₀_ne⟩
      have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
        (gfJ S hnoX (C_pair γ)) (toFX L (ge1 C hC) m₀)≤1:=by
       rw[Equiv.apply_symm_apply];exact hv_le γ hγC P_idx
      have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
        (gfJ S hnoX (C_pair γ))
        (toFX L (ge1 C hC) m₀ -
         algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (algebraMap L[X] (RatFunc L) p))<1:=by
       rw[Equiv.apply_symm_apply]
       have h:=hv_lt γ hγC P_idx
       rw[hev_eq,gfu] at h
       exact h
      obtain⟨hm₀C,hXC,hres⟩:=gf6 S hnoX (C_pair γ) m₀ p hx_le hx_lt
      refine⟨m₀,hm₀_S,hm₀C, ?_⟩
      rw[hres]
      exact gf5 S (C_pair γ) p hp_ne hXC
    ·
     intro m hm
     obtain⟨P_idx,hP_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hm).1
     obtain⟨q,hq_deg,hev_eq⟩:=factors P_idx hP_poly
     have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
       (gfJ S hnoX (C_pair γ))
       (toFX L (ge1 C hC) (ge1.gfI C hC P_idx))≤1:=by
      rw[Equiv.apply_symm_apply]
      exact hv_le γ hγC P_idx
     have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
       (gfJ S hnoX (C_pair γ))
       (toFX L (ge1 C hC) (ge1.gfI C hC P_idx) -
        algebraMap (RatFunc L) (ge4 L (ge1 C hC))
         (algebraMap L[X] (RatFunc L) (g*q)))<1:=by
      rw[Equiv.apply_symm_apply]
      have h:=hv_lt γ hγC P_idx
      rw[hev_eq,gfu] at h
      exact h
     obtain⟨hmC,hXC,hres⟩:=
      gf6 S hnoX (C_pair γ) _ (g*q) hx_le hx_lt
     exact⟨q,hmC,hXC,hq_deg,hres⟩
   have hp_pos:0<ringChar L:=by rw[gf7];decide
   have heps_char:1000*dTi 178276 k_deg L0<129*ringChar L:=by
    rw[gf7];exact hC.eps_pos
   have hcore:=lxg hnoX hnoZ (ge1.ggg C hC) hnef hAA hBB hAB_pos
    hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (dTi 178276 k_deg L0)
    (bd8.bd9.gf4 178276 k_deg L0) (bd8.bd9.rUH 178276 k_deg L0) heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
   rw[hcard_split,gf7] at hcore
   rw[←ha_cast]
   dsimp only[k_deg,ε] at hcore ⊢
   simpa using hcore
theorem npA(keep:ggT):
 ∀(M:Model) {Γ:Finset K}
  (F:Family M Γ),
  0≤M.gfZ→M.gfZ≤5588 →
  ∀(L0:dTg) (C:Ideal bdH),
   (Admissible keep L0) →
   ge8 178276 (131071+M.gfZ.toNat) L0 C →
   ∀(Γ_C:Finset K),
    Γ_C⊆Γ →
    (∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (gg1 keep M F γ) f=0) →
    ((10000*Γ_C.card:ℕ):ℚ) ≤
     (ge9 178276 (131071+M.gfZ.toNat) L0:ℚ)*gfy C L0:=by
 intro M Γ F hoh_lo hoh_hi L0 C hkeep hC Γ_C hΓ_sub hΓ_vanish
 by_cases hΓ_empty:Γ_C= ∅
 · rw[hΓ_empty,Finset.card_empty,mul_zero,Nat.cast_zero]
   have hdeg_nn:(0:ℚ)≤gfy C L0:=by
    rw[mzs hC]
    have:=mzV hC
    exact_mod_cast (show(0:ℤ)≤_ by omega)
   exact mul_nonneg (Nat.cast_nonneg _) hdeg_nn
 obtain⟨γ_def,hγ_def⟩:=Finset.nonempty_iff_ne_empty.mpr hΓ_empty
 have hex_place:∀γ∈Γ_C,
   ∃v:IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))),
    v.asIdeal.under (RatFunc L)[X] =
     Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
      Set (RatFunc L)[X]) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC))
     (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (gft (MvPolynomial.aeval (gg1 keep M F γ) p)))<1):=
  fun γ hγ=>ggU hC (gg1 keep M F γ) (hΓ_vanish γ hγ)
   (algebraMap K L (M.label γ)) rfl
 let v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))):=
  fun γ=>if hγ:γ∈Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
 have hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]):=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.1
 have hv_le:∀γ∈Γ_C, ∀p:bdH,
   (v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.1
 have hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (gg1 keep M F γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let ε:ℚ:=1-(1000*(dTi 178276 k_deg L0:ℚ))/(129*(bb9:ℚ))
 have hdeg_nn:(0:ℚ) ≤
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=by
  have:=mzV hC
  exact_mod_cast (show(0:ℤ)≤_ by omega)
 have hG_nn:0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))):=by
  unfold Divisor.deg;rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (gfA (RatFunc L) (ge5 L (ge1 C hC)) P) (Nat.cast_nonneg _)
 have hmain_bound:(Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=by
  by_cases hG0:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
    (gfz (RatFunc L) (ge5 L (ge1 C hC)))=0
  · have hv_z:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
      (gfC hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (RatFunc.C (algebraMap K L (M.label γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (3:Fin 4))
     have h3:gft
       (MvPolynomial.aeval (gg1 keep M F γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
       RatFunc.C (algebraMap K L (M.label γ)):=by
      rw[MvPolynomial.aeval_X]
      change gft
       (algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L (M.label γ)))) =
       RatFunc.C (algebraMap K L (M.label γ))
      rw[gfu];rfl
     rw[h3] at h;exact h
    have hv_Y:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
      (gfC hC (MvPolynomial.X (0:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (algebraMap L[X] (RatFunc L) (a7X (F.scalar γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (0:Fin 4))
     have h0:gft
       (MvPolynomial.aeval (gg1 keep M F γ) (MvPolynomial.X (R:=dVZ) (0:Fin 4))) =
       algebraMap L[X] (RatFunc L) (a7X (F.scalar γ)):=by
      rw[MvPolynomial.aeval_X]
      change gft
       (algebraMap (Polynomial L) dVZ (a7X (F.scalar γ)))=_
      exact gfu _
     rw[h0] at h;exact h
    have h89:=r5Q M F hoh_lo hoh_hi hC hG0
     Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
    exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
  · exact r5U keep M F hoh_lo hoh_hi hC hkeep
     (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hΓ_sub hΓ_vanish v_of hv_under hv_le hv_lt
 rw[mzs hC]
 have hK:=myN 178276 k_deg L0 hC.eps_pos
 calc ((10000*Γ_C.card:ℕ):ℚ)
   = (10000:ℚ)*(Γ_C.card:ℚ):=by push_cast;ring
  _≤(10000:ℚ)*(max (89/10:ℚ) (4*(1+ε)/ε^2) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ)):=
    mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
  _=((10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=
    (mul_assoc _ _ _).symm
  _≤(ge9 178276 k_deg L0:ℚ) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=
    mul_le_mul_of_nonneg_right hK hdeg_nn
end
end a6I.Curve
/- QuartzBridge -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open dRo.dTh (bb9 dVZ bdH)
open bd8.bd9 (ge8 dTi ge9)
open bd8.dTf (dTg gfy)
open geU (gft gfu)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
def ggX(keep:ggT)(g:a5j)(z:K):Fin 4→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (g z)
 ![ι sL,if keep.first then ι sL.derivative else 0,
  if keep.second then ι (Polynomial.hasseDeriv 2 sL) else 0,
  ι (Polynomial.C (algebraMap K L z))]
theorem npL(h:Input r g t B V F a w)(keep:ggT)(z:K):
  gg1 keep _ (npK h) z=ggX keep g z:=by
 simp only[gg1,npK,model,Model.label,sub_zero]
 rfl
theorem r5T(keep:ggT)(g:a5j):
  Function.Injective (fun z=>ggX keep g z 3):=by
 intro x y h
 apply(algebraMap K L).injective
 apply Polynomial.C_injective
 exact IsFractionRing.injective (Polynomial L) dVZ h
theorem qqQ(h:Input r g t B V F a w)(keep:ggT):
  Set.InjOn (fun z=>ggX keep g z 0) t:=by
 intro x hx y hy hxy
 apply h.inj hx hy
 apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
 exact IsFractionRing.injective (Polynomial L) dVZ hxy
theorem npx{T k T' k':ℕ}{L0:dTg}{C:Ideal bdH}
  (hC:ge8 T k L0 C)
  (heps:1000*dTi T' k' L0<129*bb9):
  ge8 T' k' L0 C:=
 ⟨hC.isPrime,hC.myG,hC.myF,heps,hC.myJ,hC.myI,hC.myK,
  hC.deg_pos,hC.myH,hC.myL⟩
theorem r5R{k:ℕ}{L0:dTg}(heps:1000*dTi 178276 k L0<129*bb9):
  1000*dTi 179108 k L0<129*bb9:=by
 exact heps
theorem m6q{T k k':ℕ}{L0:dTg}(hk:k≤k'):
  dTi T k L0≤dTi T k' L0:=by
 unfold dTi bd8.bd9.gf4
 dsimp only
 split_ifs<;>gcongr
theorem mWI{T k:ℕ}{L0:dTg}(hlam:dTi T k L0≤18720360):
  1000*dTi T k L0<129*bb9∧ge9 T k L0≤89000:=by
 constructor
 · change _<274861129857
   omega
 unfold ge9
 dsimp only
 apply max_le le_rfl
 set a:=129*bb9-1000*dTi T k L0
 have ha:256140769857≤a:=by
  change 256140769857≤274861129857-_
  omega
 have ha0:0<a:=by omega
 rw[Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha0 ha0)]
 change 40000*274861129857*(274861129857+a)+a*a-1≤_
 have h2:40000*274861129857*(274861129857+a)≤89000*(a*a):=by
  nlinarith only[ha,sq_nonneg (a-256140769857),Nat.sub_add_cancel ha]
 omega
theorem np9{d k:ℕ}(hd:d≤700)(hk:k≤136659):
  1000*dTi 178276 k (d,0,0,0)<129*bb9 ∧
  ge9 178276 k (d,0,0,0)≤89000:=by
 apply mWI
 apply(m6q hk).trans
 refine(bd8.bd9.rUI _ _ _).trans ?_
 refine(bd8.bd9.qq7).trans ?_
 change 15420*(d-0)+bd8.bd9.bec (d-0)+136659*0≤18720360
 have:=bd8.bd9.gg3 (d-0)
 omega
end Curve
open Curve
theorem Input.myL(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (keep:ggT){L0:dTg}{C:Ideal bdH}(hk:Admissible keep L0)
  (hC:ge8 178276 (131071+(B.natDegree-a)) L0 C)
  (hv:∀z∈Γ, ∀f∈C,eval (ggX keep g z) f=0):
  ((10000*Γ.card:ℕ):ℚ) ≤
   (ge9 178276 (131071+(B.natDegree-a)) L0:ℚ)*gfy C L0:=by
 have hm:(model r (B.natDegree-a)).gfZ.toNat=B.natDegree-a:=by simp[model]
 have hs:0≤(model r (B.natDegree-a)).gfZ:=by simp[model]
 have ht:(model r (B.natDegree-a)).gfZ≤5588:=by
  have:=h.upper
  simp only[model]
  omega
 have hc:=npA keep _ (npK h) hs ht L0 C hk
 rw[hm] at hc
 refine hc hC Γ hΓ ?_
 intro z hz f hf
 rw[npL]
 exact hv z hz f hf
end a6I
end
namespace a6I.aae
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
/- QuartzCensus -/
section
structure Core(C:Ideal bdH):Prop where
 isPrime:C.IsPrime
 myJ:∀f:Polynomial dVZ,f≠0 →
  Polynomial.aeval (MvPolynomial.X (3:Fin 4)) f∉C
 myI:∀f:Polynomial dVZ,f≠0 →
  Polynomial.aeval (MvPolynomial.X (0:Fin 4)) f∉C
 myK:Module.Finite gdz (Poly3Z ⧸ C.map toPoly3Z)
 deg_pos:1≤Module.finrank gdz (Poly3Z ⧸ C.map toPoly3Z)
 myH:Module.finrank gdz (Poly3Z ⧸ C.map toPoly3Z)<bb9
def gdA(C:Ideal bdH)(S:Set (Fin 3 →₀ ℕ)):Prop:=
 Submodule.span gdz ((fun m=>Ideal.Quotient.mk (C.map toPoly3Z)
  (MvPolynomial.monomial m (1:gdz))) '' S)= ⊤
def Rectangle(d a:ℕ):Set (Fin 3 →₀ ℕ):=
 {m | m 0≤d∧m 1≤a∧m 2=0}
def Slice(s:dTg):Set (Fin 3 →₀ ℕ):=
 gfk s.1 s.2.1 s.2.2.1 s.2.2.2
abbrev Witness(C:Ideal bdH) (D:ℕ):=
 ge8 0 0 (D,D,D,2*D) C
def m6A(g:a5j)(z:K):Fin 4→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 ![ι (a7X (g z)),ι (Polynomial.C (algebraMap K L (σ z))),0,
  ι (Polynomial.C (algebraMap K L z))]
def m6b(C:Ideal bdH)(i:Fin 4)(n:ℕ):Prop:=
 ∀D (hC:Witness C D),Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
  (mzY hC ({0,Finsupp.single i 1}:Set (Fin 4 →₀ ℕ)))≤(n:ℤ)
end
/- QuartzWitness -/
section
open geU (myW myV)
variable{C:Ideal bdH}{P J:Ideal Poly3Z}
lemma Core.prime(h:Core C):(C.map toPoly3Z).IsPrime:=by
 let:Algebra bdH Poly3Z:=toPoly3Z.toAlgebra
 have hloc:=myV
 have hdisj:Disjoint (myW:Set bdH) (C:Set bdH):=by
  rw[Set.disjoint_left]
  rintro _ ⟨f,hf,rfl⟩ hm
  exact h.myJ f hf hm
 exact IsLocalization.isPrime_of_isPrime_disjoint myW Poly3Z C h.isPrime hdisj
lemma r5S{R:Type} [Field R]{P:Ideal (MvPolynomial (Fin 3) R)}(h:P.IsPrime)
  (hi:∀i:Fin 3,IsIntegral R (Ideal.Quotient.mk P (MvPolynomial.X i))):
  P.IsMaximal:=by
 let _:P.IsPrime:=h
 let _:IsDomain (MvPolynomial (Fin 3) R ⧸ P):=Ideal.Quotient.isDomain _
 have ha:Algebra.IsIntegral R (MvPolynomial (Fin 3) R ⧸ P):=by
  constructor
  intro x
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C a=>
   change IsIntegral R (algebraMap R (MvPolynomial (Fin 3) R ⧸ P) a)
   exact isIntegral_algebraMap
  | add f g hf hg=>rw[map_add];exact hf.add hg
  | mul_X f i hf=>rw[map_mul];exact hf.mul (hi i)
 have hinj:Function.Injective (algebraMap R (MvPolynomial (Fin 3) R ⧸ P)):=RingHom.injective _
 have hf:IsField (MvPolynomial (Fin 3) R ⧸ P):=
  (Algebra.IsIntegral.isField_iff_isField (R:=R) (S:=MvPolynomial (Fin 3) R ⧸ P) hinj).mp
   (Field.toIsField R)
 exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hf
lemma r5V(P:Ideal Poly3Z)(i:Fin 3)(f:Polynomial gdz):
  Polynomial.aeval (MvPolynomial.X i) f∈P↔
   Polynomial.aeval (Ideal.Quotient.mk P (MvPolynomial.X i)) f=0:=by
 rw[←Ideal.Quotient.eq_zero_iff_mem]
 exact Iff.of_eq (congrArg (fun x=>x=0)
  (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ gdz P) (MvPolynomial.X i) f).symm)
lemma Core.relations(h:Core C):
  ∃R:Fin 3→ Poly3Z,(Ideal.span {R 0,R 1,R 2}).IsMinimalPrime (C.map toPoly3Z):=by
 let I:=C.map toPoly3Z
 have hi:I.IsPrime:=h.prime
 let _:Module.Finite gdz (Poly3Z ⧸ I):=h.myK
 have ha:Algebra.IsIntegral gdz (Poly3Z ⧸ I):=Algebra.IsIntegral.of_finite gdz _
 have hc (i:Fin 3):∃f:Polynomial gdz,f.Monic ∧
   Polynomial.aeval (MvPolynomial.X i) f∈I:=by
  obtain⟨f,hf,he⟩:=ha.isIntegral (Ideal.Quotient.mk I (MvPolynomial.X i))
  exact⟨f,hf,(r5V I i f).mpr he⟩
 choose f hf hmem using hc
 let R:Fin 3→ Poly3Z:=fun i=>Polynomial.aeval (MvPolynomial.X i) (f i)
 have hs:Ideal.span {R 0,R 1,R 2}≤I:=by
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl|rfl)
  · exact hmem _
  · exact hmem _
  · exact hmem _
 refine⟨R,⟨hi,hs⟩,?_⟩
 intro J hJ hJI
 have hm:J.IsMaximal:=by
  refine r5S hJ.1 fun i=>⟨f i,hf i,(r5V J i _).mp ?_⟩
  apply hJ.2
  exact Ideal.subset_span (show R i∈({R 0,R 1,R 2}:Set Poly3Z) by fin_cases i<;>simp)
 exact(hm.eq_of_le hi.ne_top hJI).ge
lemma Core.witness(h:Core C):∃D,Witness C D:=by
 obtain⟨R,hr⟩:=h.relations
 let B:=Finset.univ.sup fun i=>(R i).support.sup fun d=>d 0+d 1+d 2
 let D:=3*B+1
 let cap:dTg:=(B,B,B,2*B)
 refine⟨D,h.isPrime,?_,?_,?_,h.myJ,h.myI,h.myK,h.deg_pos,h.myH,
  fun _=>cap,R,?_,?_,?_,?_,?_,?_,hr⟩
 · simp only[geX];omega
 · unfold D;omega
 · apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (bd8.bd9.rUI _ _ _))
   simp[bd8.bd9.gf4,bd8.bd9.bec,bb9]<;>split_ifs<;>omega
 · intro i;simp only[geX,cap];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · dsimp[cap,D];omega
 · intro i d hd
   have hb:d 0+d 1+d 2≤B:=
    le_trans (Finset.le_sup (f:=fun d:Fin 3 →₀ ℕ=>d 0+d 1+d 2) hd)
     (Finset.le_sup (f:=fun i=>(R i).support.sup fun d=>d 0+d 1+d 2) (Finset.mem_univ i))
   change d 2≤B∧d 1+d 2≤B∧d 1+2*d 2≤2*B∧d 0+d 1+d 2≤B
   omega
end
end
end a6I.aae
/- QuartzAtlas -/
namespace a6I.aae
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
open geU (toPoly3Z_monomial_embed3 my8 my6)
structure aj0 where
 support:Set (Fin 4 →₀ ℕ)
 finite:support.Finite
 zero:0∈support
 value:Finsupp.single 0 1∈support
namespace aj0
variable(W:aj0){C:Ideal bdH}{D:ℕ}
instance:Finite W.support:=W.finite.to_subtype
def front:Set (Fin 3 →₀ ℕ):={m | bcS m∈W.support}
def aFk:Finset bdH:=W.finite.toFinset.image
 (fun m=>MvPolynomial.monomial m (1:dVZ))
def gdG(Q:Finset bdH):Prop:=
 Submodule.span dVZ (Q:Set bdH) =
  Submodule.span dVZ (W.aFk:Set bdH)
theorem r5X{m:Fin 4 →₀ ℕ}(hm:m∈W.support):
  MvPolynomial.monomial m (1:dVZ)∈W.aFk:=
 Finset.mem_image_of_mem _ (W.finite.mem_toFinset.mpr hm)
theorem one_mem{Q:Finset bdH}(he:W.gdG Q):
  (1:bdH)∈Submodule.span dVZ (Q:Set bdH):=by
 rw[he]
 exact Submodule.subset_span (by simpa using W.r5X W.zero)
theorem r5W(hC:Witness C D)(hspan_ratZ:gdA C W.front):
  Submodule.span (RatFunc (RatFunc L))
   ((fun m=>gfs.toFX L (ge1 C hC)
    (ge1.gfI C hC (MvPolynomial.monomial (bcS m) 1))) ''
     W.front)= ⊤ := by
 have:(C.map toPoly3Z).IsMaximal:=mzP hC
 let:Field (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.field (C.map toPoly3Z)
 have:Module.Finite gdz (Poly3Z ⧸ C.map toPoly3Z):=hC.myK
 unfold gdA at hspan_ratZ
 rw[eq_top_iff]
 intro x _
 let xQ:Poly3Z ⧸ C.map toPoly3Z:=
  ge1.toQuotEquiv C hC ((gfs.toFX L (ge1 C hC)).symm x)
 have hx_mem:xQ∈Submodule.span gdz
   ((fun α=>Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:gdz))) ''
    W.front):=by
  rw[hspan_ratZ];trivial
 have hmem:=Submodule.span_induction
  (p:=fun y _=>
   gfs.toFX L (ge1 C hC) ((ge1.toQuotEquiv C hC).symm y) ∈
    Submodule.span (RatFunc (RatFunc L))
     ((fun m=>gfs.toFX L (ge1 C hC)
      (ge1.gfI C hC (MvPolynomial.monomial (bcS m) 1))) ''
       W.front))
  (by
   rintro _ ⟨α,hα,rfl⟩
   refine Submodule.subset_span ⟨α,hα, ?_⟩
   change gfs.toFX L (ge1 C hC)
     (ge1.gfI C hC (MvPolynomial.monomial (bcS α) 1)) =
    gfs.toFX L (ge1 C hC) ((ge1.toQuotEquiv C hC).symm
     (Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:gdz))))
   congr 1
   rw[ge1.mzD,toPoly3Z_monomial_embed3];rfl)
  (by rw[map_zero,map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add,map_add];exact Submodule.add_mem _ ha hb)
  (fun r y _ hy=>by
   have hsmul:gfs.toFX L (ge1 C hC) ((ge1.toQuotEquiv C hC).symm (r•y)) =
     (my8 r) •
      gfs.toFX L (ge1 C hC) ((ge1.toQuotEquiv C hC).symm y):=by
    rw[map_smul]
    change gfs.toFX L (ge1 C hC)
      (algebraMap gdz (ge1 C hC) r*(ge1.toQuotEquiv C hC).symm y) =
     algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) (my8 r) *
      gfs.toFX L (ge1 C hC) ((ge1.toQuotEquiv C hC).symm y)
    rw[map_mul]
    congr 1
    change algebraMap gdz (ge1 C hC) r =
     algebraMap gdz (ge1 C hC) (my6.symm (my6 r))
    rw[AlgEquiv.symm_apply_apply]
   rw[hsmul]
   exact Submodule.smul_mem _ _ hy) hx_mem
 simpa[xQ] using hmem
def pole(hC:Witness C D):Divisor (RatFunc L) (ge4 L (ge1 C hC)):=
 mzY hC W.support
def weight(hC:Witness C D):ℤ:=
 Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC)
end aj0
end
end a6I.aae
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzEnvelope -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace a6I.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
variable(W:aj0){C:Ideal bdH}{D:ℕ}
def agu
  (hC:Witness C D)(Q:Finset bdH):Finset (ge1 C hC):=
 ((Q).image (ge1.gfI C hC)).filter (· ≠ 0)
lemma gfV
  (hC:Witness C D)(Q:Finset bdH){x:ge1 C hC}
  (hx:x∈agu hC Q):x≠0:=
 (Finset.mem_filter.mp hx).2
lemma gfW
  (hC:Witness C D){Q:Finset bdH}
  (amJ:W.gdG Q):
  (agu hC Q).Nonempty:=by
 by_contra hemp
 rw[Finset.not_nonempty_iff_eq_empty] at hemp
 have hall0:∀p∈Q,ge1.gfI C hC p=0:=by
  intro p hp
  by_contra hne
  have hmem:ge1.gfI C hC p∈agu hC Q:=
   Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hne⟩
  rw[hemp] at hmem
  exact Finset.notMem_empty _ hmem
 have h1_mem:(1:bdH)∈Submodule.span dVZ (Q:Set bdH):=
  W.one_mem amJ
 have h1_zero:ge1.gfI C hC (1:bdH)=0:=by
  refine Submodule.span_induction
   (p:=fun q _=>ge1.gfI C hC q=0) ?_ (map_zero _)
   (fun _ _ _ _ hx hy=>by rw[map_add,hx,hy,add_zero])
   (fun c q _ hq=>by
    rw[MvPolynomial.smul_eq_C_mul,map_mul,hq,mul_zero]) h1_mem
  intro q hq
  exact hall0 q (Finset.mem_coe.mp hq)
 rw[map_one] at h1_zero
 exact one_ne_zero h1_zero
lemma gfX
  (hC:Witness C D){Q:Finset bdH}
  (amJ:W.gdG Q):
  let S_fin:=agu hC Q
  let hne:(S_fin.image (toFX L (ge1 C hC))).Nonempty:=
   (gfW W hC amJ).image _
  gfQ (RatFunc L) (ge4 L (ge1 C hC))
   (S_fin.image (toFX L (ge1 C hC))) hne=W.pole hC:=by
 dsimp only
 let S_fin:=agu hC Q
 have hneS:S_fin.Nonempty:=gfW W hC amJ
 let hne:(S_fin.image (toFX L (ge1 C hC))).Nonempty:=hneS.image _
 let:Algebra dVZ (ge4 L (ge1 C hC)):=
  ((algebraMap (RatFunc L) (ge4 L (ge1 C hC))).comp gft.toRingHom).toAlgebra
 let φ:bdH →ₐ[dVZ] ge4 L (ge1 C hC):=
  { toRingHom:=gfC hC
    commutes':=fun r=>mzv hC r }
 ext v
 have hv_const:∀c:dVZ,c≠0 →
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
    (algebraMap dVZ (ge4 L (ge1 C hC)) c)=1:=fun c hc=>by
  change Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
   (algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (gft c))=1
  exact Place.k4h (RatFunc L) (ge4 L (ge1 C hC)) v
   ((map_ne_zero_iff gft gft.injective).mpr hc)
 have hsup_eq:=bd8.gfi.k1o
  (Place.val (RatFunc L) (ge4 L (ge1 C hC)) v) hv_const φ
  (A:=Q) (B:=W.aFk) amJ
 let dL:ℤ:=gfQ (RatFunc L) (ge4 L (ge1 C hC))
  (S_fin.image (toFX L (ge1 C hC))) hne v
 let dR:ℤ:=W.pole hC v
 have hLHS:(Q).sup
   (fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p)) =
   WithZero.exp dL:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    by_cases hp0:ge1.gfI C hC p=0
    · have hev0:gfC hC p=0:=by
       change toFX L (ge1 C hC) (ge1.gfI C hC p)=0
       rw[hp0,map_zero]
      rw[hev0,map_zero];exact zero_le
    · have hmem:gfC hC p∈S_fin.image (toFX L (ge1 C hC)):=
       Finset.mem_image.mpr ⟨ge1.gfI C hC p,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hp0⟩,rfl⟩
      have hev_ne:gfC hC p≠0:=
       (map_ne_zero_iff (toFX L (ge1 C hC)) (toFX L (ge1 C hC)).injective).mpr hp0
      rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hev_ne,
       WithZero.exp_le_exp]
      exact Finset.le_sup' (f:=fun y=> -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v y)
       hmem
  · obtain⟨y,hy_mem,hy_eq⟩:=Finset.exists_mem_eq_sup' hne
     (fun y=> -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v y)
    obtain⟨x,hx_S,rfl⟩:=Finset.mem_image.mp hy_mem
    have hx0:x≠0:=gfV hC Q hx_S
    obtain⟨p,hp_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx_S).1
    have hev_ne:gfC hC p≠0:=
     (map_ne_zero_iff (toFX L (ge1 C hC)) (toFX L (ge1 C hC)).injective).mpr hx0
    have hdL_eq:dL= -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p):=hy_eq
    rw[hdL_eq, ←Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hev_ne]
    exact Finset.le_sup (f:=fun q=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
     (gfC hC q)) hp_poly
 have hRHS:((W.finite).toFinset.image
   (fun m=>MvPolynomial.monomial m (1:dVZ))).sup
   (fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v (gfC hC p)) =
   WithZero.exp dR:=by
  apply le_antisymm
  · refine Finset.sup_le fun p hp=> ?_
    obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hp
    have hm_bz:=W.finite.mem_toFinset.mp hm
    exact mzU hC hm_bz v
  · by_cases hd0:dR=0
    · rw[hd0,WithZero.exp_zero]
      have h0_mem:MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ) ∈
        (W.finite).toFinset.image
         (fun m=>MvPolynomial.monomial m (1:dVZ)):=
       Finset.mem_image.mpr ⟨0,
         (W.finite.mem_toFinset.mpr W.zero),rfl⟩
      have h1:Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ)))=1:=by
       have:gfC hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) (1:dVZ))=1:=by simp
       rw[this,map_one]
      rw[←h1]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
       (gfC hC p)) h0_mem
    · have hnn:0≤dR:=mz2 hC _ v
      have hpos:0<(W.finite).toFinset.sup (fun m=>
        (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
         (gfC hC (MvPolynomial.monomial m 1)))).toNat):=by
       dsimp only[dR] at hd0 hnn;rw[aj0.pole,mz0] at hd0 hnn;omega
      have hneM:(W.finite).toFinset.Nonempty:=
       ⟨0,(W.finite).mem_toFinset.mpr (W.zero)⟩
      obtain⟨m,hm_fin,hmax⟩:=Finset.exists_max_image
       (W.finite).toFinset
       (fun m'=>(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hneM
      have hm_eq:(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m 1)))).toNat =
        (W.finite).toFinset.sup (fun m'=>
         (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
          (gfC hC (MvPolynomial.monomial m' 1)))).toNat):=
       le_antisymm
        (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
         (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
        (Finset.sup_le hmax)
      have hm_ne:gfC hC (MvPolynomial.monomial m (1:dVZ))≠0:=fun h0=>by
       have hord0:Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v 0=0:=by simp[Place.ord]
       rw[h0,hord0] at hm_eq;simp at hm_eq;omega
      have hdR_eq:dR= -Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
        (gfC hC (MvPolynomial.monomial m 1)):=by
       dsimp only[dR];rw[aj0.pole,mz0, ←hm_eq];omega
      have hm_bz:=(W.finite).mem_toFinset.mp hm_fin
      have hm_sh:m∈W.support:=hm_bz
      have hmem_img:MvPolynomial.monomial m (1:dVZ) ∈
        (W.finite).toFinset.image
         (fun m'=>MvPolynomial.monomial m' (1:dVZ)):=
       Finset.mem_image.mpr ⟨m,
        (W.finite).mem_toFinset.mpr hm_sh,rfl⟩
      rw[hdR_eq, ←Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) v hm_ne]
      exact Finset.le_sup (f:=fun p=>Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
       (gfC hC p)) hmem_img
 have hexp_eq:WithZero.exp dL=WithZero.exp dR:=by
  rw[←hLHS, ←hRHS]
  exact hsup_eq
 exact le_antisymm (WithZero.exp_le_exp.mp hexp_eq.le) (WithZero.exp_le_exp.mp hexp_eq.ge)
lemma r6c(hs:gdA C W.front)
  (hC:Witness C D){Q:Finset bdH}
  (amJ:W.gdG Q):
  Submodule.span (RatFunc (RatFunc L))
   (((agu hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC)))= ⊤ := by
 rw[eq_top_iff, ←W.r5W hC hs]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 have hm_sh:bcS m∈W.support:=hm
 have hmem_span:MvPolynomial.monomial (bcS m) (1:dVZ) ∈
   Submodule.span dVZ (Q:Set bdH):=by
  unfold aj0.gdG at amJ
  rw[amJ]
  exact Submodule.subset_span (W.r5X hm_sh)
 change gfC hC (MvPolynomial.monomial (bcS m) (1:dVZ))∈_
 refine Submodule.span_induction
  (p:=fun q _=>gfC hC q∈Submodule.span (RatFunc (RatFunc L))
   (((agu hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC))))
  ?_ (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ hx hy=>by rw[map_add];exact Submodule.add_mem _ hx hy)
  (fun c q _ hq=>by
   rw[MvPolynomial.smul_eq_C_mul,map_mul,mzv]
   let cRF:RatFunc (RatFunc L):=algebraMap (RatFunc L) (RatFunc (RatFunc L))
    (gft c)
   have hsm:algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (gft c) *
     gfC hC q=cRF•gfC hC q:=by
    rw[Algebra.smul_def]
    congr 1
   rw[hsm]
   exact Submodule.smul_mem _ cRF hq) hmem_span
 intro q hq
 by_cases hq0:ge1.gfI C hC q=0
 · change toFX L (ge1 C hC) (ge1.gfI C hC q)∈_
   rw[hq0,map_zero];exact Submodule.zero_mem _
 · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨ge1.gfI C hC q,
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hq),hq0⟩,rfl⟩))
lemma r6d(hs:gdA C W.front)
  (hC:Witness C D){Q:Finset bdH}
  (amJ:W.gdG Q):
  let S_fin_sw:Finset (gfr L (ge1 C hC)):=agu hC Q
  Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (gfr L (ge1 C hC))):Finset (ge5 L (ge1 C hC))):
    Set (ge5 L (ge1 C hC)))= ⊤ := by
 dsimp only
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=agu hC Q
 let eXZ:ge4 L (ge1 C hC) ≃+* ge5 L (ge1 C hC):=RingEquiv.refl (ge1 C hC)
 rw[eq_top_iff]
 intro y _
 have hy_mem:eXZ.symm y∈Submodule.span (RatFunc (RatFunc L))
   (((agu hC Q).image (toFX L (ge1 C hC)):
    Finset (ge4 L (ge1 C hC))):Set (ge4 L (ge1 C hC))):=by
  rw[r6c W hs hC amJ];trivial
 have hmem:=Submodule.span_induction
  (p:=fun z _=>eXZ z∈Submodule.span (RatFunc (RatFunc L))
   ((S_fin_sw.image (toFX L (gfr L (ge1 C hC))):Finset (ge5 L (ge1 C hC))):
    Set (ge5 L (ge1 C hC))))
  (fun z hz=>by
   obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hz)
   exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
  (by rw[map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add];exact Submodule.add_mem _ ha hb)
  (fun (r:RatFunc (RatFunc L)) z _ hz=>by
   let r':RatFunc (RatFunc L):=
    k74.k8k L (lg9 L ((k74.k8k L).symm r))
   have hsmul:eXZ (r•z)=r'•eXZ z:=by
    let zK:ge1 C hC:=(toFX L (ge1 C hC)).symm z
    let r0:k74 L:=(k74.k8k L).symm r
    have hr':(k74.k8k L).symm r'=lg9 L r0:=AlgEquiv.symm_apply_apply _ _
    change algebraMap (k74 L) (ge1 C hC) r0*zK =
     algebraMap (k74 L) (ge1 C hC) (lg9 L ((k74.k8k L).symm r'))*zK
    rw[hr',lhc]
   rw[hsmul]
   exact Submodule.smul_mem _ r' hz) hy_mem
 rwa[eXZ.apply_symm_apply] at hmem
lemma gfU(hs:gdA C W.front)
  (hC:Witness C D){Q:Finset bdH}
  (amJ:W.gdG Q):
  let S_fin_sw:Finset (gfr L (ge1 C hC)):=agu hC Q
  let hneZ:(S_fin_sw.image (toFX L (gfr L (ge1 C hC)))).Nonempty:=
   (gfW W hC amJ).image _
  let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC))
   (S_fin_sw.image (toFX L (gfr L (ge1 C hC)))) hneZ
  0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z ∧
  Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))) ≤
   2*Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=by
 dsimp only
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=agu hC Q
 have hneS:(agu hC Q).Nonempty:=gfW W hC amJ
 let S_Z:Finset (ge5 L (ge1 C hC)):=S_fin_sw.image (toFX L (gfr L (ge1 C hC)))
 have hneZ:S_Z.Nonempty:=hneS.image _
 let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC)) S_Z hneZ
 obtain⟨m₀,hm₀⟩:=hneS
 have hm₀_ne:m₀≠0:=gfV hC Q hm₀
 let y₀:ge5 L (ge1 C hC):=toFX L (gfr L (ge1 C hC)) m₀
 have hy₀_mem:y₀∈S_Z:=Finset.mem_image_of_mem _ hm₀
 have hy₀_ne:y₀≠0:=
  (map_ne_zero_iff (toFX L (gfr L (ge1 C hC)))
   (toFX L (gfr L (ge1 C hC))).injective).mpr hm₀_ne
 have hS_Z_ne:∀y∈S_Z,y≠0:=fun y hy=>by
  obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hy
  exact(map_ne_zero_iff (toFX L (gfr L (ge1 C hC)))
   (toFX L (gfr L (ge1 C hC))).injective).mpr (gfV hC Q hm)
 let S_div:Finset (ge5 L (ge1 C hC)):=S_Z.image (· / y₀)
 have h1_div:(1:ge5 L (ge1 C hC))∈S_div:=
  Finset.mem_image.mpr ⟨y₀,hy₀_mem,div_self hy₀_ne⟩
 have hne_div:S_div.Nonempty:=⟨1,h1_div⟩
 let Δ_Z':=lw0 (RatFunc L) (ge5 L (ge1 C hC)) S_div hne_div
 have hΔ_shift:Δ_Z+k3D (RatFunc L) (ge5 L (ge1 C hC)) y₀=Δ_Z':=by
  ext v
  dsimp only[Δ_Z,Δ_Z']
  rw[Finsupp.add_apply,lxj,k3E _ _ hy₀_ne v,
   lw1]
  have hord_div:∀y∈S_Z,
    -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v (y/y₀) =
     -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v y +
     Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v y₀:=fun y hy=>by
   rw[Place.ord_div (RatFunc L) (ge5 L (ge1 C hC)) v (hS_Z_ne y hy) hy₀_ne];ring
  apply le_antisymm
  · rw[←le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun y hy=> ?_
    have hmem:y/y₀∈S_div:=Finset.mem_image_of_mem _ hy
    have hle:=Finset.le_sup' (f:=fun u=>
     max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v u)) hmem
    have hmax:=le_max_right (0:ℤ)
     (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v (y/y₀))
    have hd:=hord_div y hy
    omega
  · refine Finset.sup'_le _ _ fun u hu=> ?_
    obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
    rw[hord_div y hy]
    refine max_le ?_ ?_
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v x) hy₀_mem
      omega
    · have hle:=Finset.le_sup' (f:=fun x=>
       -Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v x) hy
      omega
 have hdeg_eq:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z =
   Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z':=by
  have h:=congr_arg (Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))) hΔ_shift
  rw[Divisor.deg_add,k1X (RatFunc L) (ge5 L (ge1 C hC)) hy₀_ne,
   add_zero] at h
  exact h
 have hΔ_Z'_nn:0≤Δ_Z':=fun v=>by
  dsimp only[Δ_Z'];rw[lw1]
  exact le_trans (le_max_left 0 _)
   (Finset.le_sup' (f:=fun m=>
    max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v m)) h1_div)
 have hdeg_nn:0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=by
  rw[hdeg_eq]
  have h:=Divisor.k1V (RatFunc L) (ge5 L (ge1 C hC)) hΔ_Z'_nn
  rwa[Divisor.deg_zero] at h
 have hS_div_rr:(S_div:Set (ge5 L (ge1 C hC))) ⊆
   (k3Y (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z':Set (ge5 L (ge1 C hC))):=by
  intro u hu v
  have hu_fin:u∈S_div:=Finset.mem_coe.mp hu
  by_cases hu0:u=0
  · rw[hu0,map_zero];exact bot_le
  · rw[Place.k4j (RatFunc L) (ge5 L (ge1 C hC)) v hu0]
    dsimp only[Δ_Z'];rw[lw1]
    have hle:=Finset.le_sup' (f:=fun z=>
     max 0 (-Place.ord (RatFunc L) (ge5 L (ge1 C hC)) v z)) hu_fin
    omega
 have hS_div_spans:Submodule.span (RatFunc (RatFunc L))
   (S_div:Set (ge5 L (ge1 C hC)))= ⊤ := by
  rw[eq_top_iff]
  intro z _
  have hzy₀:z*y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_Z:Set (ge5 L (ge1 C hC))):=by
   rw[r6d W hs hC amJ];trivial
  have hdiv_mem:(z*y₀)/y₀∈Submodule.span (RatFunc (RatFunc L))
    (S_div:Set (ge5 L (ge1 C hC))):=by
   refine Submodule.span_induction
    (p:=fun w _=>w/y₀∈Submodule.span (RatFunc (RatFunc L))
     (S_div:Set (ge5 L (ge1 C hC))))
    (fun w hw=>Submodule.subset_span (Finset.mem_coe.mpr
     (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))))
    (by rw[zero_div];exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb=>by rw[add_div];exact Submodule.add_mem _ ha hb)
    (fun r w _ hw=>by
     rw[Algebra.smul_def,mul_div_assoc, ←Algebra.smul_def]
     exact Submodule.smul_mem _ r hw) hzy₀
  rwa[mul_div_cancel_right₀ z hy₀_ne] at hdiv_mem
 have htame_FZ:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (ge5 L (ge1 C hC))<ringChar (RatFunc L):=by
  rw[ge4.lg8 L]
  change ringChar L=0∨Module.finrank (k74 L) (gfr L (ge1 C hC))<ringChar L
  rw[(gfr.finrank_eq L (ge1 C hC)).2]
  exact ge1.ggg C hC
 have hG_le:=lx4.lyb
  (RatFunc L) (ge5 L (ge1 C hC)) htame_FZ hS_div_rr hS_div_spans
 rw[←hdeg_eq] at hG_le
 exact⟨hdeg_nn,hG_le⟩
end
end a6I.aae
end
/- QuartzStill -/
section
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace a6I.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
open mAa (mAZ)
open a6I.Curve (Model Family r5Y)
variable(W:aj0){C:Ideal bdH}{D:ℕ}
theorem aj0.weight_pos(hC:Witness C D):
  1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=by
 let Yk:ge4 L (ge1 C hC):=gfC hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.myI Polynomial.X Polynomial.X_ne_zero (by
   rw[←mzS hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈W.support:=W.value
 have hle:lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk≤W.pole hC:=fun v=>by
  rw[lyB hYk_ne v,aj0.pole,mz0]
  have hm:=W.finite.mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
    (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:dVZ) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have hY_pole_pos:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
   (lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk):=by
  by_contra hlt;push Not at hlt
  have hnn:0≤lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk:=fun v=>by
   rw[Finsupp.zero_apply,lyB hYk_ne v];omega
  have h0:lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk=0:=by
   ext v
   by_contra hne
   have hne':lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk v≠0:=by simpa using hne
   have hpos:1≤lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk v:=by
    have:=hnn v;rw[Finsupp.zero_apply] at this;omega
   have hdeg_pos:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
     (lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk):=by
    unfold Divisor.deg
    rw[Finsupp.sum]
    have hv_mem:v∈(lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk).support:=
     Finsupp.mem_support_iff.mpr hne'
    have hterm:1≤lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk v *
      (Place.deg (RatFunc L) (ge4 L (ge1 C hC)) v:ℤ):=
     one_le_mul_of_one_le_of_one_le hpos
      (by exact_mod_cast Place.deg_pos (RatFunc L) (ge4 L (ge1 C hC)) v)
    have hsum_ge:=Finset.single_le_sum
     (f:=fun w=>lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk w *
      (Place.deg (RatFunc L) (ge4 L (ge1 C hC)) w:ℤ))
     (fun w _=>mul_nonneg (hnn w) (Nat.cast_nonneg _)) hv_mem
    linarith
   omega
  have hYk_rr0:Yk∈k3Y (RatFunc L) (ge4 L (ge1 C hC)) 0:=fun v=>by
   have hv0:lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk v=0:=by rw[h0];rfl
   rw[lyB hYk_ne v] at hv0
   rw[Finsupp.zero_apply,
    Place.k4j (RatFunc L) (ge4 L (ge1 C hC)) v hYk_ne 0]
   omega
  have hYk_alg:IsAlgebraic (RatFunc L) Yk:=by
   let A0:Subalgebra (RatFunc L) (ge4 L (ge1 C hC)):=
    { carrier:=
       (k3Y (RatFunc L) (ge4 L (ge1 C hC)) 0:Set (ge4 L (ge1 C hC)))
      add_mem':=(k3Y (RatFunc L) (ge4 L (ge1 C hC)) 0).add_mem
      one_mem':=fun v=>by simp
      mul_mem':=fun hf hg=>by
       simpa using k32 (RatFunc L) (ge4 L (ge1 C hC)) hf hg
      algebraMap_mem':=fun c v=>by
       change Place.val (RatFunc L) (ge4 L (ge1 C hC)) v
        (algebraMap (RatFunc L) (ge4 L (ge1 C hC)) c)≤WithZero.exp 0
       rw[WithZero.exp_zero]
       rcases eq_or_ne c 0 with rfl | hc
       · simp
       · rw[Place.k4h (RatFunc L) (ge4 L (ge1 C hC)) v hc] }
   letI:FiniteDimensional (RatFunc L) A0:=
    inferInstanceAs
     (FiniteDimensional (RatFunc L) (k3Y (RatFunc L) (ge4 L (ge1 C hC)) 0))
   exact(IsIntegral.map A0.val (Algebra.IsIntegral.isIntegral (⟨Yk,hYk_rr0⟩:A0))).isAlgebraic
  obtain⟨f,hf0,hfev⟩:=hYk_alg
  let fB:Polynomial dVZ:=f.map gft.symm.toRingHom
  have hfB0:fB≠0:=fun hzero=>
   hf0 (Polynomial.map_injective _ gft.symm.injective
    (by simpa[fB] using hzero))
  have hev_all:∀g:Polynomial (RatFunc L),
    gfC hC (Polynomial.aeval (MvPolynomial.X (0:Fin 4))
      (g.map gft.symm.toRingHom)) =
     Polynomial.aeval (R:=RatFunc L) Yk g:=fun g=>by
   induction g using Polynomial.induction_on' with
   | add g₁ g₂ h₁ h₂=>rw[Polynomial.map_add,map_add,map_add,map_add,h₁,h₂]
   | monomial n c=>
    rw[Polynomial.map_monomial,Polynomial.aeval_monomial,Polynomial.aeval_monomial,
     map_mul,map_pow,MvPolynomial.algebraMap_eq,mzv]
    change algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (gft (gft.symm c))*Yk^n=_
    rw[AlgEquiv.apply_symm_apply]
  have hmemC:Polynomial.aeval (MvPolynomial.X (0:Fin 4)) fB∈C:=by
   rw[←mzS hC,RingHom.mem_ker,hev_all f,hfev]
  exact hC.myI fB hfB0 hmemC
 exact le_trans hY_pole_pos (Divisor.k1V (RatFunc L) (ge4 L (ge1 C hC)) hle)
theorem agJ
  (M:Model){Γ:Finset K}
  (F:Family M Γ)
  (hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5588)
  (hC:Witness C D)
  (hG0:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC)))=0)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (v_of:K→ Place (RatFunc L) (ge4 L (ge1 C hC)))
  (hv_z:∀γ∈Γ_C,
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
    (gfC hC (MvPolynomial.X (3:Fin 4)) -
     algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (RatFunc.C (algebraMap K L (M.label γ))))<1)
  (hv_Y:∀γ∈Γ_C,
   Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
    (gfC hC (MvPolynomial.X (0:Fin 4)) -
     algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (algebraMap (Polynomial L) (RatFunc L) (a7X (F.scalar γ))))<1):
  (Γ_C.card:ℚ) ≤
   (89/10:ℚ)*(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=by
 let Yk:ge4 L (ge1 C hC):=gfC hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.myI Polynomial.X Polynomial.X_ne_zero (by
   rw[←mzS hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈W.support:=W.value
 have hpoleY_le:lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk≤W.pole hC:=fun v=>by
  rw[lyB hYk_ne v,aj0.pole,mz0]
  have hm:=W.finite.mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v
    (gfC hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:dVZ) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (ge4 L (ge1 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  W.weight_pos hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 have hdegY_le_a:Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
   (lyz (RatFunc L) (ge4 L (ge1 C hC)) Yk)≤(a:ℤ):=by
  rw[ha_cast];exact Divisor.k1V _ _ hpoleY_le
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_C:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let s_of:K→ L[X]:=fun γ=>a7X (F.scalar γ)
 have hs_inj:Set.InjOn s_of Γ_C:=fun γ₁ hγ₁ γ₂ hγ₂ h=>
  F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
   (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
 have hs_deg:∀γ∈Γ_C,(s_of γ).natDegree≤136659:=fun γ hγ=>by
  dsimp only[s_of,a7X]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.aqL γ (hΓ_sub hγ)).ggZ with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.gfZ at hle
    omega
 let d0b:P1.I→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective d0b:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:P1.I→ L:=fun i=>algebraMap K L (M.word i)
 have hagree:∀γ∈Γ_C,
   178276≤(Finset.univ.filter fun i:P1.I=>(s_of γ).eval (d0b i)=wordL i).card:=by
  intro γ hγ
  let B:=(F.aqL γ (hΓ_sub hγ)).bad
  have hsub:B.support ⊆
    Finset.univ.filter fun i:P1.I=>(s_of γ).eval (d0b i)=wordL i:=by
   intro i hi
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
   dsimp only[s_of,a7X,d0b,wordL]
   rw[Polynomial.eval_map_apply,(F.aqL γ (hΓ_sub hγ)).gg0 i hi]
  exact le_trans B.lGs (Finset.card_le_card hsub)
 have hdich:∀i:P1.I,
   (Γ_C.filter fun γ=>(s_of γ).eval (d0b i)=wordL i).card≤a ∨
   (Γ_C.filter fun γ=>(s_of γ).eval (d0b i)≠wordL i).card≤a:=by
  intro i
  have hv_z':∀γ∈Γ_C,
    Place.val (RatFunc L) (ge4 L (ge1 C hC)) (v_of γ)
     (algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)) RatFunc.X -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)))<1:=
   fun γ hγ=>by rw[←gfD hC];exact hv_z γ hγ
  rcases mAZ (ge1.ggg C hC) hG0 Yk hYk_ne
    Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (d0b i) (wordL i) with h1 | h2
  · left
    have:((Γ_C.filter fun γ=>(s_of γ).eval (d0b i)=wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h1 hdegY_le_a
    omega
  · right
    have:((Γ_C.filter fun γ=>(s_of γ).eval (d0b i)≠wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h2 hdegY_le_a
    omega
 have hlt:Γ_C.card<7*a:=
  r5Y Γ_C s_of hs_inj hs_deg d0b hnode_inj wordL hagree a ha_pos
   hdich
 rw[←ha_cast]
 have hq:(Γ_C.card:ℚ)≤7*(a:ℚ):=by
  have hnat:Γ_C.card≤7*a:=le_of_lt hlt
  exact_mod_cast hnat
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 push_cast
 linarith
end
end a6I.aae
end
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace a6I.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
/- QuartzMissing -/
section
variable(W:aj0){C:Ideal bdH}{D:ℕ}
def r6e
  (hC:Witness C D):Finset (ge1 C hC):=
 (((W.finite).toFinset).image
  fun m=>ge1.gfI C hC (MvPolynomial.monomial m (1:dVZ))).filter (· ≠ 0)
lemma r5Z
  (hC:Witness C D){x:ge1 C hC}(hx:x∈r6e W hC):
  ∃e∈W.support,
   x=ge1.gfI C hC (MvPolynomial.monomial e (1:dVZ)):=by
 obtain⟨e,he,hEq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
 exact⟨e,(W.finite).mem_toFinset.mp he,hEq.symm⟩
lemma r6f(hs:gdA C W.front)
  (hC:Witness C D):
  Submodule.span (RatFunc (RatFunc L))
   (((r6e W hC).image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
    Set (ge4 L (ge1 C hC)))= ⊤ := by
 rw[eq_top_iff, ←W.r5W hC hs]
 refine Submodule.span_le.mpr ?_
 rintro _ ⟨m,hm,rfl⟩
 dsimp only
 by_cases hm0:ge1.gfI C hC (MvPolynomial.monomial (bcS m) (1:dVZ))=0
 · rw[hm0,map_zero]
   exact Submodule.zero_mem _
 · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
   refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨bcS m, ?_,rfl⟩,hm0⟩
   refine(W.finite).mem_toFinset.mpr ?_
   exact hm
lemma r6a(M:Curve.Model)(jet:K→Fin 4→dVZ)(hs:gdA C W.front)
   (hC:Witness C D)
  (Γ_C:Finset K)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (jet γ) p)))<1):
  let Γ_miss:=Γ_C.filter fun γ=>
   Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
  2*(Γ_miss.card:ℤ) +
   Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
    (gfz (RatFunc L) (ge4 L (ge1 C hC))) ≤
   2*Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=by
 dsimp only
 let S_fin:=r6e W hC
 have hS_rr_FX:((S_fin.image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
   Set (ge4 L (ge1 C hC))) ⊆
   (k3Y (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):
    Set (ge4 L (ge1 C hC))):=by
  rintro _ hy
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain⟨e,he,rfl⟩:=r5Z W hC hx
  exact mzU hC he
 have htame_FX:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))<ringChar (RatFunc L):=by
  rw[ge4.lg8 L,ge4.finrank_eq]
  exact ge1.ggg C hC
 let Γ_miss:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
 obtain⟨b,hb_sub,lar,hb_li⟩:=
  exists_linearIndependent (RatFunc (RatFunc L))
   ((S_fin.image (toFX L (ge1 C hC)):Finset (ge4 L (ge1 C hC))):
    Set (ge4 L (ge1 C hC)))
 let b_basis:Module.Basis b (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)):=
  Module.Basis.mk hb_li
   (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,lar,r6f W hs hC])
 have:Finite b:=Module.Finite.finite_basis b_basis
 let:Fintype b:=Fintype.ofFinite b
 have hcard:Fintype.card b=Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC)):=
  (Module.finrank_eq_card_basis b_basis).symm
 let e_b:Fin (Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))) ≃ b:=
  (Fintype.equivFinOfCardEq hcard).symm
 let s:Fin (Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))) →
   ge4 L (ge1 C hC):=
  fun i=>(e_b i:ge4 L (ge1 C hC))
 have hs_exp:∀i, ∃e∈W.support,
   s i=gfC hC (MvPolynomial.monomial e (1:dVZ)):=fun i=>by
  have hmem:s i∈S_fin.image (toFX L (ge1 C hC)):=Finset.mem_coe.mp (hb_sub (e_b i).2)
  obtain⟨x,hx,hEq⟩:=Finset.mem_image.mp hmem
  obtain⟨e,he,rfl⟩:=r5Z W hC hx
  exact⟨e,he,hEq.symm⟩
 let mkZ:K→RatFunc L:=fun γ=>RatFunc.C (algebraMap K L (M.label γ))
 have hmkZ_inj:Function.Injective mkZ:=fun γ₁ γ₂ h=>by
  have h1:Polynomial.C (algebraMap K L (M.label γ₁)) =
    Polynomial.C (algebraMap K L (M.label γ₂)):=
   IsFractionRing.injective L[X] (RatFunc L) h
  have h2:M.label γ₁=M.label γ₂:=(algebraMap K L).injective (Polynomial.C_injective h1)
  unfold Curve.Model.label at h2
  exact sub_left_inj.mp h2
 let T_miss:Finset (RatFunc L):=Γ_miss.image mkZ
 have hT_card:T_miss.card=Γ_miss.card:=Finset.card_image_of_injective _ hmkZ_inj
 have hs_indep:LinearIndependent (RatFunc (RatFunc L)) s:=hb_li.comp e_b e_b.injective
 have hbound:=lx4.lyu (RatFunc L) (ge4 L (ge1 C hC))
  htame_FX hs_indep (fun i=>hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
   intro t₀ ht₀
   obtain⟨γ,hγm,rfl⟩:=Finset.mem_image.mp ht₀
   have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγm).1
   have hdeg_ne1:Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1:=
    (Finset.mem_filter.mp hγm).2
   refine⟨v_of γ,hv_under γ hγC, ?_⟩
   have hΔ_nn:0≤W.pole hC (Sum.inl (v_of γ)):=mz2 hC _ _
   by_cases hΔ0:W.pole hC (Sum.inl (v_of γ))=0
   · right
     refine⟨hΔ0, ?_,fun i=> ?_⟩
     · have:=Place.deg_pos (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ));omega
     · obtain⟨e,_,hs_eq⟩:=hs_exp i
       refine⟨gft
        (MvPolynomial.aeval (jet γ) (MvPolynomial.monomial e (1:dVZ))), ?_⟩
       rw[hs_eq];exact hv_lt γ hγC (MvPolynomial.monomial e 1)
   · left
     intro i
     obtain⟨e,_,hs_eq⟩:=hs_exp i
     rw[hs_eq]
     exact(hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
      (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega))
 rwa[hT_card] at hbound
end
/- QuartzReady -/
section
open a6I.Curve (Model Family gfG gf6 gf5)
def gff(W:aj0)(jet:K→Fin 4→dVZ)(Ω:Finset K)(n:ℕ):Prop:=
 ∃Q:Finset bdH,W.gdG Q ∧
  ∀γ∈Ω, ∃g:L[X], ∀P∈Q, ∃q:L[X],q.natDegree≤n ∧
   MvPolynomial.aeval (jet γ) P=algebraMap L[X] dVZ (g*q)
theorem aj0.gfF{W:aj0}{Q:Finset bdH}(hQ:W.gdG Q)
  {x:Fin 4→dVZ}{n:ℕ}{g:L[X]}(hx:∀P∈Q, ∃q:L[X],
   q.natDegree≤n∧MvPolynomial.aeval x P=algebraMap L[X] dVZ (g*q)):
  ∃P∈Q, ∃r:L[X],r≠0 ∧
   MvPolynomial.aeval x P=algebraMap L[X] dVZ r:=by
 by_contra! hh
 have hzero:∀P∈Q,MvPolynomial.aeval x P=0:=by
  intro P hP
  obtain⟨q,_,he⟩:=hx P hP
  have hr:g*q=0:=Classical.byContradiction fun hn=>hh _ hP _ hn he
  rw[he,hr,map_zero]
 have hmem:(1:bdH)∈LinearMap.ker (MvPolynomial.aeval x).toLinearMap:=by
  refine(Submodule.span_le.mpr ?_:Submodule.span dVZ (Q:Set bdH) ≤
   LinearMap.ker (MvPolynomial.aeval x).toLinearMap) (W.one_mem hQ)
  exact fun P hP=>hzero _ hP
 change MvPolynomial.aeval x (1:bdH)=0 at hmem
 rw[map_one] at hmem
 exact one_ne_zero hmem
variable(W:aj0){C:Ideal bdH}{D:ℕ}
lemma r6b(M:Model)(jet:K→Fin 4→dVZ)
  (h₃:∀γ,jet γ 3=algebraMap L[X] dVZ (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:dTg)(hC:Witness C D)(hs:gdA C W.front)
  (heps:1000*dTi 178276 (131071+M.gfZ.toNat) L0<129*bb9)
  (hG_pos:0<Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))))
  (Γ_C:Finset K)
  (hprep:gff W jet Γ_C (bd8.bd9.gf4 178276 (131071+M.gfZ.toNat) L0))
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (jet γ) p)))<1):
  let k_deg:ℕ:=131071+M.gfZ.toNat
  let ε:ℚ:=1-(1000*(dTi 178276 k_deg L0:ℚ))/(129*(bb9:ℚ))
  (Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=by
 dsimp only
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let ε:ℚ:=1-(1000*(dTi 178276 k_deg L0:ℚ))/(129*(bb9:ℚ))
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  W.weight_pos hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 obtain⟨Q,amJ,hfactor⟩:=hprep
 let S_fin:=agu hC Q
 have hne_S:S_fin.Nonempty:=gfW W hC amJ
 have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>gfV hC Q hm
 have hmiss_bound:=r6a W M jet hs hC Γ_C v_of hv_under hv_le hv_lt
 obtain⟨hb0_nn,hG_le⟩:=gfU W hs hC amJ
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=S_fin
 let hneZ:(S_fin_sw.image (toFX L (gfr L (ge1 C hC)))).Nonempty:=hne_S.image _
 let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC))
  (S_fin_sw.image (toFX L (gfr L (ge1 C hC)))) hneZ
 let b_0:ℕ:=(Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z).toNat
 have hb0_cast:(b_0:ℤ)=Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=
  Int.toNat_of_nonneg hb0_nn
 let Γ_rat:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1
 let Γ_miss:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
 have hcard_split:Γ_rat.card+Γ_miss.card=Γ_C.card:=
  Finset.card_filter_add_card_filter_not _
 obtain⟨S,_,hnef,hAA,hBB,hAB_eq,_,_,hRA_eq,hRB_eq,hnoX,hnoZ⟩:=
  gfE (C:=L) (K:=ge1 C hC) (ge1.ggg C hC)
 have hAB_pos:0< inter S (gfo.gf0 S) (gfo.gf1 S):=by
  rw[hAB_eq,ge1.gfH C hC];have:=hC.deg_pos;omega
 have hG_S_pos:0< inter S (gfB S) (gfo.gf1 S):=by
  rw[hRB_eq];exact hG_pos
 have hDA_le:inter S (gfP S S_fin hne_S) (gfo.gf0 S)≤(a:ℤ):=by
  rw[gfR S hnoX S_fin hne_S,
   gfX W hC amJ,ha_cast]
 have hDB_eq:inter S (gfP S S_fin hne_S) (gfo.gf1 S)=(b_0:ℤ):=by
  rw[gfS S hnoZ S_fin hne_S];exact hb0_cast.symm
 have hG_S_le:inter S (gfB S) (gfo.gf1 S)≤2*(b_0:ℤ):=by
  rw[hRB_eq,hb0_cast];exact hG_le
 have hmiss_S:2*(Γ_miss.card:ℤ) +
   inter S (gfB S) (gfo.gf0 S)≤2*(a:ℤ):=by
  rw[hRA_eq,ha_cast];exact hmiss_bound
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_rat:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let C_pair:K→{ D:S.toProjModel.gfg // ge6 S D }:=fun γ=>
  (gfJ S hnoX).symm (Sum.inl (v_of γ))
 let C_i:K→ S.toProjModel.gfg:=fun γ=>(C_pair γ).1
 have hG_lift:∀γ∈Γ_rat,ge7 S (z_of γ) (C_i γ):=fun γ hγ=>by
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  have hdeg1:Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1:=
   (Finset.mem_filter.mp hγ).2
  constructor
  · rw[gfK S hnoX (C_pair γ),Equiv.apply_symm_apply]
    have hfx_eq:
      toFX L (ge1 C hC) (zk L (ge1 C hC)-algebraMap L (ge1 C hC) (z_of γ)) =
      gfC hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)):=by
     rw[map_sub,gfD hC];rfl
    rw[hfx_eq]
    have hlt:=hv_lt γ hγC (MvPolynomial.X (3:Fin 4))
    have h3:gft
      (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
      RatFunc.C (z_of γ):=by
     rw[MvPolynomial.aeval_X,h₃ γ]
     change gft
      (algebraMap (Polynomial L) dVZ (Polynomial.C (z_of γ)))=RatFunc.C (z_of γ)
     rw[gfu];rfl
    rw[h3] at hlt
    have hne:gfC hC (MvPolynomial.X (3:Fin 4)) -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ))≠0:=by
     rw[gfD hC]
     have hrew:
       algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
        (RatFunc.X:RatFunc (RatFunc L)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)) =
       algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
        (RatFunc.X-RatFunc.C (RatFunc.C (z_of γ))):=by
      rw[map_sub];congr 1
     rw[hrew]
     refine(map_ne_zero_iff _
      (gfG (algebraMap (RatFunc (RatFunc L))
       (ge4 L (ge1 C hC))))).mpr ?_
     rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
     exact(map_ne_zero_iff _
      (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
      (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
    change Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) _<1 at hlt
    rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) hne,
     ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt
    omega
  · rw[gfL S hnoX (C_i γ) (C_pair γ).2,
     Equiv.apply_symm_apply,hdeg1];rfl
 have hpoly_lift:∀γ∈Γ_rat, ∃g:L[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i γ).1,IsLocalRing.residue (C_i γ).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:L[X])(hmC:m∈(C_i γ).1)(hXC:Xk L (ge1 C hC)∈(C_i γ).1),
    q.natDegree≤bd8.bd9.gf4 178276 k_deg L0 ∧
    IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (ge1 C hC),hXC⟩)
      (g*q)):=by
  intro γ hγ
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  obtain⟨g,hfact⟩:=hfactor γ hγC
  refine⟨g, ?_, ?_⟩
  · obtain⟨P_idx,hidx,p,hp_ne,hev_eq⟩:=aj0.gfF amJ hfact
    let m₀:ge1 C hC:=ge1.gfI C hC P_idx
    have hm₀_ne:m₀≠0:=by
     intro h0
     have hmemC:P_idx∈C:=by
      rw[←ge1.gfM C hC,RingHom.mem_ker];exact h0
     have hev0:MvPolynomial.aeval (jet γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
     rw[hev_eq] at hev0
     exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] dVZ)).mp hev0)
    have hm₀_S:m₀∈S_fin:=
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx,hm₀_ne⟩
    have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ)) (toFX L (ge1 C hC) m₀)≤1:=by
     rw[Equiv.apply_symm_apply];exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) m₀ -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (algebraMap L[X] (RatFunc L) p))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,gfu] at h
     exact h
    obtain⟨hm₀C,hXC,hres⟩:=gf6 S hnoX (C_pair γ) m₀ p hx_le hx_lt
    refine⟨m₀,hm₀_S,hm₀C, ?_⟩
    rw[hres]
    exact gf5 S (C_pair γ) p hp_ne hXC
  · intro m hm
    obtain⟨P_idx,hP_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    obtain⟨q,hq_deg,hev_eq⟩:=hfact _ hP_poly
    have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) (ge1.gfI C hC P_idx))≤1:=by
     rw[Equiv.apply_symm_apply]
     exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) (ge1.gfI C hC P_idx) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (algebraMap L[X] (RatFunc L) (g*q)))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,gfu] at h
     exact h
    obtain⟨hmC,hXC,hres⟩:=
     gf6 S hnoX (C_pair γ) _ (g*q) hx_le hx_lt
    exact⟨q,hmC,hXC,hq_deg,hres⟩
 have hp_pos:0<ringChar L:=by rw[gf7];decide
 have heps_char:1000*dTi 178276 k_deg L0<129*ringChar L:=by
  rw[gf7];exact heps
 have hcore:=lxg hnoX hnoZ (ge1.ggg C hC) hnef hAA hBB hAB_pos
  hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (dTi 178276 k_deg L0)
  (bd8.bd9.gf4 178276 k_deg L0) (bd8.bd9.rUH 178276 k_deg L0) heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
 rw[hcard_split,gf7] at hcore
 rw[←ha_cast]
 dsimp only[k_deg,ε] at hcore ⊢
 simpa using hcore
end
end
end a6I.aae
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzPrice -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace a6I.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
section
open a6I.Curve (Model Family ggU)
open bd8.bd9 (myN)
variable(W:aj0){C:Ideal bdH}{D:ℕ}
theorem r6x(M:Model){Γ:Finset K}
  (F:Family M Γ)(hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5588)
  (jet:K→Fin 4→dVZ)(h₀:∀γ,jet γ 0 =
   algebraMap L[X] dVZ (a7X (F.scalar γ)))
  (h₃:∀γ,jet γ 3=algebraMap L[X] dVZ (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:dTg)(hC:Witness C D)(hs:gdA C W.front)
  (heps:1000*dTi 178276 (131071+M.gfZ.toNat) L0<129*bb9)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (hprep:Γ_C.card≤1∨gff W jet Γ_C (bd8.bd9.gf4 178276 (131071+M.gfZ.toNat) L0)):
  ((10000*Γ_C.card:ℕ):ℚ) ≤
   (ge9 178276 (131071+M.gfZ.toNat) L0:ℚ)*(W.weight hC:ℚ):=by
 by_cases hsmall:Γ_C.card≤1
 · have hwe:(1:ℚ)≤(W.weight hC:ℚ):=by
    unfold aj0.weight
    exact_mod_cast W.weight_pos hC
   have hK:=myN 178276 (131071+M.gfZ.toNat) L0 heps
   have hk':(10000:ℚ)≤(ge9 178276 (131071+M.gfZ.toNat) L0:ℚ):=
    le_trans (le_trans (by norm_num:(10000:ℚ)≤10000*(89/10))
     (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) hK
   push_cast
   exact mul_le_mul hk' (le_trans (by exact_mod_cast hsmall:(Γ_C.card:ℚ)≤1) hwe)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 replace hprep:=hprep.resolve_left hsmall
 have hΓ_empty:Γ_C≠ ∅ := by
  intro hh
  simp[hh] at hsmall
 obtain⟨γ_def,hγ_def⟩:=Finset.nonempty_iff_ne_empty.mpr hΓ_empty
 have hex_place:∀γ∈Γ_C,
   ∃v:IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))),
    v.asIdeal.under (RatFunc L)[X] =
     Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
      Set (RatFunc L)[X]) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC))
     (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (gft (MvPolynomial.aeval (jet γ) p)))<1):=
  fun γ hγ=>ggU hC (jet γ) (hΓ_vanish γ hγ)
   (algebraMap K L (M.label γ)) (h₃ γ)
 let v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))):=
  fun γ=>if hγ:γ∈Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
 have hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]):=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.1
 have hv_le:∀γ∈Γ_C, ∀p:bdH,
   (v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.1
 have hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (jet γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let ε:ℚ:=1-(1000*(dTi 178276 k_deg L0:ℚ))/(129*(bb9:ℚ))
 have hdeg_nn:(0:ℚ) ≤
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=by
  have:=W.weight_pos hC
  exact_mod_cast (show(0:ℤ)≤_ by omega)
 have hG_nn:0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))):=by
  unfold Divisor.deg;rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (gfA (RatFunc L) (ge5 L (ge1 C hC)) P) (Nat.cast_nonneg _)
 have hmain_bound:(Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=by
  by_cases hG0:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
    (gfz (RatFunc L) (ge5 L (ge1 C hC)))=0
  · have hv_z:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
      (gfC hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (RatFunc.C (algebraMap K L (M.label γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (3:Fin 4))
     have h3:gft
       (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
       RatFunc.C (algebraMap K L (M.label γ)):=by
      rw[MvPolynomial.aeval_X,h₃ γ]
      change gft
       (algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L (M.label γ)))) =
       RatFunc.C (algebraMap K L (M.label γ))
      rw[gfu];rfl
     rw[h3] at h;exact h
    have hv_Y:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
      (gfC hC (MvPolynomial.X (0:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (algebraMap L[X] (RatFunc L) (a7X (F.scalar γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (0:Fin 4))
     have h0:gft
       (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (0:Fin 4))) =
       algebraMap L[X] (RatFunc L) (a7X (F.scalar γ)):=by
      rw[MvPolynomial.aeval_X,h₀ γ]
      change gft
       (algebraMap (Polynomial L) dVZ (a7X (F.scalar γ)))=_
      exact gfu _
     rw[h0] at h;exact h
    have h89:=agJ W M F hoh_lo hoh_hi hC hG0
     Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
    exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
  · exact r6b W M jet h₃ L0 hC hs heps
     (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hprep hΓ_vanish v_of hv_under hv_le hv_lt
 unfold aj0.weight
 have hK:=myN 178276 k_deg L0 heps
 calc ((10000*Γ_C.card:ℕ):ℚ)
   = (10000:ℚ)*(Γ_C.card:ℚ):=by push_cast;ring
  _≤(10000:ℚ)*(max (89/10:ℚ) (4*(1+ε)/ε^2) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ)):=
    mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
  _=((10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=
    (mul_assoc _ _ _).symm
  _≤(ge9 178276 k_deg L0:ℚ) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):ℚ):=
    mul_le_mul_of_nonneg_right hK hdeg_nn
end
/- QuartzJet -/
section
open scoped Pointwise
open bd8.dTf (myv)
namespace aj0
variable{C:Ideal bdH}{D:ℕ}
def jet(L0:dTg)(hp:1≤L0.1):aj0 where
 support:=gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
 finite:=gfl _ _ _ _ _
 zero:=ggl _ _ _ _ _
 value:=by simp[gfj,hp]
theorem gdH{L0:dTg}(hp:1≤L0.1):(jet L0 hp).front=Slice L0:=by
 ext m
 simp[front,jet,Slice,gfj,gfk,bcS]
theorem r6h{L0:dTg}(hp:1≤L0.1)(hch:geX L0)
  {Q:Finset bdH}(amJ:a6I.Curve.rb1 L0 Q):
  (jet L0 hp).gdG Q:=by
 unfold gdG aFk
 rw[amJ,Finset.coe_image,Set.Finite.coe_toFinset]
 have he:bd8.gfi.gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 =
   (jet L0 hp).support:=by
  ext m
  simp[bd8.gfi.gfj,jet,gfj]
  tauto
 rw[he]
variable(hC:Witness C D){L0:dTg}(hch:geX L0)
lemma r6i(hch:geX L0):
  mzY hC
   (gfj (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) -
  mzY hC
   (gfj (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   mzY hC (gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0):=by
 let S₀:=gfj L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
 let S₁:=gfj 1 1 1 2 1
 have h0₀:(0:Fin 4 →₀ ℕ)∈S₀:=ggl _ _ _ _ _
 have h0₁:(0:Fin 4 →₀ ℕ)∈S₁:=ggl _ _ _ _ _
 obtain⟨hset2,hset1⟩:=myv hch
 have h2S₀:(2:ℕ)•S₀=S₀+S₀:=by
  rw[succ_nsmul,one_nsmul]
 have h0_add:(0:Fin 4 →₀ ℕ)∈S₀+S₀:=by
  simpa using Set.add_mem_add h0₀ h0₀
 let:Finite (S₀+S₀):=(S₀.toFinite.add S₀.toFinite).to_subtype
 let:Finite (S₀+S₀+S₁):=((S₀+S₀).toFinite.add S₁.toFinite).to_subtype
 let:Finite (S₀+S₁):=(S₀.toFinite.add S₁.toFinite).to_subtype
 have hdiv2:mzY hC
   (gfj (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) =
   mzY hC S₀+mzY hC S₀+mzY hC S₁:=by
  rw[mz1 hC (h2S₀ ▸ hset2).symm,
   mzZ hC h0_add h0₁,mzZ hC h0₀ h0₀]
 have hdiv1:mzY hC
   (gfj (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   mzY hC S₀+mzY hC S₁:=by
  rw[mz1 hC hset1.symm,mzZ hC h0₀ h0₁]
 rw[hdiv2,hdiv1]
 abel
theorem ggV(hch:geX L0)(hp:1≤L0.1):
  gfy C L0=((jet L0 hp).weight hC:ℚ):=by
 unfold weight pole
 unfold gfy
 rw[mzp hC (by omega) (by omega) (by omega) (by omega),
   mzp hC (by omega) (by omega) (by omega) (by omega),
   ←Int.cast_sub, ←Divisor.k1Z,r6i hC hch]
 rfl
end aj0
end
end
end a6I.aae
/- QuartzPrepare -/
section
namespace a6I.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
open a6I.Curve (ggT Model Family Admissible gg1 r5J)
theorem ggY(keep:ggT)(M:Model){Γ:Finset K}
  (F:Family M Γ)(hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5588)
  (L0:dTg)(hch:geX L0)(hp:1≤L0.1)
  (hkeep:Admissible keep L0)(Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ):
  Γ_C.card≤1∨gff (aj0.jet L0 hp) (gg1 keep M F) Γ_C
   (bd8.bd9.gf4 178276 (131071+M.gfZ.toNat) L0):=by
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let d0b:Fin (2^18)→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective d0b:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:Fin (2^18)→ L:=fun i=>algebraMap K L (M.word i)
 have hsL_deg:∀γ∈Γ_C,(a7X (F.scalar γ)).natDegree≤k_deg:=fun γ hγ=>by
  dsimp only[a7X,k_deg]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.aqL γ (hΓ_sub hγ)).ggZ with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.gfZ at hle
    omega
 have hsL_match:∀(γ:K) (hγ:γ∈Γ_C),
   let S_γ:Finset (Fin (2^18)):=(F.aqL γ (hΓ_sub hγ)).bad.support
   178276≤S_γ.card∧ ∀i∈S_γ,(a7X (F.scalar γ)).eval (d0b i)=wordL i:=by
  intro γ hγ
  refine⟨(F.aqL γ (hΓ_sub hγ)).bad.lGs,fun i hi=> ?_⟩
  dsimp only[a7X,d0b,wordL]
  rw[Polynomial.eval_map_apply,(F.aqL γ (hΓ_sub hγ)).gg0 i hi]
 obtain⟨Q,amJ,hB_factor⟩:=a6I.Curve.r5N (h:=M.gfZ.toNat)
  hnode_inj hch.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
 exact Or.inr ⟨Q,aj0.r6h hp hch amJ,hB_factor⟩
end
end a6I.aae
noncomputable section
namespace a6I
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open dRo.dTh (bb9 dVZ bdH)
open bd8.bd9 (dTi ge9)
open bd8.dTf (dTg geX gfy)
open Curve aae
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.spanning(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {k:ℕ}(hk₀:B.natDegree-a≤k)(hk₁:k≤5588)
  (keep:ggT){L0:dTg}{C:Ideal bdH}(hk:Admissible keep L0)
  (hch:geX L0)(hp:1≤L0.1)
  (heps:1000*dTi 178276 (131071+k) L0<129*bb9)
  (hcore:Core C)(hspan:gdA C (Slice L0))
  (hv:∀z∈Γ, ∀f∈C,MvPolynomial.eval (ggX keep g z) f=0):
  ((10000*Γ.card:ℕ):ℚ) ≤
   (ge9 178276 (131071+k) L0:ℚ)*gfy C L0:=by
 obtain⟨D,hC⟩:=hcore.witness
 let fam:Family (model r k) t:={
  scalar:=g
  aqL:=fun z hz=>
   { bad:=⟨marks r (g z),h.akt z hz⟩
     ggZ:=by
      right
      have h₀:=h.degree z hz
      simp only[model]
      omega
     gg0:=fun i hi=>(Finset.mem_filter.mp hi).2 }
  distinct:=h.inj }
 have hm:(model r k).gfZ.toNat=k:=by simp[model]
 have hs:0≤(model r k).gfZ:=by simp[model]
 have ht:(model r k).gfZ≤5588:=by
  simp only[model]
  omega
 rw[aj0.ggV hC hch hp,←hm]
 refine r6x (aj0.jet L0 hp) _ fam hs ht
  (gg1 keep _ fam) (fun _=>rfl) (fun _=>rfl) L0 hC
  (by rwa[aj0.gdH]) (by rwa[hm]) Γ hΓ ?_
  (ggY keep _ fam hs ht L0 hch hp hk Γ hΓ)
 intro z hz f hf
 have hj:gg1 keep _ fam z=ggX keep g z:=by
  simp only[gg1,fam,model,Model.label,sub_zero]
  rfl
 rw[hj]
 exact hv z hz f hf
end a6I
end
end
namespace a6I.aae
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
open scoped Pointwise
namespace aj0
/- QuartzSegment -/
section
def segment(i:Fin 4)(n:ℕ):Set (Fin 4 →₀ ℕ):=Finsupp.single i '' Set.Iic n
instance (i:Fin 4) (n:ℕ):Finite (segment i n):=
 ((Set.finite_Iic n).image (Finsupp.single i)).to_subtype
lemma r6v(i:Fin 4)(n:ℕ):0∈segment i n:=by
 exact⟨0,Nat.zero_le _,Finsupp.single_zero _⟩
theorem r6s(i:Fin 4)(a b:ℕ):segment i (a+b)=segment i a+segment i b:=by
 ext m
 constructor
 · rintro ⟨j,hj,rfl⟩
   change j≤a+b at hj
   refine⟨_,⟨min j a,Set.mem_Iic.mpr (min_le_right _ _),rfl⟩,
    _,⟨j-min j a,Set.mem_Iic.mpr (by omega),rfl⟩,?_⟩
   dsimp only
   rw[←Finsupp.single_add,Nat.add_sub_of_le (min_le_left _ _)]
 · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,rfl⟩
   exact⟨j+k,Nat.add_le_add hj hk,Finsupp.single_add _ _ _⟩
lemma r6u(i:Fin 4):segment i 1={0,Finsupp.single i 1}:=by
 ext m
 constructor
 · rintro ⟨n,hn,rfl⟩
   change n≤1 at hn
   interval_cases n<;>simp
 · rintro (rfl|rfl)
   · exact r6v _ _
   · exact⟨1,Set.mem_Iic.mpr le_rfl,rfl⟩
def rectangle(d a:ℕ)(hd:1≤d):aj0 where
 support:=segment 0 d+segment 1 a
 finite:=(segment 0 d).toFinite.add (segment 1 a).toFinite
 zero:=by simpa using Set.add_mem_add (r6v 0 d) (r6v 1 a)
 value:=by
  have h:Finsupp.single (0:Fin 4) 1∈segment 0 d:=⟨1,hd,rfl⟩
  simpa using Set.add_mem_add h (r6v 1 a)
theorem r6p{d:ℕ}(a:ℕ)(hd:1≤d):
  (rectangle d a hd).front=Rectangle d a:=by
 ext m
 constructor
 · rintro ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,he⟩
   have h₀:=DFunLike.congr_fun he 0
   have h₁:=DFunLike.congr_fun he 1
   have h₂:=DFunLike.congr_fun he 2
   simp[bcS] at h₀ h₁ h₂
   exact⟨h₀ ▸ hj,h₁ ▸ hk,h₂.symm⟩
 · rintro ⟨hj,hk,hl⟩
   refine⟨_,⟨m 0,hj,rfl⟩,_,⟨m 1,hk,rfl⟩,?_⟩
   simp[bcS,hl]
variable{C:Ideal bdH}{D:ℕ}(hC:Witness C D)
lemma r6t(i:Fin 4)(n:ℕ){h:ℕ}(hb:m6b C i h):
  Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
   (mzY hC (segment i n))≤ ↑(n*h):=by
 induction n with
 | zero=>
  let:Finite (segment i 0+segment i 0):=
   ((segment i 0).toFinite.add (segment i 0).toFinite).to_subtype
  have he:=mz1 hC (r6s i 0 0)
  rw[mzZ hC (r6v _ _) (r6v _ _)] at he
  have hd:=congrArg (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))) he
  rw[Divisor.deg_add] at hd
  simp only[Nat.zero_add,Nat.zero_mul,Nat.cast_zero] at *
  omega
 | succ n ih=>
  let:Finite (segment i n+segment i 1):=
   ((segment i n).toFinite.add (segment i 1).toFinite).to_subtype
  rw[mz1 hC (r6s i n 1),
   mzZ hC (r6v _ _) (r6v _ _),
   mz1 hC (r6u i),Divisor.deg_add,Nat.succ_mul n h,Nat.cast_add]
  exact add_le_add ih (hb D hC)
theorem r6o{d H T:ℕ}(a:ℕ)(hd:1≤d)
  (hu:m6b C 0 H)(ht:m6b C 1 T):
  (rectangle d a hd).weight hC≤ ↑(d*H+a*T):=by
 let:Finite (segment 0 d+segment 1 a):=
  ((segment 0 d).toFinite.add (segment 1 a).toFinite).to_subtype
 unfold weight pole
 change Divisor.deg _ _ (mzY hC (segment 0 d+segment 1 a))≤_
 rw[mzZ hC (r6v _ _) (r6v _ _),Divisor.deg_add,Nat.cast_add]
 exact add_le_add (r6t hC _ _ hu) (r6t hC _ _ ht)
end
/- QuartzExpand -/
section
theorem r6l{W:aj0}{P:bdH}:P∈W.aFk↔
  ∃m∈W.support,MvPolynomial.monomial m (1:dVZ)=P:=by
 simp[aFk,Finset.mem_image,Set.Finite.mem_toFinset]
abbrev line(d:ℕ) (hd:1≤d):=jet (d,0,0,0) hd
theorem r6j{d:ℕ}(hd:1≤d):
  (line d hd).support=segment 0 d:=by
 ext m
 constructor
 · rintro ⟨h₃,h₂,h₁,hw,hu⟩
   dsimp only at h₃ h₂ h₁ hw hu
   refine⟨m 0,Set.mem_Iic.mpr (by omega),?_⟩
   ext i
   fin_cases i<;>simp<;>omega
 · rintro ⟨j,hj,rfl⟩
   change j≤d at hj
   simp[line,jet,gfj,hj]
def expand(Q:Finset bdH)(a:ℕ):Finset bdH:=
 (Q ×ˢ Finset.range (a+1)).image (fun p=>p.1*MvPolynomial.X (1:Fin 4)^p.2)
lemma r6k{Q:Finset bdH}{P:bdH}{a:ℕ}:
  P∈expand Q a↔ ∃R∈Q, ∃j≤a,R*MvPolynomial.X (1:Fin 4)^j=P:=by
 simp[expand,Finset.mem_image,and_assoc]
lemma r6r{d:ℕ}(hd:1≤d)(a:ℕ):
  (rectangle d a hd).aFk=expand (line d hd).aFk a:=by
 ext P
 rw[r6l,r6k]
 constructor
 · rintro ⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,rfl⟩
   refine⟨_,(line d hd).r5X (m:=m) (by rwa[r6j]),j,hj,?_⟩
   exact(MvPolynomial.monomial_add_single).symm
 · rintro ⟨R,hR,j,hj,rfl⟩
   obtain⟨m,hm,rfl⟩:=r6l.mp hR
   rw[r6j] at hm
   exact⟨_,⟨m,hm,_,⟨j,hj,rfl⟩,rfl⟩,MvPolynomial.monomial_add_single⟩
lemma r6w{Q R:Finset bdH}(a:ℕ)
  (hle:Submodule.span dVZ (Q:Set bdH)≤Submodule.span dVZ (R:Set bdH)):
  Submodule.span dVZ (expand Q a:Set bdH) ≤
   Submodule.span dVZ (expand R a:Set bdH):=by
 rw[Submodule.span_le]
 intro P hP
 obtain⟨U,hY,j,hj,rfl⟩:=r6k.mp hP
 have hY':=hle (Submodule.subset_span (a:=U) hY)
 exact Submodule.span_induction
  (p:=fun U _=>U*MvPolynomial.X (1:Fin 4)^j ∈
   Submodule.span dVZ (expand R a:Set bdH))
  (fun X₀ hX=>Submodule.subset_span (r6k.mpr ⟨X₀,hX,j,hj,rfl⟩))
  (by rw[zero_mul];exact Submodule.zero_mem _)
  (fun _ _ _ _ hx hy=>by rw[add_mul];exact Submodule.add_mem _ hx hy)
  (fun r _ _ hx=>by rw[smul_mul_assoc];exact Submodule.smul_mem _ r hx) hY'
theorem r6q{d:ℕ}{hd:1≤d}{Q:Finset bdH}(a:ℕ)
  (hQ:(line d hd).gdG Q):
  (rectangle d a hd).gdG (expand Q a):=by
 unfold gdG at *
 rw[r6r]
 exact le_antisymm (r6w a hQ.le) (r6w a hQ.ge)
theorem hOl{d:ℕ}{hd:1≤d}{Q:Finset bdH}
  (hQ:(line d hd).gdG Q){P:bdH}(hP:P∈Q)
  {x y:Fin 4→dVZ}(hxy:x 0=y 0):
  MvPolynomial.aeval x P=MvPolynomial.aeval y P:=by
 have hm:P∈Submodule.span dVZ ((line d hd).aFk:Set bdH):=by
  rw[←hQ]
  exact Submodule.subset_span hP
 refine Submodule.span_induction
  (p:=fun R _=>MvPolynomial.aeval x R=MvPolynomial.aeval y R)
  ?_ (by simp) (fun _ _ _ _ hx hy=>by simp only[map_add,hx,hy])
  (fun r _ _ hx=>by simp only[map_smul,hx]) hm
 intro R hR
 obtain⟨m,hm,rfl⟩:=r6l.mp hR
 rw[r6j] at hm
 obtain⟨j,_,rfl⟩:=hm
 rw[←MvPolynomial.X_pow_eq_monomial]
 simp[hxy]
end
end aj0
end
end a6I.aae
end
section
set_option maxRecDepth 10000
/- QuartzScale -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace a6I
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
open dRo.dTh (bb9 dVZ bdH)
open bd8.bd9 (dTi ge9)
open bd8.dTf (dTg geX)
open a6I.Curve aae
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Curve.m6f{T k:ℕ}{L0:dTg}(hlam:dTi T k L0≤18720360):
  1000*dTi T k L0<129*bb9∧ge9 T k L0≤89000:=by
 exact Curve.mWI hlam
theorem aae.gff.rectangle{d n:ℕ}(A:ℕ){hd:1≤d}
  {x:K→Fin 4→dVZ}(hx:∀z,x z 0=m6A g z 0)
  (hp:gff (aj0.line d hd) x Γ n):
  gff (aj0.rectangle d A hd) (m6A g) Γ n:=by
 obtain⟨Q,hQ,he⟩:=hp
 refine⟨_,aj0.r6q A hQ,?_⟩
 intro z hz
 obtain⟨g₀,hg₀⟩:=he z hz
 refine⟨g₀,?_⟩
 intro R hR
 obtain⟨P,hP,j,_,rfl⟩:=aj0.r6k.mp hR
 obtain⟨q,hq,heq⟩:=hg₀ P hP
 refine⟨q*Polynomial.C ((algebraMap K L (σ z))^j),
  (Polynomial.natDegree_mul_C_le _ _).trans hq,?_⟩
 rw[map_mul,aj0.hOl hQ hP (hx z).symm,heq,map_pow,aeval_X]
 change algebraMap (Polynomial L) dVZ (g₀*q) *
  (algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L (σ z))))^j=_
 rw[map_mul _ g₀ q,map_mul _ g₀ (q*_),
  map_mul _ q (Polynomial.C _),map_pow Polynomial.C,map_pow,mul_assoc]
theorem r6g{c k h:ℕ}{v:ℤ}
  (hp:((10000*c:ℕ):ℚ)≤(k:ℚ)*(v:ℚ))
  (hv:v≤(h:ℤ)):10000*c≤k*h:=by
 have hv':(v:ℚ)≤(h:ℚ):=by exact_mod_cast hv
 exact_mod_cast hp.trans (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _))
end a6I
end
end
/- QuartzRectJet -/
section
set_option profiler true
noncomputable section
namespace a6I
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
open dRo.dTh (bb9 dVZ bdH)
open bd8.bd9 (dTi ge9)
open bd8.dTf (dTg geX)
open a6I.Curve aae
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.r6m(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {d:ℕ}(A:ℕ)(hd:1≤d)
  (hs:0≤(model r (B.natDegree-a)).gfZ)
  (ht':(model r (B.natDegree-a)).gfZ≤5588):
  Γ.card≤1∨gff (aj0.rectangle d A hd) (m6A g) Γ
   (bd8.bd9.gf4 178276 (131071+(model r (B.natDegree-a)).gfZ.toNat) (d,0,0,0)):=by
 let x:=gg1 value _ (npK h)
 have he:∀z,x z 0=m6A g z 0:=by
  intro z
  dsimp only[x]
  rw[npL]
  rfl
 have hc:geX (d,0,0,0):=
  ⟨Nat.le_refl _,Nat.zero_le _,le_rfl,le_rfl⟩
 have ha:Admissible value (d,0,0,0):=⟨.inr rfl,.inr rfl⟩
 let m:=bd8.bd9.gf4 178276 (131071+(model r (B.natDegree-a)).gfZ.toNat) (d,0,0,0)
 have hmap:gff (aj0.line d hd) x Γ m →
   gff (aj0.rectangle d A hd) (m6A g) Γ m:=
  gff.rectangle (hd:=hd) (x:=x) (Γ:=Γ) (g:=g) A he
 exact Or.imp_right hmap (ggY value _ (npK h) hs ht' (d,0,0,0) hc hd ha Γ hΓ)
end a6I
end
end
noncomputable section
namespace a6I
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
open dRo.dTh (bb9 dVZ bdH)
open bd8.bd9 (dTi ge9)
open bd8.dTf (dTg geX)
open a6I.Curve aae
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
/- QuartzRectUpper -/
section
theorem Input.r6n(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {d A H T:ℕ}{C:Ideal bdH}(hd:1≤d)
  (heps:1000*dTi 178276 (131071+(B.natDegree-a)) (d,0,0,0)<129*bb9)
  (hcore:Core C)(hspan:gdA C (Rectangle d A))
  (hu:m6b C 0 H)(ht:m6b C 1 T)
  (hv:∀z∈Γ, ∀f∈C,eval (m6A g z) f=0):
  10000*Γ.card≤ge9 178276 (131071+(B.natDegree-a)) (d,0,0,0)*(d*H+A*T):=by
 obtain⟨D,hC⟩:=hcore.witness
 have hm:(model r (B.natDegree-a)).gfZ.toNat=B.natDegree-a:=by simp[model]
 have hs:0≤(model r (B.natDegree-a)).gfZ:=by simp[model]
 have ht':(model r (B.natDegree-a)).gfZ≤5588:=by
  have:=h.upper
  simp only[model]
  omega
 rw[←hm]
 refine r6g (c:=Γ.card) (k:=ge9 178276 (131071+(model r (B.natDegree-a)).gfZ.toNat) (d,0,0,0)) (h:=d*H+A*T) (v:=(aj0.rectangle d A hd).weight hC) ?_
  (aj0.r6o hC A hd hu ht)
 refine r6x (aj0.rectangle d A hd) _ (npK h) hs ht'
  (m6A g) (fun _=>rfl) ?_ (d,0,0,0) hC
  (by rw[aj0.r6p];exact hspan) (by rw[hm];exact heps) Γ hΓ (fun z hz f hf=>hv z hz f hf) ?_
 · intro z
   change algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L z)) =
    algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L (z-0)))
   rw[sub_zero]
 · exact h.r6m hΓ A hd hs ht'
end
/- QuartzRectangle -/
section
theorem Input.rectangle(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {A H T:ℕ}{C:Ideal bdH}(hcore:Core C)(hspan:gdA C (Rectangle 1158 A))
  (hu:m6b C 0 H)(ht:m6b C 1 T)
  (hv:∀z∈Γ, ∀f∈C,eval (m6A g z) f=0):
  10000*Γ.card≤89000*(1158*H+A*T):=by
 have hk:131071+(B.natDegree-a)≤136659:=by have:=h.upper;omega
 obtain⟨heps,ad3⟩:=Curve.m6f
  ((Curve.m6q (T:=178276) (L0:=(1158,0,0,0)) hk).trans (by decide))
 exact(h.r6n (d:=1158) hΓ (by decide) heps hcore hspan hu ht hv).trans
  (Nat.mul_le_mul_right _ ad3)
end
end a6I
end
end
end
end
