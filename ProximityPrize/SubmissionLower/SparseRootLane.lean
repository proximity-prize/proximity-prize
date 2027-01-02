import ProximityPrize.SubmissionLower.Iris7112
import ProximityPrize.SubmissionLower.QuinticGrid11
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
section
/-!
Interpolation using a set of decoders of minimum total overlap.
For m+1 selected decoders, Cauchy–Schwarz bounds the sum of pairwise
overlaps from below. Exchanging a selected decoder with any outside
decoder cannot decrease that sum. This forces a large common divisor
in the evaluations of the Lagrange basis at every outside decoder.
On the selected decoders the evaluations have only one nonzero entry.
In either case dividing by the common factor leaves a short family.
-/
noncomputable section
namespace bd8.gfi.Compression
open Polynomial Finset
open scoped Polynomial Classical
variable{L α:Type*} [Field L]
local notation "F" => dVZ L
local notation "U" => bdH L
local notation "ι" => algebraMap L[X] (dVZ L)
local notation "Y" => (MvPolynomial.X (0:Fin 4) : bdH L)
abbrev rbZ:=Finset (Fin 262144)
def rcC(A:α→ rbZ)(x y:α):=(A x ∩ A y).card
def rcp(A:α→ rbZ)(s:Finset α)(x:α):= ∑y∈s,rcC A x y
def rce(A:α→ rbZ)(s:Finset α):= ∑x∈s,rcp A s x
variable{A:α→ rbZ}{s Γ:Finset α}{x:α}{m:ℕ}
theorem rcD(A:α→ rbZ)(x y:α):rcC A x y=rcC A y x:=by
 rw[rcC,rcC,inter_comm]
theorem rcf(hx:x∉s)(h:(A x).card=178276):
  rce A (insert x s)=178276+2*rcp A s x+rce A s:=by
 unfold rce rcp
 rw[sum_insert hx,sum_insert hx]
 have hs:rcC A x x=178276:=by simp[rcC,h]
 simp_rw [sum_insert hx]
 rw[sum_add_distrib,hs]
 have hsym: ∑y∈s,rcC A y x= ∑y∈s,rcC A x y:=
  sum_congr rfl fun y _=>rcD A y x
 rw[hsym]
 ring
theorem rcg(h:∀i∈s,(A i).card=178276):
  s.card*(s.card*121239)≤rce A s:=by
 let f (i:α) (j:Fin 262144):=if j∈A i then (1:ℕ) else 0
 let g (j:Fin 262144):= ∑i∈s,f i j
 have ha: ∑j,g j=s.card*178276:=by
  unfold g
  rw[sum_comm]
  have he (i) (hi:i∈s): ∑j,f i j=178276:=by simp[f,h i hi]
  rw[sum_congr rfl he,sum_const,smul_eq_mul]
 have hb: ∑j,g j^2=rce A s:=by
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
/-- At minimum energy72 no exchange reduces the overlap. -/
theorem rb3(A:α→ rbZ)(h:∀i∈Γ,(A i).card=178276)
  (hs:m+1≤Γ.card):
  ∃s⊆Γ,s.card=m+1∧ ∀z∈Γ,z∉s →
   s.card*121239≤(if 10≤ m then 63963 else 83868)+rcp A s z:=by
 obtain⟨s,hs,hmin⟩:=exists_min_image _ (rce A) (powersetCard_nonempty.mpr hs)
 obtain⟨hsub,hc⟩:=mem_powersetCard.mp hs
 refine⟨s,hsub,hc,fun z hz hzs=> ?_⟩
 have hle (i) (hi:i∈s):rcp A s i+rcC A z i≤178276+rcp A s z:=by
  have hn:z∉s.erase i:=fun e=>hzs (mem_of_mem_erase e)
  have h₀:=hmin (insert z (s.erase i)) (mem_powersetCard.mpr
   ⟨insert_subset hz ((erase_subset i s).trans hsub),by
    rw[card_insert_of_notMem hn,card_erase_of_mem hi,hc];omega⟩)
  have h₁:=rcf (s:=s.erase i) (notMem_erase i s) (h i (hsub hi))
  rw[insert_erase hi] at h₁
  rw[h₁,rcf hn (h z hz)] at h₀
  have e (x):rcp A (s.erase i) x+rcC A x i=rcp A s x:=
   sum_erase_add _ _ hi
  have e':rcC A i i=178276:=by simp[rcC,h i (hsub hi)]
  have:=e i
  have:=e z
  omega
 have hu:=sum_le_sum hle
 rw[sum_add_distrib,sum_const,smul_eq_mul] at hu
 change rce A s+rcp A s z≤ s.card*(178276+rcp A s z) at hu
 have he:=rcg (A:=A) (s:=s) fun i hi=>h i (hsub hi)
 have hl:s.card*(s.card*121239)+rcp A s z≤ s.card*(178276+rcp A s z):=
  (Nat.add_le_add_right he _).trans hu
 split
 · apply le_of_mul_le_mul_left _ (show 0< m by omega)
   rw[hc] at hl ⊢
   nlinarith only[hl,show 10≤ m by assumption]
 have hb (i) (hi:i∈s):rcp A s i≤83868+rcp A s z:=by
  have hj:(A z ∪ A i).card≤262144:=by
   simpa only[Fintype.card_fin] using card_le_univ (A z ∪ A i)
  have hk:=card_union_add_card_inter (A z) (A i)
  rw[h z hz,h i (hsub hi)] at hk
  change (A z ∪ A i).card+rcC A z i=_ at hk
  have:=hle i hi
  omega
 have ht:=(rcg (A:=A) fun i hi=>h i (hsub hi)).trans
  (sum_le_card_nsmul s _ _ hb)
 rw[smul_eq_mul] at ht
 exact le_of_mul_le_mul_left ht (by omega)
def rb6(v:α→F)(s:Finset α)(i:α):U:=
 ∏j∈s.erase i,(Y-MvPolynomial.C (v j))
theorem rb7(v:α→F)(s:Finset α):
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
theorem rb9{v:α→F}(hv:Set.InjOn v s)(hc:s.card=m+1):
  Submodule.span F (s.image (rb6 v s):Set U)=Submodule.span F (powers L m):=by
 refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
 · intro p hp
   obtain⟨i,hi,rfl⟩:=mem_image.mp hp
   simpa[rb6,card_erase_of_mem hi,hc] using rb7 v (s.erase i)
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
 exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem (rb6 v s) hj))
variable{k:ℕ}
theorem rca{D W:L[X]}(hd:D≠0)(hw:W≠0)(h:D.natDegree=178276)
  (hh:(m+1)*121239≤(if 10≤ m then 63963 else 83868)+W.natDegree):
  ∃g:L[X], ∀p:L[X],W∣D*p→p.natDegree≤ m*k →
   ∃q,p=g*q∧q.natDegree≤(k-121239)*m+bd8.bd9.bec m:=by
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
 unfold bd8.bd9.bec
 split_ifs at hh ⊢<;>omega
theorem rcm(v:α→ L[X])(i:α)(s:Finset α)(f:L[X])(z:F):
  jet f z (rb6 (fun i=>ι (v i)) s i)=ι (∏j∈s.erase i,(f-v j)):=by
 simp[jet,rb6]
theorem rcv(v:α→ L[X]){i:α}(hi:i∈s)(z:F):
  ∃g:L[X], ∀j∈s, ∃q:L[X],
   jet (v i) z (rb6 (fun i=>ι (v i)) s j)=ι (g*q)∧q.natDegree≤0:=by
 refine⟨∏l∈s.erase i,(v i-v l),fun j hj=> ?_⟩
 rw[rcm]
 by_cases h:i=j
 · subst j
   exact⟨1,by simp⟩
 refine⟨0,?_,by simp⟩
 rw[prod_eq_zero (mem_erase.mpr ⟨h,hi⟩) (sub_self _),mul_zero]
variable{v:α→ L[X]}{node word:Fin 262144→ L}
theorem rcE(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178276)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hk:∀i∈Γ,(v i).natDegree≤k)
  (hs:s⊆Γ)(hc:s.card=m+1){i:α}(hi:i∈Γ)
  (hu:s.card*121239≤(if 10≤ m then 63963 else 83868)+rcp A s i)(z:F):
  ∃g:L[X], ∀j∈s, ∃q:L[X],
   jet (v i) z (rb6 (fun i=>ι (v i)) s j)=ι (g*q) ∧
    q.natDegree≤(k-121239)*m+bd8.bd9.bec m:=by
 let D:=ggf node (A i)
 let f (j:α):=ggf node (A i ∩ A j)
 let W:= ∏j∈s,f j
 have hf (j:α) (_:j∈s):f j≠0:=k1n _ _
 have dw:W.natDegree=rcp A s i:=by
  unfold W
  rw[natDegree_prod s f hf]
  simp only[f,k1m,rcp,rcC]
 have dd:D.natDegree=178276:=by simp only[D,k1m,hA i hi]
 obtain⟨g,hg⟩:=rca (k:=k) (m:=m) (show D≠0 from k1n _ _)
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
 exact⟨q,by rw[rcm,hq],hq'⟩
/-- Each basis element omits one of the selected polynomials. On an outside
label all products share the overlap factors, up to one copy of its locator.
At a selected label only one of the products can be nonzero. -/
theorem rb4(m:ℕ)(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178276)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U)=Submodule.span F (powers L m)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121239)*m+bd8.bd9.bec m:=by
 have ht:=IsFractionRing.injective L[X] F
 by_cases h:m+1≤Γ.card
 · obtain⟨s,hs,hc,hgood⟩:=rb3 A hA h
   have hin:Set.InjOn (fun i=>ι (v i)) s:=
    fun i hi j hj hij=>hv (hs hi) (hs hj) (ht hij)
   refine⟨_,rb9 hin hc,fun i hi z=> ?_⟩
   by_cases hi':i∈s
   · obtain⟨g,hg⟩:=rcv v hi' z
     refine⟨g,fun p hp=> ?_⟩
     obtain⟨j,hj,rfl⟩:=mem_image.mp hp
     obtain⟨q,hq,hl⟩:=hg j hj
     exact⟨q,hq,le_trans hl (Nat.zero_le _)⟩
   obtain⟨g,hg⟩:=rcE hn hA he hk hs hc hi (hgood i hi hi') z
   refine⟨g,fun p hp=> ?_⟩
   obtain⟨j,hj,rfl⟩:=mem_image.mp hp
   exact hg j hj
 obtain⟨s,hs,hc⟩:=Infinite.exists_superset_card_eq (Γ.image v) (m+1)
  (card_image_le.trans (by omega))
 have hin:Set.InjOn (fun x:L[X]=>ι x) s:=ht.injOn
 refine⟨_,rb9 hin hc,fun i hi z=> ?_⟩
 obtain⟨g,hg⟩:=rcv (fun x:L[X]=>x) (hs (mem_image_of_mem v hi)) z
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨j,hj,rfl⟩:=mem_image.mp hp
 obtain⟨q,hq,hl⟩:=hg j hj
 exact⟨q,hq,le_trans hl (Nat.zero_le _)⟩
theorem rb2{d t u w:ℕ}(htd:t≤d)
  (hn:Function.Injective node)(hA:∀i∈Γ,178276≤(A i).card)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' gfj d t u w 0)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121239)*(d-t)+bd8.bd9.bec (d-t)+k*t:=by
 choose! A' hs hc using fun i hi=>exists_subset_card_eq (hA i hi)
 obtain⟨B,hB,huse⟩:=rb4 (d-t) hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 refine⟨_,nPa (u:=u) (w:=w) htd hB,fun i hi z=> ?_⟩
 obtain⟨g,hg⟩:=huse i hi z
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_image₂.mp hp
 obtain⟨q,hq,h₀⟩:=hg a ha
 obtain⟨r,hr,h₁⟩:=nPi _ hb _ (hk i hi) z
 refine⟨q*r,?_,natDegree_mul_le.trans (Nat.add_le_add h₀ h₁)⟩
 rw[map_mul,hq,hr,←map_mul,mul_assoc]
end bd8.gfi.Compression
section
namespace bd8.dTh
open Polynomial MvPolynomial
open K1 (K)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy)
def nfX(_T k:ℕ)(L0:dTg):ℕ:=
 (k-121239)*(L0.1-L0.2.1)+bd8.bd9.bec (L0.1-L0.2.1)+k*L0.2.1
def nfR(T k:ℕ)(L0:dTg):ℕ:=
 let lam:ℕ:=nfX T k L0
 let D:ℕ:=129*bb9
 let num:ℕ:=D-1000*lam
 max 89000 ((40000*D*(D+num)+num*num-1)/(num*num))
lemma rcx(T k:ℕ)(L0:dTg)
  (heps:1000*nfX T k L0<129*bb9):
  let ε:ℚ:=1-(1000*(nfX T k L0:ℚ))/(129*(bb9:ℚ))
  (10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)≤(nfR T k L0:ℚ):=by
 intro ε
 unfold nfR
 dsimp only
 set lam:=nfX T k L0
 set D:ℕ:=129*bb9
 set num:ℕ:=D-1000*lam
 have hnum_pos:0<num:=Nat.sub_pos_of_lt heps
 have hD_pos:(0:ℚ)<(D:ℚ):=by
  change (0:ℚ)<((129*2130706433:ℕ):ℚ)
  norm_num
 have hnum_q:(num:ℚ)=(D:ℚ)-1000*(lam:ℚ):=by
  have hle:1000*lam≤D:=le_of_lt heps
  have h1:((D-1000*lam:ℕ):ℚ)=(D:ℚ)-((1000*lam:ℕ):ℚ):=Nat.cast_sub hle
  simpa[num] using h1
 have hnum_pos_q:(0:ℚ)<(num:ℚ):=Nat.cast_pos.mpr hnum_pos
 have hε_eq:ε=(num:ℚ)/(D:ℚ):=by
  dsimp only[ε]
  rw[show(129*(bb9:ℚ))=(D:ℚ) by push_cast [D];ring]
  rw[hnum_q]
  field_simp [ne_of_gt hD_pos]
  rfl
 rw[Nat.cast_max,mul_max_of_nonneg _ _ (by norm_num:(0:ℚ)≤10000)]
 refine max_le_max (by norm_num) ?_
 have hrhs_eq:(10000:ℚ)*(4*(1+ε)/ε^2) =
   ((40000*D*(D+num):ℕ):ℚ)/((num*num:ℕ):ℚ):=by
  rw[hε_eq]
  push_cast
  field_simp [ne_of_gt hD_pos,ne_of_gt hnum_pos_q]
  ring
 rw[hrhs_eq]
 have hnn_pos:0<num*num:=Nat.mul_pos hnum_pos hnum_pos
 have hceil:40000*D*(D+num) ≤
   ((40000*D*(D+num)+num*num-1)/(num*num))*(num*num):=by
  have hdiv:=Nat.div_add_mod (40000*D*(D+num)+num*num-1) (num*num)
  have hmod:=Nat.mod_lt (40000*D*(D+num)+num*num-1) hnn_pos
  rw[mul_comm] at hdiv
  omega
 rw[div_le_iff₀ (Nat.cast_pos.mpr hnn_pos)]
 exact_mod_cast hceil
end bd8.dTh
end
section
noncomputable section
namespace ghP
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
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
structure rbY where
 support:Finset I
 lGs:178276≤ support.card
structure rb0(M:Model) (S:Polynomial K) where
 bad:rbY
 ggZ:S=0∨(S.natDegree:ℤ)≤(131072:ℤ)-1+M.gfZ
 gg0:∀i∈bad.support,S.eval (P1.node i)=M.word i
structure nfQ(M:Model) (Γ:Finset K) where
 scalar:a5j
 aqL:∀z∈Γ,rb0 M (scalar z)
 distinct:Set.InjOn scalar Γ
def nf5(keep:ggT)(M:Model){Γ:Finset K}
  (F:nfQ M Γ)(γ:K):Fin 4→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (F.scalar γ)
 ![ι sL,if keep.first then ι sL.derivative else 0,if keep.second then ι (hasse2 sL) else 0,
  ι (Polynomial.C (algebraMap K L (M.label γ)))]
def rcl(M:Model){Γ:Finset K}(F:nfQ M Γ)(γ:K):=
 let ι:=algebraMap (Polynomial L) dVZ
 let sL:=a7X (F.scalar γ)
 ![ι sL,ι sL.derivative,ι (hasse2 sL),ι (Polynomial.C (algebraMap K L (M.label γ)))]
theorem rci(keep:ggT)(M:Model)
  {Γ:Finset K}(F:nfQ M Γ)(γ:K)(a b:L[X]×L[X])(d t:ℕ)
  (idx:ℕ×ℕ×ℕ×ℕ)(hc:(keep.first=true∨idx.2.2.1=0) ∧
   (keep.second=true∨idx.2.2.2=0)):
  MvPolynomial.aeval (nf5 keep M F γ) (gf9 a b d t idx) =
   MvPolynomial.aeval (rcl M F γ) (gf9 a b d t idx):=by
 rcases hc with ⟨h₁|h₁,h₂|h₂⟩ <;>
  simp[nf5,rcl,gf9,bd8.gfi.k1f,h₁,h₂]
end Curve
end ghP
end
end
section
/- Adapted from ZeroVertDiff7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
namespace ghP.Curve
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open a6C (L a7X)
open ge2 ge3 ge0 gfs
open mAa (mAZ)
open mzm
open dRo.dTh (bdH dVZ)
open bd8.dTf (dTg gfj gfl)
open bd8.dTh (ge8)
lemma rcd {ι : Type*} (Γ_C : Finset ι) (s_of : ι → L[X])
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
theorem rb8
  (M:Model){Γ:Finset K}
  (F:nfQ M Γ)
  (hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5588)
  {L0:dTg}{C:Ideal bdH}
  (hC:ge8 178276 0 L0 C)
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
  rcd Γ_C s_of hs_inj hs_deg d0b hnode_inj wordL hagree a ha_pos
   hdich
 rw[←ha_cast]
 have hq:(Γ_C.card:ℚ)≤7*(a:ℚ):=by
  have hnat:Γ_C.card≤7*a:=le_of_lt hlt
  exact_mod_cast hnat
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 push_cast
 linarith
end
end ghP.Curve
end
/- QuartzLifts -/
section
namespace ghP.Curve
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
 gfq ge0 gfs geW mzm
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open bd8.dTh (ge8 nfX nfR rcx)
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
lemma rcr(keep:ggT)
  (M:Model){Γ:Finset K}(F:nfQ M Γ)
  {T k:ℕ}{L0:dTg}{C:Ideal bdH}(hC:ge8 T k L0 C)
  (Γ_C:Finset K)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (nf5 keep M F γ) p)))<1):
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
        (MvPolynomial.aeval (nf5 keep M F γ) (MvPolynomial.monomial e (1:dVZ))), ?_⟩
       rw[hs_eq];exact hv_lt γ hγC (MvPolynomial.monomial e 1)
   · left
     intro i
     obtain⟨e,_,hs_eq⟩:=hs_exp i
     rw[hs_eq]
     exact(hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
      (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega))
 rwa[hT_card] at hbound
end
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
lemma rb1.rcA{L0:dTg}{Q:Finset bdH}(h:rb1 L0 Q)
  (htd:L0.2.1≤L0.1){keep:ggT}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:nfQ M Γ)(γ:K)
  (P:bdH)(hP:P∈Q):
  MvPolynomial.aeval (nf5 keep M F γ) P=MvPolynomial.aeval (rcl M F γ) P:=by
 have hm:P∈Submodule.span dVZ (Q:Set bdH):=Submodule.subset_span hP
 rw[h,←ggb (a:=((1,0):L[X]×L[X]))
  (b:=(0,1)) (by simp) htd] at hm
 refine Submodule.span_induction (p:=fun p _=>MvPolynomial.aeval (nf5 keep M F γ) p =
  MvPolynomial.aeval (rcl M F γ) p) ?_ (by simp)
  (fun _ _ _ _ hx hy=>by rw[map_add,map_add,hx,hy])
  (fun c p _ hp=>by rw[map_smul,map_smul,hp]) hm
 intro p hp
 obtain⟨idx,hidx,rfl⟩:=Finset.mem_image.mp hp
 obtain⟨_,hjl,_,hl⟩:=gfN.mp hidx
 exact rci keep M F γ _ _ _ _ _
  ⟨hk.1.imp_right (fun h=>by omega),hk.2.imp_right (fun h=>by omega)⟩
theorem rcK{h:ℕ}
  {d0b wordL:Fin (2^18)→ L}(hnode:Function.Injective d0b)
  {L0:dTg}(htd:L0.2.1≤L0.1){keep:ggT}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:nfQ M Γ){Γ_C:Finset K}(hs:Γ_C⊆Γ)
  (hd:∀γ∈Γ_C,(a7X (F.scalar γ)).natDegree≤131071+h)
  (he:∀(γ:K)(hγ:γ∈Γ_C),
   let S:Finset (Fin (2^18)):=(F.aqL γ (hs hγ)).bad.support
   178276≤S.card∧ ∀i∈S,(a7X (F.scalar γ)).eval (d0b i)=wordL i):
  ∃Q:Finset bdH,rb1 L0 Q ∧
   ∀γ∈Γ_C, ∃g:L[X], ∀p∈Q, ∃q:L[X],
    q.natDegree≤nfX 178276 (131071+h) L0 ∧
    MvPolynomial.aeval (nf5 keep M F γ) p=algebraMap L[X] dVZ (g*q):=by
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
 obtain⟨Q,hQ,huse⟩:=bd8.gfi.Compression.rb2
  (u:=L0.2.2.1) (w:=L0.2.2.2) htd hnode ha he' hv hd
 refine⟨Q,hQ,fun γ hγ=> ?_⟩
 obtain⟨g,hg⟩:=huse γ hγ
  (algebraMap L[X] dVZ (Polynomial.C (algebraMap K L (M.label γ))))
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨q,hq,hq'⟩:=hg p hp
 refine⟨q,hq',?_⟩
 rw[rb1.rcA (L0:=L0) hQ htd hk M F γ p hp]
 exact hq
end
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
lemma rcw(keep:ggT)
  (M:Model){Γ:Finset K}(F:nfQ M Γ)
  (hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5588)
  {L0:dTg}{C:Ideal bdH}
  (hC:ge8 178276 0 L0 C)
  (hepsilon:1000*nfX 178276 (131071+M.gfZ.toNat) L0<129*bb9)
  (hkeep:Admissible keep L0)
  (hG_pos:0<Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))))
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (nf5 keep M F γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (nf5 keep M F γ) p)))<1):
  let k_deg:ℕ:=131071+M.gfZ.toNat
  let ε:ℚ:=1-(1000*(nfX 178276 k_deg L0:ℚ))/(129*(bb9:ℚ))
  (Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=by
 dsimp only
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let ε:ℚ:=1-(1000*(nfX 178276 k_deg L0:ℚ))/(129*(bb9:ℚ))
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
 · obtain⟨Q,amJ,hB_factor⟩:=rcK (h:=M.gfZ.toNat)
    hnode_inj hC.myG.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
   let S_fin:=rcG hC Q
   have hne_S:S_fin.Nonempty:=rcI hC amJ
   have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>rcH hC Q hm
   have hmiss_bound:=rcr keep M F hC Γ_C v_of hv_under hv_le hv_lt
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
        (MvPolynomial.aeval (nf5 keep M F γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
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
      q.natDegree≤nfX 178276 k_deg L0 ∧
      IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
       Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (ge1 C hC),hXC⟩)
        (g*q)):=by
    intro γ hγ
    have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
    obtain⟨g,factors⟩:=hB_factor γ hγC
    refine⟨g, ?_, ?_⟩
    · obtain⟨P_idx,hidx,hp'⟩:=rb1.rck amJ (nf5 keep M F γ)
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
       have hev0:MvPolynomial.aeval (nf5 keep M F γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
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
   have heps_char:1000*nfX 178276 k_deg L0<129*ringChar L:=by
    rw[gf7];exact hepsilon
   have hcore:=lxf hnoX hnoZ (ge1.ggg C hC) hnef hAA hBB hAB_pos
    hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (nfX 178276 k_deg L0)
    heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
   rw[hcard_split,gf7] at hcore
   rw[←ha_cast]
   dsimp only[k_deg,ε] at hcore ⊢
   simpa using hcore
theorem rcB(keep:ggT):
 ∀(M:Model) {Γ:Finset K}
  (F:nfQ M Γ),
  0≤M.gfZ→M.gfZ≤5588 →
  ∀(L0:dTg) (C:Ideal bdH),
   (Admissible keep L0) →
   ge8 178276 0 L0 C →
   1000*nfX 178276 (131071+M.gfZ.toNat) L0<129*bb9 →
   ∀(Γ_C:Finset K),
    Γ_C⊆Γ →
    (∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (nf5 keep M F γ) f=0) →
    ((10000*Γ_C.card:ℕ):ℚ) ≤
     (nfR 178276 (131071+M.gfZ.toNat) L0:ℚ)*gfy C L0:=by
 intro M Γ F hoh_lo hoh_hi L0 C hkeep hC hepsilon Γ_C hΓ_sub hΓ_vanish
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
      (gft (MvPolynomial.aeval (nf5 keep M F γ) p)))<1):=
  fun γ hγ=>ggU hC (nf5 keep M F γ) (hΓ_vanish γ hγ)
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
    (gft (MvPolynomial.aeval (nf5 keep M F γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 let k_deg:ℕ:=131071+M.gfZ.toNat
 let ε:ℚ:=1-(1000*(nfX 178276 k_deg L0:ℚ))/(129*(bb9:ℚ))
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
       (MvPolynomial.aeval (nf5 keep M F γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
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
       (MvPolynomial.aeval (nf5 keep M F γ) (MvPolynomial.X (R:=dVZ) (0:Fin 4))) =
       algebraMap L[X] (RatFunc L) (a7X (F.scalar γ)):=by
      rw[MvPolynomial.aeval_X]
      change gft
       (algebraMap (Polynomial L) dVZ (a7X (F.scalar γ)))=_
      exact gfu _
     rw[h0] at h;exact h
    have h89:=rb8 M F hoh_lo hoh_hi hC hG0
     Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
    exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
  · exact rcw keep M F hoh_lo hoh_hi hC hepsilon hkeep
     (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hΓ_sub hΓ_vanish v_of hv_under hv_le hv_lt
 rw[mzs hC]
 have hK:=rcx 178276 k_deg L0 hepsilon
 calc ((10000*Γ_C.card:ℕ):ℚ)
   = (10000:ℚ)*(Γ_C.card:ℚ):=by push_cast;ring
  _≤(10000:ℚ)*(max (89/10:ℚ) (4*(1+ε)/ε^2) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ)):=
    mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
  _=((10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=
    (mul_assoc _ _ _).symm
  _≤(nfR 178276 k_deg L0:ℚ) *
     (Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (mzX hC):ℚ):=
    mul_le_mul_of_nonneg_right hK hdeg_nn
end
end
end ghP.Curve
end
section
namespace ghP.Curve
noncomputable section
open MvPolynomial Finset
open dRo.dTh (dVZ bdH bb9)
open K1 (K I)
open a6C (L a7X)
open scoped Classical BigOperators
open dRo.mvx (mv4 mvy mvG mv3)
open bd8.dTf
open bd8.mES (mEZ mEV mEW)
open dRo.mCk (mDp mDq)
open bd8.dTh (nfR nfX)
open dRo.kbB (mDY)
theorem rcz(keep:ggT)(M:Model){Γ:Finset K}(F:nfQ M Γ):
  Function.Injective fun γ=>nf5 keep M F γ 3:=by
 intro a b he
 have hm:M.label a=M.label b:=by
  apply(algebraMap K L).injective
  apply Polynomial.C_injective
  exact IsFractionRing.injective (Polynomial L) dVZ he
 exact sub_left_inj.mp hm
lemma rcy(keep:ggT)(M:Model){Γ:Finset K}(F:nfQ M Γ):
  Set.InjOn (fun γ=>nf5 keep M F γ 0) (Γ:Set K):=by
 intro a ha b hb he
 apply F.distinct ha hb
 have hL:a7X (F.scalar a)=a7X (F.scalar b):=
  IsFractionRing.injective (Polynomial L) dVZ he
 exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
theorem rcb(keep:ggT)(hk₂:keep.second=false)(M:Model){Γ:Finset K}
  (F:nfQ M Γ)(hlo:0≤M.gfZ)(hhi:M.gfZ≤5588)
  {f g:bdH}(hf:Irreducible f)(hp:npv f=f)(hg:npv g=g)(hnd:¬f∣g)
  {x y:mwh}(hx:geX x.1)(hy:geX y.1)
  (hfx:mwv f x)(hgy:mwv g y)
  {l:dTg}(hkeep:Admissible keep l)(hch:geX l)(hpos:1≤l.1)
  {R:ℕ}(heps:1000*nfX 178276 (131071+M.gfZ.toNat) l<129*bb9)
  (hk:nfR 178276 (131071+M.gfZ.toNat) l≤R)
  (h1:x.1.1+y.1.1≤l.1+2)
  (h2:x.1.2.1+y.1.2.1≤l.2.1+1)
  (h3:x.1.2.2.1+y.1.2.2.1=0)
  (h4:x.1.2.2.2+y.1.2.2.2≤l.2.2.2+1)
  (hU:I4 x y mwC mwU<(bb9:ℤ))
  {Δ:Finset K}(hs:Δ⊆Γ)
  (hvf:∀γ∈Δ,eval (nf5 keep M F γ) f=0)
  (hvg:∀γ∈Δ,eval (nf5 keep M F γ) g=0):
  10000*(Δ.card:ℤ)≤charge x y l R:=by
 have hP:=npE hf hp
 have hir:Irreducible (MvPolynomial.X 2:bdH):=prime_X.irreducible
 have hgP:g∉agK f:=by rw[npC hp,hg];exact hnd
 obtain⟨hdim,hndim⟩:=mEV hir (npF hf.ne_zero hp) (npD hf hp)
 let J:=agK f⊔Ideal.span {g}
 let Q (γ:K):=nf5 keep M F γ
 let pts (C:Ideal bdH):=Δ.filter fun γ=>C≤ mv4 (Q γ)
 let T:=J.minimalPrimesFinset.filter fun C=>(pts C).Nonempty
 have hmin:∀C∈T,J.IsMinimalPrime C:=fun C hC=>
  Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
 have hall:Δ⊆T.biUnion pts:=by
  intro γ hγ
  have he:J≤ mv4 (Q γ):=by
   refine sup_le ?_ (by rw[Ideal.span_singleton_le_iff_mem];exact RingHom.mem_ker.mpr (hvg γ hγ))
   rw[agK,Ideal.span_le]
   rintro P (rfl|rfl)
   · apply RingHom.mem_ker.mpr
     rw[MvPolynomial.eval_X]
     simp[Q,nf5,hk₂]
   · exact RingHom.mem_ker.mpr (hvf γ hγ)
  have:(mv4 (Q γ)).IsPrime:=RingHom.ker_isPrime _
  obtain⟨C,hm,hle⟩:=Ideal.exists_minimalPrimes_le he
  have hγC:γ∈pts C:=Finset.mem_filter.mpr ⟨hγ,hle⟩
  exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hm,γ,hγC⟩,hγC⟩
 have hdv:=npB hf hp hgP hx hy hfx hgy T hmin
 let k:=131071+M.gfZ.toNat
 have hone:∀C∈T,
   10000*((pts C).card:ℚ)≤10000*mxj C mwC+10000*mxj C mwU +
    (R:ℚ)*mxj C (l,0):=by
  intro C hC
  have hc:=hmin C hC
  obtain⟨hc1,hc0⟩:=mEW hP hdim hndim hgP hc
  have hnonneg (v:mwh):0≤ mxj C v:=
   myd _ C {0} (by simpa using hc1)
  have hJ:=hnonneg mwC
  have hV:=hnonneg mwU
  have hL:=hnonneg (l,0)
  have hRL:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) R) hL
  by_cases hsingle:(pts C).card≤1
  · have hb:((pts C).card:ℚ)≤1:=by exact_mod_cast hsingle
    obtain⟨γ,hγ⟩:=(Finset.mem_filter.mp hC).2
    have ha:C≤ mv4 (Q γ):=(Finset.mem_filter.mp hγ).2
    by_cases hx3:MvPolynomial.X 3-MvPolynomial.C (Q γ 3)∈C
    · linarith [mDp hc.isPrime hc1 hc0 ha hx3]
    · linarith [mDq hc.isPrime hc1 ha hx3]
  obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (lt_of_not_ge hsingle)
  have hxa:C≤ mv4 (Q a):=(Finset.mem_filter.mp ha).2
  have hxb:C≤ mv4 (Q b):=(Finset.mem_filter.mp hb).2
  have hsub:pts C⊆Γ:=(Finset.filter_subset _ _).trans hs
  have hz:=npt hc.isPrime hxa hxb
   (show Q a 3≠Q b 3 from fun h=>hab (rcz keep M F h))
  have hy0:=npt hc.isPrime hxa hxb
   (show Q a 0≠Q b 0 from fun h=>hab (rcy keep M F (hsub ha) (hsub hb) h))
  have hdeg:mxj C mwU<(bb9:ℚ):=by
   have h:=npB hf hp hgP hx hy hfx hgy {C}
    (fun t ht=>(Finset.mem_singleton.mp ht).symm ▸ hc) mwU mw7
   rw[Finset.sum_singleton] at h
   exact h.trans_lt (by exact_mod_cast hU)
  have he:J=Ideal.span {MvPolynomial.X 2,f,g}:=by
   unfold J agK;rw[Ideal.span_insert,Ideal.span_insert,Ideal.span_insert]
   ac_rfl
  rw[he] at hc
  have hi:=mDY (k:=0) (L0:=l)
   hch hpos (by
    change 1000*(0*(l.1-l.2.1)+235368+0*l.2.1)<274861129857
    simp) hc.isPrime hc1 hz hy0 hdeg
   mw6 hx hy
   (by change 1+_+_≤l.1+3;omega)
   (by change 1+_+_≤l.2.1+2;omega)
   (by change 1+_+_≤l.2.2.1+1;omega)
   (by change 2+_+_≤l.2.2.2+3;omega)
   mxO hfx hgy hc
  have hi':=rcB keep M F hlo hhi l C hkeep (npx (T':=178276) (k':=0) hi (by change 1000*(0*(l.1-l.2.1)+235368+0*l.2.1)<274861129857;simp)) heps
   (pts C) hsub (fun γ hγ f hf=>by
    have h0:C≤ mv4 (Q γ):=(Finset.mem_filter.mp hγ).2
    exact RingHom.mem_ker.mp (h0 hf))
  rw[mxp hc1 hch] at hi'
  push_cast at hi'
  have hkk:(nfR 178276 k l:ℚ)≤(R:ℚ):=by exact_mod_cast hk
  have hll:=mul_le_mul_of_nonneg_right hkk hL
  unfold k at hll
  linarith
 have hb:(Δ.card:ℚ)≤ ∑C∈T,((pts C).card:ℚ):=by
  exact_mod_cast (Finset.card_le_card hall).trans (Finset.card_biUnion_le)
 have ht:=Finset.sum_le_sum hone
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at ht
 have hc:10000*(Δ.card:ℚ)≤(charge x y l R:ℚ):=by
  unfold charge
  push_cast
  linarith [hdv mwC mw6,hdv mwU mw7,mul_le_mul_of_nonneg_left (hdv (l,0) hch) (Nat.cast_nonneg (α:=ℚ) R)]
 exact_mod_cast hc
end
end ghP.Curve
end
section
noncomputable section
namespace ghP
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open dRo.dTh (bb9 dVZ bdH)
open bd8.dTh (ge8 nfX nfR)
open bd8.dTf
open geU (gft gfu)
namespace Curve
variable{d e l R:ℕ}{P:bdH}
theorem nf6(M:Model)(G:nfQ M t)(hlo:0≤M.gfZ)
  (hhi:M.gfZ≤5588)(hΓ:Γ⊆t)(hp:P≠0)
  (h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)(hd:P.degreeOf 0≤d)
  (he:P.degreeOf 3≤e)(hp0:1≤l)(hl:d≤l+1)(hdp:d<bb9)
  (heps:1000*nfX 178276 (131071+M.gfZ.toNat) (l,0,0,0)<129*bb9)
  (hk:nfR 178276 (131071+M.gfZ.toNat) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (nf5 value M G z) P=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have hir:Irreducible (MvPolynomial.X 1:bdH):=prime_X.irreducible
 have hy:geX (((d,0,0,0),e):mwh).1:=by simp[geX]
 have hfix:npv (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[npv]
 have hkeep:Admissible value (l,0,0,0):=⟨Or.inr rfl,Or.inr rfl⟩
 have hu:I4 (myj,0) ((d,0,0,0),e) mwC mwU<(bb9:ℤ):=by
  simpa[I4,M4,M4Z,mw0,myj,mwC,mwU] using hdp
 have hx:geX ((myj,0):mwh).1:=mw9
 have hv':∀z∈Γ,eval (nf5 value M G z) (MvPolynomial.X 1)=0:=by
  intro z _
  rw[eval_X]
  rfl
 have h:=rcb value rfl M G hlo hhi hir hfix (npw h₂)
  (nqb hp h₁) hx hy mxN (np8 h₁ h₂ hd he) hkeep
  (by simp[geX]) hp0 heps hk (by change 1+d≤l+2;omega)
  (by change 1+0≤0+1;decide) (by change 0+0=0;decide) (by change 1+0≤0+1;decide) hu hΓ hv' hv
 rw[np7] at h
 exact_mod_cast h
end Curve
end ghP
end
end
section
namespace ghP.Curve
open dRo.dTh (bb9)
open bd8.dTf (dTg)
open bd8.dTh (nfR nfX)
theorem nfT{T k:ℕ}{L0:dTg}(hlam:nfX T k L0≤18720360):
  1000*nfX T k L0<129*bb9∧nfR T k L0≤89000:=by
 constructor
 · change _<274861129857
   omega
 unfold nfR
 dsimp only
 apply max_le le_rfl
 set a:=129*bb9-1000*nfX T k L0
 have ha:256140769857≤a:=by
  change 256140769857≤274861129857-_
  omega
 have ha0:0<a:=by omega
 rw[Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha0 ha0)]
 change 40000*274861129857*(274861129857+a)+a*a-1≤_
 have h2:40000*274861129857*(274861129857+a)≤89000*(a*a):=by
  nlinarith only[ha,sq_nonneg (a-256140769857),Nat.sub_add_cancel ha]
 omega
end ghP.Curve
end
namespace bd8.dTh
open bd8.dTf (dTg)
/-- Absorb rounding at large degrees. At small degrees the fixed charge suffices. -/
theorem rco{s:dTg}(hs:s.2.1≤ s.1){h:ℕ}(hl:970≤h)(hh:h≤5588):
  nfX 178276 (131071+h) s≤ max 18720360 ((10002+bee h)*s.1+123200*s.2.1):=by
 have hx:(131071+h-121239)*(s.1-s.2.1)+bd8.bd9.bec (s.1-s.2.1)+(131071+h)*s.2.1 =
   (9832+h)*s.1+121239*s.2.1+bd8.bd9.bec (s.1-s.2.1):=by
  rw[show 131071+h-121239=9832+h by omega]
  nlinarith only[congrArg (fun x=>(9832+h)*x) (Nat.sub_add_cancel hs)]
 unfold nfX
 rw[hx]
 rcases le_or_gt ((9832+h)*s.1+121239*s.2.1+bd8.bd9.bec (s.1-s.2.1)) 18720360 with he|he
 · exact le_max_of_le_left he
 exact le_max_of_le_right (beh hh he)
end bd8.dTh
section
noncomputable section
namespace ahk.Geo.ahm
open baw baw.baA abk.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable{f q:MvPolynomial (Fin 2) Ω}
variable{m i j k n h d e:ℕ}{Δ Γ:Finset K}
variable{X₀:K→Fin 2→Ω}{z:K}{x:Fin 2→Ω}
variable{g:a5j}{w:K}
variable{a b u v r c:ℚ}
variable{μ:ℚ}
section
open bd8.dTh (nfR nfX myM)
def dV9(h:ℕ):ℚ:=(10002+bee h)/((129/1000)*bb9:ℚ)
theorem dRl(h:ℕ):0≤dV9 h:=by unfold dV9;positivity
theorem rcn(lo:970≤h)(hi:h≤5588)(d:ℕ):
  nfX 178276 (131071+h) (d,0,0,0)≤ max 18720360 ((10002+bee h)*d):=by
 simpa using bd8.dTh.rco (s:=(d,0,0,0)) (Nat.zero_le d) lo hi
theorem rcM(hl:dV9 h*d<1):
  1000*((10002+bee h)*d)<129*bb9:=by
 rw[dV9,div_mul_eq_mul_div] at hl
 have hp:(0:ℚ)<bb9:=by norm_num[bb9]
 have hr:(1000:ℚ)*((10002+bee h)*d)<129*bb9:=by
  have hv:=(div_lt_iff₀ (by positivity)).mp hl
  norm_num[bb9] at hv ⊢
  linarith
 exact_mod_cast hr
theorem rch(lo:970≤h)(hi:h≤5588)(hl:dV9 h*d<1):
  1000*nfX 178276 (131071+h) (d,0,0,0)<129*bb9:=by
 have ha:=rcn lo hi d
 have hb:=rcM hl
 unfold bb9 at *
 omega
theorem rb5(hl:dV9 h*d<1):d<bb9:=by
 have hx:=rcM hl
 nlinarith
theorem rcL(lo:970≤h)(hi:h≤5588)(hl:dV9 h*d<1):
  (nfR 178276 (131071+h) (d,0,0,0):ℚ)≤10000*cost (dV9 h*d):=by
 have hx:=rch lo hi hl
 have hm:=mWJ (mul_nonneg (dRl h) (Nat.cast_nonneg d)) hl
 have hr:=rcn lo hi d
 rcases le_max_iff.mp hr with hd|hd
 · have hc:=(ghP.Curve.nfT hd).2
   exact(Nat.cast_le.mpr hc).trans (by push_cast;linarith only[hm])
 unfold nfR
 dsimp only
 rw[Nat.cast_max]
 refine max_le ?_ (nfS hx hl ?_)
 · push_cast
   linarith only[hm]
 · have hd':=Nat.cast_le (α:=ℚ) |>.mpr hd
   rw[dV9]
   push_cast at hd' ⊢
   norm_num[bb9]
   linarith only[hd']
end
section
open ghP.Curve (Model nfQ nf5 value)
open bd8.dTh (nfR nfX)
theorem rcu(lo:970≤h)(hi:h≤5588)(hl:dV9 h*d<1)
  (h₀:10000*Δ.card≤10000*d+10000*e+nfR 178276 (131071+h) (d,0,0,0)*d*e):
  (Δ.card:ℚ)≤cost (dV9 h*d)*(e*(d:ℚ))+(e+(d:ℚ)):=by
 have hn:10000*(Δ.card:ℚ)≤10000*d+10000*e +
   (nfR 178276 (131071+h) (d,0,0,0):ℚ)*d*e:=by exact_mod_cast h₀
 have hd:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rcL lo hi hl)
  (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
 linarith only[hd,hn]
theorem dV7{r:I→K}{B V:Polynomial K}{G₀:a5j}{a:ℕ}
  (q:Chord r g Γ B V G₀ a w)(akt:∀z∈Γ,178276≤(marks r (g z)).card)
  (heq:(a+891≤B.natDegree∧1145≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)(lo:970≤h)(hi:h≤5588)
  (hs:Δ⊆Γ)(hf:f≠0)(hl:dV9 h*depth f<1)
  (hv:∀z∈Δ,aeval (pair g w z) f=0):
  (Δ.card:ℚ)≤cost (dV9 h*depth f)*area f+(length f+depth f):=by
 rcases Nat.eq_zero_or_pos (degreeOf 1 f) with he|he
 · simpa[area,depth,he] using horizontal hf he hv
 let M:Model:=⟨r,h,w⟩
 let G:nfQ M Γ:=⟨g,fun z hz=>
  { bad:=⟨marks r (g z),akt z hz⟩
    ggZ:=by
     right
     have h₀:=q.degree z hz
     have h₁:=heq
     simp only[M]
     omega
    gg0:=fun i hi=>(Finset.mem_filter.mp hi).2 },q.inj⟩
 obtain⟨F,hn,h₁,h₂,hd,ha,hf⟩:=descend hf
 have hy (z:K):((algebraMap dVZ Ω) ∘ nf5 value M G z ∘ nf7)=pair g w z:=by
  funext i
  fin_cases i<;>rfl
 refine rcu (d:=degreeOf 1 f) (e:=degreeOf 0 f) lo hi hl ?_
 have hp:1000*nfX 178276 (131071+M.gfZ.toNat) (degreeOf 1 f,0,0,0)<129*bb9:=by
  simpa only[M,Int.toNat_natCast] using rch (d:=degreeOf 1 f) lo hi hl
 have ht:=ghP.Curve.nf6 M G (by simp[M]) (by simp[M];omega) hs hn h₁ h₂ hd ha
  he (Nat.le_succ _) (rb5 hl) hp le_rfl (fun z hz=>hf _ (by rw[hy];exact hv z hz))
 simpa only[M,Int.toNat_natCast] using ht
theorem dRj{r:I→K}{B V:Polynomial K}{G₀:a5j}{a:ℕ}
  (q:Chord r g Γ B V G₀ a w)(akt:∀z∈Γ,178276≤(marks r (g z)).card)
  (heq:(a+891≤B.natDegree∧1145≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)(lo:970≤h)(hi:h≤5588)
  (hs:Δ⊆Γ):dQF (pair g w) Δ (dV9 h):=by
 intro f hf hl
 rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 exact dV7 q akt heq lo hi ((filter_subset _ _).trans hs) hf.ne_zero hl
  (fun z hz=>(ord_pos hf.ne_zero).mp (mem_filter.mp hz).2)
end
end ahk.Geo.ahm
end
end
end
end
section
noncomputable section
namespace baw.Lift.d3g
open Polynomial Finset a6C dZW
open abk.Protocol abk.a5m abk.a5m.Orbit
open dZX.dZY (hasse2 kdL)
open scoped Classical
/-- A single copy of a factor clears the first two logarithmic derivatives
    of every positive power, with one copy per order. -/
private theorem mVY(P:Polynomial L)(hp:P≠0)(n:ℕ):aNC (P^n) P:=by
 induction n with
 | zero=>rw[pow_zero];exact⟨one_ne_zero,one_dvd _,one_dvd _⟩
 | succ n ih=>
  obtain⟨a,ha⟩:=ih.first
  obtain⟨b,hb⟩:=ih.second
  rw[pow_succ]
  refine⟨mul_ne_zero ih.regular hp,⟨a+P.derivative,?_⟩,⟨b+a*P.derivative+P*hasse2 P,?_⟩⟩
  · rw[derivative_mul]
    linear_combination P*ha
  · rw[kdL]
    linear_combination P*hb+P*P.derivative*ha
private theorem mVX{P Q R T:Polynomial L}(p:aNC P R)(q:aNC Q T):
  aNC (P*Q) (R*T):=by
 obtain⟨a,ha⟩:=p.first
 obtain⟨b,hb⟩:=p.second
 obtain⟨c,hc⟩:=q.first
 obtain⟨d,hd⟩:=q.second
 refine⟨mul_ne_zero p.regular q.regular,⟨T*a+R*c,?_⟩,⟨T^2*b+R*T*a*c+R^2*d,?_⟩⟩
 · rw[derivative_mul]
   linear_combination T*Q*ha+R*P*hc
 · rw[kdL]
   linear_combination T^2*Q*hb+R^2*P*hd+R*T^2*Q.derivative*ha+R*T*P*a*hc
private theorem mQT(S:Finset L)(f:L→ L)(e:L→ℕ):
  aNC (∏x∈S,(Polynomial.X-Polynomial.C (f x))^e x) (∏x∈S,(Polynomial.X-Polynomial.C (f x))):=by
 induction S using Finset.induction_on with
 | empty=>simp only[prod_empty];exact⟨one_ne_zero,one_dvd _,one_dvd _⟩
 | @insert a s ha ih=>
  rw[prod_insert ha,prod_insert ha]
  exact mVX (mVY _ (X_sub_C_ne_zero _) _) ih
private theorem mV5(s:Finset L)(e:L→ℕ)(f:L→ L)
  (hf:Function.Injective f){b C₀:ℕ}{H:Polynomial L}
  (hprod:H= ∏x∈s,(Polynomial.X-Polynomial.C (f x))^e x)
  (hc:H.natDegree+2*s.card≤C₀)
  (hb:H.natDegree≤b+(s.filter fun x=>e x=1).card):kbQ H C₀ b:=by
 let s₁:=s.filter fun x=>e x=1
 let s₂:=s.filter fun x=> ¬e x=1
 let K₀:= ∏x∈s₂,(Polynomial.X-Polynomial.C (f x))^e x
 have hK:H=K₀ * ∏y∈s₁.image f,(Polynomial.X-Polynomial.C y):=by
  rw[prod_image hf.injOn,mul_comm,hprod]
  symm
  refine Eq.trans ?_ (prod_filter_mul_prod_filter_not s (fun x=>e x=1)
   (fun x=>(Polynomial.X-Polynomial.C (f x))^e x))
  apply congrArg (· * K₀)
  refine prod_congr rfl fun x hx=> ?_
  rw[(mem_filter.mp hx).2,pow_one]
 have hclr:aNC H (∏x∈s,(Polynomial.X-Polynomial.C (f x))):=hprod.symm ▸ mQT s f e
 refine⟨_,K₀,s₁.image f,hclr,(monic_prod_X_sub_C f s).ne_zero,?_,?_,hK,?_⟩
 · rw[natDegree_prod_of_monic _ _ (fun x _=>monic_X_sub_C (f x))]
   simpa only[natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one] using hc
 · have hne:K₀≠0:=by
    intro h
    exact hclr.regular (by rw[hK,h,zero_mul])
   have ht:=congrArg natDegree hK
   rw[natDegree_mul hne (monic_prod_X_sub_C (fun y:L=>y) (s₁.image f)).ne_zero,
     natDegree_prod_of_monic (s₁.image f) (fun y=>Polynomial.X-Polynomial.C y) (fun y _=>monic_X_sub_C y)] at ht
   simp only[natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_image_of_injective _ hf] at ht
   change H.natDegree≤b+s₁.card at hb
   omega
 · intro y hy
   obtain⟨x,hx,rfl⟩:=mem_image.mp hy
   unfold K₀
   rw[eval_prod]
   refine prod_ne_zero_iff.mpr fun z hz=> ?_
   have hne:x≠z:=fun he=>(mem_filter.mp hz).2 (he ▸ (mem_filter.mp hx).2)
   rw[eval_pow,eval_sub,eval_X,eval_C]
   exact pow_ne_zero _ (sub_ne_zero.mpr (hf.ne hne))
private theorem mVW(H:Polynomial L)(hm:H.Monic):
  ∃m≤H.natDegree, ∀φ:L →+* L,kbQ (H.map φ)
   (2*H.natDegree+m) (H.natDegree-m):=by
 let s:=H.roots.toFinset
 let e:=fun x=>H.roots.count x
 let t:=s.filter fun x=>e x=1
 have hd: ∑x∈s,e x=H.natDegree:=
  (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
 have hP:∀(φ:L →+* L),H.map φ= ∏x∈s,(Polynomial.X-Polynomial.C (φ x))^e x:=by
  intro φ
  have h:=(IsAlgClosed.splits H).eq_prod_roots
  rw[hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at h
  conv_lhs=>rw[h]
  rw[Polynomial.map_prod]
  simp only[Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl
 have he (x:L) (hx:x∈s):0<e x:=Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
 have hsmall:s.card≤H.natDegree:=by
  rw[←hd]
  simpa only[sum_const,smul_eq_mul,mul_one] using (sum_le_sum (s:=s) (f:=fun _=>(1:ℕ)) he)
 have hlow:2*s.card≤H.natDegree+t.card:=by
  have he': ∑_x∈s,(2:ℕ)≤ ∑x∈s,(e x+if e x=1 then 1 else 0):=by
   exact sum_le_sum fun x hx=>by have:=he x hx;split<;>omega
  rw[sum_add_distrib,←sum_filter,hd] at he'
  simpa[t,mul_comm] using he'
 have ht:t.card≤H.natDegree:=(Finset.card_filter_le ..).trans hsmall
 refine⟨t.card,ht,fun φ=>mV5 s e φ φ.injective (hP φ) ?_ ?_⟩
 · rw[natDegree_map_eq_of_injective φ.injective];omega
 rw[natDegree_map_eq_of_injective φ.injective]
 change H.natDegree≤H.natDegree-t.card+t.card
 omega
private theorem rsa(H:Polynomial L)(hm:H.Monic):
  ∃m≤H.natDegree,m=(H.roots.toFinset.filter fun x=>H.roots.count x=1).card ∧
   2*H.roots.toFinset.card≤H.natDegree+m ∧
   ∀φ:L →+* L,kbQ (H.map φ)
   (2*H.natDegree+m) (H.natDegree-m):=by
 let s:=H.roots.toFinset
 let e:=fun x=>H.roots.count x
 let t:=s.filter fun x=>e x=1
 have hd: ∑x∈s,e x=H.natDegree:=
  (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
 have hP:∀(φ:L →+* L),H.map φ= ∏x∈s,(Polynomial.X-Polynomial.C (φ x))^e x:=by
  intro φ
  have h:=(IsAlgClosed.splits H).eq_prod_roots
  rw[hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at h
  conv_lhs=>rw[h]
  rw[Polynomial.map_prod]
  simp only[Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl
 have he (x:L) (hx:x∈s):0<e x:=Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
 have hsmall:s.card≤H.natDegree:=by
  rw[←hd]
  simpa only[sum_const,smul_eq_mul,mul_one] using (sum_le_sum (s:=s) (f:=fun _=>(1:ℕ)) he)
 have hlow:2*s.card≤H.natDegree+t.card:=by
  have he': ∑_x∈s,(2:ℕ)≤ ∑x∈s,(e x+if e x=1 then 1 else 0):=by
   exact sum_le_sum fun x hx=>by have:=he x hx;split<;>omega
  rw[sum_add_distrib,←sum_filter,hd] at he'
  simpa[t,mul_comm] using he'
 have ht:t.card≤H.natDegree:=(Finset.card_filter_le ..).trans hsmall
 refine⟨t.card,ht,rfl,hlow,fun φ=>mV5 s e φ φ.injective (hP φ) ?_ ?_⟩
 · rw[natDegree_map_eq_of_injective φ.injective];omega
 rw[natDegree_map_eq_of_injective φ.injective]
 change H.natDegree≤H.natDegree-t.card+t.card
 omega
open mVV
open abk.a5m.a6J.a6M (σ)
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}{a h:ℕ}{w:K}
def mV4(i:Fin 2):L →+* L:=if i=0 then RingHom.id L else frobenius L K1.p
theorem mV6:(frobenius L K1.p).comp (algebraMap K L) =
  (algebraMap K L).comp σ:=by
 apply RingHom.ext
 intro z
 change (algebraMap K L z)^K1.p=algebraMap K L (z^K1.p)
 exact(_root_.map_pow _ _ _).symm
theorem mV1(i:Fin 2):(mVZ 0 B).map (mV4 i)=mVZ i B:=by
 fin_cases i
 · exact Polynomial.map_id
 · change (B.map (algebraMap K L)).map (frobenius L K1.p) =
    (B.map σ).map (algebraMap K L)
   rw[Polynomial.map_map,Polynomial.map_map,mV6]
/-- Both trims use the same roots transported by the action on coefficients. -/
theorem mV3(c:Chord r g t B V F a w)(hc:h≤B.natDegree):
  ∃D:dZ0 h,Nonempty (dZR D)∧(∀j i,(D.block j).eval (d0b i)≠0) ∧
   (∀z∈t,kbG D (z-w) (g z)) ∧
   (∃m≤h, ∀i,kbQ (D.block i) (2*h+m) (h-m)):=by
 let D:=bjx c
 obtain⟨H,hm,hd,hv⟩:=a6C.trim (mVZ 0 B) h (hc.trans_eq (mV2 0 B).symm)
 let φ:=mV4
 let T:Fin 2→ Polynomial L:=fun i=>H.map (φ i)
 have hv' (i):T i∣D.block i:=by
  change H.map (φ i)∣normalize (mVZ i B)
  rw[dvd_normalize_iff,←mV1 i]
  exact Polynomial.map_dvd (φ i) hv
 let Q:dZ0 h:={
  block:=T,offset:=D.offset,constant:=D.constant,slope:=D.slope
  monic:=fun i=>hm.map (φ i)
  degree:=fun i=>(natDegree_map_eq_of_injective (φ i).injective H).trans hd
  coprime:=(D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
  determinant:=fun i=>(D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
 refine⟨Q,mi0.mi6 Q,?_,?_,?_⟩
 · exact fun j i ht=>nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht)
 · intro z hz j
   obtain⟨ha,hb⟩:=pair c hz j
   exact⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
 · have hs:=mVW H hm
   rw[hd] at hs
   obtain⟨m,hl,ht⟩:=hs
   exact⟨m,hl,fun i=>ht (φ i)⟩
set_option maxHeartbeats 2200000 in
theorem aHb(c:Chord r g t B V F a w)
  (lo:951≤h)(hi:h≤B.natDegree+a∧B.natDegree≤a+h∧a≤B.natDegree)(cap:h≤5588):
  ∃m≤h, ∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m →
   dQC g w t h τ C:=by
 let nh:=min h B.natDegree
 have hd:nh≤h:=min_le_left _ _
 have hh:h≤2*nh:=by unfold nh;omega
 obtain⟨D,hc,hn,hr,m,hm,b⟩:=mV3 c (show nh≤B.natDegree from min_le_right _ _)
 have hdeg:∀z∈t,(g z).natDegree≤131071+(2*nh-h):=by
  intro z hz
  have hg:=c.degree z hz
  unfold nh
  omega
 refine⟨m,hm.trans hd,fun C τ hl hu ht=>
  ⟨by omega,hu,nh,hd,hh,by omega,hdeg,D,hc,hn,hr,nh-m,by omega,by omega,?_,?_⟩⟩
 · intro i
   obtain⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩:=b i
   exact⟨R,M,S,h₀,h₁,h₂.trans (by omega),h₃.trans (Nat.sub_le _ _),h₄,h₅⟩
 intro i
 obtain⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩:=b i
 exact baw.Lift.kbJ.mUZ (D.monic i) h₄ h₃
set_option maxHeartbeats 2200000 in
theorem rts(c:Chord r g t B V F a w)
  (lo:951≤h)(hi:h≤B.natDegree+a∧B.natDegree≤a+h∧a≤B.natDegree)(cap:h≤5588):
  ∃m≤h, ∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m →
   dQC g w t h τ C:=by
 let nh:=min h B.natDegree
 have hd:nh≤h:=min_le_left _ _
 have hh:h≤2*nh:=by unfold nh;omega
 obtain⟨D,hc,hn,hr,m,hm,b⟩:=mV3 c (show nh≤B.natDegree from min_le_right _ _)
 have hdeg:∀z∈t,(g z).natDegree≤131071+(2*nh-h):=by
  intro z hz
  have hg:=c.degree z hz
  unfold nh
  omega
 refine⟨m,hm.trans hd,fun C τ hl hu ht=>
  ⟨by omega,hu,nh,hd,hh,by omega,hdeg,D,hc,hn,hr,nh-m,by omega,by omega,?_,?_⟩⟩
 · intro i
   obtain⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩:=b i
   exact⟨R,M,S,h₀,h₁,h₂.trans (by omega),h₃.trans (Nat.sub_le _ _),h₄,h₅⟩
 intro i
 obtain⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩:=b i
 exact baw.Lift.kbJ.mUZ (D.monic i) h₄ h₃
/-- The trimmed pole blocks and their exact common simple-root count. -/
def rr8(g:a5j)(w:K)(t:Finset K)(B:Polynomial K)(h m:ℕ):Prop:=
 ∃(H:Polynomial L) (D:dZ0 h),H.Monic∧H.natDegree=h∧H∣mVZ 0 B ∧
  m=(H.roots.toFinset.filter fun x=>H.roots.count x=1).card ∧
  (∀j,D.block j=H.map (mV4 j)) ∧
  Nonempty (dZR D)∧(∀j i,(D.block j).eval (d0b i)≠0) ∧
  (∀z∈t,kbG D (z-w) (g z)) ∧
  (∀i,kbQ (D.block i) (2*h+m) (h-m))
/-- The truncation can retain as many distinct roots as its degree permits. -/
theorem nhX(P:Polynomial L)(n:ℕ)(hn:n≤P.natDegree):
  ∃H:Polynomial L,H.Monic∧H.natDegree=n∧H∣P ∧
   H.roots.toFinset.card=min n P.roots.toFinset.card:=by
 classical
 obtain⟨s,hs,hc⟩:=Finset.exists_subset_card_eq (min_le_right n P.roots.toFinset.card)
 have hl:s.val≤P.roots:=(Finset.val_le_iff.mpr hs).trans (Multiset.dedup_le P.roots)
 have total:=Multiset.sub_add_cancel hl
 have hv:=congrArg Multiset.card total
 rw[Multiset.card_add,Finset.card_val,IsAlgClosed.card_roots_eq_natDegree] at hv
 have ht:n-s.card≤(P.roots-s.val).card:=by omega
 have pos:0<((P.roots-s.val).powersetCard (n-s.card)).card:=by
  rw[Multiset.card_powersetCard]
  exact Nat.choose_pos ht
 obtain⟨q,hq⟩:=Multiset.card_pos_iff_exists_mem.mp pos
 obtain⟨hq,hsize⟩:=Multiset.mem_powersetCard.mp hq
 let t:=q+s.val
 have htP:t≤P.roots:=(add_le_add_left hq s.val).trans_eq total
 have htn:t.card=n:=by
  rw[show t=q+s.val from rfl,Multiset.card_add,Finset.card_val]
  omega
 refine⟨_,monic_multisetProd_X_sub_C t,(natDegree_multiset_prod_X_sub_C_eq_card t).trans htn,
  (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map htP)).trans P.prod_multiset_X_sub_C_dvd,?_⟩
 rw[Polynomial.roots_multiset_prod_X_sub_C]
 have hsub:t.toFinset⊆P.roots.toFinset:=Multiset.toFinset_subset.mpr (Multiset.subset_of_le htP)
 refine le_antisymm (le_min ((Multiset.toFinset_card_le t).trans_eq htn) (Finset.card_le_card hsub)) ?_
 rw[←hc]
 exact Finset.card_le_card (show s⊆t.toFinset by intro x hx;simp[t,hx])
def d3i(B:Polynomial K):ℕ:=(mVZ 0 B).roots.toFinset.card
def rtq(H:Polynomial L):ℕ:=
 (H.roots.toFinset.filter fun x=>H.roots.count x=1).card
/-- Every possible trim that supports the height max h 1060 has fewer
than one thousand simple roots. -/
def rr9(B:Polynomial K)(h:ℕ):Prop:=
 ∀H:Polynomial L,H.Monic→H∣mVZ 0 B →
  H.natDegree≤ max h 1060→h+max h 1060≤2*H.natDegree →
  rtq H<1000
theorem rr9.bound{B:Polynomial K}{a h:ℕ}
  (floor:a+h=B.natDegree)(lo:981≤h)(top:1060≤B.natDegree+a)
  (small:rr9 B h):4*d3i B<h+max h 1060+2000:=by
 let n:=(h+max h 1060+1)/2
 have hn:n≤(mVZ 0 B).natDegree:=by rw[mV2];unfold n;omega
 obtain⟨H,hm,hd,hv,hr⟩:=nhX (mVZ 0 B) n hn
 have hc:=small H hm hv (by unfold n at *;omega) (by unfold n at *;omega)
 obtain⟨j,_,hj,low,_⟩:=rsa H hm
 change j=rtq H at hj
 unfold d3i
 unfold n at *
 omega
set_option maxHeartbeats 2200000 in
theorem nhW(c:Chord r g t B V F a w)
  {n:ℕ}(H:Polynomial L)(hm:H.Monic)(hd:H.natDegree=n)(hv:H∣mVZ 0 B)
  (lo:951≤h)(hc:n≤h)(hn:h≤2*n)(hi:B.natDegree+h≤a+2*n)(cap:h≤5588):
  ∃m≤n,rr8 g w t B n m∧m=rtq H ∧
   2*H.roots.toFinset.card≤n+m ∧
   ∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→dQC g w t h τ C:=by
 let D:=bjx c
 let φ:=mV4
 let T:Fin 2→ Polynomial L:=fun i=>H.map (φ i)
 have hv' (i):T i∣D.block i:=by
  change H.map (φ i)∣normalize (mVZ i B)
  rw[dvd_normalize_iff,←mV1 i]
  exact Polynomial.map_dvd (φ i) hv
 let Q:dZ0 n:={
  block:=T,offset:=D.offset,constant:=D.constant,slope:=D.slope
  monic:=fun i=>hm.map (φ i)
  degree:=fun i=>(natDegree_map_eq_of_injective (φ i).injective H).trans hd
  coprime:=(D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
  determinant:=fun i=>(D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
 have hs:=rsa H hm
 rw[hd] at hs
 obtain⟨m,hl,ht,low,hr⟩:=hs
 have cf:=mi0.mi6 Q
 have nodes' (j i):(Q.block j).eval (d0b i)≠0:=
  fun ht'=>nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht')
 have labs (z) (hz:z∈t):kbG Q (z-w) (g z):=by
  intro j
  obtain⟨ha,hb⟩:=pair c hz j
  exact⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
 have block (i):kbQ (Q.block i) (2*n+m) (n-m):=hr (φ i)
 have hdeg:∀z∈t,(g z).natDegree≤131071+(2*n-h):=by
  intro z hz
  have hg:=c.degree z hz
  omega
 refine⟨m,hl,⟨H,Q,hm,hd,hv,ht,fun _=>rfl,cf,nodes',labs,block⟩,ht,low,
  fun C τ hC hτ ht'=>
   ⟨by omega,hτ,n,hc,hn,by omega,hdeg,Q,cf,nodes',labs,n-m,by omega,by omega,?_,?_⟩⟩
 · intro i
   obtain⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩:=block i
   exact⟨R,M,S,h₀,h₁,h₂.trans (by omega),h₃.trans (Nat.sub_le _ _),h₄,h₅⟩
 intro i
 obtain⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩:=block i
 exact baw.Lift.kbJ.mUZ (Q.monic i) h₄ h₃
private theorem rsb(H:Polynomial L)(hm:H.Monic):
  let p:=H.roots.toFinset.card
  let m:=(H.roots.toFinset.filter fun x=>H.roots.count x=1).card
  m≤p∧2*p≤H.natDegree+m∧p≤H.natDegree ∧
  ∀φ:L →+* L,p≤(H.map φ).roots.toFinset.card ∧
   kbQ (H.map φ) (H.natDegree+2*p) H.natDegree:=by
 intro p m
 let s:=H.roots.toFinset
 let e:=fun x=>H.roots.count x
 let t:=s.filter fun x=>e x=1
 have hd: ∑x∈s,e x=H.natDegree:=
  (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
 have hP:∀(φ:L →+* L),H.map φ= ∏x∈s,(Polynomial.X-Polynomial.C (φ x))^e x:=by
  intro φ
  have h:=(IsAlgClosed.splits H).eq_prod_roots
  rw[hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at h
  conv_lhs=>rw[h]
  rw[Polynomial.map_prod]
  simp only[Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl
 have he (x:L) (hx:x∈s):0<e x:=Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
 have hsmall:s.card≤H.natDegree:=by
  rw[←hd]
  simpa only[sum_const,smul_eq_mul,mul_one] using (sum_le_sum (s:=s) (f:=fun _=>(1:ℕ)) he)
 have hlow:2*s.card≤H.natDegree+t.card:=by
  have he': ∑_x∈s,(2:ℕ)≤ ∑x∈s,(e x+if e x=1 then 1 else 0):=by
   exact sum_le_sum fun x hx=>by have:=he x hx;split<;>omega
  rw[sum_add_distrib,←sum_filter,hd] at he'
  simpa[t,mul_comm] using he'
 refine⟨Finset.card_filter_le ..,hlow,hsmall,?_⟩
 intro φ
 constructor
 · have hs:s.image φ⊆(H.map φ).roots.toFinset:=by
    intro y hy
    obtain⟨x,hx,rfl⟩:=mem_image.mp hy
    rw[Multiset.mem_toFinset,mem_roots (hm.map φ).ne_zero,Polynomial.IsRoot.def,
     Polynomial.eval_map_apply]
    have hh:H.eval x=0:=
     (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hx)
    rw[hh,map_zero]
   have hh:=Finset.card_le_card hs
   rwa[Finset.card_image_of_injective _ φ.injective] at hh
 have hclr:aNC (H.map φ) (∏x∈s,(Polynomial.X-Polynomial.C (φ x))):=
  (hP φ).symm ▸ mQT s φ e
 refine⟨_,H.map φ,∅,hclr,(monic_prod_X_sub_C φ s).ne_zero,?_,?_,by simp,by simp⟩
 · rw[natDegree_map_eq_of_injective φ.injective,
    natDegree_prod_of_monic _ _ (fun x _=>monic_X_sub_C (φ x))]
   simp only[natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
   exact le_rfl
 exact(natDegree_map_eq_of_injective φ.injective H).le
set_option maxHeartbeats 2200000 in
theorem nXv(c:Chord r g t B V F a w)
  {n:ℕ}(H:Polynomial L)(hm:H.Monic)(hd:H.natDegree=n)(hv:H∣mVZ 0 B)
  (lo:951≤h)(hc:n≤h)(hn:h≤2*n)(hi:B.natDegree+h≤a+2*n)(cap:h≤5588):
  ∃m≤n,rr8 g w t B n m∧m=rtq H ∧
   m≤H.roots.toFinset.card∧2*H.roots.toFinset.card≤n+m∧H.roots.toFinset.card≤n ∧
   ∀C τ:ℕ,6≤C→n+2*H.roots.toFinset.card≤C→ C≤τ →
    47226+h≤τ+2*H.roots.toFinset.card→dQC g w t h τ C:=by
 let D:=bjx c
 let φ:=mV4
 let T:Fin 2→ Polynomial L:=fun i=>H.map (φ i)
 have hv' (i):T i∣D.block i:=by
  change H.map (φ i)∣normalize (mVZ i B)
  rw[dvd_normalize_iff,←mV1 i]
  exact Polynomial.map_dvd (φ i) hv
 let Q:dZ0 n:={
  block:=T,offset:=D.offset,constant:=D.constant,slope:=D.slope
  monic:=fun i=>hm.map (φ i)
  degree:=fun i=>(natDegree_map_eq_of_injective (φ i).injective H).trans hd
  coprime:=(D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
  determinant:=fun i=>(D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
 have hs:=rsa H hm
 rw[hd] at hs
 obtain⟨m,hl,ht,low,hr⟩:=hs
 have cf:=mi0.mi6 Q
 have nodes' (j i):(Q.block j).eval (d0b i)≠0:=
  fun ht'=>nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht')
 have labs (z) (hz:z∈t):kbG Q (z-w) (g z):=by
  intro j
  obtain⟨ha,hb⟩:=pair c hz j
  exact⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
 have block (i):kbQ (Q.block i) (2*n+m) (n-m):=hr (φ i)
 have hdeg:∀z∈t,(g z).natDegree≤131071+(2*n-h):=by
  intro z hz
  have hg:=c.degree z hz
  omega
 let p:=H.roots.toFinset.card
 have hds:=rsb H hm
 dsimp only at hds
 rw[hd,←ht] at hds
 obtain⟨hmp,_,hp,hrd⟩:=hds
 refine⟨m,hl,⟨H,Q,hm,hd,hv,ht,fun _=>rfl,cf,nodes',labs,block⟩,
  ht,hmp,low,hp,?_⟩
 intro C τ h6 hC hτ ht'
 have hp':p≤n:=hp
 refine⟨h6,hτ,n,hc,hn,by omega,hdeg,Q,cf,nodes',labs,n-p,by omega,by omega,?_,?_⟩
 · intro i
   obtain⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩:=(hrd (φ i)).2
   exact⟨R,M,S,h₀,h₁,h₂.trans hC,h₃,h₄,h₅⟩
 · intro i
   rw[Q.degree]
   have hroot:p≤(Q.block i).roots.toFinset.card:=(hrd (φ i)).1
   omega
set_option maxHeartbeats 2200000 in
theorem rtr(c:Chord r g t B V F a w)
  (lo:951≤h)(hc:h≤B.natDegree)(hi:B.natDegree≤a+h)(cap:h≤5588):
  ∃m p:ℕ,m≤p∧2*p≤h+m∧p≤h∧rr8 g w t B h m ∧
   ∀C τ:ℕ,6≤C→h+2*p≤C→ C≤τ→47226+h≤τ+2*p →
    dQC g w t h τ C:=by
 obtain⟨H,hm,hd,hv,_⟩:=nhX (mVZ 0 B) h (by rw[mV2];exact hc)
 obtain⟨m,_,ch,_,mp,low,hp,lift⟩:=nXv c H hm hd hv
  lo le_rfl (by omega) (by omega) cap
 exact⟨m,_,mp,low,hp,ch,lift⟩
end baw.Lift.d3g
end
namespace baw.avW.Mixed.dQE
section
open dRp.dRn dRo.dRr dRo.dRq
private theorem dRt(f:ℕ→ℤ)(m n:ℕ)(p:ℕ→ℤ)
  (a b:ℤ)(ha:aid f m=a)
  (hd:∀k:ℕ,k<n→60*f (m+k)=p (k+1)-p k)
  (hb:60*b=60*a+(p n-p 0)):aid f (m+n)=b:=by
 suffices he:60*aid f (m+n)=60*aid f m+(p n-p 0) by
  rw[ha, ←hb] at he
  omega
 clear hb
 induction n with
 | zero=>simp
 | succ n ih=>
  have h₀:=ih (fun k hk=>hd k (Nat.lt_succ_of_lt hk))
  rw[Nat.add_succ,aid,mul_add,h₀,hd n (Nat.lt_succ_self _)]
  ring
/-- Pair consecutive columns in the middle range where the two clipped
lengths agree. This removes a division by two from the summand. -/
private theorem dRu(f:ℕ→ℤ)(m n:ℕ)(p:ℕ→ℤ)
  (a b:ℤ)(ha:aid f m=a)
  (hd:∀k:ℕ,k<n →
   60*(f (m+2*k)+f (m+2*k+1))=p (k+1)-p k)
  (hb:60*b=60*a+(p n-p 0)):aid f (m+2*n)=b:=by
 suffices he:60*aid f (m+2*n)=60*aid f m+(p n-p 0) by
  rw[ha, ←hb] at he
  omega
 clear hb
 induction n with
 | zero=>simp
 | succ n ih=>
  have h₀:=ih (fun k hk=>hd k (Nat.lt_succ_of_lt hk))
  rw[show m+2*n.succ=m+2*n+1+1 by omega,aid,aid,add_assoc,
   mul_add,h₀,hd n (Nat.lt_succ_self _)]
  ring
private theorem rt2{a b c d x y z v:ℤ}
  (ha:a=x)(hb:b=y)(hc:c=z)(hd:d=v):
  Table.mk a b c d=Table.mk x y z v:=by rw[ha,hb,hc,hd]
private theorem rtt:aid (fun a=>(atoms 37000 12145 a:ℤ)) 6073=607775279053:=by
 refine dRt (fun a=>(atoms 37000 12145 a:ℤ)) 0 6073
  (fun i=>let x:=(i:ℤ); -20*x^3+1110030*x^2+1110050*x)
  0 607775279053 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤37000+1:=by omega
 have hr:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtu:aid (fun a=>(atoms 37000 12145 a:ℤ)) 12146=1140872012757:=by
 refine dRt (fun a=>(atoms 37000 12145 a:ℤ)) 6073 6073
  (fun i=>let x:=(i:ℤ);20*x^3-1110060*x^2+11270654680*x)
  607775279053 1140872012757 rtt ?_ Dp
 intro k hk
 have ht:(6073+k)≤37000+1:=by omega
 have hr:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(6073+k)≤12145:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtv:aid (fun a=>(atoms 37000 12145 a:ℤ)*(37000+a)) 6073=24910162978108244:=by
 refine dRt (fun a=>(atoms 37000 12145 a:ℤ)*(37000+a)) 0 6073
  (fun i=>let x:=(i:ℤ); -15*x^4+30*x^3+41071110015*x^2+41071109970*x)
  0 24910162978108244 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤37000+1:=by omega
 have hr:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtw:aid (fun a=>(atoms 37000 12145 a:ℤ)*(37000+a)) 12146=48913429701498232:=by
 refine dRt (fun a=>(atoms 37000 12145 a:ℤ)*(37000+a)) 6073 6073
  (fun i=>let x:=(i:ℤ);15*x^4+121410*x^3-42177732015*x^2+485455273889310*x)
  24910162978108244 48913429701498232 rtv ?_ Dp
 intro k hk
 have ht:(6073+k)≤37000+1:=by omega
 have hr:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(6073+k)≤12145:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtx:aid (fun a=>(atoms 37000 12145 a:ℤ)*(2*a+radius 12145 a)) 6073=7267432959441732:=by
 refine dRt (fun a=>(atoms 37000 12145 a:ℤ)*(2*a+radius 12145 a)) 0 6073
  (fun i=>let x:=(i:ℤ); -45*x^4+2220090*x^3+45*x^2-2220090*x)
  0 7267432959441732 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤37000+1:=by omega
 have hr:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rty:aid (fun a=>(atoms 37000 12145 a:ℤ)*(2*a+radius 12145 a)) 12146=18020580366618800:=by
 refine dRt (fun a=>(atoms 37000 12145 a:ℤ)*(2*a+radius 12145 a)) 6073 6073
  (fun i=>let x:=(i:ℤ);15*x^4-375690*x^3-14587190715*x^2+205323151817910*x)
  7267432959441732 18020580366618800 rtx ?_ Dp
 intro k hk
 have ht:(6073+k)≤37000+1:=by omega
 have hr:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(6073+k)≤12145:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtz:aid (aNp 37000 12145) 6073=2796128577978523570896:=by
 refine dRt (aNp 37000 12145) 0 6073
  (fun i=>let x:=(i:ℤ); -960*x^5+59772540*x^4-903243831480*x^3+8043457766704260*x^2+8044361070309240*x)
  0 2796128577978523570896 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤37000+1:=by omega
 have hr:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[aNp,atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtA:aid (aNp 37000 12145) 12146=4857088495859617909152:=by
 refine dRt (aNp 37000 12145) 6073 6073
  (fun i=>let x:=(i:ℤ);384*x^5-20014740*x^4+310889567400*x^3-5257917859640940*x^2+44787756357941372376*x)
  2796128577978523570896 4857088495859617909152 rtz ?_ Dp
 intro k hk
 have ht:(6073+k)≤37000+1:=by omega
 have hr:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[aNp,atoms,hr]
 have hw:(6073+k)≤12145:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
theorem rtZ:table 37000 12145=⟨1140872012757,48913429701498232,18020580366618800,4857088495859617909152⟩:=
 rt2 rtu rtw rty rtA
private theorem rse:aid (dRs 27107 37000 12145) 751=2192181461721504:=by
 refine dRt (dRs 27107 37000 12145) 0 751
  (fun i=>let x:=(i:ℤ);240*x^4-22808880*x^3+249871739880*x^2+249894549000*x)
  0 2192181461721504 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (0+k)+1)
   (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((0+k):ℕ)+radius 12145 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsf:aid (dRs 27107 37000 12145) 2251=16912048674419004:=by
 refine dRu (dRs 27107 37000 12145) 751 750
  (fun i=>let x:=(i:ℤ);10320*x^4-176699040*x^3+797181978360*x^2+674742353245800*x)
  2192181461721504 16912048674419004 rse ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (751+2*k)+1)
   (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((751+2*k):ℕ)+radius 12145 (751+2*k)-1)+1).toNat/2)=750-k:=by
  unfold radius;omega
 have hr0:radius 12145 (751+2*k)=(751+2*k):=by unfold radius;omega
 have hc1:min (radius 12145 (751+2*k+1)+1)
   (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((751+2*k+1):ℕ)+radius 12145 (751+2*k+1)-1)+1).toNat/2)=750-k:=by
  unfold radius;omega
 have hr1:radius 12145 (751+2*k+1)=(751+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤750 by omega)]
 ring
private theorem rsg:aid (dRs 27107 37000 12145) 6073=79277101885237908:=by
 refine dRt (dRs 27107 37000 12145) 2251 3822
  (fun i=>let x:=(i:ℤ);630*x^4-18217260*x^3+108609784290*x^2+794875345393140*x)
  16912048674419004 79277101885237908 rsf ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (2251+k)+1)
   (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((2251+k):ℕ)+radius 12145 (2251+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 12145 (2251+k)=(2251+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsh:aid (dRs 27107 37000 12145) 12146=106089467917499400:=by
 refine dRt (dRs 27107 37000 12145) 6073 6073
  (fun i=>let x:=(i:ℤ); -810*x^4+21704580*x^3-217621378350*x^2+967445628640740*x)
  79277101885237908 106089467917499400 rsg ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (6073+k)+1)
   (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((6073+k):ℕ)+radius 12145 (6073+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(6073+k)≤12145 by omega)]
 ring
theorem rsd:dRv 37000 12145 27107=106089467917499400:=rsh
private theorem rsj:aid (dRs 27115 37000 12145) 753=2204435160970068:=by
 refine dRt (dRs 27115 37000 12145) 0 753
  (fun i=>let x:=(i:ℤ);240*x^4-22810800*x^3+249978302760*x^2+250001113800*x)
  0 2204435160970068 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (0+k)+1)
   (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((0+k):ℕ)+radius 12145 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsk:aid (dRs 27115 37000 12145) 2259=17026599768234588:=by
 refine dRu (dRs 27115 37000 12145) 753 753
  (fun i=>let x:=(i:ℤ);10320*x^4-176707680*x^3+797060793720*x^2+676650835689720*x)
  2204435160970068 17026599768234588 rsj ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (753+2*k)+1)
   (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((753+2*k):ℕ)+radius 12145 (753+2*k)-1)+1).toNat/2)=753-k:=by
  unfold radius;omega
 have hr0:radius 12145 (753+2*k)=(753+2*k):=by unfold radius;omega
 have hc1:min (radius 12145 (753+2*k+1)+1)
   (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((753+2*k+1):ℕ)+radius 12145 (753+2*k+1)-1)+1).toNat/2)=753-k:=by
  unfold radius;omega
 have hr1:radius 12145 (753+2*k+1)=(753+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤753 by omega)]
 ring
private theorem rsl:aid (dRs 27115 37000 12145) 6073=79325045790519948:=by
 refine dRt (dRs 27115 37000 12145) 2259 3814
  (fun i=>let x:=(i:ℤ);630*x^4-18202860*x^3+108246835170*x^2+797032336639860*x)
  17026599768234588 79325045790519948 rsk ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (2259+k)+1)
   (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((2259+k):ℕ)+radius 12145 (2259+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 12145 (2259+k)=(2259+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsm:aid (dRs 27115 37000 12145) 12146=106163909666683728:=by
 refine dRt (dRs 27115 37000 12145) 6073 6073
  (fun i=>let x:=(i:ℤ); -810*x^4+21710340*x^3-217734445710*x^2+968181643550340*x)
  79325045790519948 106163909666683728 rsl ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (6073+k)+1)
   (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((6073+k):ℕ)+radius 12145 (6073+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(6073+k)≤12145 by omega)]
 ring
theorem rsi:dRv 37000 12145 27115=106163909666683728:=rsm
private theorem rtB:aid (fun a=>(atoms 52000 17068 a:ℤ)) 8535=1687012680100:=by
 refine dRt (fun a=>(atoms 52000 17068 a:ℤ)) 0 8535
  (fun i=>let x:=(i:ℤ); -20*x^3+1560030*x^2+1560050*x)
  0 1687012680100 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤52000+1:=by omega
 have hr:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtC:aid (fun a=>(atoms 52000 17068 a:ℤ)) 17069=3166406862075:=by
 refine dRt (fun a=>(atoms 52000 17068 a:ℤ)) 8535 8534
  (fun i=>let x:=(i:ℤ);20*x^3-1560030*x^2+22257890650*x)
  1687012680100 3166406862075 rtB ?_ Dp
 intro k hk
 have ht:(8535+k)≤52000+1:=by omega
 have hr:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(8535+k)≤17068:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtD:aid (fun a=>(atoms 52000 17068 a:ℤ)*(52000+a)) 8535=97175197509044820:=by
 refine dRt (fun a=>(atoms 52000 17068 a:ℤ)*(52000+a)) 0 8535
  (fun i=>let x:=(i:ℤ); -15*x^4+30*x^3+81121560015*x^2+81121559970*x)
  0 97175197509044820 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤52000+1:=by omega
 have hr:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtE:aid (fun a=>(atoms 52000 17068 a:ℤ)*(52000+a)) 17069=190790844251530650:=by
 refine dRt (fun a=>(atoms 52000 17068 a:ℤ)*(52000+a)) 8535 8534
  (fun i=>let x:=(i:ℤ);15*x^4+170670*x^3-83306690715*x^2+1347370281812430*x)
  97175197509044820 190790844251530650 rtD ?_ Dp
 intro k hk
 have ht:(8535+k)≤52000+1:=by omega
 have hr:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(8535+k)≤17068:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtF:aid (fun a=>(atoms 52000 17068 a:ℤ)*(2*a+radius 17068 a)) 8535=28351614431534460:=by
 refine dRt (fun a=>(atoms 52000 17068 a:ℤ)*(2*a+radius 17068 a)) 0 8535
  (fun i=>let x:=(i:ℤ); -45*x^4+3120090*x^3+45*x^2-3120090*x)
  0 28351614431534460 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤52000+1:=by omega
 have hr:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtG:aid (fun a=>(atoms 52000 17068 a:ℤ)*(2*a+radius 17068 a)) 17069=70289063609269590:=by
 refine dRt (fun a=>(atoms 52000 17068 a:ℤ)*(2*a+radius 17068 a)) 8535 8534
  (fun i=>let x:=(i:ℤ);15*x^4-527970*x^3-28811722755*x^2+569857645626630*x)
  28351614431534460 70289063609269590 rtF ?_ Dp
 intro k hk
 have ht:(8535+k)≤52000+1:=by omega
 have hr:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(8535+k)≤17068:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtH:aid (aNp 52000 17068) 8535=15329190292904050479840:=by
 refine dRt (aNp 52000 17068) 0 8535
  (fun i=>let x:=(i:ℤ); -960*x^5+84003240*x^4-1783983255120*x^3+22327165924636920*x^2+22328949991896240*x)
  0 15329190292904050479840 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤52000+1:=by omega
 have hr:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[aNp,atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtI:aid (aNp 52000 17068) 17069=26625647151426873586656:=by
 refine dRt (aNp 52000 17068) 8535 8534
  (fun i=>let x:=(i:ℤ);384*x^5-28127640*x^4+613987476240*x^3-14594172964235880*x^2+174697724629847433456*x)
  15329190292904050479840 26625647151426873586656 rtH ?_ Dp
 intro k hk
 have ht:(8535+k)≤52000+1:=by omega
 have hr:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[aNp,atoms,hr]
 have hw:(8535+k)≤17068:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
theorem rt0:table 52000 17068=⟨3166406862075,190790844251530650,70289063609269590,26625647151426873586656⟩:=
 rt2 rtC rtE rtG rtI
private theorem rso:aid (dRs 38096 52000 17068) 1055=8541296922132480:=by
 refine dRt (dRs 38096 52000 17068) 0 1055
  (fun i=>let x:=(i:ℤ);240*x^4-32055480*x^3+493520514240*x^2+493552569960*x)
  0 8541296922132480 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (0+k)+1)
   (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsp:aid (dRs 38096 52000 17068) 3163=65944453984826388:=by
 refine dRu (dRs 38096 52000 17068) 1055 1054
  (fun i=>let x:=(i:ℤ);10320*x^4-248337120*x^3+1574670703800*x^2+1871826914910360*x)
  8541296922132480 65944453984826388 rso ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (1055+2*k)+1)
   (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k):ℕ)+radius 17068 (1055+2*k)-1)+1).toNat/2)=1054-k:=by
  unfold radius;omega
 have hr0:radius 17068 (1055+2*k)=(1055+2*k):=by unfold radius;omega
 have hc1:min (radius 17068 (1055+2*k+1)+1)
   (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k+1):ℕ)+radius 17068 (1055+2*k+1)-1)+1).toNat/2)=1054-k:=by
  unfold radius;omega
 have hr1:radius 17068 (1055+2*k+1)=(1055+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤1054 by omega)]
 ring
private theorem rsq:aid (dRs 38096 52000 17068) 8535=309237077919199320:=by
 refine dRt (dRs 38096 52000 17068) 3163 5372
  (fun i=>let x:=(i:ℤ);630*x^4-25603380*x^3+214554161970*x^2+2205961348034700*x)
  65944453984826388 309237077919199320 rsp ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (3163+k)+1)
   (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3163+k):ℕ)+radius 17068 (3163+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (3163+k)=(3163+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsr:aid (dRs 38096 52000 17068) 17069=413802693640575540:=by
 refine dRt (dRs 38096 52000 17068) 8535 8534
  (fun i=>let x:=(i:ℤ); -810*x^4+30501180*x^3-429764912190*x^2+2684842568661420*x)
  309237077919199320 413802693640575540 rsq ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (8535+k)+1)
   (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(8535+k)≤17068 by omega)]
 ring
theorem rsn:dRv 52000 17068 38096=413802693640575540:=rsr
private theorem rst:aid (dRs 38097 52000 17068) 1055=8541639824815680:=by
 refine dRt (dRs 38097 52000 17068) 0 1055
  (fun i=>let x:=(i:ℤ);240*x^4-32055720*x^3+493539234600*x^2+493571290560*x)
  0 8541639824815680 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (0+k)+1)
   (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsu:aid (dRs 38097 52000 17068) 3165=66020915368297440:=by
 refine dRu (dRs 38097 52000 17068) 1055 1055
  (fun i=>let x:=(i:ℤ);10320*x^4-248343360*x^3+1574742545760*x^2+1871904349515120*x)
  8541639824815680 66020915368297440 rst ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (1055+2*k)+1)
   (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k):ℕ)+radius 17068 (1055+2*k)-1)+1).toNat/2)=1055-k:=by
  unfold radius;omega
 have hr0:radius 17068 (1055+2*k)=(1055+2*k):=by unfold radius;omega
 have hc1:min (radius 17068 (1055+2*k+1)+1)
   (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k+1):ℕ)+radius 17068 (1055+2*k+1)-1)+1).toNat/2)=1054-k:=by
  unfold radius;omega
 have hr1:radius 17068 (1055+2*k+1)=(1055+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤1055 by omega),Nat.cast_sub (show k≤1054 by omega)]
 ring
private theorem rsv:aid (dRs 38097 52000 17068) 8535=309253710049570440:=by
 refine dRt (dRs 38097 52000 17068) 3165 5370
  (fun i=>let x:=(i:ℤ);630*x^4-25599060*x^3+214413579810*x^2+2206923350118300*x)
  66020915368297440 309253710049570440 rsu ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (3165+k)+1)
   (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3165+k):ℕ)+radius 17068 (3165+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (3165+k)=(3165+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsw:aid (dRs 38097 52000 17068) 17069=413828515119592440:=by
 refine dRt (dRs 38097 52000 17068) 8535 8534
  (fun i=>let x:=(i:ℤ); -810*x^4+30501900*x^3-429784771590*x^2+2685024219348900*x)
  309253710049570440 413828515119592440 rsv ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (8535+k)+1)
   (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(8535+k)≤17068 by omega)]
 ring
theorem rss:dRv 52000 17068 38097=413828515119592440:=rsw
private theorem rsy:aid (dRs 38107 52000 17068) 1058=8591944884853248:=by
 refine dRt (dRs 38107 52000 17068) 0 1058
  (fun i=>let x:=(i:ℤ);240*x^4-32058120*x^3+493726438200*x^2+493758496560*x)
  0 8591944884853248 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (0+k)+1)
   (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsz:aid (dRs 38107 52000 17068) 3174=66381551936816868:=by
 refine dRu (dRs 38107 52000 17068) 1058 1058
  (fun i=>let x:=(i:ℤ);10320*x^4-248343840*x^3+1574343397560*x^2+1877403402096840*x)
  8591944884853248 66381551936816868 rsy ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (1058+2*k)+1)
   (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1058+2*k):ℕ)+radius 17068 (1058+2*k)-1)+1).toNat/2)=1058-k:=by
  unfold radius;omega
 have hr0:radius 17068 (1058+2*k)=(1058+2*k):=by unfold radius;omega
 have hc1:min (radius 17068 (1058+2*k+1)+1)
   (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1058+2*k+1):ℕ)+radius 17068 (1058+2*k+1)-1)+1).toNat/2)=1058-k:=by
  unfold radius;omega
 have hr1:radius 17068 (1058+2*k+1)=(1058+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤1058 by omega)]
 ring
private theorem rsA:aid (dRs 38107 52000 17068) 8535=309420054290321568:=by
 refine dRt (dRs 38107 52000 17068) 3174 5361
  (fun i=>let x:=(i:ℤ);630*x^4-25583580*x^3+213852766770*x^2+2211819970482180*x)
  66381551936816868 309420054290321568 rsz ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (3174+k)+1)
   (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3174+k):ℕ)+radius 17068 (3174+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (3174+k)=(3174+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsB:aid (dRs 38107 52000 17068) 17069=414086776883239068:=by
 refine dRt (dRs 38107 52000 17068) 8535 8534
  (fun i=>let x:=(i:ℤ); -810*x^4+30509100*x^3-429983385390*x^2+2686841064189900*x)
  309420054290321568 414086776883239068 rsA ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (8535+k)+1)
   (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(8535+k)≤17068 by omega)]
 ring
theorem rsx:dRv 52000 17068 38107=414086776883239068:=rsB
private theorem rtJ:aid (fun a=>(atoms 75000 24618 a:ℤ)) 12310=5061338022975:=by
 refine dRt (fun a=>(atoms 75000 24618 a:ℤ)) 0 12310
  (fun i=>let x:=(i:ℤ); -20*x^3+2250030*x^2+2250050*x)
  0 5061338022975 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤75000+1:=by omega
 have hr:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtK:aid (fun a=>(atoms 75000 24618 a:ℤ)) 24619=9500101181200:=by
 refine dRt (fun a=>(atoms 75000 24618 a:ℤ)) 12310 12309
  (fun i=>let x:=(i:ℤ);20*x^3-2250030*x^2+46302061150*x)
  5061338022975 9500101181200 rtJ ?_ Dp
 intro k hk
 have ht:(12310+k)≤75000+1:=by omega
 have hr:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(12310+k)≤24618:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtL:aid (fun a=>(atoms 75000 24618 a:ℤ)*(75000+a)) 12310=420495721532145870:=by
 refine dRt (fun a=>(atoms 75000 24618 a:ℤ)*(75000+a)) 0 12310
  (fun i=>let x:=(i:ℤ); -15*x^4+30*x^3+168752250015*x^2+168752249970*x)
  0 420495721532145870 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤75000+1:=by omega
 have hr:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtM:aid (fun a=>(atoms 75000 24618 a:ℤ)*(75000+a)) 24619=825617135787445150:=by
 refine dRt (fun a=>(atoms 75000 24618 a:ℤ)*(75000+a)) 12310 12309
  (fun i=>let x:=(i:ℤ);15*x^4+246170*x^3-173297963715*x^2+4042609808350930*x)
  420495721532145870 825617135787445150 rtL ?_ Dp
 intro k hk
 have ht:(12310+k)≤75000+1:=by omega
 have hr:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(12310+k)≤24618:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtN:aid (fun a=>(atoms 75000 24618 a:ℤ)*(2*a+radius 24618 a)) 12310=122686109427062610:=by
 refine dRt (fun a=>(atoms 75000 24618 a:ℤ)*(2*a+radius 24618 a)) 0 12310
  (fun i=>let x:=(i:ℤ); -45*x^4+4500090*x^3+45*x^2-4500090*x)
  0 122686109427062610 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤75000+1:=by omega
 have hr:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtO:aid (fun a=>(atoms 75000 24618 a:ℤ)*(2*a+radius 24618 a)) 24619=304173758244669940:=by
 refine dRt (fun a=>(atoms 75000 24618 a:ℤ)*(2*a+radius 24618 a)) 12310 12309
  (fun i=>let x:=(i:ℤ);15*x^4-761470*x^3-59936952255*x^2+1709819363491630*x)
  122686109427062610 304173758244669940 rtN ?_ Dp
 intro k hk
 have ht:(12310+k)≤75000+1:=by omega
 have hr:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(12310+k)≤24618:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtP:aid (aNp 75000 24618) 12310=95669520702656828458440:=by
 refine dRt (aNp 75000 24618) 0 12310
  (fun i=>let x:=(i:ℤ); -960*x^5+121158240*x^4-3711163425120*x^3+66989818326511920*x^2+66993529611096240*x)
  0 95669520702656828458440 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤75000+1:=by omega
 have hr:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[aNp,atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtQ:aid (aNp 75000 24618) 24619=166175507773391827827696:=by
 refine dRt (aNp 75000 24618) 12310 12309
  (fun i=>let x:=(i:ℤ);384*x^5-40568640*x^4+1277253534240*x^3-43787061278096880*x^2+755980214444442897456*x)
  95669520702656828458440 166175507773391827827696 rtP ?_ Dp
 intro k hk
 have ht:(12310+k)≤75000+1:=by omega
 have hr:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[aNp,atoms,hr]
 have hw:(12310+k)≤24618:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
theorem rt1:table 75000 24618=⟨9500101181200,825617135787445150,304173758244669940,166175507773391827827696⟩:=
 rt2 rtK rtM rtO rtQ
private theorem rsD:aid (dRs 54946 75000 24618) 1521=36920959187639436:=by
 refine dRt (dRs 54946 75000 24618) 0 1521
  (fun i=>let x:=(i:ℤ);240*x^4-46233480*x^3+1026650445240*x^2+1026696678960*x)
  0 36920959187639436 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (0+k)+1)
   (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsE:aid (dRs 54946 75000 24618) 4563=285446483637817788:=by
 refine dRu (dRs 54946 75000 24618) 1521 1521
  (fun i=>let x:=(i:ℤ);10320*x^4-358190880*x^3+3276073723800*x^2+5613200120991480*x)
  36920959187639436 285446483637817788 rsD ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (1521+2*k)+1)
   (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1521+2*k):ℕ)+radius 24618 (1521+2*k)-1)+1).toNat/2)=1521-k:=by
  unfold radius;omega
 have hr0:radius 24618 (1521+2*k)=(1521+2*k):=by unfold radius;omega
 have hc1:min (radius 24618 (1521+2*k+1)+1)
   (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1521+2*k+1):ℕ)+radius 24618 (1521+2*k+1)-1)+1).toNat/2)=1521-k:=by
  unfold radius;omega
 have hr1:radius 24618 (1521+2*k+1)=(1521+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤1521 by omega)]
 ring
private theorem rsF:aid (dRs 54946 75000 24618) 12310=1338115936240639920:=by
 refine dRt (dRs 54946 75000 24618) 4563 7747
  (fun i=>let x:=(i:ℤ);630*x^4-36925380*x^3+446224250970*x^2+6619154864195700*x)
  285446483637817788 1338115936240639920 rsE ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (4563+k)+1)
   (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4563+k):ℕ)+radius 24618 (4563+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (4563+k)=(4563+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsG:aid (dRs 54946 75000 24618) 24619=1790622868545499440:=by
 refine dRt (dRs 54946 75000 24618) 12310 12309
  (fun i=>let x:=(i:ℤ); -810*x^4+43992180*x^3-894023198190*x^2+8055561541638420*x)
  1338115936240639920 1790622868545499440 rsF ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (12310+k)+1)
   (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(12310+k)≤24618 by omega)]
 ring
theorem rsC:dRv 75000 24618 54946=1790622868545499440:=rsG
private theorem rsI:aid (dRs 54947 75000 24618) 1522=36968778518734860:=by
 refine dRt (dRs 54947 75000 24618) 0 1522
  (fun i=>let x:=(i:ℤ);240*x^4-46233720*x^3+1026677445600*x^2+1026723679560*x)
  0 36968778518734860 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (0+k)+1)
   (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsJ:aid (dRs 54947 75000 24618) 4564=285565552295317728:=by
 refine dRu (dRs 54947 75000 24618) 1522 1521
  (fun i=>let x:=(i:ℤ);10320*x^4-358176480*x^3+3275640067800*x^2+5616637022532840*x)
  36968778518734860 285565552295317728 rsI ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (1522+2*k)+1)
   (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1522+2*k):ℕ)+radius 24618 (1522+2*k)-1)+1).toNat/2)=1521-k:=by
  unfold radius;omega
 have hr0:radius 24618 (1522+2*k)=(1522+2*k):=by unfold radius;omega
 have hc1:min (radius 24618 (1522+2*k+1)+1)
   (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1522+2*k+1):ℕ)+radius 24618 (1522+2*k+1)-1)+1).toNat/2)=1521-k:=by
  unfold radius;omega
 have hr1:radius 24618 (1522+2*k+1)=(1522+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤1521 by omega)]
 ring
private theorem rsK:aid (dRs 54947 75000 24618) 12310=1338165835561159008:=by
 refine dRt (dRs 54947 75000 24618) 4564 7746
  (fun i=>let x:=(i:ℤ);630*x^4-36923580*x^3+446132263770*x^2+6620263694515980*x)
  285565552295317728 1338165835561159008 rsJ ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (4564+k)+1)
   (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4564+k):ℕ)+radius 24618 (4564+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (4564+k)=(4564+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsL:aid (dRs 54947 75000 24618) 24619=1790700339437894508:=by
 refine dRt (dRs 54947 75000 24618) 12310 12309
  (fun i=>let x:=(i:ℤ); -810*x^4+43992900*x^3-894051841590*x^2+8055939422115900*x)
  1338165835561159008 1790700339437894508 rsK ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (12310+k)+1)
   (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(12310+k)≤24618 by omega)]
 ring
theorem rsH:dRv 75000 24618 54947=1790700339437894508:=rsL
private theorem rsN:aid (dRs 54962 75000 24618) 1527=37218682235647440:=by
 refine dRt (dRs 54962 75000 24618) 0 1527
  (fun i=>let x:=(i:ℤ);240*x^4-46237320*x^3+1027082451000*x^2+1027128688560*x)
  0 37218682235647440 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (0+k)+1)
   (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsO:aid (dRs 54962 75000 24618) 4579=287354241726184188:=by
 refine dRu (dRs 54962 75000 24618) 1527 1526
  (fun i=>let x:=(i:ℤ);10320*x^4-358166880*x^3+3274507911000*x^2+5635432724878440*x)
  37218682235647440 287354241726184188 rsN ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (1527+2*k)+1)
   (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1527+2*k):ℕ)+radius 24618 (1527+2*k)-1)+1).toNat/2)=1526-k:=by
  unfold radius;omega
 have hr0:radius 24618 (1527+2*k)=(1527+2*k):=by unfold radius;omega
 have hc1:min (radius 24618 (1527+2*k+1)+1)
   (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1527+2*k+1):ℕ)+radius 24618 (1527+2*k+1)-1)+1).toNat/2)=1526-k:=by
  unfold radius;omega
 have hr1:radius 24618 (1527+2*k+1)=(1527+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤1526 by omega)]
 ring
private theorem rsP:aid (dRs 54962 75000 24618) 12310=1338914429468862048:=by
 refine dRt (dRs 54962 75000 24618) 4579 7731
  (fun i=>let x:=(i:ℤ);630*x^4-36896580*x^3+444752887770*x^2+6636878978097780*x)
  287354241726184188 1338914429468862048 rsO ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (4579+k)+1)
   (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4579+k):ℕ)+radius 24618 (4579+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (4579+k)=(4579+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsQ:aid (dRs 54962 75000 24618) 24619=1791862616020866048:=by
 refine dRt (dRs 54962 75000 24618) 12310 12309
  (fun i=>let x:=(i:ℤ); -810*x^4+44003700*x^3-894481535790*x^2+8061608692818900*x)
  1338914429468862048 1791862616020866048 rsP ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (12310+k)+1)
   (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(12310+k)≤24618 by omega)]
 ring
theorem rsM:dRv 75000 24618 54962=1791862616020866048:=rsQ
private theorem rtR:aid (fun a=>(atoms 88021 28892 a:ℤ)) 14447=8181321537424:=by
 refine dRt (fun a=>(atoms 88021 28892 a:ℤ)) 0 14447
  (fun i=>let x:=(i:ℤ); -20*x^3+2640660*x^2+2640680*x)
  0 8181321537424 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtS:aid (fun a=>(atoms 88021 28892 a:ℤ)) 28893=15356474362984:=by
 refine dRt (fun a=>(atoms 88021 28892 a:ℤ)) 14447 14446
  (fun i=>let x:=(i:ℤ);20*x^3-2640660*x^2+63774507640*x)
  8181321537424 15356474362984 rtR ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtT:aid (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 14447=797709452572228056:=by
 refine dRt (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 0 14447
  (fun i=>let x:=(i:ℤ); -15*x^4+30*x^3+232433533875*x^2+232433533830*x)
  0 797709452572228056 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtU:aid (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 28893=1566271477098913416:=by
 refine dRt (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 14447 14446
  (fun i=>let x:=(i:ℤ);15*x^4+288910*x^3-238694574735*x^2+6534814362041810*x)
  797709452572228056 1566271477098913416 rtT ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtV:aid (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 14447=232744048579890456:=by
 refine dRt (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 0 14447
  (fun i=>let x:=(i:ℤ); -45*x^4+5281350*x^3+45*x^2-5281350*x)
  0 232744048579890456 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtW:aid (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 28893=577046461684038576:=by
 refine dRt (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 14447 14446
  (fun i=>let x:=(i:ℤ);15*x^4-893670*x^3-82554989595*x^2+2763891499796250*x)
  232744048579890456 577046461684038576 rtV ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
private theorem rtX:aid (aNp 88021 28892) 14447=212999931019363424629056:=by
 refine dRt (aNp 88021 28892) 0 14447
  (fun i=>let x:=(i:ℤ); -960*x^5+142192560*x^4-5111618309520*x^3+108288489331276800*x^2+108293601091779840*x)
  0 212999931019363424629056 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[aNp,atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring
private theorem rtY:aid (aNp 88021 28892) 28893=369979375806035561475168:=by
 refine dRt (aNp 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ);384*x^5-47611920*x^4+1759252833360*x^3-70781476543231200*x^2+1434186357441465245376*x)
  212999931019363424629056 369979375806035561475168 rtX ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[aNp,atoms,hr]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring
theorem dRB:table 88021 28892=⟨15356474362984,1566271477098913416,577046461684038576,369979375806035561475168⟩:=
 rt2 rtS rtU rtW rtY
private theorem rtc:aid (dRs 64486 88021 28892) 1786=70108637786523264:=by
 refine dRt (dRs 64486 88021 28892) 0 1786
  (fun i=>let x:=(i:ℤ);240*x^4-54260280*x^3+1414093610280*x^2+1414147870800*x)
  0 70108637786523264 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (0+k)+1)
   (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rtd:aid (dRs 64486 88021 28892) 5356=541662222285458664:=by
 refine dRu (dRs 64486 88021 28892) 1786 1785
  (fun i=>let x:=(i:ℤ);10320*x^4-420361440*x^3+4511841344760*x^2+9077575896223800*x)
  70108637786523264 541662222285458664 rtc ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (1786+2*k)+1)
   (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k):ℕ)+radius 28892 (1786+2*k)-1)+1).toNat/2)=1785-k:=by
  unfold radius;omega
 have hr0:radius 28892 (1786+2*k)=(1786+2*k):=by unfold radius;omega
 have hc1:min (radius 28892 (1786+2*k+1)+1)
   (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k+1):ℕ)+radius 28892 (1786+2*k+1)-1)+1).toNat/2)=1785-k:=by
  unfold radius;omega
 have hr1:radius 28892 (1786+2*k+1)=(1786+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤1785 by omega)]
 ring
private theorem rte:aid (dRs 64486 88021 28892) 14447=2538547947162475404:=by
 refine dRt (dRs 64486 88021 28892) 5356 9091
  (fun i=>let x:=(i:ℤ);630*x^4-43334460*x^3+614524221090*x^2+10700763730702740*x)
  541662222285458664 2538547947162475404 rtd ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (5356+k)+1)
   (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5356+k):ℕ)+radius 28892 (5356+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (5356+k)=(5356+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rtf:aid (dRs 64486 88021 28892) 28893=3397047304200218700:=by
 refine dRt (dRs 64486 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ); -810*x^4+51630300*x^3-1231421759910*x^2+13022140782117780*x)
  2538547947162475404 3397047304200218700 rte ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (14447+k)+1)
   (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(14447+k)≤28892 by omega)]
 ring
theorem rtb:dRv 88021 28892 64486=3397047304200218700:=rtf
private theorem rs7:aid (dRs 64474 88021 28892) 1782=69786487946655216:=by
 refine dRt (dRs 64474 88021 28892) 0 1782
  (fun i=>let x:=(i:ℤ);240*x^4-54257400*x^3+1413713355240*x^2+1413767612880*x)
  0 69786487946655216 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (0+k)+1)
   (((((64474:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rs8:aid (dRs 64474 88021 28892) 5344=539354720595958848:=by
 refine dRu (dRs 64474 88021 28892) 1782 1781
  (fun i=>let x:=(i:ℤ);10320*x^4-420369120*x^3+4512904197240*x^2+9056867140945080*x)
  69786487946655216 539354720595958848 rs7 ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (1782+2*k)+1)
   (((((64474:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1782+2*k):ℕ)+radius 28892 (1782+2*k)-1)+1).toNat/2)=1781-k:=by
  unfold radius;omega
 have hr0:radius 28892 (1782+2*k)=(1782+2*k):=by unfold radius;omega
 have hc1:min (radius 28892 (1782+2*k+1)+1)
   (((((64474:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1782+2*k+1):ℕ)+radius 28892 (1782+2*k+1)-1)+1).toNat/2)=1781-k:=by
  unfold radius;omega
 have hr1:radius 28892 (1782+2*k+1)=(1782+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤1781 by omega)]
 ring
private theorem rs9:aid (dRs 64474 88021 28892) 14447=2537580123673445808:=by
 refine dRt (dRs 64474 88021 28892) 5344 9103
  (fun i=>let x:=(i:ℤ);630*x^4-43356060*x^3+615819953250*x^2+10682425043236980*x)
  539354720595958848 2537580123673445808 rs8 ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (5344+k)+1)
   (((((64474:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5344+k):ℕ)+radius 28892 (5344+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (5344+k)=(5344+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rta:aid (dRs 64474 88021 28892) 28893=3395544740237834568:=by
 refine dRt (dRs 64474 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ); -810*x^4+51621660*x^3-1231018390710*x^2+13015895775133860*x)
  2537580123673445808 3395544740237834568 rs9 ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (14447+k)+1)
   (((((64474:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(14447+k)≤28892 by omega)]
 ring
theorem rs6:dRv 88021 28892 64474=3395544740237834568:=rta
private theorem rsS:aid (dRs 64378 88021 28892) 1750=67237305600486000:=by
 refine dRt (dRs 64378 88021 28892) 0 1750
  (fun i=>let x:=(i:ℤ);240*x^4-54234360*x^3+1410671314920*x^2+1410725549520*x)
  0 67237305600486000 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (0+k)+1)
   (((((64378:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsT:aid (dRs 64378 88021 28892) 5248=521053421021544192:=by
 refine dRu (dRs 64378 88021 28892) 1750 1749
  (fun i=>let x:=(i:ℤ);10320*x^4-420430560*x^3+4521403699320*x^2+8891254290538680*x)
  67237305600486000 521053421021544192 rsS ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (1750+2*k)+1)
   (((((64378:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1750+2*k):ℕ)+radius 28892 (1750+2*k)-1)+1).toNat/2)=1749-k:=by
  unfold radius;omega
 have hr0:radius 28892 (1750+2*k)=(1750+2*k):=by unfold radius;omega
 have hc1:min (radius 28892 (1750+2*k+1)+1)
   (((((64378:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1750+2*k+1):ℕ)+radius 28892 (1750+2*k+1)-1)+1).toNat/2)=1749-k:=by
  unfold radius;omega
 have hr1:radius 28892 (1750+2*k+1)=(1750+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤1749 by omega)]
 ring
private theorem rsU:aid (dRs 64378 88021 28892) 14447=2529843734827214736:=by
 refine dRt (dRs 64378 88021 28892) 5248 9199
  (fun i=>let x:=(i:ℤ);630*x^4-43528860*x^3+626204472930*x^2+10534843938513780*x)
  521053421021544192 2529843734827214736 rsT ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (5248+k)+1)
   (((((64378:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5248+k):ℕ)+radius 28892 (5248+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (5248+k)=(5248+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rsV:aid (dRs 64378 88021 28892) 28893=3383536919051930856:=by
 refine dRt (dRs 64378 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ); -810*x^4+51552540*x^3-1227793303350*x^2+12965989640534820*x)
  2529843734827214736 3383536919051930856 rsU ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (14447+k)+1)
   (((((64378:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(14447+k)≤28892 by omega)]
 ring
theorem rsR:dRv 88021 28892 64378=3383536919051930856:=rsV
private theorem rth:aid (dRs 64487 88021 28892) 1786=70110300575212608:=by
 refine dRt (dRs 64487 88021 28892) 0 1786
  (fun i=>let x:=(i:ℤ);240*x^4-54260520*x^3+1414125298200*x^2+1414179558960*x)
  0 70110300575212608 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (0+k)+1)
   (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rti:aid (dRs 64487 88021 28892) 5358=542033094389117712:=by
 refine dRu (dRs 64487 88021 28892) 1786 1786
  (fun i=>let x:=(i:ℤ);10320*x^4-420367680*x^3+4511962951680*x^2+9077797744794720*x)
  70110300575212608 542033094389117712 rth ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (1786+2*k)+1)
   (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k):ℕ)+radius 28892 (1786+2*k)-1)+1).toNat/2)=1786-k:=by
  unfold radius;omega
 have hr0:radius 28892 (1786+2*k)=(1786+2*k):=by unfold radius;omega
 have hc1:min (radius 28892 (1786+2*k+1)+1)
   (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k+1):ℕ)+radius 28892 (1786+2*k+1)-1)+1).toNat/2)=1785-k:=by
  unfold radius;omega
 have hr1:radius 28892 (1786+2*k+1)=(1786+2*k+1):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hc1,hr0,hr1]
 simp only[aAY]
 push_cast [Nat.cast_sub (show k≤1786 by omega),Nat.cast_sub (show k≤1785 by omega)]
 ring
private theorem rtj:aid (dRs 64487 88021 28892) 14447=2538628606887609300:=by
 refine dRt (dRs 64487 88021 28892) 5358 9089
  (fun i=>let x:=(i:ℤ);630*x^4-43330140*x^3+614286272610*x^2+10703519565347700*x)
  542033094389117712 2538628606887609300 rti ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (5358+k)+1)
   (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5358+k):ℕ)+radius 28892 (5358+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (5358+k)=(5358+k):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast
 ring
private theorem rtk:aid (dRs 64487 88021 28892) 28893=3397172533770818592:=by
 refine dRt (dRs 64487 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ); -810*x^4+51631020*x^3-1231455376350*x^2+13022661266976060*x)
  2538628606887609300 3397172533770818592 rtj ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (14447+k)+1)
   (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[dRs]
 rw[hc0,hr0]
 simp only[aAY]
 push_cast [Nat.cast_sub (show(14447+k)≤28892 by omega)]
 ring
theorem rtg:dRv 88021 28892 64487=3397172533770818592:=rtk
end
section
open dRp.dRn dRo.dRr dRo.dRq
open baw.dZS
open K1 (I)
structure cfs where
 D:ℕ
 W:ℕ
 S:ℕ
 C:ℕ
 deg:ℕ
 idx:ℕ
 g:ℕ
 nodes:ℕ
 z:ℕ
structure cfs.dQJ(x:cfs):Prop where
 count:(fup x.D x.W x.W (x.W/2):ℤ)=x.C
 degree:(fuq x.D x.W x.W (x.W/2):ℤ)=x.deg
 index:(fur x.D x.W x.W (x.W/2):ℤ)=x.idx
 ajE:(fug x.D x.W x.W (x.W/2) (x.D+x.W) 0:ℤ)≤x.g
 rank:(ftx x.S x.D x.W x.W (x.W/2):ℤ)=x.nodes
 thin:(d0k x.D x.W:ℤ)=x.z
theorem cfs.verify(x:cfs)(G:ℤ)(j:ℕ)
  (ht:table x.D x.W=⟨x.C,2*(x.deg:ℤ),2*(x.idx:ℤ),G⟩)
  (hs:dRv x.D x.W x.S=12*(x.nodes:ℤ))
  (h:x.W≤x.D∧2*j≤x.W∧x.W+j≤x.D∧2*x.W≤x.S ∧
   (x.z:ℤ)=x.idx-2*(x.deg:ℤ)+x.D*(x.C:ℤ) ∧
   30*G≤720*(x.g:ℤ)+360*j*(4*(x.deg:ℤ)+2*x.idx+
    (1-(j:ℤ)-2*x.D-2*x.W)*x.C)+((x.W+j-1:ℕ):ℤ)^5):x.dQJ:=by
 obtain⟨hw,hj,hd,hw',hz,hl⟩:=h
 have hc:=mCa x.D x.W
 have hdeg:=mCb hw
 have hidx:=mCc x.D x.W
 have hg:=Offset.trimmed hw hj hd
 have hr:=mCe hw hw'
 rw[hs] at hr
 rw[ht] at hc hdeg hidx hg
 dsimp only at hc hdeg hidx hg
 have hd':(fuq x.D x.W x.W (x.W/2):ℤ)=x.deg:=by omega
 have hi':(fur x.D x.W x.W (x.W/2):ℤ)=x.idx:=by omega
 refine⟨hc.symm,hd',hi',?_,by omega,?_⟩
 · linarith only[hl,hg]
 rw[kgU hw,hd',hi',←hc,hz]
/-- The gain is affine in h. Keep the intercept and derivative explicit. -/
def cfs.dQK(x:cfs)(J A B:ℕ)(h:ℤ):ℤ:=
 36*((A:ℤ)*B*(x.S*178276*(x.C:ℤ)-(131071-h)*x.deg+x.idx-262144*x.nodes) -
    ((A:ℤ)+B)*h*x.g-B*h*((A:ℤ)+x.D)*x.z) +
  (A:ℤ)*B*J*(J+1)*(J+2)*
   (4*262144*((x.S:ℤ)+x.W-x.D)+2*262144-12*(x.S*178276+(x.W:ℤ))+
    12*(131071-h)*x.D-6*(131071-h)*J)
theorem cfs.hHX{x:cfs}(hx:x.dQJ)(J A B h:ℕ)(ha:0<A)(hb:0<B)
  (hh:2*h≤131071+h):
  x.dQK J A B h≤Mixed.aaP x.S x.D x.W J (A-1) (B-1) h:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold dQK Mixed.aaP balance fui ftv fuc
 rw[units,hx.count,hx.degree,hx.index,hx.rank,hx.thin,hc]
 push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
 have hl:=mul_le_mul_of_nonneg_left hx.ajE (show 0≤36*((A:ℤ)+B)*h by positivity)
 linarith only[hl]
end
section
def rbU:cfs:=⟨37000,12145,27107,1140872012757,24456714850749116,9010290183309400,200151710000291701681,8840788993124950,2309124953820168⟩
theorem rbS:rbU.dQJ:=by
 apply cfs.verify rbU 4857088495859617909152 1861
 · exact(rtZ).trans Dp
 · exact(rsd).trans Dp
 · decide
def rbV:cfs:=⟨37000,12145,27115,1140872012757,24456714850749116,9010290183309400,200151710000291701681,8846992472223644,2309124953820168⟩
theorem rbT:rbV.dQJ:=by
 apply cfs.verify rbV 4857088495859617909152 1861
 · exact(rtZ).trans Dp
 · exact(rsi).trans Dp
 · decide
def q44:cfs:=⟨52000,17068,38096,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34483557803381295,9006844381004145⟩
theorem q41:q44.dQJ:=by
 apply cfs.verify q44 26625647151426873586656 2616
 · exact(rt0).trans Dp
 · exact(rsn).trans Dp
 · decide
def q45:cfs:=⟨52000,17068,38097,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34485709593299370,9006844381004145⟩
theorem q42:q45.dQJ:=by
 apply cfs.verify q45 26625647151426873586656 2616
 · exact(rt0).trans Dp
 · exact(rss).trans Dp
 · decide
def q46:cfs:=⟨52000,17068,38107,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34507231406936589,9006844381004145⟩
theorem q43:q46.dQJ:=by
 apply cfs.verify q46 26625647151426873586656 2616
 · exact(rt0).trans Dp
 · exact(rsx).trans Dp
 · decide
def qUy:cfs:=⟨75000,24618,54946,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149218572378791620,38977331924889820⟩
theorem qUv:qUy.dQJ:=by
 apply cfs.verify qUy 166175507773391827827696 3772
 · exact(rt1).trans Dp
 · exact(rsC).trans Dp
 · decide
def qUz:cfs:=⟨75000,24618,54947,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149225028286491209,38977331924889820⟩
theorem qUw:qUz.dQJ:=by
 apply cfs.verify qUz 166175507773391827827696 3772
 · exact(rt1).trans Dp
 · exact(rsH).trans Dp
 · decide
def qUA:cfs:=⟨75000,24618,54962,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149321884668405504,38977331924889820⟩
theorem qUx:qUA.dQJ:=by
 apply cfs.verify qUA 166175507773391827827696 3772
 · exact(rt1).trans Dp
 · exact(rsM).trans Dp
 · decide
def qI2:cfs:=⟨88021,28892,64486,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283087275350018225,73943983647320536⟩
theorem qIZ:qI2.dQJ:=by
 apply cfs.verify qI2 369979375806035561475168 4427
 · exact(dRB).trans Dp
 · exact(rtb).trans Dp
 · decide
def rrW:cfs:=⟨88021,28892,64474,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,282962061686486214,73943983647320536⟩
theorem rrV:rrW.dQJ:=by
 apply cfs.verify rrW 369979375806035561475168 4427
 · exact(dRB).trans Dp
 · exact(rs6).trans Dp
 · decide
def qI1:cfs:=⟨88021,28892,64378,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,281961409920994238,73943983647320536⟩
theorem qIY:qI1.dQJ:=by
 apply cfs.verify qI1 369979375806035561475168 4427
 · exact(dRB).trans Dp
 · exact(rsR).trans Dp
 · decide
def qI3:cfs:=⟨88021,28892,64487,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283097711147568216,73943983647320536⟩
theorem qI0:qI3.dQJ:=by
 apply cfs.verify qI3 369979375806035561475168 4427
 · exact(dRB).trans Dp
 · exact(rtg).trans Dp
 · decide
end
end baw.avW.Mixed.dQE
namespace ahk.Geo.ahm.ahl
section
open Finset
def loop(f:ℕ→ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>loop f n+f n
def blocks(f:ℕ→ℕ)(n:ℕ):=
 loop (fun j=>loop (fun i=>f (256*j+i)) 256) (n/256) +
  loop (fun i=>f (256*(n/256)+i)) (n%256)
theorem loop_eq(f:ℕ→ℕ)(n:ℕ):loop f n= ∑i∈range n,f i:=by
 induction n with
 | zero=>simp[loop]
 | succ n h=>rw[loop,h,sum_range_succ]
theorem dQM(f:ℕ→ℕ)(n:ℕ):blocks f n= ∑i∈range n,f i:=by
 have ht (j:ℕ):
   loop (fun j=>loop (fun i=>f (256*j+i)) 256) j= ∑i∈range (256*j),f i:=by
  induction j with
  | zero=>simp[loop]
  | succ j h=>rw[loop,h,loop_eq,Nat.mul_succ,sum_range_add]
 rw[blocks,ht,loop_eq,←sum_range_add,Nat.div_add_mod]
def aaE(D W A B x a b n:ℕ):=
 blocks (fun i=>baq (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))*(B-b*(i+1))) n
def dQV(D W:ℕ):=
 blocks (fun j=>baq (D+1-(j+1)) (W+1-2*(j+1))) (min D (W/2))
/-- All tables with the same jet parameters share two partial sums.
The last factor in the fee is affine until it vanishes. -/
def rsc(D W A x a i:ℕ):=
 baq (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))
def hIS(D W A x a n u v:ℕ):Prop:=
 blocks (rsc D W A x a) n=u ∧
 blocks (fun i=>rsc D W A x a i*(i+1)) n=v
namespace hIS
variable{D W A x a n u v:ℕ}
theorem zero(D W A x a:ℕ):hIS D W A x a 0 0 0:=by
 simp only[hIS,dQM,Finset.range_zero,Finset.sum_empty,and_self]
theorem extend(h:hIS D W A x a n u v)(m s t:ℕ)
  (hs:blocks (fun i=>rsc D W A x a (n+i)) m=s)
  (ht:blocks (fun i=>rsc D W A x a (n+i)*(n+i+1)) m=t):
  hIS D W A x a (n+m) (u+s) (v+t):=by
 simp only[hIS,dQM] at h hs ht ⊢
 rw[Finset.sum_range_add,Finset.sum_range_add,h.1,h.2,hs,ht]
 trivial
theorem close(h:hIS D W A x a n u v){B b m F:ℕ}
  (hc:n≤ m∧b*n≤B∧(m=n∨B≤b*(n+1))∧F+b*v=B*u):
  aaE D W A B x a b m=F:=by
 obtain⟨hn,hb,he,hval⟩:=hc
 simp only[hIS,dQM] at h
 rw[aaE,dQM]
 let g:=rsc D W A x a
 change (∑i∈range m,g i*(B-b*(i+1)))=F
 have aux:(∑i∈range n,g i*(B-b*(i+1)))= ∑i∈range m,g i*(B-b*(i+1)):=by
  apply Finset.sum_subset (Finset.range_mono hn)
  intro i hi hnot
  simp only[Finset.mem_range] at hi hnot
  have hle:B≤b*(i+1):=by
   rcases he with he | he
   · omega
   exact he.trans (Nat.mul_le_mul_left _ (by omega))
  rw[Nat.sub_eq_zero_of_le hle,Nat.mul_zero]
 rw[←aux]
 apply Nat.add_right_cancel (m:=b*v)
 rw[hval,←h.1,←h.2,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 have hle:b*(i+1)≤B:=(Nat.mul_le_mul_left _ (Finset.mem_range.mp hi)).trans hb
 change g i*(B-b*(i+1))+b*(g i*(i+1))=B*g i
 rw[show b*(g i*(i+1))=g i*(b*(i+1)) by ac_rfl,←Nat.mul_add,
  Nat.sub_add_cancel hle,Nat.mul_comm]
end hIS
end
section
open Finset ProximityPrize.Benchmark baw.avW.Mixed.dQE
open baw.avW
open scoped Classical
structure a9d where
 p:Page
 x:cfs
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 dRc:ℕ
 V:ℕ
namespace a9d
def aSZ(r:a9d)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def ak5(r:a9d)(a b:ℕ):baG:=⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47284+h-2*m
def dQP(r:a9d)(h:ℕ):=3*(h-r.save)
def full(r:a9d):=baq (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:a9d):=r.dRc*r.A*r.p.B
def aEZ(r:a9d)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*r.x.dQK r.J r.A r.p.B h -
  36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*bb9*r.V)
def dcu(r:a9d):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<bb9∧r.A+r.ah*(r.p.W+r.p.W/2)≤bb9 ∧
 (r.p.D<5*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47284+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 bb9*r.p.M+2900*bb9*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5588∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178276+r.p.W ∧
 r.V<Page.aPM∧0<r.aEZ (max r.lo (if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else if r.lo=1075 then 1145 else 1248):ℕ)∧0<r.aEZ r.p.top∧(if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else if r.lo=1075 then 1145 else 1248)<r.p.top
instance (r:a9d):Decidable r.dcu:=by unfold dcu;infer_instance
structure aEg(r:a9d):Prop where
 atj:r.x.dQJ
 dLS:r.p.dQz 0 r.p.stop r.V
 aaE:ahl.aaE r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop=r.F
 tails:dQV r.p.D r.p.W=r.dRc
 ready:r.dcu
variable{r:a9d}{a b h m:ℕ}
theorem interpolate(r:a9d)(l t h:ℤ):
  (t-l)*r.aEZ h=(t-h)*r.aEZ l+(h-l)*r.aEZ t:=by
 unfold aEZ cfs.dQK
 ring
theorem dQ7(ok:r.aEg)(low:r.lo≤h)(cut:(if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else if r.lo=1075 then 1145 else 1248)≤h)(high:h≤r.p.top):0<r.aEZ h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo (if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else if r.lo=1075 then 1145 else 1248):ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo (if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else if r.lo=1075 then 1145 else 1248):ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo (if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else if r.lo=1075 then 1145 else 1248):ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo (if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else if r.lo=1075 then 1145 else 1248):ℕ):ℤ))*r.aEZ h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)
theorem dQX(ok:r.aEg)(ha:r.al≤a)(hb:r.p.lo≤b):
  dQW (r.ak5 a b) (r.aSZ b)≤r.F:=by
 rw[←ok.aaE,aaE,dQM]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold dQW
 apply sum_le_sum
 intro i _
 simp only[dQO,ak5,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)
theorem aen(ok:r.aEg)(a b:ℕ):
  dRd (r.ak5 a b)=r.tail:=by
 rw[tail,←ok.tails,dQV,dQM]
 simp only[dRd,limit,baG.depth,baG.agE,ak5,dQO,mul_zero,Nat.sub_zero,sum_mul]
end a9d
end
end ahk.Geo.ahm.ahl
namespace ahk.Geo.ahm.ahl.a9d
open Finset ProximityPrize.Benchmark baw.avW.Mixed.dQE
open baw.avW
open scoped Classical
variable{r:a9d}{a b h m:ℕ}
section
structure aj0(r:a9d) (a b h m:ℕ):Prop where
 low:r.lo≤h
 ahw:(if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else if r.lo=1075 then 1145 else 1248)≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem fits(ok:r.aEg)(w:r.aj0 a b h m):Mixed.ajh r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase
theorem height(ok:r.aEg)(w:r.aj0 a b h m):
  2*h≤r.dQP h∧tangent h m≤r.p.τ+(h-r.lo)∧r.dQP h=r.p.c+3*(h-r.lo) ∧
  tangent h m*r.p.c≤r.p.τ*r.dQP h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.dQP h=r.p.c+3*(h-r.lo):=by unfold dQP;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]
theorem adG(ok:r.aEg)(w:r.aj0 a b h m):
  r.p.Within (r.ak5 a b) (tangent h m) (r.dQP h) (r.aSZ b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
  (by omega),hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold aSZ at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[ak5]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold aSZ
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*bb9) hb') (bb9*r.p.M)) hfee
end
section
theorem a4T(ok:r.aEg)(w:r.aj0 a b h m):
  36*(r.p.dRe (r.ak5 a b) (tangent h m) (2*h) (r.dQP h) (r.aSZ b) r.V:ℤ) <
   6*1024^2*Mixed.aaP r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h:=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=dQ7 ok w.low w.ahw w.high
 have hs:=cfs.hHX ok.atj r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.dRe (r.ak5 a b) (tangent h m) (2*h) (r.dQP h) (r.aSZ b) r.V:ℤ) ≤
   1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*bb9*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.dQP h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
  have h₃:=dQX ok w.tags.1 w.tags.2.2.1
  have h₄:dQO (r.ak5 a b) 0 0=r.full:=by simp[ak5,dQO,full]
  rw[Page.dRe,h₄,aen ok]
  push_cast
  rw[h₂]
  gcongr
 unfold aEZ at hx
 dsimp only at hx
 linarith only[hh,hx,hs]
theorem dQ6(ok:r.aEg)(w:r.aj0 a b h m):
  ∃f,dQH (r.ak5 a b) (tangent h m) (2*h) (r.dQP h) r.x.S r.J h r.p.cut (r.aSZ b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact ok.dLS.dHd hv (adG ok w) (a4T ok w)
end
end ahk.Geo.ahm.ahl.a9d
namespace ahk.Geo.ahm.ahl.dQA
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:a9d,r.aEg∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem Row.single{r:a9d}(ok:r.aEg):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩
variable{l t s k f A B x y:ℕ}
theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'
def dQB(l t s k f g A B:ℕ):Prop:=
 Row l t s k f A B 1 80∧Row l t s k g A B 81 100
def charge(bm1:Bool)(a b:ℕ):ℕ:=
 if 80<b then (if bm1 then 980 else 1050) else
 if a≤900 then (if bm1 then 730 else 785) else
 if a≤3000 then (if bm1 then 770 else 830) else
 if a≤6000 then (if bm1 then 830 else 870) else
 (if bm1 then 919 else 960)
def dQD(l t s k:ℕ)(bm1:Bool):Prop:=
 dQB l t s k (if bm1 then 730 else 785) (if bm1 then 980 else 1050) 1 900 ∧
 dQB l t s k (if bm1 then 770 else 830) (if bm1 then 980 else 1050) 901 3000 ∧
 dQB l t s k (if bm1 then 830 else 870) (if bm1 then 980 else 1050) 3001 6000 ∧
 dQB l t s k (if bm1 then 919 else 960) (if bm1 then 980 else 1050) 6001 11000
theorem dQB.find{g:ℕ}(c:dQB l t s k f g A B){a b:ℕ}(ha:A≤a)(ha':a≤B)
  (hb:0<b)(hb':b≤100):
  ∃r:a9d,r.aEg∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=(if 80<b then g else f)∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 split
 · exact c.2 a b ha ha' (by omega) hb'
 · exact c.1 a b ha ha' hb (by omega)
theorem dQD.find{bm1:Bool}(u:dQD l t s k bm1){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:0<b)(hb':b≤100):
  ∃r:a9d,r.aEg∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=charge bm1 a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold charge
 by_cases h:a≤900
 · simp only[if_pos h]
   exact dQB.find u.1 ha h hb hb'
 simp only[if_neg h]
 by_cases j:a≤3000
 · simp only[if_pos j]
   exact dQB.find u.2.1 (by omega) j hb hb'
 simp only[if_neg j]
 by_cases k':a≤6000
 · simp only[if_pos k']
   exact dQB.find u.2.2.1 (by omega) k' hb hb'
 simp only[if_neg k']
 exact dQB.find u.2.2.2 (by omega) ha' hb hb'
end ahk.Geo.ahm.ahl.dQA
noncomputable section
namespace ahk.Geo.ahm.ahl
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
section
/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem dQU(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<5*I₀∨w₀<I₀∨A≤bbf F*I₀∨B≤bbg F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ (2*h) c cut bb9 M R₀ μ (b i))
  (hsurplus:36*aav (dRf F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b <
   (aaP S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+2900*bb9*bbg F:=by
 obtain⟨nh,U,u⟩:=ke0 (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound l graph asH hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
  (aLv g s U₀ A B d₀ w₀ τ (2*h) c) (fun _=>dQQ F hA hB)
  (fun _ _ hv _ hz=>dQR _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply dQL
   simpa only[dRf,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.dRb) (by norm_num)
end
section
variable{τ₀ c₀ lo hi top fee:ℕ}
theorem dRa(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate bb9 top)
  (rc:dQH (dRf F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.agt
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine dQU l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.dQY (fun i j m=>dQ8 bb9 (b i j m)) ?_ (bhu rc.bhu)
 intro i hi'
 exact(dQ4 rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.agt rc.af6
  hμ hprice' (b i) (rc.cover i hi')).dQ5 hc hτ rc.char (2*h)
end
section
variable{dQN:a9d}{m:ℕ}
/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem a9d.dQ1(ok:dQN.aEg)(win:dQN.aj0 (bbf F) (bbg F) h m)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h (a9d.tangent h m) (dQN.dQP h))
  (l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hprice':μ≤rate bb9 dQN.p.top):
  Γ.card<dQN.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=a9d.dQ6 ok win
 have hf:dRf F dQN.A dQN.p.B dQN.p.D dQN.p.W=dQN.ak5 (bbf F) (bbg F):=by
  simp only[dRf,hx,hy,a9d.ak5]
 rw[←hf] at hb'
 exact dRa l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (a9d.fits ok win) (a9d.height ok win).1 b hprice' hb'
end
end ahk.Geo.ahm.ahl
end
noncomputable section
namespace ahk.Geo.ahm.ahl.dQA
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
section
variable{d h m l t j k:ℕ}{μ:ℚ}{bm1:Bool}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem dQD.agx(u:dQD l t j k bm1)(ahw:(if l=1000 then 1337 else if l=1468 then 1862 else if l=1075 then 1145 else 1248)≤h)
  (hl:l≤h)(hu:h≤t)(hm:j≤ m)(hm':m≤h)(hk:3*k+m≤h)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(hb':bbg F≤100)(on₀:On g s P Γ)
  (hp:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→dQC g s U₀ h τ C)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hw:μ≤rate bb9 h):
  Γ.card<charge bm1 (bbf F) (bbg F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.aj0 (bbf F) (bbg F) h m:=⟨by omega,by rw[h₀];exact ahw,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:dQC g s U₀ h (a9d.tangent h m) (b.dQP h):=by
  unfold a9d.tangent a9d.dQP
  apply lif<;>omega
 rw[←h₄]
 apply a9d.dQ1 hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph asH
 apply hw.trans
 have hprice:=beg hi
 unfold rate
 gcongr
/-- Both bands use the same lift for all exceptional components. -/
structure kDB:Prop where
 high:dQD 1165 1336 883 0 true
 mid:dQD 970 1336 820 21 false
 low:dQD 970 1336 0 50 false
 up:dQD 1000 1861 0 0 false
 top:dQD 1468 5588 0 0 false
def rt3(h m:ℕ):Bool:=decide (h≤1336∧883≤ m)
theorem kDB.agx(u:kDB)
  (hl:1248≤h)(hu:h≤5588)(hm:m≤h)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(hb':bbg F≤100)(on₀:On g s P Γ)
  (hp:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→dQC g s U₀ h τ C)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hw:μ≤rate bb9 h):
  Γ.card<charge (rt3 h m) (bbf F) (bbg F)*100000000000000:=by
 have aux {l t j k:ℕ} {p:Bool} (v:dQD l t j k p) (e:rt3 h m=p)
   (hlcut:(if l=1000 then 1337 else if l=1468 then 1862 else if l=1075 then 1145 else 1248)≤h)(hl':l≤h)(hu':h≤t)(hm':j≤ m)(hk:3*k+m≤h):
   Γ.card<charge (rt3 h m) (bbf F) (bbg F)*100000000000000:=by
  rw[e]
  exact v.agx hlcut hl' hu' hm' hm hk hx hy ha ha' hb hb' on₀ hp hμ hr hs ch agree he lif law graph asH hw
 unfold rt3 at aux ⊢
 by_cases h₀:h≤1336
 · by_cases h₁:883≤ m
   · apply aux u.high<;>(try simp only[decide_eq_true_eq])<;>(try norm_num)<;>omega
   by_cases h₂:820≤ m
   · apply aux u.mid<;>(try simp only[decide_eq_false_iff_not])<;>(try norm_num)<;>omega
   apply aux u.low<;>(try simp only[decide_eq_false_iff_not])<;>(try norm_num)<;>omega
 by_cases h₃:h≤1861
 · apply aux u.up<;>(try simp only[decide_eq_false_iff_not])<;>(try norm_num)<;>omega
 apply aux u.top<;>(try simp only[decide_eq_false_iff_not])<;>(try norm_num)<;>omega
end
section
variable{d h m:ℕ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem dRm(h:ℕ):dV9 h=rate bb9 h:=by
 unfold dV9 rate
 norm_num[bb9]
<;>ring
theorem dRk(hu:h≤5588):dV9 h*35≤1/100:=by
 have hx:(bee h:ℚ)≤5588:=by exact_mod_cast (bef h).trans hu
 unfold dV9
 norm_num[bb9]
 linarith
def kDC(g:a5j)(s:K)(U₀:Finset K)(h m:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {Γ:Finset K} {d:ℕ},
  Γ⊆U₀→ bbh F=5→ bbi F=1→0<bbf F→ bbf F≤11000 →
  0<bbg F→ bbg F≤100→On g s P Γ →
  baC P F d→ bay P F H→dQI P →
  Γ.card<charge (rt3 h m) (bbf F) (bbg F)*100000000000000
theorem kDB.components(u:kDB)
  (hl:1248≤h)(hu:h≤5588)(hm:m≤h)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→dQC g s U₀ h τ C):
  kDC g s U₀ h m:=by
 intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph asH
 exact u.agx hl hu hm hx hy ha ha' hb hb' on₀ (dRj ch agree he (by omega) hu hs)
  (dRl h) (dRk hu) hs ch agree he lif law graph asH (dRm h).le
/-- A common motion index governs the prices of all components of the chord. -/
theorem kDB.refined(u:kDB)
  (hl:1248≤h)(hu:h≤5588)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h):
  ∃m≤h,kDC g s U₀ h m ∧
   ∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→dQC g s U₀ h τ C:=by
 obtain⟨m,hm,lif⟩:=d3g.aHb ch (show 951≤h by omega) (by omega) hu
 exact⟨m,hm,u.components hl hu hm ch agree he lif,lif⟩
def n9Z(h m:ℕ):Bool:=decide (h≤1336∧908≤ m)
def kDA(g:a5j)(s:K)(U₀:Finset K)(h m:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {Γ:Finset K} {d:ℕ},
  Γ⊆U₀→ bbh F=5→ bbi F=1→0<bbf F→ bbf F≤11000 →
  0<bbg F→ bbg F≤100→On g s P Γ →
  baC P F d→ bay P F H→dQI P →
  Γ.card<charge (n9Z h m) (bbf F) (bbg F)*100000000000000
theorem kDC.bld(u:kDC g s U₀ h m):kDA g s U₀ h m:=by
 intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph asH
 refine lt_of_lt_of_le (u hs hx hy ha ha' hb hb' on₀ law graph asH) (Nat.mul_le_mul_right _ ?_)
 unfold n9Z rt3 charge
 by_cases bm1:h≤1336∧883≤ m
 · rw[decide_eq_true bm1]
   cases decide (h≤1336∧908≤ m)<;>simp only[Bool.false_eq_true,if_false,if_true]<;>split_ifs<;>omega
 have off:¬(h≤1336∧908≤ m):=by omega
 rw[decide_eq_false bm1,decide_eq_false off]
theorem kDB.bGl(u:kDB)
  (hl:1248≤h)(hu:h≤5588)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h):
  ∃m≤h,kDA g s U₀ h m ∧
   ∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→dQC g s U₀ h τ C:=by
 obtain⟨m,hm,dSc,lift⟩:=u.refined hl hu ch agree he
 exact⟨m,hm,dSc.bld,lift⟩
end
end ahk.Geo.ahm.ahl.dQA
end
end
section
namespace ahk.Geo.ahm.ahl.dQA
open baw.avW.Mixed.dQE
theorem qUu:dQV 75000 24618=233863991549338920 :=Kq
private theorem qT7:hIS 75000 24618 2019925433 5 901 4616 370107040297004869107441132 740263615632926696599396508796:=
 hIS.extend (hIS.zero 75000 24618 2019925433 5 901) 4616 370107040297004869107441132 740263615632926696599396508796 Kq Kq
private theorem qT8:hIS 75000 24618 2019925433 5 901 4688 373731331314478292448268536 757125303397991755865002292136:=
 hIS.extend qT7 72 3624291017473423340827404 16861687765065059265605783340 Kq Kq
private theorem qT9:hIS 75000 24618 2019925433 5 901 4883 383276752533920733387599670 802803318911932463528164627668:=
 hIS.extend qT8 195 9545421219442440939331134 45678015513940707663162335532 Kq Kq
private theorem qUa:hIS 75000 24618 2019925433 5 901 4915 384805944044811174650288742 810295565006732708440030122756:=
 hIS.extend qT9 32 1529191510890441262689072 7492246094800244911865495088 Kq Kq
private theorem qUb:hIS 75000 24618 2019925433 5 901 4948 386372050880181636990928470 818019573653090022974885266740:=
 hIS.extend qUa 33 1566106835370462340639728 7724008646357314534855143984 Kq Kq
private theorem qUc:hIS 75000 24618 2019925433 5 901 5017 389611174057509910766884668 834159849430175703495013329948:=
 hIS.extend qUb 69 3239123177328273775956198 16140275777085680520128063208 Kq Kq
private theorem qUd:hIS 75000 24618 2019925433 5 901 5082 392618953172160443825053650 849348906080250885982607829048:=
 hIS.extend qUc 65 3007779114650533058168982 15189056650075182487594499100 Kq Kq
private theorem qUe:hIS 75000 24618 2019925433 5 901 5090 392986238308599902889157686 851217101510455843066264501956:=
 hIS.extend qUd 8 367285136439459064104036 1868195430204957083656672908 Kq Kq
private theorem qUf:hIS 75000 24618 2019925433 5 901 5167 396489037270506065049596328 869182582480242951976499861208:=
 hIS.extend qUe 77 3502798961906162160438642 17965480969787108910235359252 Kq Kq
private theorem qUg:hIS 75000 24618 2019925433 5 901 5206 398240964123961527123049608 878269778754412175721130500672:=
 hIS.extend qUf 39 1751926853455462073453280 9087196274169223744630639464 Kq Kq
private theorem qUh:hIS 75000 24618 2019925433 5 901 5294 402139638168979810942296468 898739216174087043633230696748:=
 hIS.extend qUg 88 3898674045018283819246860 20469437419674867912100196076 Kq Kq
private theorem qUi:hIS 75000 24618 2019925433 5 901 5347 404451624504547819606169070 911041176328095815044996989420:=
 hIS.extend qUh 53 2311986335568008663872602 12301960154008771411766292672 Kq Kq
private theorem qUj:hIS 75000 24618 2019925433 5 901 5423 407720051676734084537966376 928642942556216890316885217624:=
 hIS.extend qUi 76 3268427172186264931797306 17601766228121075271888228204 Kq Kq
private theorem qUk:hIS 75000 24618 2019925433 5 901 5569 413845816733174143364911128 962310777457007103286644137688:=
 hIS.extend qUj 146 6125765056440058826944752 33667834900790212969758920064 Kq Kq
private theorem qUl:hIS 75000 24618 2019925433 5 901 5625 416142678019731409171973196 975167323151297456597851213260:=
 hIS.extend qUk 56 2296861286557265807062068 12856545694290353311207075572 Kq Kq
private theorem qUm:hIS 75000 24618 2019925433 5 901 5859 425430102157543856254355694 1028490673203257649314588198124:=
 hIS.extend qUl 234 9287424137812447082382498 53323350051960192716736984864 Kq Kq
private theorem qUn:hIS 75000 24618 2019925433 5 901 6312 442035270512721873232282332 1129482781023665640786837588300:=
 hIS.extend qUm 453 16605168355178016977926638 100992107820407991472249390176 Kq Kq
private theorem qUo:hIS 75000 24618 2019925433 5 901 6567 450620099218643573777600988 1184757731026775810312335275468:=
 hIS.extend qUn 255 8584828705921700545318656 55274950003110169525497687168 Kq Kq
private theorem qUp:hIS 75000 24618 2019925433 5 901 6575 450880845161654485686143976 1186471222652973719441907110040:=
 hIS.extend qUo 8 260745943010911908542988 1713491626197909129571834572 Kq Kq
private theorem qUq:hIS 75000 24618 2019925433 5 901 6840 459230532824627562191259636 1242468686611793062129783479156:=
 hIS.extend qUp 265 8349687662973076505115660 55997463958819342687876369116 Kq Kq
private theorem qUr:hIS 75000 24618 2019925433 5 901 7993 489509996774726804186126124 1466146846786844339592655486572:=
 hIS.extend qUq 1153 30279463950099241994866488 223678160175051277462872007416 Kq Kq
private theorem qUs:hIS 75000 24618 2019925433 5 901 8327 496605624206369623688457132 1524031243617511206544482437052:=
 hIS.extend qUr 334 7095627431642819502331008 57884396830666866951826950480 Kq Kq
private theorem qUt:hIS 75000 24618 2019925433 5 901 9402 515017465295236959520937538 1686677744682021779989982466216:=
 hIS.extend qUs 1075 18411841088867335832480406 162646501064510573445500029164 Kq Kq
private theorem qT4:hIS 75000 24618 2019925433 5 901 10906 531277635215865872847340338 1850563285129191102569605504152:=
 hIS.extend qUt 1504 16260169920628913326402800 163885540447169322579623037936 Kq Kq
private theorem qT5:hIS 75000 24618 2019925433 5 901 12983 540545983027673641195432920 1959129536309469094828776205164:=
 hIS.extend qT4 2077 9268347811807768348092582 108566251180277992259170701012 Kq Kq
private theorem qT6:hIS 75000 24618 2019925433 5 901 15001 541510367656390030737475650 1972055388182251940691647444016:=
 hIS.extend qT5 2018 964384628716389542042730 12925851872782845862871238852 Kq Kq
theorem qQc:aaE 75000 24618 2019925433 494200 5 901 1 15001=265642368307605701249768818785984:=hIS.close qT6 Kq
theorem qQd:aaE 75000 24618 2019925433 472899 5 901 2 15001=252135600577974685264338202521318:=hIS.close qT6 Kq
theorem qQe:aaE 75000 24618 2019925433 451597 5 901 3 15001=238628291337976012888876848781002:=hIS.close qT6 Kq
theorem qQf:aaE 75000 24618 2019925433 447336 5 901 4 15001=234348860273209883027212817592336:=hIS.close qT6 Kq
theorem qQg:aaE 75000 24618 2019925433 443076 5 901 5 15001=230069970718811409555579523879320:=hIS.close qT6 Kq
theorem qQh:aaE 75000 24618 2019925433 438816 5 901 6 15001=225791081164412936083946230166304:=hIS.close qT6 Kq
theorem qQi:aaE 75000 24618 2019925433 434555 5 901 7 15001=221511650099646806222282198977638:=hIS.close qT6 Kq
theorem qQj:aaE 75000 24618 2019925433 432425 5 901 8 15001=218386177628356443516119728399122:=hIS.close qT6 Kq
theorem qQk:aaE 75000 24618 2019925433 430295 5 901 9 15001=215260705157066080809957257820606:=hIS.close qT6 Kq
theorem qQl:aaE 75000 24618 2019925433 428165 5 901 10 15001=212135232685775718103794787242090:=hIS.close qT6 Kq
theorem qQm:aaE 75000 24618 2019925433 426035 5 901 11 15001=209009760214485355397632316663574:=hIS.close qT6 Kq
theorem qQn:aaE 75000 24618 2019925433 400473 5 901 12 15001=193195616808270461491229316654258:=hIS.close qT6 Kq
theorem qQo:aaE 75000 24618 2019925433 374911 5 901 13 15001=177381473402055567584826316644942:=hIS.close qT6 Kq
theorem qQp:aaE 75000 24618 2019925433 349348 5 901 14 15001=161566788485473017288392579159976:=hIS.close qT6 Kq
theorem qQq:aaE 75000 24618 2019925433 323786 5 901 15 15001=145752645079258123381989579150660:=hIS.close qT6 Kq
theorem qQr:aaE 75000 24618 2019925433 306745 5 901 17 15001=132580656127661076986808961710978:=hIS.close qT6 Kq
theorem qQs:aaE 75000 24618 2019925433 289704 5 901 19 15001=119408667176064030591628344271296:=hIS.close qT6 Kq
theorem qQt:aaE 75000 24618 2019925433 272662 5 901 21 12984=106244628561792699364224830524596:=hIS.close qT5 Kq
theorem qQu:aaE 75000 24618 2019925433 272662 5 901 25 10907=98595140444998643058061373635956:=hIS.close qT4 Kq
theorem qQv:aaE 75000 24618 2019925433 272662 5 901 29 9403=91512037526551268237188379465892:=hIS.close qUt Kq
theorem qQw:aaE 75000 24618 2019925433 274792 5 901 33 8328=86170221647538851816630591793828:=hIS.close qUs Kq
theorem qQx:aaE 75000 24618 2019925433 280473 5 901 41 6841=77860549081838250703148041242432:=hIS.close qUq Kq
theorem qQy:aaE 75000 24618 2019925433 322189 5 901 49 6576=87131758711792584836079593091504:=hIS.close qUp Kq
theorem qQz:aaE 75000 24618 2019925433 334011 5 901 57 5860=83474365479157694960442072415566:=hIS.close qUm Kq
theorem qQA:aaE 75000 24618 2019925433 339763 5 901 61 5570=81908538805836013171607007183696:=hIS.close qUk Kq
theorem qQB:aaE 75000 24618 2019925433 352544 5 901 65 5424=83377466632168443228755278914984:=hIS.close qUj Kq
theorem qQC:aaE 75000 24618 2019925433 365325 5 901 69 5295=84898657398070543421801539096488:=hIS.close qUh Kq
theorem qQD:aaE 75000 24618 2019925433 377204 5 901 73 5168=86106922293526234266683443438728:=hIS.close qUf Kq
theorem qQE:aaE 75000 24618 2019925433 381793 5 901 75 5091=86198112269271094493790342764298:=hIS.close qUe Kq
theorem qQF:aaE 75000 24618 2019925433 386381 5 901 77 5018=86308046637391207662903638500512:=hIS.close qUc Kq
theorem qQG:aaE 75000 24618 2019925433 390969 5 901 79 4949=86435948041979622617690376914970:=hIS.close qUb Kq
theorem qQH:aaE 75000 24618 2019925433 393262 5 901 80 4916=86505909966411915490119441435924:=hIS.close qUa Kq
theorem qQI:aaE 75000 24618 2019925433 395557 5 901 81 4884=86580733570193553990817427825082:=hIS.close qT9 Kq
theorem qQJ:aaE 75000 24618 2019925433 420070 5 901 91 4617=88106875394966505975417714018804:=hIS.close qT7 Kq
theorem qQK:aaE 75000 24618 2019925433 553504 5 901 1 15001=297756099151100255632624074733584:=hIS.close qT6 Kq
def b46:a9d:=⟨aAv.qSU,qUy,4105,2019925433,901,3000,1165,883,0,770,297756099151100255632624074733584,233863991549338920,249893726340033909094324860⟩
theorem c46:b46.aEg:=⟨qUv,aAv.qKD.dLS,qQK,qUu,by decide+kernel⟩
theorem qQL:aaE 75000 24618 2019925433 529647 5 901 2 15001=282865230921739506728628470707518:=hIS.close qT6 Kq
def b47:a9d:=⟨aAv.qSZ,qUy,4105,2019925433,901,3000,1165,883,0,770,282865230921739506728628470707518,233863991549338920,228339126726131072222595744⟩
theorem c47:b47.aEg:=⟨qUv,aAv.qKI.dLS,qQL,qUu,by decide+kernel⟩
theorem qQM:aaE 75000 24618 2019925433 505789 5 901 3 15001=267973821182011101434602129205802:=hIS.close qT6 Kq
def b48:a9d:=⟨aAv.qS0,qUy,4105,2019925433,901,3000,1165,883,0,770,267973821182011101434602129205802,233863991549338920,206571607664639598147827648⟩
theorem c48:b48.aEg:=⟨qUv,aAv.qKJ.dLS,qQM,qUu,by decide+kernel⟩
theorem qQN:aaE 75000 24618 2019925433 501016 5 901 4 15001=263417136809004899877200510484336:=hIS.close qT6 Kq
def b49:a9d:=⟨aAv.qS1,qUy,4105,2019925433,901,3000,1165,883,0,770,263417136809004899877200510484336,233863991549338920,214631585622798230889974784⟩
theorem c49:b49.aEg:=⟨qUv,aAv.qKK.dLS,qQN,qUu,by decide+kernel⟩
theorem qQO:aaE 75000 24618 2019925433 496245 5 901 5 15001=258861535456734011099860366714170:=hIS.close qT6 Kq
def b50:a9d:=⟨aAv.qS2,qUy,4105,2019925433,901,3000,1165,883,0,770,258861535456734011099860366714170,233863991549338920,202692970681283027992816404⟩
theorem c50:b50.aEg:=⟨qUv,aAv.qKL.dLS,qQO,qUu,by decide+kernel⟩
theorem qQP:aaE 75000 24618 2019925433 491474 5 901 6 15001=254305934104463122322520222944004:=hIS.close qT6 Kq
def b51:a9d:=⟨aAv.qS3,qUy,4105,2019925433,901,3000,1165,883,0,770,254305934104463122322520222944004,233863991549338920,205590457441884770096045400⟩
theorem c51:b51.aEg:=⟨qUv,aAv.qKM.dLS,qQP,qUu,by decide+kernel⟩
theorem qQR:aaE 75000 24618 2019925433 486702 5 901 7 15001=249749791241824577155149341698188:=hIS.close qT6 Kq
def b52:a9d:=⟨aAv.qS4,qUy,4105,2019925433,901,3000,1165,883,0,770,249749791241824577155149341698188,233863991549338920,206939451381993094451859216⟩
theorem c52:b52.aEg:=⟨qUv,aAv.qKN.dLS,qQR,qUu,by decide+kernel⟩
theorem qQS:aaE 75000 24618 2019925433 484316 5 901 8 15001=246485692116414178601118077353272:=hIS.close qT6 Kq
def b53:a9d:=⟨aAv.qS5,qUy,4105,2019925433,901,3000,1165,883,0,770,246485692116414178601118077353272,233863991549338920,210391960766662985869255536⟩
theorem c53:b53.aEg:=⟨qUv,aAv.qKO.dLS,qQS,qUu,by decide+kernel⟩
theorem qQT:aaE 75000 24618 2019925433 481930 5 901 9 15001=243221592991003780047086813008356:=hIS.close qT6 Kq
def b54:a9d:=⟨aAv.qS6,qUy,4105,2019925433,901,3000,1165,883,0,770,243221592991003780047086813008356,233863991549338920,219773742442376816698195968⟩
theorem c54:b54.aEg:=⟨qUv,aAv.qKP.dLS,qQT,qUu,by decide+kernel⟩
theorem qQU:aaE 75000 24618 2019925433 428165 5 901 10 15001=212135232685775718103794787242090:=hIS.close qT6 Kq
def b55:a9d:=⟨aAv.qS7,qUy,4105,2019925433,901,3000,1165,883,0,770,212135232685775718103794787242090,233863991549338920,162482430017249985833680896⟩
theorem c55:b55.aEg:=⟨qUv,aAv.qKQ.dLS,qQU,qUu,by decide+kernel⟩
theorem qQV:aaE 75000 24618 2019925433 426035 5 901 11 15001=209009760214485355397632316663574:=hIS.close qT6 Kq
def b56:a9d:=⟨aAv.qTa,qUy,4105,2019925433,901,3000,1165,883,0,770,209009760214485355397632316663574,233863991549338920,165821600641881330012378240⟩
theorem c56:b56.aEg:=⟨qUv,aAv.qKT.dLS,qQV,qUu,by decide+kernel⟩
theorem qQW:aaE 75000 24618 2019925433 400473 5 901 12 15001=193195616808270461491229316654258:=hIS.close qT6 Kq
def b57:a9d:=⟨aAv.qTl,qUy,4105,2019925433,901,3000,1165,883,0,770,193195616808270461491229316654258,233863991549338920,146650153745237753529205248⟩
theorem c57:b57.aEg:=⟨qUv,aAv.qK4.dLS,qQW,qUu,by decide+kernel⟩
theorem qQX:aaE 75000 24618 2019925433 374911 5 901 13 15001=177381473402055567584826316644942:=hIS.close qT6 Kq
def b58:a9d:=⟨aAv.qTw,qUy,4105,2019925433,901,3000,1165,883,0,770,177381473402055567584826316644942,233863991549338920,134646974410497742002551280⟩
theorem c58:b58.aEg:=⟨qUv,aAv.qLf.dLS,qQX,qUu,by decide+kernel⟩
theorem qQY:aaE 75000 24618 2019925433 391270 5 901 14 15001=184267986118364200156969033359276:=hIS.close qT6 Kq
def b59:a9d:=⟨aAv.qTH,qUy,4105,2019925433,901,3000,1165,883,0,770,184267986118364200156969033359276,233863991549338920,166806965979256346930697984⟩
theorem c59:b59.aEg:=⟨qUv,aAv.qLq.dLS,qQY,qUu,by decide+kernel⟩
theorem qQZ:aaE 75000 24618 2019925433 362640 5 901 15 15001=166792488904179501636263458055760:=hIS.close qT6 Kq
def b60:a9d:=⟨aAv.qTK,qUy,4105,2019925433,901,3000,1165,883,0,770,166792488904179501636263458055760,233863991549338920,153630110438390160444479488⟩
theorem c60:b60.aEg:=⟨qUv,aAv.qLt.dLS,qQZ,qUu,by decide+kernel⟩
theorem qQ0:aaE 75000 24618 2019925433 343554 5 901 17 15001=152513111250725137628224702911828:=hIS.close qT6 Kq
def b61:a9d:=⟨aAv.qTL,qUy,4105,2019925433,901,3000,1165,883,0,770,152513111250725137628224702911828,233863991549338920,149472559775658588494440960⟩
theorem c61:b61.aEg:=⟨qUv,aAv.qLu.dLS,qQ0,qUu,by decide+kernel⟩
theorem qQ1:aaE 75000 24618 2019925433 324468 5 901 19 15001=138233733597270773620185947767896:=hIS.close qT6 Kq
def b62:a9d:=⟨aAv.qTM,qUy,4105,2019925433,901,3000,1165,883,0,770,138233733597270773620185947767896,233863991549338920,149276017734222795804719200⟩
theorem c62:b62.aEg:=⟨qUv,aAv.qLv.dLS,qQ1,qUu,by decide+kernel⟩
theorem qQ2:aaE 75000 24618 2019925433 272662 5 901 21 12984=106244628561792699364224830524596:=hIS.close qT5 Kq
def b63:a9d:=⟨aAv.qTN,qUy,4105,2019925433,901,3000,1165,883,0,770,106244628561792699364224830524596,233863991549338920,105470004161546153139509376⟩
theorem c63:b63.aEg:=⟨qUv,aAv.qLw.dLS,qQ2,qUu,by decide+kernel⟩
theorem qQ3:aaE 75000 24618 2019925433 272662 5 901 25 10907=98595140444998643058061373635956:=hIS.close qT4 Kq
def b64:a9d:=⟨aAv.qTO,qUy,4105,2019925433,901,3000,1165,883,0,770,98595140444998643058061373635956,233863991549338920,123545565644718257124884608⟩
theorem c64:b64.aEg:=⟨qUv,aAv.qLx.dLS,qQ3,qUu,by decide+kernel⟩
theorem qQ4:aaE 75000 24618 2019925433 272662 5 901 29 9403=91512037526551268237188379465892:=hIS.close qUt Kq
def b65:a9d:=⟨aAv.qTP,qUy,4105,2019925433,901,3000,1165,883,0,770,91512037526551268237188379465892,233863991549338920,125392691172375159094490112⟩
theorem c65:b65.aEg:=⟨qUv,aAv.qLy.dLS,qQ4,qUu,by decide+kernel⟩
theorem qQ5:aaE 75000 24618 2019925433 263800 5 901 33 7994=80749891205207067737742440454324:=hIS.close qUr Kq
def b66:a9d:=⟨aAv.qTQ,qUy,4105,2019925433,901,3000,1165,883,0,770,80749891205207067737742440454324,233863991549338920,125631451723608130957880832⟩
theorem c66:b66.aEg:=⟨qUv,aAv.qLz.dLS,qQ5,qUu,by decide+kernel⟩
theorem qQ6:aaE 75000 24618 2019925433 269254 5 901 41 6568=72756197222918848591108430128764:=hIS.close qUo Kq
def b67:a9d:=⟨aAv.qTR,qUy,4105,2019925433,901,3000,1165,883,0,770,72756197222918848591108430128764,233863991549338920,150979434218248961428088832⟩
theorem c67:b67.aEg:=⟨qUv,aAv.qLA.dLS,qQ6,qUu,by decide+kernel⟩
theorem qQ7:aaE 75000 24618 2019925433 309301 5 901 49 6313=81377294934695771714063115743232:=hIS.close qUn Kq
def b68:a9d:=⟨aAv.qTS,qUy,4105,2019925433,901,3000,1165,883,0,770,81377294934695771714063115743232,233863991549338920,167855005389833858839026240⟩
theorem c68:b68.aEg:=⟨qUv,aAv.qLB.dLS,qQ7,qUu,by decide+kernel⟩
theorem qQ8:aaE 75000 24618 2019925433 320651 5 901 57 5626=77852028430080941056324858114776:=hIS.close qUl Kq
def b69:a9d:=⟨aAv.qTT,qUy,4105,2019925433,901,3000,1165,883,0,770,77852028430080941056324858114776,233863991549338920,200512192087328566742546688⟩
theorem c69:b69.aEg:=⟨qUv,aAv.qLC.dLS,qQ8,qUu,by decide+kernel⟩
theorem qQ9:aaE 75000 24618 2019925433 326172 5 901 61 5348=76347283511883526698838561545420:=hIS.close qUi Kq
def b70:a9d:=⟨aAv.qTU,qUy,4105,2019925433,901,3000,1165,883,0,770,76347283511883526698838561545420,233863991549338920,206972281795835816342537728⟩
theorem c70:b70.aEg:=⟨qUv,aAv.qLD.dLS,qQ9,qUu,by decide+kernel⟩
theorem qRa:aaE 75000 24618 2019925433 338442 5 901 65 5207=77693932761004995740705672887056:=hIS.close qUg Kq
def b71:a9d:=⟨aAv.qTV,qUy,4105,2019925433,901,3000,1165,883,0,770,77693932761004995740705672887056,233863991549338920,212785521047131661963755520⟩
theorem c71:b71.aEg:=⟨qUv,aAv.qLE.dLS,qRa,qUu,by decide+kernel⟩
theorem qRb:aaE 75000 24618 2019925433 350712 5 901 69 5083=79091103785377422441972275494488:=hIS.close qUd Kq
def b72:a9d:=⟨aAv.qTW,qUy,4105,2019925433,901,3000,1165,883,0,770,79091103785377422441972275494488,233863991549338920,210745867970499005659706880⟩
theorem c72:b72.aEg:=⟨qUv,aAv.qLF.dLS,qRb,qUu,by decide+kernel⟩
theorem qRc:aaE 75000 24618 2019925433 377204 5 901 73 5168=86106922293526234266683443438728:=hIS.close qUf Kq
def b73:a9d:=⟨aAv.qTX,qUy,4105,2019925433,901,3000,1165,883,0,770,86106922293526234266683443438728,233863991549338920,278197233382340807536230400⟩
theorem c73:b73.aEg:=⟨qUv,aAv.qLG.dLS,qRc,qUu,by decide+kernel⟩
theorem qRd:aaE 75000 24618 2019925433 381793 5 901 75 5091=86198112269271094493790342764298:=hIS.close qUe Kq
def b74:a9d:=⟨aAv.qTY,qUy,4105,2019925433,901,3000,1165,883,0,770,86198112269271094493790342764298,233863991549338920,278234245256696370247504128⟩
theorem c74:b74.aEg:=⟨qUv,aAv.qLH.dLS,qRd,qUu,by decide+kernel⟩
theorem qRe:aaE 75000 24618 2019925433 386381 5 901 77 5018=86308046637391207662903638500512:=hIS.close qUc Kq
def b75:a9d:=⟨aAv.qTZ,qUy,4105,2019925433,901,3000,1165,883,0,770,86308046637391207662903638500512,233863991549338920,271836659318818333106188800⟩
theorem c75:b75.aEg:=⟨qUv,aAv.qLI.dLS,qRe,qUu,by decide+kernel⟩
theorem qRf:aaE 75000 24618 2019925433 390969 5 901 79 4949=86435948041979622617690376914970:=hIS.close qUb Kq
def b76:a9d:=⟨aAv.qT0,qUy,4105,2019925433,901,3000,1165,883,0,770,86435948041979622617690376914970,233863991549338920,274078159391633931603059264⟩
theorem c76:b76.aEg:=⟨qUv,aAv.qLJ.dLS,qRf,qUu,by decide+kernel⟩
theorem qRg:aaE 75000 24618 2019925433 393262 5 901 80 4916=86505909966411915490119441435924:=hIS.close qUa Kq
def b77:a9d:=⟨aAv.qT1,qUy,4105,2019925433,901,3000,1165,883,0,770,86505909966411915490119441435924,233863991549338920,270155901673323785404454400⟩
theorem c77:b77.aEg:=⟨qUv,aAv.qLK.dLS,qRg,qUu,by decide+kernel⟩
theorem qRh:aaE 75000 24618 2019925433 379735 5 901 81 4689=80591717521466082157778066854944:=hIS.close qT8 Kq
def b78:a9d:=⟨aAv.qT2,qUy,4105,2019925433,901,3000,1165,883,0,980,80591717521466082157778066854944,233863991549338920,250780094525614085247766528⟩
theorem c78:b78.aEg:=⟨qUv,aAv.qLL.dLS,qRh,qUu,by decide+kernel⟩
theorem qRi:aaE 75000 24618 2019925433 420070 5 901 91 4617=88106875394966505975417714018804:=hIS.close qT7 Kq
def b79:a9d:=⟨aAv.qT3,qUy,4105,2019925433,901,3000,1165,883,0,980,88106875394966505975417714018804,233863991549338920,323158106770356162721898496⟩
theorem c79:b79.aEg:=⟨qUv,aAv.qLM.dLS,qRi,qUu,by decide+kernel⟩
theorem kDI:dQB 1165 1336 883 0 770 980 901 3000:=
 ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c46) (Row.single c47)) (Row.extend 3 (Row.single c48) (Row.single c49))) (Row.extend 6 (Row.extend 5 (Row.single c50) (Row.single c51)) (Row.extend 7 (Row.single c52) (Row.single c53)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c54) (Row.single c55)) (Row.extend 11 (Row.single c56) (Row.single c57))) (Row.extend 14 (Row.extend 13 (Row.single c58) (Row.single c59)) (Row.extend 16 (Row.single c60) (Row.single c61))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c62) (Row.single c63)) (Row.extend 28 (Row.single c64) (Row.single c65))) (Row.extend 48 (Row.extend 40 (Row.single c66) (Row.single c67)) (Row.extend 56 (Row.single c68) (Row.single c69)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c70) (Row.single c71)) (Row.extend 72 (Row.single c72) (Row.single c73))) (Row.extend 78 (Row.extend 76 (Row.single c74) (Row.single c75)) (Row.extend 79 (Row.single c76) (Row.single c77)))))),
  (Row.extend 90 (Row.single c78) (Row.single c79))⟩
def qLN:a9d:=⟨aAv.qRj,qUy,4105,2019925433,901,3000,970,820,21,830,265642368307605701249768818785984,233863991549338920,201649852165598840460307600⟩
theorem qN0:qLN.aEg:=⟨qUv,aAv.qI4.dLS,qQc,qUu,by decide+kernel⟩
def qLO:a9d:=⟨aAv.qRk,qUy,4105,2019925433,901,3000,970,820,21,830,252135600577974685264338202521318,233863991549338920,180452005246825976839708176⟩
theorem qN1:qLO.aEg:=⟨qUv,aAv.qI5.dLS,qQd,qUu,by decide+kernel⟩
def qLP:a9d:=⟨aAv.qRl,qUy,4105,2019925433,901,3000,970,820,21,830,238628291337976012888876848781002,233863991549338920,164721911643610662037622440⟩
theorem qN2:qLP.aEg:=⟨qUv,aAv.qI6.dLS,qQe,qUu,by decide+kernel⟩
def qLQ:a9d:=⟨aAv.qRm,qUy,4105,2019925433,901,3000,970,820,21,830,234348860273209883027212817592336,233863991549338920,166852831964187800220474880⟩
theorem qN3:qLQ.aEg:=⟨qUv,aAv.qI7.dLS,qQf,qUu,by decide+kernel⟩
def qLR:a9d:=⟨aAv.qRn,qUy,4105,2019925433,901,3000,970,820,21,830,230069970718811409555579523879320,233863991549338920,159376482747287960993426304⟩
theorem qN4:qLR.aEg:=⟨qUv,aAv.qI8.dLS,qQg,qUu,by decide+kernel⟩
def qLS:a9d:=⟨aAv.qRo,qUy,4105,2019925433,901,3000,970,820,21,830,225791081164412936083946230166304,233863991549338920,156721991839773871833581568⟩
theorem qN5:qLS.aEg:=⟨qUv,aAv.qI9.dLS,qQh,qUu,by decide+kernel⟩
def qLT:a9d:=⟨aAv.qRp,qUy,4105,2019925433,901,3000,970,820,21,830,221511650099646806222282198977638,233863991549338920,154096843920640226907725424⟩
theorem qN6:qLT.aEg:=⟨qUv,aAv.qJa.dLS,qQi,qUu,by decide+kernel⟩
def qLU:a9d:=⟨aAv.qRq,qUy,4105,2019925433,901,3000,970,820,21,830,218386177628356443516119728399122,233863991549338920,147877177874054782626700032⟩
theorem qN7:qLU.aEg:=⟨qUv,aAv.qJb.dLS,qQj,qUu,by decide+kernel⟩
def qLV:a9d:=⟨aAv.qRr,qUy,4105,2019925433,901,3000,970,820,21,830,215260705157066080809957257820606,233863991549338920,156263787353882981089817568⟩
theorem qN8:qLV.aEg:=⟨qUv,aAv.qJc.dLS,qQk,qUu,by decide+kernel⟩
def qLW:a9d:=⟨aAv.qRs,qUy,4105,2019925433,901,3000,970,820,21,830,212135232685775718103794787242090,233863991549338920,161059181560324013077526016⟩
theorem qN9:qLW.aEg:=⟨qUv,aAv.qJd.dLS,qQl,qUu,by decide+kernel⟩
def qLX:a9d:=⟨aAv.qRt,qUy,4105,2019925433,901,3000,970,820,21,830,209009760214485355397632316663574,233863991549338920,169957562983977796293468928⟩
theorem qOa:qLX.aEg:=⟨qUv,aAv.qJe.dLS,qQm,qUu,by decide+kernel⟩
def qLY:a9d:=⟨aAv.qRu,qUy,4105,2019925433,901,3000,970,820,21,830,193195616808270461491229316654258,233863991549338920,152018522767644589107084032⟩
theorem qOb:qLY.aEg:=⟨qUv,aAv.qJf.dLS,qQn,qUu,by decide+kernel⟩
def qLZ:a9d:=⟨aAv.qRv,qUy,4105,2019925433,901,3000,970,820,21,830,177381473402055567584826316644942,233863991549338920,139025386231380592315490016⟩
theorem qOc:qLZ.aEg:=⟨qUv,aAv.qJg.dLS,qQo,qUu,by decide+kernel⟩
def qL0:a9d:=⟨aAv.qRw,qUy,4105,2019925433,901,3000,970,820,21,830,161566788485473017288392579159976,233863991549338920,119999939584786472172156928⟩
theorem qOd:qL0.aEg:=⟨qUv,aAv.qJh.dLS,qQp,qUu,by decide+kernel⟩
def qL1:a9d:=⟨aAv.qRx,qUy,4105,2019925433,901,3000,970,820,21,830,145752645079258123381989579150660,233863991549338920,105006011064670430053032960⟩
theorem qOe:qL1.aEg:=⟨qUv,aAv.qJi.dLS,qQq,qUu,by decide+kernel⟩
def qL2:a9d:=⟨aAv.qRy,qUy,4105,2019925433,901,3000,970,820,21,830,132580656127661076986808961710978,233863991549338920,103101996557226219118408128⟩
theorem qOf:qL2.aEg:=⟨qUv,aAv.qJj.dLS,qQr,qUu,by decide+kernel⟩
def qL3:a9d:=⟨aAv.qRz,qUy,4105,2019925433,901,3000,970,820,21,830,119408667176064030591628344271296,233863991549338920,109268169364801222340445440⟩
theorem qOg:qL3.aEg:=⟨qUv,aAv.qJk.dLS,qQs,qUu,by decide+kernel⟩
def qL4:a9d:=⟨aAv.qRA,qUy,4105,2019925433,901,3000,970,820,21,830,106244628561792699364224830524596,233863991549338920,103570924145839497729567360⟩
theorem qOh:qL4.aEg:=⟨qUv,aAv.qJl.dLS,qQt,qUu,by decide+kernel⟩
def qL5:a9d:=⟨aAv.qRB,qUy,4105,2019925433,901,3000,970,820,21,830,98595140444998643058061373635956,233863991549338920,103385794317221670001109400⟩
theorem qOi:qL5.aEg:=⟨qUv,aAv.qJm.dLS,qQu,qUu,by decide+kernel⟩
def qL6:a9d:=⟨aAv.qRC,qUy,4105,2019925433,901,3000,970,820,21,830,91512037526551268237188379465892,233863991549338920,118938999355098632696079840⟩
theorem qOj:qL6.aEg:=⟨qUv,aAv.qJn.dLS,qQv,qUu,by decide+kernel⟩
def qL7:a9d:=⟨aAv.qRD,qUy,4105,2019925433,901,3000,970,820,21,830,86170221647538851816630591793828,233863991549338920,150105458258798063009172480⟩
theorem qOk:qL7.aEg:=⟨qUv,aAv.qJo.dLS,qQw,qUu,by decide+kernel⟩
def qL8:a9d:=⟨aAv.qRE,qUy,4105,2019925433,901,3000,970,820,21,830,77860549081838250703148041242432,233863991549338920,175156455106743650409365184⟩
theorem qOl:qL8.aEg:=⟨qUv,aAv.qJp.dLS,qQx,qUu,by decide+kernel⟩
def qL9:a9d:=⟨aAv.qRF,qUy,4105,2019925433,901,3000,970,820,21,830,87131758711792584836079593091504,233863991549338920,194650330888758044850456192⟩
theorem qOm:qL9.aEg:=⟨qUv,aAv.qJq.dLS,qQy,qUu,by decide+kernel⟩
def qMa:a9d:=⟨aAv.qRG,qUy,4105,2019925433,901,3000,970,820,21,830,83474365479157694960442072415566,233863991549338920,173147450258762852917144576⟩
theorem qOn:qMa.aEg:=⟨qUv,aAv.qJr.dLS,qQz,qUu,by decide+kernel⟩
def qMb:a9d:=⟨aAv.qRH,qUy,4105,2019925433,901,3000,970,820,21,830,81908538805836013171607007183696,233863991549338920,245095261026017292327890432⟩
theorem qOo:qMb.aEg:=⟨qUv,aAv.qJs.dLS,qQA,qUu,by decide+kernel⟩
def qMc:a9d:=⟨aAv.qRI,qUy,4105,2019925433,901,3000,970,820,21,830,83377466632168443228755278914984,233863991549338920,251148176701613660805529600⟩
theorem qOp:qMc.aEg:=⟨qUv,aAv.qJt.dLS,qQB,qUu,by decide+kernel⟩
def qMd:a9d:=⟨aAv.qRJ,qUy,4105,2019925433,901,3000,970,820,21,830,84898657398070543421801539096488,233863991549338920,248724957431867185100602368⟩
theorem qOq:qMd.aEg:=⟨qUv,aAv.qJu.dLS,qQC,qUu,by decide+kernel⟩
def qMe:a9d:=⟨aAv.qRK,qUy,4105,2019925433,901,3000,970,820,21,830,86106922293526234266683443438728,233863991549338920,257052713247691445507635200⟩
theorem qOr:qMe.aEg:=⟨qUv,aAv.qJv.dLS,qQD,qUu,by decide+kernel⟩
def qMf:a9d:=⟨aAv.qRL,qUy,4105,2019925433,901,3000,970,820,21,830,86198112269271094493790342764298,233863991549338920,252723441203348640733443072⟩
theorem qOs:qMf.aEg:=⟨qUv,aAv.qJw.dLS,qQE,qUu,by decide+kernel⟩
def qMg:a9d:=⟨aAv.qRM,qUy,4105,2019925433,901,3000,970,820,21,830,86308046637391207662903638500512,233863991549338920,249019746373850783349879296⟩
theorem qOt:qMg.aEg:=⟨qUv,aAv.qJx.dLS,qQF,qUu,by decide+kernel⟩
def qMh:a9d:=⟨aAv.qRN,qUy,4105,2019925433,901,3000,970,820,21,830,86435948041979622617690376914970,233863991549338920,248136780857269082905369600⟩
theorem qOu:qMh.aEg:=⟨qUv,aAv.qJy.dLS,qQG,qUu,by decide+kernel⟩
def qMi:a9d:=⟨aAv.qRO,qUy,4105,2019925433,901,3000,970,820,21,830,86505909966411915490119441435924,233863991549338920,242411911359564741598189568⟩
theorem qOv:qMi.aEg:=⟨qUv,aAv.qJz.dLS,qQH,qUu,by decide+kernel⟩
def qMj:a9d:=⟨aAv.qRP,qUy,4105,2019925433,901,3000,970,820,21,1050,86580733570193553990817427825082,233863991549338920,268891974062541267870250368⟩
theorem qOw:qMj.aEg:=⟨qUv,aAv.qJA.dLS,qQI,qUu,by decide+kernel⟩
def qMk:a9d:=⟨aAv.qRQ,qUy,4105,2019925433,901,3000,970,820,21,1050,88106875394966505975417714018804,233863991549338920,269246459110367362310517760⟩
theorem qOx:qMk.aEg:=⟨qUv,aAv.qJB.dLS,qQJ,qUu,by decide+kernel⟩
theorem kDJ:dQB 970 1336 820 21 830 1050 901 3000:=
 ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single qN0) (Row.single qN1)) (Row.extend 3 (Row.single qN2) (Row.single qN3))) (Row.extend 6 (Row.extend 5 (Row.single qN4) (Row.single qN5)) (Row.extend 7 (Row.single qN6) (Row.single qN7)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single qN8) (Row.single qN9)) (Row.extend 11 (Row.single qOa) (Row.single qOb))) (Row.extend 14 (Row.extend 13 (Row.single qOc) (Row.single qOd)) (Row.extend 16 (Row.single qOe) (Row.single qOf))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single qOg) (Row.single qOh)) (Row.extend 28 (Row.single qOi) (Row.single qOj))) (Row.extend 48 (Row.extend 40 (Row.single qOk) (Row.single qOl)) (Row.extend 56 (Row.single qOm) (Row.single qOn)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single qOo) (Row.single qOp)) (Row.extend 72 (Row.single qOq) (Row.single qOr))) (Row.extend 78 (Row.extend 76 (Row.single qOs) (Row.single qOt)) (Row.extend 79 (Row.single qOu) (Row.single qOv)))))),
  (Row.extend 90 (Row.single qOw) (Row.single qOx))⟩
def qMl:a9d:=⟨aAv.qRR,qUy,4105,2019925433,901,3000,970,0,50,830,265642368307605701249768818785984,233863991549338920,214002196019566332537003712⟩
theorem qOy:qMl.aEg:=⟨qUv,aAv.qJC.dLS,qQc,qUu,by decide+kernel⟩
def qMm:a9d:=⟨aAv.qRS,qUy,4105,2019925433,901,3000,970,0,50,830,252135600577974685264338202521318,233863991549338920,191689871795145901194435392⟩
theorem qOz:qMm.aEg:=⟨qUv,aAv.qJD.dLS,qQd,qUu,by decide+kernel⟩
def qMn:a9d:=⟨aAv.qRT,qUy,4105,2019925433,901,3000,970,0,50,830,238628291337976012888876848781002,233863991549338920,174676480807271565830952792⟩
theorem qOA:qMn.aEg:=⟨qUv,aAv.qJE.dLS,qQe,qUu,by decide+kernel⟩
def qMo:a9d:=⟨aAv.qRU,qUy,4105,2019925433,901,3000,970,0,50,830,234348860273209883027212817592336,233863991549338920,174897757334122505263387840⟩
theorem qOB:qMo.aEg:=⟨qUv,aAv.qJF.dLS,qQf,qUu,by decide+kernel⟩
def qMp:a9d:=⟨aAv.qRV,qUy,4105,2019925433,901,3000,970,0,50,830,230069970718811409555579523879320,233863991549338920,168412543136392863927941336⟩
theorem qOC:qMp.aEg:=⟨qUv,aAv.qJG.dLS,qQg,qUu,by decide+kernel⟩
def qMq:a9d:=⟨aAv.qRW,qUy,4105,2019925433,901,3000,970,0,50,830,225791081164412936083946230166304,233863991549338920,162386342147609686790746182⟩
theorem qOD:qMq.aEg:=⟨qUv,aAv.qJH.dLS,qQh,qUu,by decide+kernel⟩
def qMr:a9d:=⟨aAv.qRX,qUy,4105,2019925433,901,3000,970,0,50,830,221511650099646806222282198977638,233863991549338920,159604486499506305783596148⟩
theorem qOE:qMr.aEg:=⟨qUv,aAv.qJI.dLS,qQi,qUu,by decide+kernel⟩
def qMs:a9d:=⟨aAv.qRY,qUy,4105,2019925433,901,3000,970,0,50,830,218386177628356443516119728399122,233863991549338920,166534650241920982033656318⟩
theorem qOF:qMs.aEg:=⟨qUv,aAv.qJJ.dLS,qQj,qUu,by decide+kernel⟩
def qMt:a9d:=⟨aAv.qRZ,qUy,4105,2019925433,901,3000,970,0,50,830,215260705157066080809957257820606,233863991549338920,171915249501132891705018450⟩
theorem qOG:qMt.aEg:=⟨qUv,aAv.qJK.dLS,qQk,qUu,by decide+kernel⟩
def qMu:a9d:=⟨aAv.qR0,qUy,4105,2019925433,901,3000,970,0,50,830,212135232685775718103794787242090,233863991549338920,178936905511347229864899000⟩
theorem qOH:qMu.aEg:=⟨qUv,aAv.qJL.dLS,qQl,qUu,by decide+kernel⟩
def qMv:a9d:=⟨aAv.qR1,qUy,4105,2019925433,901,3000,970,0,50,830,209009760214485355397632316663574,233863991549338920,185760507807261251766006831⟩
theorem qOI:qMv.aEg:=⟨qUv,aAv.qJM.dLS,qQm,qUu,by decide+kernel⟩
def qMw:a9d:=⟨aAv.qR2,qUy,4105,2019925433,901,3000,970,0,50,830,193195616808270461491229316654258,233863991549338920,165506207456404799699219460⟩
theorem qOJ:qMw.aEg:=⟨qUv,aAv.qJN.dLS,qQn,qUu,by decide+kernel⟩
def qMx:a9d:=⟨aAv.qR3,qUy,4105,2019925433,901,3000,970,0,50,830,177381473402055567584826316644942,233863991549338920,151539206826050524527382480⟩
theorem qOK:qMx.aEg:=⟨qUv,aAv.qJO.dLS,qQo,qUu,by decide+kernel⟩
def qMy:a9d:=⟨aAv.qR4,qUy,4105,2019925433,901,3000,970,0,50,830,161566788485473017288392579159976,233863991549338920,133464227092855024688125184⟩
theorem qOL:qMy.aEg:=⟨qUv,aAv.qJP.dLS,qQp,qUu,by decide+kernel⟩
def qMz:a9d:=⟨aAv.qR5,qUy,4105,2019925433,901,3000,970,0,50,830,145752645079258123381989579150660,233863991549338920,116551321711586298187476180⟩
theorem qOM:qMz.aEg:=⟨qUv,aAv.qJQ.dLS,qQq,qUu,by decide+kernel⟩
def qMA:a9d:=⟨aAv.qR6,qUy,4105,2019925433,901,3000,970,0,50,830,132580656127661076986808961710978,233863991549338920,111435810430889736260176200⟩
theorem qON:qMA.aEg:=⟨qUv,aAv.qJR.dLS,qQr,qUu,by decide+kernel⟩
def qMB:a9d:=⟨aAv.qR7,qUy,4105,2019925433,901,3000,970,0,50,830,119408667176064030591628344271296,233863991549338920,112685407758476335094101560⟩
theorem qOO:qMB.aEg:=⟨qUv,aAv.qJS.dLS,qQs,qUu,by decide+kernel⟩
def qMC:a9d:=⟨aAv.qR8,qUy,4105,2019925433,901,3000,970,0,50,830,106244628561792699364224830524596,233863991549338920,106931080862348161632076240⟩
theorem qOP:qMC.aEg:=⟨qUv,aAv.qJT.dLS,qQt,qUu,by decide+kernel⟩
def qMD:a9d:=⟨aAv.qR9,qUy,4105,2019925433,901,3000,970,0,50,830,98595140444998643058061373635956,233863991549338920,117115114339588806301657792⟩
theorem qOQ:qMD.aEg:=⟨qUv,aAv.qJU.dLS,qQu,qUu,by decide+kernel⟩
def qME:a9d:=⟨aAv.qSa,qUy,4105,2019925433,901,3000,970,0,50,830,91512037526551268237188379465892,233863991549338920,130823933860326447184063776⟩
theorem qOR:qME.aEg:=⟨qUv,aAv.qJV.dLS,qQv,qUu,by decide+kernel⟩
def qMF:a9d:=⟨aAv.qSb,qUy,4105,2019925433,901,3000,970,0,50,830,86170221647538851816630591793828,233863991549338920,130963218742733669584253440⟩
theorem qOS:qMF.aEg:=⟨qUv,aAv.qJW.dLS,qQw,qUu,by decide+kernel⟩
def qMG:a9d:=⟨aAv.qSc,qUy,4105,2019925433,901,3000,970,0,50,830,77860549081838250703148041242432,233863991549338920,148276103995101749480902656⟩
theorem qOT:qMG.aEg:=⟨qUv,aAv.qJX.dLS,qQx,qUu,by decide+kernel⟩
def qMH:a9d:=⟨aAv.qSd,qUy,4105,2019925433,901,3000,970,0,50,830,87131758711792584836079593091504,233863991549338920,162666171685702458881547648⟩
theorem qOU:qMH.aEg:=⟨qUv,aAv.qJY.dLS,qQy,qUu,by decide+kernel⟩
def qMI:a9d:=⟨aAv.qSe,qUy,4105,2019925433,901,3000,970,0,50,830,83474365479157694960442072415566,233863991549338920,183601198124788657550893056⟩
theorem qOV:qMI.aEg:=⟨qUv,aAv.qJZ.dLS,qQz,qUu,by decide+kernel⟩
def qMJ:a9d:=⟨aAv.qSf,qUy,4105,2019925433,901,3000,970,0,50,830,81908538805836013171607007183696,233863991549338920,191441062344769068800542720⟩
theorem qOW:qMJ.aEg:=⟨qUv,aAv.qJ0.dLS,qQA,qUu,by decide+kernel⟩
def qMK:a9d:=⟨aAv.qSg,qUy,4105,2019925433,901,3000,970,0,50,830,83377466632168443228755278914984,233863991549338920,253816256624084673428830464⟩
theorem qOX:qMK.aEg:=⟨qUv,aAv.qJ1.dLS,qQB,qUu,by decide+kernel⟩
def qML:a9d:=⟨aAv.qSh,qUy,4105,2019925433,901,3000,970,0,50,830,84898657398070543421801539096488,233863991549338920,265623338281483427682453312⟩
theorem qOY:qML.aEg:=⟨qUv,aAv.qJ2.dLS,qQC,qUu,by decide+kernel⟩
def qMM:a9d:=⟨aAv.qSi,qUy,4105,2019925433,901,3000,970,0,50,830,86106922293526234266683443438728,233863991549338920,259305198536535612000878592⟩
theorem qOZ:qMM.aEg:=⟨qUv,aAv.qJ3.dLS,qQD,qUu,by decide+kernel⟩
def qMN:a9d:=⟨aAv.qSj,qUy,4105,2019925433,901,3000,970,0,50,830,86198112269271094493790342764298,233863991549338920,269939641021038936176627136⟩
theorem qO0:qMN.aEg:=⟨qUv,aAv.qJ4.dLS,qQE,qUu,by decide+kernel⟩
def qMO:a9d:=⟨aAv.qSk,qUy,4105,2019925433,901,3000,970,0,50,830,86308046637391207662903638500512,233863991549338920,267091324206243243316515840⟩
theorem qO1:qMO.aEg:=⟨qUv,aAv.qJ5.dLS,qQF,qUu,by decide+kernel⟩
def qMP:a9d:=⟨aAv.qSl,qUy,4105,2019925433,901,3000,970,0,50,830,86435948041979622617690376914970,233863991549338920,265195483880555701692421760⟩
theorem qO2:qMP.aEg:=⟨qUv,aAv.qJ6.dLS,qQG,qUu,by decide+kernel⟩
def qMQ:a9d:=⟨aAv.qSm,qUy,4105,2019925433,901,3000,970,0,50,830,86505909966411915490119441435924,233863991549338920,260446469798635555701437440⟩
theorem qO3:qMQ.aEg:=⟨qUv,aAv.qJ7.dLS,qQH,qUu,by decide+kernel⟩
def qMR:a9d:=⟨aAv.qSn,qUy,4105,2019925433,901,3000,970,0,50,1050,86580733570193553990817427825082,233863991549338920,199602253886698825262876352⟩
theorem qO4:qMR.aEg:=⟨qUv,aAv.na1.dLS,qQI,qUu,by decide+kernel⟩
def qMS:a9d:=⟨aAv.qSo,qUy,4105,2019925433,901,3000,970,0,50,1050,88106875394966505975417714018804,233863991549338920,292503617859042920535990400⟩
theorem qO5:qMS.aEg:=⟨qUv,aAv.qJ8.dLS,qQJ,qUu,by decide+kernel⟩
theorem kDK:dQB 970 1336 0 50 830 1050 901 3000:=
 ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single qOy) (Row.single qOz)) (Row.extend 3 (Row.single qOA) (Row.single qOB))) (Row.extend 6 (Row.extend 5 (Row.single qOC) (Row.single qOD)) (Row.extend 7 (Row.single qOE) (Row.single qOF)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single qOG) (Row.single qOH)) (Row.extend 11 (Row.single qOI) (Row.single qOJ))) (Row.extend 14 (Row.extend 13 (Row.single qOK) (Row.single qOL)) (Row.extend 16 (Row.single qOM) (Row.single qON))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single qOO) (Row.single qOP)) (Row.extend 28 (Row.single qOQ) (Row.single qOR))) (Row.extend 48 (Row.extend 40 (Row.single qOS) (Row.single qOT)) (Row.extend 56 (Row.single qOU) (Row.single qOV)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single qOW) (Row.single qOX)) (Row.extend 72 (Row.single qOY) (Row.single qOZ))) (Row.extend 78 (Row.extend 76 (Row.single qO0) (Row.single qO1)) (Row.extend 79 (Row.single qO2) (Row.single qO3)))))),
  (Row.extend 90 (Row.single qO4) (Row.single qO5))⟩
def qMT:a9d:=⟨aAv.qSp,qUz,4079,2019925433,901,3000,1000,0,0,830,265642368307605701249768818785984,233863991549338920,293143942133725798417367040⟩
theorem qO6:qMT.aEg:=⟨qUw,aAv.qJ9.dLS,qQc,qUu,by decide+kernel⟩
def qMU:a9d:=⟨aAv.qSq,qUz,4079,2019925433,901,3000,1000,0,0,830,252135600577974685264338202521318,233863991549338920,265928651857824650499809280⟩
theorem qO7:qMU.aEg:=⟨qUw,aAv.qKa.dLS,qQd,qUu,by decide+kernel⟩
def qMV:a9d:=⟨aAv.qSr,qUz,4079,2019925433,901,3000,1000,0,0,830,238628291337976012888876848781002,233863991549338920,245806470608866409513344000⟩
theorem qO8:qMV.aEg:=⟨qUw,aAv.qKb.dLS,qQe,qUu,by decide+kernel⟩
def qMW:a9d:=⟨aAv.qSs,qUz,4079,2019925433,901,3000,1000,0,0,830,234348860273209883027212817592336,233863991549338920,246753286219809396354170880⟩
theorem qO9:qMW.aEg:=⟨qUw,aAv.qKc.dLS,qQf,qUu,by decide+kernel⟩
def qMX:a9d:=⟨aAv.qSt,qUz,4079,2019925433,901,3000,1000,0,0,830,230069970718811409555579523879320,233863991549338920,253354572366319401060777984⟩
theorem qPa:qMX.aEg:=⟨qUw,aAv.qKd.dLS,qQg,qUu,by decide+kernel⟩
def qMY:a9d:=⟨aAv.qSu,qUz,4079,2019925433,901,3000,1000,0,0,830,225791081164412936083946230166304,233863991549338920,248907143366437173775269888⟩
theorem qPb:qMY.aEg:=⟨qUw,aAv.qKe.dLS,qQh,qUu,by decide+kernel⟩
def qMZ:a9d:=⟨aAv.qSv,qUz,4079,2019925433,901,3000,1000,0,0,830,221511650099646806222282198977638,233863991549338920,229325649878588612646683328⟩
theorem qPc:qMZ.aEg:=⟨qUw,aAv.qKf.dLS,qQi,qUu,by decide+kernel⟩
def qM0:a9d:=⟨aAv.qSw,qUz,4079,2019925433,901,3000,1000,0,0,830,218386177628356443516119728399122,233863991549338920,237775653484179669724269312⟩
theorem qPd:qM0.aEg:=⟨qUw,aAv.qKg.dLS,qQj,qUu,by decide+kernel⟩
def qM1:a9d:=⟨aAv.qSx,qUz,4079,2019925433,901,3000,1000,0,0,830,215260705157066080809957257820606,233863991549338920,246497939759539200239531712⟩
theorem qPe:qM1.aEg:=⟨qUw,aAv.qKh.dLS,qQk,qUu,by decide+kernel⟩
def qM2:a9d:=⟨aAv.qSy,qUz,4079,2019925433,901,3000,1000,0,0,830,212135232685775718103794787242090,233863991549338920,255342994129709840134783104⟩
theorem qPf:qM2.aEg:=⟨qUw,aAv.qKi.dLS,qQl,qUu,by decide+kernel⟩
def qM3:a9d:=⟨aAv.qSz,qUz,4079,2019925433,901,3000,1000,0,0,830,209009760214485355397632316663574,233863991549338920,264365319980394413037593280⟩
theorem qPg:qM3.aEg:=⟨qUw,aAv.qKj.dLS,qQm,qUu,by decide+kernel⟩
def qM4:a9d:=⟨aAv.qSA,qUz,4079,2019925433,901,3000,1000,0,0,830,193195616808270461491229316654258,233863991549338920,246172032268813103022314544⟩
theorem qPh:qM4.aEg:=⟨qUw,aAv.qKk.dLS,qQn,qUu,by decide+kernel⟩
def qM5:a9d:=⟨aAv.qSB,qUz,4079,2019925433,901,3000,1000,0,0,830,177381473402055567584826316644942,233863991549338920,225160822199122368783362880⟩
theorem qPi:qM5.aEg:=⟨qUw,aAv.qKl.dLS,qQo,qUu,by decide+kernel⟩
def qM6:a9d:=⟨aAv.qSC,qUz,4079,2019925433,901,3000,1000,0,0,830,161566788485473017288392579159976,233863991549338920,191047346805583981381263360⟩
theorem qPj:qM6.aEg:=⟨qUw,aAv.qKm.dLS,qQp,qUu,by decide+kernel⟩
def qM7:a9d:=⟨aAv.qSD,qUz,4079,2019925433,901,3000,1000,0,0,830,145752645079258123381989579150660,233863991549338920,178715839600813328912165760⟩
theorem qPk:qM7.aEg:=⟨qUw,aAv.qKn.dLS,qQq,qUu,by decide+kernel⟩
def qM8:a9d:=⟨aAv.qSE,qUz,4079,2019925433,901,3000,1000,0,0,830,132580656127661076986808961710978,233863991549338920,176407889354126796029472000⟩
theorem qPl:qM8.aEg:=⟨qUw,aAv.qKo.dLS,qQr,qUu,by decide+kernel⟩
def qM9:a9d:=⟨aAv.qSF,qUz,4079,2019925433,901,3000,1000,0,0,830,119408667176064030591628344271296,233863991549338920,166063398732788381403664384⟩
theorem qPm:qM9.aEg:=⟨qUw,aAv.qKp.dLS,qQs,qUu,by decide+kernel⟩
def qNa:a9d:=⟨aAv.qSG,qUz,4079,2019925433,901,3000,1000,0,0,830,106244628561792699364224830524596,233863991549338920,167772340704505602428396160⟩
theorem qPn:qNa.aEg:=⟨qUw,aAv.qKq.dLS,qQt,qUu,by decide+kernel⟩
def qNb:a9d:=⟨aAv.qSH,qUz,4079,2019925433,901,3000,1000,0,0,830,98595140444998643058061373635956,233863991549338920,178498634477850731731667200⟩
theorem qPo:qNb.aEg:=⟨qUw,aAv.qKr.dLS,qQu,qUu,by decide+kernel⟩
def qNc:a9d:=⟨aAv.qSI,qUz,4079,2019925433,901,3000,1000,0,0,830,91512037526551268237188379465892,233863991549338920,193143842572648340190953984⟩
theorem qPp:qNc.aEg:=⟨qUw,aAv.qKs.dLS,qQv,qUu,by decide+kernel⟩
def qNd:a9d:=⟨aAv.qSJ,qUz,4079,2019925433,901,3000,1000,0,0,830,86170221647538851816630591793828,233863991549338920,217104693640285476548754432⟩
theorem qPq:qNd.aEg:=⟨qUw,aAv.qKt.dLS,qQw,qUu,by decide+kernel⟩
def qNe:a9d:=⟨aAv.qSK,qUz,4079,2019925433,901,3000,1000,0,0,830,77860549081838250703148041242432,233863991549338920,235905073410310960773527424⟩
theorem qPr:qNe.aEg:=⟨qUw,aAv.qKu.dLS,qQx,qUu,by decide+kernel⟩
def qNf:a9d:=⟨aAv.qSL,qUz,4079,2019925433,901,3000,1000,0,0,830,87131758711792584836079593091504,233863991549338920,279891610739233982499935232⟩
theorem qPs:qNf.aEg:=⟨qUw,aAv.qKv.dLS,qQy,qUu,by decide+kernel⟩
def qNg:a9d:=⟨aAv.qSM,qUz,4079,2019925433,901,3000,1000,0,0,830,83474365479157694960442072415566,233863991549338920,317854841536434812500875600⟩
theorem qPt:qNg.aEg:=⟨qUw,aAv.qKw.dLS,qQz,qUu,by decide+kernel⟩
def qNh:a9d:=⟨aAv.qSN,qUz,4079,2019925433,901,3000,1000,0,0,830,81908538805836013171607007183696,233863991549338920,317426638619701082249131200⟩
theorem qPu:qNh.aEg:=⟨qUw,aAv.qKx.dLS,qQA,qUu,by decide+kernel⟩
def qNi:a9d:=⟨aAv.qSO,qUz,4079,2019925433,901,3000,1000,0,0,830,83377466632168443228755278914984,233863991549338920,339411179476612026916070400⟩
theorem qPv:qNi.aEg:=⟨qUw,aAv.qKy.dLS,qQB,qUu,by decide+kernel⟩
def qNj:a9d:=⟨aAv.qSP,qUz,4079,2019925433,901,3000,1000,0,0,830,84898657398070543421801539096488,233863991549338920,331098560034384629066025600⟩
theorem qPw:qNj.aEg:=⟨qUw,aAv.qKz.dLS,qQC,qUu,by decide+kernel⟩
def qNk:a9d:=⟨aAv.qSR,qUz,4079,2019925433,901,3000,1000,0,0,830,86106922293526234266683443438728,233863991549338920,351345435777486120106160640⟩
theorem qPx:qNk.aEg:=⟨qUw,aAv.qKA.dLS,qQD,qUu,by decide+kernel⟩
def qNl:a9d:=⟨aAv.qSS,qUz,4079,2019925433,901,3000,1000,0,0,830,86198112269271094493790342764298,233863991549338920,372851791063533027850579968⟩
theorem qPy:qNl.aEg:=⟨qUw,aAv.qKB.dLS,qQE,qUu,by decide+kernel⟩
def qNm:a9d:=⟨aAv.qST,qUz,4079,2019925433,901,3000,1000,0,0,830,86308046637391207662903638500512,233863991549338920,343680544155081315804386688⟩
theorem qPz:qNm.aEg:=⟨qUw,aAv.qKC.dLS,qQF,qUu,by decide+kernel⟩
def qNn:a9d:=⟨aAv.qSV,qUz,4079,2019925433,901,3000,1000,0,0,830,86435948041979622617690376914970,233863991549338920,369177061794089365738823680⟩
theorem qPA:qNn.aEg:=⟨qUw,aAv.qKE.dLS,qQG,qUu,by decide+kernel⟩
def qNo:a9d:=⟨aAv.qSW,qUz,4079,2019925433,901,3000,1000,0,0,830,86505909966411915490119441435924,233863991549338920,371979379153663590019989504⟩
theorem qPB:qNo.aEg:=⟨qUw,aAv.qKF.dLS,qQH,qUu,by decide+kernel⟩
def qNp:a9d:=⟨aAv.qSX,qUz,4079,2019925433,901,3000,1000,0,0,1050,86580733570193553990817427825082,233863991549338920,315900743908489639564572864⟩
theorem qPC:qNp.aEg:=⟨qUw,aAv.qKG.dLS,qQI,qUu,by decide+kernel⟩
def qNq:a9d:=⟨aAv.qSY,qUz,4079,2019925433,901,3000,1000,0,0,1050,88106875394966505975417714018804,233863991549338920,341602470132606650408208768⟩
theorem qPD:qNq.aEg:=⟨qUw,aAv.qKH.dLS,qQJ,qUu,by decide+kernel⟩
theorem kDL:dQB 1000 1861 0 0 830 1050 901 3000:=
 ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single qO6) (Row.single qO7)) (Row.extend 3 (Row.single qO8) (Row.single qO9))) (Row.extend 6 (Row.extend 5 (Row.single qPa) (Row.single qPb)) (Row.extend 7 (Row.single qPc) (Row.single qPd)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single qPe) (Row.single qPf)) (Row.extend 11 (Row.single qPg) (Row.single qPh))) (Row.extend 14 (Row.extend 13 (Row.single qPi) (Row.single qPj)) (Row.extend 16 (Row.single qPk) (Row.single qPl))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single qPm) (Row.single qPn)) (Row.extend 28 (Row.single qPo) (Row.single qPp))) (Row.extend 48 (Row.extend 40 (Row.single qPq) (Row.single qPr)) (Row.extend 56 (Row.single qPs) (Row.single qPt)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single qPu) (Row.single qPv)) (Row.extend 72 (Row.single qPw) (Row.single qPx))) (Row.extend 78 (Row.extend 76 (Row.single qPy) (Row.single qPz)) (Row.extend 79 (Row.single qPA) (Row.single qPB)))))),
  (Row.extend 90 (Row.single qPC) (Row.single qPD))⟩
def qNr:a9d:=⟨aAv.qS8,qUA,3671,2019925433,901,3000,1468,0,0,830,265642368307605701249768818785984,233863991549338920,879308734369262669629405440⟩
theorem qPE:qNr.aEg:=⟨qUx,aAv.qKR.dLS,qQc,qUu,by decide+kernel⟩
def qNs:a9d:=⟨aAv.qS9,qUA,3671,2019925433,901,3000,1468,0,0,830,252135600577974685264338202521318,233863991549338920,844212157632268694676420864⟩
theorem qPF:qNs.aEg:=⟨qUx,aAv.qKS.dLS,qQd,qUu,by decide+kernel⟩
def qNt:a9d:=⟨aAv.qTb,qUA,3671,2019925433,901,3000,1468,0,0,830,238628291337976012888876848781002,233863991549338920,823809941100303733876667904⟩
theorem qPG:qNt.aEg:=⟨qUx,aAv.qKU.dLS,qQe,qUu,by decide+kernel⟩
def qNu:a9d:=⟨aAv.qTc,qUA,3671,2019925433,901,3000,1468,0,0,830,234348860273209883027212817592336,233863991549338920,858401575896506950423452672⟩
theorem qPH:qNu.aEg:=⟨qUx,aAv.qKV.dLS,qQf,qUu,by decide+kernel⟩
def qNv:a9d:=⟨aAv.qTd,qUA,3671,2019925433,901,3000,1468,0,0,830,230069970718811409555579523879320,233863991549338920,866118385046492333370418176⟩
theorem qPI:qNv.aEg:=⟨qUx,aAv.qKW.dLS,qQg,qUu,by decide+kernel⟩
def qNw:a9d:=⟨aAv.qTe,qUA,3671,2019925433,901,3000,1468,0,0,830,225791081164412936083946230166304,233863991549338920,886155501716744093143110144⟩
theorem qPJ:qNw.aEg:=⟨qUx,aAv.qKX.dLS,qQh,qUu,by decide+kernel⟩
def qNx:a9d:=⟨aAv.qTf,qUA,3671,2019925433,901,3000,1468,0,0,830,221511650099646806222282198977638,233863991549338920,906352147122891811119656448⟩
theorem qPK:qNx.aEg:=⟨qUx,aAv.qKY.dLS,qQi,qUu,by decide+kernel⟩
def qNy:a9d:=⟨aAv.qTg,qUA,3671,2019925433,901,3000,1468,0,0,830,218386177628356443516119728399122,233863991549338920,901912036613186858660502272⟩
theorem qPL:qNy.aEg:=⟨qUx,aAv.qKZ.dLS,qQj,qUu,by decide+kernel⟩
def qNz:a9d:=⟨aAv.qTh,qUA,3671,2019925433,901,3000,1468,0,0,830,215260705157066080809957257820606,233863991549338920,721128525573913468340218848⟩
theorem qPM:qNz.aEg:=⟨qUx,aAv.qK0.dLS,qQk,qUu,by decide+kernel⟩
def qNA:a9d:=⟨aAv.qTi,qUA,3671,2019925433,901,3000,1468,0,0,830,212135232685775718103794787242090,233863991549338920,758389705838143494441868224⟩
theorem qPN:qNA.aEg:=⟨qUx,aAv.qK1.dLS,qQl,qUu,by decide+kernel⟩
def qNB:a9d:=⟨aAv.qTj,qUA,3671,2019925433,901,3000,1468,0,0,830,209009760214485355397632316663574,233863991549338920,796337247092422209492207744⟩
theorem qPO:qNB.aEg:=⟨qUx,aAv.qK2.dLS,qQm,qUu,by decide+kernel⟩
def qNC:a9d:=⟨aAv.qTk,qUA,3671,2019925433,901,3000,1468,0,0,830,193195616808270461491229316654258,233863991549338920,746496114908360684803030272⟩
theorem qPP:qNC.aEg:=⟨qUx,aAv.qK3.dLS,qQn,qUu,by decide+kernel⟩
def qND:a9d:=⟨aAv.qTm,qUA,3671,2019925433,901,3000,1468,0,0,830,177381473402055567584826316644942,233863991549338920,711416887894541106782751168⟩
theorem qPQ:qND.aEg:=⟨qUx,aAv.qK5.dLS,qQo,qUu,by decide+kernel⟩
def qNE:a9d:=⟨aAv.qTn,qUA,3671,2019925433,901,3000,1468,0,0,830,161566788485473017288392579159976,233863991549338920,651804922340518326163421184⟩
theorem qPR:qNE.aEg:=⟨qUx,aAv.qK6.dLS,qQp,qUu,by decide+kernel⟩
def qNG:a9d:=⟨aAv.qTo,qUA,3671,2019925433,901,3000,1468,0,0,830,145752645079258123381989579150660,233863991549338920,657395105542614935128916352⟩
theorem qPS:qNG.aEg:=⟨qUx,aAv.qK7.dLS,qQq,qUu,by decide+kernel⟩
def qNH:a9d:=⟨aAv.qTp,qUA,3671,2019925433,901,3000,1468,0,0,830,132580656127661076986808961710978,233863991549338920,653859583725923837162370720⟩
theorem qPT:qNH.aEg:=⟨qUx,aAv.qK8.dLS,qQr,qUu,by decide+kernel⟩
def qNI:a9d:=⟨aAv.qTq,qUA,3671,2019925433,901,3000,1468,0,0,830,119408667176064030591628344271296,233863991549338920,615091904461648794983731968⟩
theorem qPU:qNI.aEg:=⟨qUx,aAv.qK9.dLS,qQs,qUu,by decide+kernel⟩
def qNJ:a9d:=⟨aAv.qTr,qUA,3671,2019925433,901,3000,1468,0,0,830,106244628561792699364224830524596,233863991549338920,491003829286541055377173440⟩
theorem qPV:qNJ.aEg:=⟨qUx,aAv.qLa.dLS,qQt,qUu,by decide+kernel⟩
def qNK:a9d:=⟨aAv.qTs,qUA,3671,2019925433,901,3000,1468,0,0,830,98595140444998643058061373635956,233863991549338920,640393876981665241519169088⟩
theorem qPW:qNK.aEg:=⟨qUx,aAv.qLb.dLS,qQu,qUu,by decide+kernel⟩
def qNL:a9d:=⟨aAv.qTt,qUA,3671,2019925433,901,3000,1468,0,0,830,91512037526551268237188379465892,233863991549338920,631385370867906044771910912⟩
theorem qPX:qNL.aEg:=⟨qUx,aAv.qLc.dLS,qQv,qUu,by decide+kernel⟩
def qNM:a9d:=⟨aAv.qTu,qUA,3671,2019925433,901,3000,1468,0,0,830,86170221647538851816630591793828,233863991549338920,686758817837649145035798528⟩
theorem qPY:qNM.aEg:=⟨qUx,aAv.qLd.dLS,qQw,qUu,by decide+kernel⟩
def qNN:a9d:=⟨aAv.qTv,qUA,3671,2019925433,901,3000,1468,0,0,830,77860549081838250703148041242432,233863991549338920,751414756711341747610675872⟩
theorem qPZ:qNN.aEg:=⟨qUx,aAv.qLe.dLS,qQx,qUu,by decide+kernel⟩
def qNO:a9d:=⟨aAv.qTx,qUA,3671,2019925433,901,3000,1468,0,0,830,87131758711792584836079593091504,233863991549338920,839400039139933265795970048⟩
theorem qP0:qNO.aEg:=⟨qUx,aAv.qLg.dLS,qQy,qUu,by decide+kernel⟩
def qNP:a9d:=⟨aAv.qTy,qUA,3671,2019925433,901,3000,1468,0,0,830,83474365479157694960442072415566,233863991549338920,818242530586990802748389376⟩
theorem qP1:qNP.aEg:=⟨qUx,aAv.qLh.dLS,qQz,qUu,by decide+kernel⟩
def qNQ:a9d:=⟨aAv.qTz,qUA,3671,2019925433,901,3000,1468,0,0,830,81908538805836013171607007183696,233863991549338920,862241734393710712277293440⟩
theorem qP2:qNQ.aEg:=⟨qUx,aAv.qLi.dLS,qQA,qUu,by decide+kernel⟩
def qNR:a9d:=⟨aAv.qTA,qUA,3671,2019925433,901,3000,1468,0,0,830,83377466632168443228755278914984,233863991549338920,916143263448946779243737088⟩
theorem qP3:qNR.aEg:=⟨qUx,aAv.qLj.dLS,qQB,qUu,by decide+kernel⟩
def qNS:a9d:=⟨aAv.qTB,qUA,3671,2019925433,901,3000,1468,0,0,830,84898657398070543421801539096488,233863991549338920,944825272797953088152786880⟩
theorem qP4:qNS.aEg:=⟨qUx,aAv.qLk.dLS,qQC,qUu,by decide+kernel⟩
def qNT:a9d:=⟨aAv.qTC,qUA,3671,2019925433,901,3000,1468,0,0,830,86106922293526234266683443438728,233863991549338920,948297724620283179070981632⟩
theorem qP5:qNT.aEg:=⟨qUx,aAv.qLl.dLS,qQD,qUu,by decide+kernel⟩
def qNU:a9d:=⟨aAv.qTD,qUA,3671,2019925433,901,3000,1468,0,0,830,86198112269271094493790342764298,233863991549338920,962874877514109010118085312⟩
theorem qP6:qNU.aEg:=⟨qUx,aAv.qLm.dLS,qQE,qUu,by decide+kernel⟩
def qNV:a9d:=⟨aAv.qTE,qUA,3671,2019925433,901,3000,1468,0,0,830,86308046637391207662903638500512,233863991549338920,978032352312443683968820992⟩
theorem qP7:qNV.aEg:=⟨qUx,aAv.qLn.dLS,qQF,qUu,by decide+kernel⟩
def qNW:a9d:=⟨aAv.qTF,qUA,3671,2019925433,901,3000,1468,0,0,830,86435948041979622617690376914970,233863991549338920,956331706679776704013934400⟩
theorem qP8:qNW.aEg:=⟨qUx,aAv.qLo.dLS,qQG,qUu,by decide+kernel⟩
def qNX:a9d:=⟨aAv.qTG,qUA,3671,2019925433,901,3000,1468,0,0,830,86505909966411915490119441435924,233863991549338920,964120747377303880764019200⟩
theorem qP9:qNX.aEg:=⟨qUx,aAv.qLp.dLS,qQH,qUu,by decide+kernel⟩
def qNY:a9d:=⟨aAv.qTI,qUA,3671,2019925433,901,3000,1468,0,0,1050,86580733570193553990817427825082,233863991549338920,885991166219204044182759744⟩
theorem qQa:qNY.aEg:=⟨qUx,aAv.qLr.dLS,qQI,qUu,by decide+kernel⟩
def qNZ:a9d:=⟨aAv.qTJ,qUA,3671,2019925433,901,3000,1468,0,0,1050,88106875394966505975417714018804,233863991549338920,953447696257347764788058496⟩
theorem qQb:qNZ.aEg:=⟨qUx,aAv.qLs.dLS,qQJ,qUu,by decide+kernel⟩
theorem kDM:dQB 1468 5588 0 0 830 1050 901 3000:=
 ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single qPE) (Row.single qPF)) (Row.extend 3 (Row.single qPG) (Row.single qPH))) (Row.extend 6 (Row.extend 5 (Row.single qPI) (Row.single qPJ)) (Row.extend 7 (Row.single qPK) (Row.single qPL)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single qPM) (Row.single qPN)) (Row.extend 11 (Row.single qPO) (Row.single qPP))) (Row.extend 14 (Row.extend 13 (Row.single qPQ) (Row.single qPR)) (Row.extend 16 (Row.single qPS) (Row.single qPT))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single qPU) (Row.single qPV)) (Row.extend 28 (Row.single qPW) (Row.single qPX))) (Row.extend 48 (Row.extend 40 (Row.single qPY) (Row.single qPZ)) (Row.extend 56 (Row.single qP0) (Row.single qP1)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single qP2) (Row.single qP3)) (Row.extend 72 (Row.single qP4) (Row.single qP5))) (Row.extend 78 (Row.extend 76 (Row.single qP6) (Row.single qP7)) (Row.extend 79 (Row.single qP8) (Row.single qP9)))))),
  (Row.extend 90 (Row.single qQa) (Row.single qQb))⟩
end ahk.Geo.ahm.ahl.dQA
end
section
namespace ahk.Geo.ahm.ahl.dQA
open baw.avW.Mixed.dQE
theorem q40:dQV 52000 17068=54041066286024870 :=Kq
private theorem q4C:hIS 52000 17068 1977094433 5 3001 3072 81449764499195002927996416 109124830235164974296941684224:=
 hIS.extend (hIS.zero 52000 17068 1977094433 5 3001) 3072 81449764499195002927996416 109124830235164974296941684224 Kq Kq
private theorem q4D:hIS 52000 17068 1977094433 5 3001 3200 83602752972773336739305280 115876801585489352718457442880:=
 hIS.extend q4C 128 2152988473578333811308864 6751971350324378421515758656 Kq Kq
private theorem q4E:hIS 52000 17068 1977094433 5 3001 3250 84421588337845581691603800 118517903657682876506069749800:=
 hIS.extend q4D 50 818835365072244952298520 2641102072193523787612306920 Kq Kq
private theorem q4F:hIS 52000 17068 1977094433 5 3001 3339 85848798613029237653564736 123220275312449481961148737056:=
 hIS.extend q4E 89 1427210275183655961960936 4702371654766605455078987256 Kq Kq
private theorem q4G:hIS 52000 17068 1977094433 5 3001 3385 86571414783279146653531020 125650033181863309826383714884:=
 hIS.extend q4F 46 722616170249908999966284 2429757869413827865234977828 Kq Kq
private theorem q4H:hIS 52000 17068 1977094433 5 3001 3431 87283895643767929960760922 128078485530377991548210368812:=
 hIS.extend q4G 46 712480860488783307229902 2428452348514681721826653928 Kq Kq
private theorem q4I:hIS 52000 17068 1977094433 5 3001 3439 87406777280958275321555526 128500645195674583454967979896:=
 hIS.extend q4H 8 122881637190345360794604 422159665296591906757611084 Kq Kq
private theorem q4J:hIS 52000 17068 1977094433 5 3001 3479 88016643419722894720572642 130610451929787534562168879332:=
 hIS.extend q4I 40 609866138764619399017116 2109806734112951107200899436 Kq Kq
private theorem q4K:hIS 52000 17068 1977094433 5 3001 3524 88693747629049578066378210 132981635314482571477324985220:=
 hIS.extend q4J 45 677104209326683345805568 2371183384695036915156105888 Kq Kq
private theorem q4L:hIS 52000 17068 1977094433 5 3001 3582 89552538574425076912663950 136033273542483222606786170448:=
 hIS.extend q4K 58 858790945375498846285740 3051638228000651129461185228 Kq Kq
private theorem q4M:hIS 52000 17068 1977094433 5 3001 3610 89961562981662281417828844 137504321418672666098079195924:=
 hIS.extend q4L 28 409024407237204505164894 1471047876189443491293025476 Kq Kq
private theorem q4N:hIS 52000 17068 1977094433 5 3001 3670 90825957379110302097899418 140651067146519150475858011628:=
 hIS.extend q4M 60 864394397448020680070574 3146745727846484377778815704 Kq Kq
private theorem q4O:hIS 52000 17068 1977094433 5 3001 3760 92092000596701557298702904 145354777695956541775460648184:=
 hIS.extend q4N 90 1266043217591255200803486 4703710549437391299602636556 Kq Kq
private theorem q4P:hIS 52000 17068 1977094433 5 3001 3900 93989905012012727775263310 152623695814975542923870279760:=
 hIS.extend q4O 140 1897904415311170476560406 7268918119019001148409631576 Kq Kq
private theorem q4Q:hIS 52000 17068 1977094433 5 3001 4062 96080199968940572794006782 160944694660192947242599116000:=
 hIS.extend q4P 162 2090294956927845018743472 8320998845217404318728836240 Kq Kq
private theorem q4R:hIS 52000 17068 1977094433 5 3001 4376 99821491341724003287445596 176720594197994785970911651860:=
 hIS.extend q4Q 314 3741291372783430493438814 15775899537801838728312535860 Kq Kq
private theorem q4S:hIS 52000 17068 1977094433 5 3001 4558 101810911497409413150359094 185606391375555689165052376584:=
 hIS.extend q4R 182 1989420155685409862913498 8885797177560903194140724724 Kq Kq
private theorem q4T:hIS 52000 17068 1977094433 5 3001 4742 103694843833095024407210994 194365693700644761221283930132:=
 hIS.extend q4S 184 1883932335685611256851900 8759302325089072056231553548 Kq Kq
private theorem q4U:hIS 52000 17068 1977094433 5 3001 5773 112111049529670016572559766 238322361115380903492852189864:=
 hIS.extend q4T 1031 8416205696574992165348772 43956667414736142271568259732 Kq Kq
private theorem q4V:hIS 52000 17068 1977094433 5 3001 6258 114969461487027084703725624 255492989804596506597832272264:=
 hIS.extend q4U 485 2858411957357068131165858 17170628689215603104980082400 Kq Kq
private theorem q4W:hIS 52000 17068 1977094433 5 3001 6518 116252261161868249341631658 263684583211264399381556781468:=
 hIS.extend q4V 260 1282799674841164637906034 8191593406667892783724509204 Kq Kq
private theorem q4X:hIS 52000 17068 1977094433 5 3001 7259 119072669043903840338126904 283042469321243227750263418584:=
 hIS.extend q4W 741 2820407882035590996495246 19357886109978828368706637116 Kq Kq
private theorem q4Y:hIS 52000 17068 1977094433 5 3001 7561 119909493541594115000723124 289239605323825175232705609804:=
 hIS.extend q4X 302 836824497690274662596220 6197136002581947482442191220 Kq Kq
private theorem q4Z:hIS 52000 17068 1977094433 5 3001 9002 121992304634648566572709584 306154659537902496665036917404:=
 hIS.extend q4Y 1441 2082811093054451571986460 16915054214077321432331307600 Kq Kq
private theorem q4B:hIS 52000 17068 1977094433 5 3001 10401 122208375285018022527125232 308162676905873044787884538424:=
 hIS.extend q4Z 1399 216070650369455954415648 2008017367970548122847621020 Kq Kq
theorem q1n:aaE 52000 17068 1977094433 342646 5 3001 1 10401=41566048281004412302041467705448:=hIS.close q4B Kq
theorem q1o:aaE 52000 17068 1977094433 327876 5 3001 2 10401=39452867901138823064527943490384:=hIS.close q4B Kq
theorem q1p:aaE 52000 17068 1977094433 313107 5 3001 3 10401=37339809729648518845036946400552:=hIS.close q4B Kq
theorem q1q:aaE 52000 17068 1977094433 310153 5 3001 4 10401=36670643512150702561703933926800:=hIS.close q4B Kq
theorem q1r:aaE 52000 17068 1977094433 307199 5 3001 5 10401=36001477294652886278370921453048:=hIS.close q4B Kq
theorem q1s:aaE 52000 17068 1977094433 304246 5 3001 6 10401=35332433285530355013060436104528:=hIS.close q4B Kq
theorem q1t:aaE 52000 17068 1977094433 301292 5 3001 7 10401=34663267068032538729727423630776:=hIS.close q4B Kq
theorem q1u:aaE 52000 17068 1977094433 299815 5 3001 8 10401=34174602620830694065666975124688:=hIS.close q4B Kq
theorem q1v:aaE 52000 17068 1977094433 298338 5 3001 9 10401=33685938173628849401606526618600:=hIS.close q4B Kq
theorem q1w:aaE 52000 17068 1977094433 296861 5 3001 10 10401=33197273726427004737546078112512:=hIS.close q4B Kq
theorem q1x:aaE 52000 17068 1977094433 295384 5 3001 11 10401=32708609279225160073485629606424:=hIS.close q4B Kq
theorem q1y:aaE 52000 17068 1977094433 277661 5 3001 12 10401=30234547567142912615449504581264:=hIS.close q4B Kq
theorem q1z:aaE 52000 17068 1977094433 259938 5 3001 13 10401=27760485855060665157413379556104:=hIS.close q4B Kq
theorem q1A:aaE 52000 17068 1977094433 224492 5 3001 15 10401=22812362430896170241341129505784:=hIS.close q4B Kq
theorem q1B:aaE 52000 17068 1977094433 212677 5 3001 17 10401=20752145123091936215607375812856:=hIS.close q4B Kq
theorem q1C:aaE 52000 17068 1977094433 200861 5 3001 19 10401=18691805606912417171851094994696:=hIS.close q4B Kq
theorem q1D:aaE 52000 17068 1977094433 189046 5 3001 21 9003=16632909371665820486338680751380:=hIS.close q4Z Kq
theorem q1E:aaE 52000 17068 1977094433 189046 5 3001 25 7562=15437419982968571683609063454604:=hIS.close q4Y Kq
theorem q1F:aaE 52000 17068 1977094433 189046 5 3001 29 6519=14330172050479877482972951755696:=hIS.close q4W Kq
theorem q1G:aaE 52000 17068 1977094433 190523 5 3001 33 5774=13495095572733750752189682032106:=hIS.close q4U Kq
theorem q1d:aaE 52000 17068 1977094433 194461 5 3001 41 4743=12195609584901056331178015968822:=hIS.close q4T Kq
theorem q1e:aaE 52000 17068 1977094433 223384 5 3001 49 4559=13648215476535075578092249401480:=hIS.close q4S Kq
theorem q1f:aaE 52000 17068 1977094433 231581 5 3001 57 4063=13076501193376228795380734970342:=hIS.close q4Q Kq
theorem q1g:aaE 52000 17068 1977094433 244430 5 3001 65 3761=13061987155614586435117008692760:=hIS.close q4O Kq
theorem q1h:aaE 52000 17068 1977094433 253292 5 3001 69 3671=13300564763359785256146936581724:=hIS.close q4N Kq
theorem q1i:aaE 52000 17068 1977094433 261528 5 3001 73 3583=13490067339690966264519787072896:=hIS.close q4L Kq
theorem q1j:aaE 52000 17068 1977094433 267891 5 3001 77 3480=13521861823759345828301921929458:=hIS.close q4J Kq
theorem q1k:aaE 52000 17068 1977094433 271072 5 3001 79 3432=13542019803047598978014765512236:=hIS.close q4H Kq
theorem q1l:aaE 52000 17068 1977094433 274253 5 3001 81 3386=13564817530827727711233761922456:=hIS.close q4G Kq
theorem q1m:aaE 52000 17068 1977094433 291249 5 3001 91 3201=13804429256287730454606296192640:=hIS.close q4D Kq
theorem q1R:aaE 52000 17068 1977094433 383764 5 3001 1 10401=46591012255973783352311802994824:=hIS.close q4B Kq
def b80:a9d:=⟨aAv.q4h,q44,2845,1977094433,3001,6000,1165,883,0,830,46591012255973783352311802994824,54041066286024870,38308159500745580782824204⟩
theorem c80:b80.aEg:=⟨q41,aAv.qWH.dLS,q1R,q40,by decide+kernel⟩
theorem q1S:aaE 52000 17068 1977094433 367221 5 3001 2 10401=44261156426727857160857685743424:=hIS.close q4B Kq
def b81:a9d:=⟨aAv.q4i,q44,2845,1977094433,3001,6000,1165,883,0,830,44261156426727857160857685743424,54041066286024870,34815299770129523133471396⟩
theorem c81:b81.aEg:=⟨q41,aAv.qWI.dLS,q1S,q40,by decide+kernel⟩
theorem q1T:aaE 52000 17068 1977094433 350680 5 3001 3 10401=41931545014232501005448622742488:=hIS.close q4B Kq
def b82:a9d:=⟨aAv.q4j,q44,2845,1977094433,3001,6000,1165,883,0,830,41931545014232501005448622742488,54041066286024870,32366582589054140871719040⟩
theorem c82:b82.aEg:=⟨q41,aAv.qWJ.dLS,q1T,q40,by decide+kernel⟩
theorem q1U:aaE 52000 17068 1977094433 347371 5 3001 4 10401=41218994823508503324118480811376:=hIS.close q4B Kq
def b83:a9d:=⟨aAv.q4k,q44,2845,1977094433,3001,6000,1165,883,0,830,41218994823508503324118480811376,54041066286024870,32196664494348433436887104⟩
theorem c83:b83.aEg:=⟨q41,aAv.qWK.dLS,q1U,q40,by decide+kernel⟩
theorem q1V:aaE 52000 17068 1977094433 344063 5 3001 5 10401=40506566841159790660810866005496:=hIS.close q4B Kq
def b84:a9d:=⟨aAv.q4l,q44,2845,1977094433,3001,6000,1165,883,0,830,40506566841159790660810866005496,54041066286024870,32364244243533119432068008⟩
theorem c84:b84.aEg:=⟨q41,aAv.qWL.dLS,q1V,q40,by decide+kernel⟩
theorem q1W:aaE 52000 17068 1977094433 340756 5 3001 6 10401=39794261067186363015525778324848:=hIS.close q4B Kq
def b85:a9d:=⟨aAv.q4m,q44,2845,1977094433,3001,6000,1165,883,0,830,39794261067186363015525778324848,54041066286024870,31586919749257425396514752⟩
theorem c85:b85.aEg:=⟨q41,aAv.qWM.dLS,q1W,q40,by decide+kernel⟩
theorem q1X:aaE 52000 17068 1977094433 337447 5 3001 7 10401=39081710876462365334195636393736:=hIS.close q4B Kq
def b86:a9d:=⟨aAv.q4n,q44,2845,1977094433,3001,6000,1165,883,0,830,39081710876462365334195636393736,54041066286024870,30265124408915352319940832⟩
theorem c86:b86.aEg:=⟨q41,aAv.qWN.dLS,q1X,q40,by decide+kernel⟩
theorem q1Y:aaE 52000 17068 1977094433 335793 5 3001 8 10401=38571415546835072480147886721584:=hIS.close q4B Kq
def b87:a9d:=⟨aAv.q4o,q44,2845,1977094433,3001,6000,1165,883,0,830,38571415546835072480147886721584,54041066286024870,31294592388914395279039800⟩
theorem c87:b87.aEg:=⟨q41,aAv.qWO.dLS,q1Y,q40,by decide+kernel⟩
theorem q1Z:aaE 52000 17068 1977094433 334139 5 3001 9 10401=38061120217207779626100137049432:=hIS.close q4B Kq
def b88:a9d:=⟨aAv.q4p,q44,2845,1977094433,3001,6000,1165,883,0,830,38061120217207779626100137049432,54041066286024870,32269047147131963925388800⟩
theorem c88:b88.aEg:=⟨q41,aAv.qWP.dLS,q1Z,q40,by decide+kernel⟩
theorem q10:aaE 52000 17068 1977094433 296861 5 3001 10 10401=33197273726427004737546078112512:=hIS.close q4B Kq
def b89:a9d:=⟨aAv.q4q,q44,2845,1977094433,3001,6000,1165,883,0,830,33197273726427004737546078112512,54041066286024870,25302051373169419086320802⟩
theorem c89:b89.aEg:=⟨q41,aAv.qWQ.dLS,q10,q40,by decide+kernel⟩
theorem q11:aaE 52000 17068 1977094433 295384 5 3001 11 10401=32708609279225160073485629606424:=hIS.close q4B Kq
def b90:a9d:=⟨aAv.q4r,q44,2845,1977094433,3001,6000,1165,883,0,830,32708609279225160073485629606424,54041066286024870,25019620870599438082551168⟩
theorem c90:b90.aEg:=⟨q41,aAv.qWR.dLS,q11,q40,by decide+kernel⟩
theorem q12:aaE 52000 17068 1977094433 277661 5 3001 12 10401=30234547567142912615449504581264:=hIS.close q4B Kq
def b91:a9d:=⟨aAv.q4s,q44,2845,1977094433,3001,6000,1165,883,0,830,30234547567142912615449504581264,54041066286024870,24396513794835877747918080⟩
theorem c91:b91.aEg:=⟨q41,aAv.qWS.dLS,q12,q40,by decide+kernel⟩
theorem q13:aaE 52000 17068 1977094433 291131 5 3001 13 10401=31572531705326232334101996917880:=hIS.close q4B Kq
def b92:a9d:=⟨aAv.q4t,q44,2845,1977094433,3001,6000,1165,883,0,830,31572531705326232334101996917880,54041066286024870,30001366693937898620412480⟩
theorem c92:b92.aEg:=⟨q41,aAv.qWT.dLS,q13,q40,by decide+kernel⟩
theorem q14:aaE 52000 17068 1977094433 251431 5 3001 15 10401=26104533852699270750199356130632:=hIS.close q4B Kq
def b93:a9d:=⟨aAv.q4u,q44,2845,1977094433,3001,6000,1165,883,0,830,26104533852699270750199356130632,54041066286024870,25001795648783853158785920⟩
theorem c93:b93.aEg:=⟨q41,aAv.qWU.dLS,q14,q40,by decide+kernel⟩
theorem q15:aaE 52000 17068 1977094433 238198 5 3001 17 10401=23871025068740881168522138858728:=hIS.close q4B Kq
def b94:a9d:=⟨aAv.q4v,q44,2845,1977094433,3001,6000,1165,883,0,830,23871025068740881168522138858728,54041066286024870,23290988441742901587050816⟩
theorem c94:b94.aEg:=⟨q41,aAv.qWV.dLS,q15,q40,by decide+kernel⟩
theorem q16:aaE 52000 17068 1977094433 200861 5 3001 19 10401=18691805606912417171851094994696:=hIS.close q4B Kq
def b95:a9d:=⟨aAv.q4w,q44,2845,1977094433,3001,6000,1165,883,0,830,18691805606912417171851094994696,54041066286024870,16182063691877918377155072⟩
theorem c95:b95.aEg:=⟨q41,aAv.qWW.dLS,q16,q40,by decide+kernel⟩
theorem q17:aaE 52000 17068 1977094433 189046 5 3001 21 9003=16632909371665820486338680751380:=hIS.close q4Z Kq
def b96:a9d:=⟨aAv.q4x,q44,2845,1977094433,3001,6000,1165,883,0,830,16632909371665820486338680751380,54041066286024870,16483462030669348215170720⟩
theorem c96:b96.aEg:=⟨q41,aAv.qWX.dLS,q17,q40,by decide+kernel⟩
theorem q18:aaE 52000 17068 1977094433 181484 5 3001 25 7260=14533722535732763866168037580936:=hIS.close q4X Kq
def b97:a9d:=⟨aAv.q4y,q44,2845,1977094433,3001,6000,1165,883,0,830,14533722535732763866168037580936,54041066286024870,16499450365414381910860704⟩
theorem c97:b97.aEg:=⟨q41,aAv.qWY.dLS,q18,q40,by decide+kernel⟩
theorem q19:aaE 52000 17068 1977094433 181484 5 3001 29 6259=13455821044178324749033805250360:=hIS.close q4V Kq
def b98:a9d:=⟨aAv.q4z,q44,2845,1977094433,3001,6000,1165,883,0,830,13455821044178324749033805250360,54041066286024870,15896721241251276101621712⟩
theorem c98:b98.aEg:=⟨q41,aAv.qWZ.dLS,q19,q40,by decide+kernel⟩
theorem q2a:aaE 52000 17068 1977094433 190523 5 3001 33 5774=13495095572733750752189682032106:=hIS.close q4U Kq
def b99:a9d:=⟨aAv.q4A,q44,2845,1977094433,3001,6000,1165,883,0,830,13495095572733750752189682032106,54041066286024870,23973285647482801072379648⟩
theorem c99:b99.aEg:=⟨q41,aAv.qW0.dLS,q2a,q40,by decide+kernel⟩
theorem q1H:aaE 52000 17068 1977094433 194461 5 3001 41 4743=12195609584901056331178015968822:=hIS.close q4T Kq
def qW1:a9d:=⟨aAv.q2b,q44,2845,1977094433,3001,6000,1165,883,0,830,12195609584901056331178015968822,54041066286024870,24414621482389428961953048⟩
theorem qY7:qW1.aEg:=⟨q41,aAv.qUB.dLS,q1H,q40,by decide+kernel⟩
theorem q1I:aaE 52000 17068 1977094433 214449 5 3001 49 4377=12747309881039626268414749675464:=hIS.close q4R Kq
def qW2:a9d:=⟨aAv.q2c,q44,2845,1977094433,3001,6000,1165,883,0,830,12747309881039626268414749675464,54041066286024870,27647988515286264799073712⟩
theorem qY8:qW2.aEg:=⟨q41,aAv.qUC.dLS,q1I,q40,by decide+kernel⟩
theorem q1J:aaE 52000 17068 1977094433 222318 5 3001 57 3901=12196097041007039666880382606260:=hIS.close q4P Kq
def qW3:a9d:=⟨aAv.q2d,q44,2845,1977094433,3001,6000,1165,883,0,830,12196097041007039666880382606260,54041066286024870,25549170393894574688614912⟩
theorem qY9:qW3.aEg:=⟨q41,aAv.qUD.dLS,q1J,q40,by decide+kernel⟩
theorem q1K:aaE 52000 17068 1977094433 234653 5 3001 65 3611=12171969746122276025162643996072:=hIS.close q4M Kq
def qW4:a9d:=⟨aAv.q2e,q44,2845,1977094433,3001,6000,1165,883,0,830,12171969746122276025162643996072,54041066286024870,27816920351218116346511220⟩
theorem qZa:qW4.aEg:=⟨q41,aAv.qUE.dLS,q1K,q40,by decide+kernel⟩
theorem q1L:aaE 52000 17068 1977094433 243160 5 3001 69 3525=12391038836780397970685101563420:=hIS.close q4K Kq
def qW5:a9d:=⟨aAv.q2f,q44,2845,1977094433,3001,6000,1165,883,0,830,12391038836780397970685101563420,54041066286024870,37256001065210430800528000⟩
theorem qZb:qW5.aEg:=⟨q41,aAv.qUF.dLS,q1L,q40,by decide+kernel⟩
theorem q1M:aaE 52000 17068 1977094433 251067 5 3001 73 3440=12564410252314106717944318713834:=hIS.close q4I Kq
def qW6:a9d:=⟨aAv.q2g,q44,2845,1977094433,3001,6000,1165,883,0,830,12564410252314106717944318713834,54041066286024870,36191992679495553626475840⟩
theorem qZc:qW6.aEg:=⟨q41,aAv.qUG.dLS,q1M,q40,by decide+kernel⟩
theorem q1N:aaE 52000 17068 1977094433 257175 5 3001 77 3340=12590203584247184082547058227488:=hIS.close q4F Kq
def qW7:a9d:=⟨aAv.q2h,q44,2845,1977094433,3001,6000,1165,883,0,830,12590203584247184082547058227488,54041066286024870,37107243679565670234642816⟩
theorem qZd:qW7.aEg:=⟨q41,aAv.qUH.dLS,q1N,q40,by decide+kernel⟩
theorem q1O:aaE 52000 17068 1977094433 271072 5 3001 79 3432=13542019803047598978014765512236:=hIS.close q4H Kq
def qW8:a9d:=⟨aAv.q2i,q44,2845,1977094433,3001,6000,1165,883,0,830,13542019803047598978014765512236,54041066286024870,45119330378308107983596032⟩
theorem qZe:qW8.aEg:=⟨q41,aAv.qUI.dLS,q1O,q40,by decide+kernel⟩
theorem q1P:aaE 52000 17068 1977094433 263283 5 3001 81 3251=12626818846080685287518873541600:=hIS.close q4E Kq
def qW9:a9d:=⟨aAv.q2j,q44,2845,1977094433,3001,6000,1165,883,0,980,12626818846080685287518873541600,54041066286024870,39280853556692426052708760⟩
theorem qZf:qW9.aEg:=⟨q41,aAv.qUJ.dLS,q1P,q40,by decide+kernel⟩
theorem q1Q:aaE 52000 17068 1977094433 279599 5 3001 91 3073=12842913152810410962643176652800:=hIS.close q4C Kq
def qXa:a9d:=⟨aAv.q2k,q44,2845,1977094433,3001,6000,1165,883,0,980,12842913152810410962643176652800,54041066286024870,37335480388570869243432768⟩
theorem qZg:qXa.aEg:=⟨q41,aAv.qUK.dLS,q1Q,q40,by decide+kernel⟩
theorem kDN:dQB 1165 1336 883 0 830 980 3001 6000:=
 ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single c80) (Row.extend 2 (Row.single c81) (Row.single c82))) (Row.extend 5 (Row.extend 4 (Row.single c83) (Row.single c84)) (Row.extend 6 (Row.single c85) (Row.single c86)))) (Row.extend 10 (Row.extend 8 (Row.single c87) (Row.extend 9 (Row.single c88) (Row.single c89))) (Row.extend 12 (Row.extend 11 (Row.single c90) (Row.single c91)) (Row.extend 14 (Row.single c92) (Row.single c93))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single c94) (Row.extend 20 (Row.single c95) (Row.single c96))) (Row.extend 32 (Row.extend 28 (Row.single c97) (Row.single c98)) (Row.extend 40 (Row.single c99) (Row.single qY7)))) (Row.extend 68 (Row.extend 56 (Row.single qY8) (Row.extend 64 (Row.single qY9) (Row.single qZa))) (Row.extend 76 (Row.extend 72 (Row.single qZb) (Row.single qZc)) (Row.extend 78 (Row.single qZd) (Row.single qZe)))))),
  (Row.extend 90 (Row.single qZf) (Row.single qZg))⟩
def qXb:a9d:=⟨aAv.q2l,q44,2845,1977094433,3001,6000,970,820,21,870,41566048281004412302041467705448,54041066286024870,29062393988788322711032192⟩
theorem qZh:qXb.aEg:=⟨q41,aAv.qUL.dLS,q1n,q40,by decide+kernel⟩
def qXc:a9d:=⟨aAv.q2m,q44,2845,1977094433,3001,6000,970,820,21,870,39452867901138823064527943490384,54041066286024870,26077151477644783145093120⟩
theorem qZi:qXc.aEg:=⟨q41,aAv.qUM.dLS,q1o,q40,by decide+kernel⟩
def qXd:a9d:=⟨aAv.q2n,q44,2845,1977094433,3001,6000,970,820,21,870,37339809729648518845036946400552,54041066286024870,23669107819345977879200940⟩
theorem qZj:qXd.aEg:=⟨q41,aAv.qUN.dLS,q1p,q40,by decide+kernel⟩
def qXe:a9d:=⟨aAv.q2o,q44,2845,1977094433,3001,6000,970,820,21,870,36670643512150702561703933926800,54041066286024870,24159995302754237033659680⟩
theorem qZk:qXe.aEg:=⟨q41,aAv.qUO.dLS,q1q,q40,by decide+kernel⟩
def qXf:a9d:=⟨aAv.q2p,q44,2845,1977094433,3001,6000,970,820,21,870,36001477294652886278370921453048,54041066286024870,23023499131315011164873328⟩
theorem qZl:qXf.aEg:=⟨q41,aAv.qUP.dLS,q1r,q40,by decide+kernel⟩
def qXg:a9d:=⟨aAv.q2q,q44,2845,1977094433,3001,6000,970,820,21,870,35332433285530355013060436104528,54041066286024870,23052071584231957749471936⟩
theorem qZm:qXg.aEg:=⟨q41,aAv.qUQ.dLS,q1s,q40,by decide+kernel⟩
def qXh:a9d:=⟨aAv.q2r,q44,2845,1977094433,3001,6000,970,820,21,870,34663267068032538729727423630776,54041066286024870,22003834222262036157993856⟩
theorem qZn:qXh.aEg:=⟨q41,aAv.qUR.dLS,q1t,q40,by decide+kernel⟩
def qXi:a9d:=⟨aAv.q2s,q44,2845,1977094433,3001,6000,970,820,21,870,34174602620830694065666975124688,54041066286024870,22865674353242025719594040⟩
theorem qZo:qXi.aEg:=⟨q41,aAv.qUS.dLS,q1u,q40,by decide+kernel⟩
def qXj:a9d:=⟨aAv.q2t,q44,2845,1977094433,3001,6000,970,820,21,870,33685938173628849401606526618600,54041066286024870,24228555411621243739915920⟩
theorem qZp:qXj.aEg:=⟨q41,aAv.qUT.dLS,q1v,q40,by decide+kernel⟩
def qXk:a9d:=⟨aAv.q2u,q44,2845,1977094433,3001,6000,970,820,21,870,33197273726427004737546078112512,54041066286024870,25649651430976785091559640⟩
theorem qZq:qXk.aEg:=⟨q41,aAv.qUU.dLS,q1w,q40,by decide+kernel⟩
def qXl:a9d:=⟨aAv.q2v,q44,2845,1977094433,3001,6000,970,820,21,870,32708609279225160073485629606424,54041066286024870,27085154204236528300162640⟩
theorem qZr:qXl.aEg:=⟨q41,aAv.qUV.dLS,q1x,q40,by decide+kernel⟩
def qXm:a9d:=⟨aAv.q2w,q44,2845,1977094433,3001,6000,970,820,21,870,30234547567142912615449504581264,54041066286024870,25205480072377961630471440⟩
theorem qZs:qXm.aEg:=⟨q41,aAv.qUW.dLS,q1y,q40,by decide+kernel⟩
def qXn:a9d:=⟨aAv.q2x,q44,2845,1977094433,3001,6000,970,820,21,870,27760485855060665157413379556104,54041066286024870,21924118239644920527752480⟩
theorem qZt:qXn.aEg:=⟨q41,aAv.qUX.dLS,q1z,q40,by decide+kernel⟩
def qXo:a9d:=⟨aAv.q2y,q44,2845,1977094433,3001,6000,970,820,21,870,22812362430896170241341129505784,54041066286024870,17279271186691809216323680⟩
theorem qZu:qXo.aEg:=⟨q41,aAv.qUY.dLS,q1A,q40,by decide+kernel⟩
def qXp:a9d:=⟨aAv.q2z,q44,2845,1977094433,3001,6000,970,820,21,870,20752145123091936215607375812856,54041066286024870,16551647916391841364784368⟩
theorem qZv:qXp.aEg:=⟨q41,aAv.qUZ.dLS,q1B,q40,by decide+kernel⟩
def qXq:a9d:=⟨aAv.q2A,q44,2845,1977094433,3001,6000,970,820,21,870,18691805606912417171851094994696,54041066286024870,16611663214608141501770240⟩
theorem qZw:qXq.aEg:=⟨q41,aAv.qU0.dLS,q1C,q40,by decide+kernel⟩
def qXr:a9d:=⟨aAv.q2B,q44,2845,1977094433,3001,6000,970,820,21,870,16632909371665820486338680751380,54041066286024870,17013415277006316246206592⟩
theorem qZx:qXr.aEg:=⟨q41,aAv.qU1.dLS,q1D,q40,by decide+kernel⟩
def qXs:a9d:=⟨aAv.q2C,q44,2845,1977094433,3001,6000,970,820,21,870,15437419982968571683609063454604,54041066286024870,15655263241629249027811744⟩
theorem qZy:qXs.aEg:=⟨q41,aAv.qU2.dLS,q1E,q40,by decide+kernel⟩
def qXt:a9d:=⟨aAv.q2D,q44,2845,1977094433,3001,6000,970,820,21,870,14330172050479877482972951755696,54041066286024870,18056278942912364860068480⟩
theorem qZz:qXt.aEg:=⟨q41,aAv.qU3.dLS,q1F,q40,by decide+kernel⟩
def qXu:a9d:=⟨aAv.q2E,q44,2845,1977094433,3001,6000,970,820,21,870,13495095572733750752189682032106,54041066286024870,23525570094638620832291840⟩
theorem qZA:qXu.aEg:=⟨q41,aAv.qU4.dLS,q1G,q40,by decide+kernel⟩
def qXv:a9d:=⟨aAv.q2F,q44,2845,1977094433,3001,6000,970,820,21,870,12195609584901056331178015968822,54041066286024870,21562753914986289177435516⟩
theorem qZB:qXv.aEg:=⟨q41,aAv.qU5.dLS,q1d,q40,by decide+kernel⟩
def qXw:a9d:=⟨aAv.q2G,q44,2845,1977094433,3001,6000,970,820,21,870,13648215476535075578092249401480,54041066286024870,31725817156184836774291840⟩
theorem qZC:qXw.aEg:=⟨q41,aAv.qU6.dLS,q1e,q40,by decide+kernel⟩
def qXx:a9d:=⟨aAv.q2H,q44,2845,1977094433,3001,6000,970,820,21,870,13076501193376228795380734970342,54041066286024870,36325425811397714605515600⟩
theorem qZD:qXx.aEg:=⟨q41,aAv.qU7.dLS,q1f,q40,by decide+kernel⟩
def qXy:a9d:=⟨aAv.q2I,q44,2845,1977094433,3001,6000,970,820,21,870,13061987155614586435117008692760,54041066286024870,28979846230596377522793960⟩
theorem qZE:qXy.aEg:=⟨q41,aAv.qU8.dLS,q1g,q40,by decide+kernel⟩
def qXz:a9d:=⟨aAv.q2J,q44,2845,1977094433,3001,6000,970,820,21,870,13300564763359785256146936581724,54041066286024870,40870461407825963437911648⟩
theorem qZF:qXz.aEg:=⟨q41,aAv.qU9.dLS,q1h,q40,by decide+kernel⟩
def qXA:a9d:=⟨aAv.q2K,q44,2845,1977094433,3001,6000,970,820,21,870,13490067339690966264519787072896,54041066286024870,39821830001461959718571520⟩
theorem qZG:qXA.aEg:=⟨q41,aAv.qVa.dLS,q1i,q40,by decide+kernel⟩
def qXB:a9d:=⟨aAv.q2L,q44,2845,1977094433,3001,6000,970,820,21,870,13521861823759345828301921929458,54041066286024870,41833545191157917535380640⟩
theorem qZH:qXB.aEg:=⟨q41,aAv.qVb.dLS,q1j,q40,by decide+kernel⟩
def qXC:a9d:=⟨aAv.q2M,q44,2845,1977094433,3001,6000,970,820,21,870,13542019803047598978014765512236,54041066286024870,37000157753253178076626944⟩
theorem qZI:qXC.aEg:=⟨q41,aAv.qVc.dLS,q1k,q40,by decide+kernel⟩
def qXD:a9d:=⟨aAv.q2N,q44,2845,1977094433,3001,6000,970,820,21,1050,13564817530827727711233761922456,54041066286024870,30003659209573078501187730⟩
theorem qZJ:qXD.aEg:=⟨q41,aAv.qVd.dLS,q1l,q40,by decide+kernel⟩
def qXE:a9d:=⟨aAv.q2O,q44,2845,1977094433,3001,6000,970,820,21,1050,13804429256287730454606296192640,54041066286024870,42258537731150613825357240⟩
theorem qZK:qXE.aEg:=⟨q41,aAv.qVe.dLS,q1m,q40,by decide+kernel⟩
theorem kDO:dQB 970 1336 820 21 870 1050 3001 6000:=
 ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single qZh) (Row.extend 2 (Row.single qZi) (Row.single qZj))) (Row.extend 5 (Row.extend 4 (Row.single qZk) (Row.single qZl)) (Row.extend 6 (Row.single qZm) (Row.single qZn)))) (Row.extend 10 (Row.extend 8 (Row.single qZo) (Row.extend 9 (Row.single qZp) (Row.single qZq))) (Row.extend 12 (Row.extend 11 (Row.single qZr) (Row.single qZs)) (Row.extend 14 (Row.single qZt) (Row.single qZu))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single qZv) (Row.extend 20 (Row.single qZw) (Row.single qZx))) (Row.extend 32 (Row.extend 28 (Row.single qZy) (Row.single qZz)) (Row.extend 40 (Row.single qZA) (Row.single qZB)))) (Row.extend 68 (Row.extend 56 (Row.single qZC) (Row.extend 64 (Row.single qZD) (Row.single qZE))) (Row.extend 76 (Row.extend 72 (Row.single qZF) (Row.single qZG)) (Row.extend 78 (Row.single qZH) (Row.single qZI)))))),
  (Row.extend 90 (Row.single qZJ) (Row.single qZK))⟩
def qXF:a9d:=⟨aAv.q2P,q44,2845,1977094433,3001,6000,970,0,50,870,41566048281004412302041467705448,54041066286024870,32353613623319697446910720⟩
theorem qZL:qXF.aEg:=⟨q41,aAv.qVf.dLS,q1n,q40,by decide+kernel⟩
def qXG:a9d:=⟨aAv.q2Q,q44,2845,1977094433,3001,6000,970,0,50,870,39452867901138823064527943490384,54041066286024870,29103243620199747070315392⟩
theorem qZM:qXG.aEg:=⟨q41,aAv.qVg.dLS,q1o,q40,by decide+kernel⟩
def qXH:a9d:=⟨aAv.q2R,q44,2845,1977094433,3001,6000,970,0,50,870,37339809729648518845036946400552,54041066286024870,27226602107738289371790984⟩
theorem qZN:qXH.aEg:=⟨q41,aAv.qVh.dLS,q1p,q40,by decide+kernel⟩
def qXI:a9d:=⟨aAv.q2S,q44,2845,1977094433,3001,6000,970,0,50,870,36670643512150702561703933926800,54041066286024870,26830526478052899286598304⟩
theorem qZO:qXI.aEg:=⟨q41,aAv.qVi.dLS,q1q,q40,by decide+kernel⟩
def qXJ:a9d:=⟨aAv.q2T,q44,2845,1977094433,3001,6000,970,0,50,870,36001477294652886278370921453048,54041066286024870,25515485601142560844993152⟩
theorem qZP:qXJ.aEg:=⟨q41,aAv.qVj.dLS,q1r,q40,by decide+kernel⟩
def qXK:a9d:=⟨aAv.q2U,q44,2845,1977094433,3001,6000,970,0,50,870,35332433285530355013060436104528,54041066286024870,25453940213882786959761872⟩
theorem qZQ:qXK.aEg:=⟨q41,aAv.qVk.dLS,q1s,q40,by decide+kernel⟩
def qXL:a9d:=⟨aAv.q2V,q44,2845,1977094433,3001,6000,970,0,50,870,34663267068032538729727423630776,54041066286024870,24259742724054360638493312⟩
theorem qZR:qXL.aEg:=⟨q41,aAv.qVl.dLS,q1t,q40,by decide+kernel⟩
def qXM:a9d:=⟨aAv.q2W,q44,2845,1977094433,3001,6000,970,0,50,870,34174602620830694065666975124688,54041066286024870,25312731802380556961255264⟩
theorem qZS:qXM.aEg:=⟨q41,aAv.qVm.dLS,q1u,q40,by decide+kernel⟩
def qXN:a9d:=⟨aAv.q2X,q44,2845,1977094433,3001,6000,970,0,50,870,33685938173628849401606526618600,54041066286024870,26388268168189988777720768⟩
theorem qZT:qXN.aEg:=⟨q41,aAv.qVn.dLS,q1v,q40,by decide+kernel⟩
def qXO:a9d:=⟨aAv.q2Y,q44,2845,1977094433,3001,6000,970,0,50,870,33197273726427004737546078112512,54041066286024870,27480653460754778862237120⟩
theorem qZU:qXO.aEg:=⟨q41,aAv.qVo.dLS,q1w,q40,by decide+kernel⟩
def qXP:a9d:=⟨aAv.q2Z,q44,2845,1977094433,3001,6000,970,0,50,870,32708609279225160073485629606424,54041066286024870,28131513281716834763771310⟩
theorem qZV:qXP.aEg:=⟨q41,aAv.qVp.dLS,q1x,q40,by decide+kernel⟩
def qXQ:a9d:=⟨aAv.q20,q44,2845,1977094433,3001,6000,970,0,50,870,30234547567142912615449504581264,54041066286024870,26281735341208182699922816⟩
theorem qZW:qXQ.aEg:=⟨q41,aAv.qVq.dLS,q1y,q40,by decide+kernel⟩
def qXR:a9d:=⟨aAv.q21,q44,2845,1977094433,3001,6000,970,0,50,870,27760485855060665157413379556104,54041066286024870,23820454500777624300926592⟩
theorem qZX:qXR.aEg:=⟨q41,aAv.qVr.dLS,q1z,q40,by decide+kernel⟩
def qXS:a9d:=⟨aAv.q22,q44,2845,1977094433,3001,6000,970,0,50,870,22812362430896170241341129505784,54041066286024870,18295702251807138098807424⟩
theorem qZY:qXS.aEg:=⟨q41,aAv.qVs.dLS,q1A,q40,by decide+kernel⟩
def qXT:a9d:=⟨aAv.q23,q44,2845,1977094433,3001,6000,970,0,50,870,20752145123091936215607375812856,54041066286024870,17265203601874386192847120⟩
theorem qZZ:qXT.aEg:=⟨q41,aAv.qVt.dLS,q1B,q40,by decide+kernel⟩
def qXU:a9d:=⟨aAv.q24,q44,2845,1977094433,3001,6000,970,0,50,870,18691805606912417171851094994696,54041066286024870,17484665106042840885307648⟩
theorem qZ0:qXU.aEg:=⟨q41,aAv.qVu.dLS,q1C,q40,by decide+kernel⟩
def qXV:a9d:=⟨aAv.q25,q44,2845,1977094433,3001,6000,970,0,50,870,16632909371665820486338680751380,54041066286024870,16914915226700499761792160⟩
theorem qZ1:qXV.aEg:=⟨q41,aAv.qVv.dLS,q1D,q40,by decide+kernel⟩
def qXW:a9d:=⟨aAv.q26,q44,2845,1977094433,3001,6000,970,0,50,870,15437419982968571683609063454604,54041066286024870,17792401005823754130018560⟩
theorem qZ2:qXW.aEg:=⟨q41,aAv.qVw.dLS,q1E,q40,by decide+kernel⟩
def qXX:a9d:=⟨aAv.q27,q44,2845,1977094433,3001,6000,970,0,50,870,14330172050479877482972951755696,54041066286024870,20292925206477178088478560⟩
theorem qZ3:qXX.aEg:=⟨q41,aAv.qVx.dLS,q1F,q40,by decide+kernel⟩
def qXY:a9d:=⟨aAv.q28,q44,2845,1977094433,3001,6000,970,0,50,870,13495095572733750752189682032106,54041066286024870,20887595895755531360682828⟩
theorem qZ4:qXY.aEg:=⟨q41,aAv.qVy.dLS,q1G,q40,by decide+kernel⟩
def qXZ:a9d:=⟨aAv.q29,q44,2845,1977094433,3001,6000,970,0,50,870,12195609584901056331178015968822,54041066286024870,23578462608281886424918176⟩
theorem qZ5:qXZ.aEg:=⟨q41,aAv.qVz.dLS,q1d,q40,by decide+kernel⟩
def qX0:a9d:=⟨aAv.q3a,q44,2845,1977094433,3001,6000,970,0,50,870,13648215476535075578092249401480,54041066286024870,25540029444009133991993760⟩
theorem qZ6:qX0.aEg:=⟨q41,aAv.qVA.dLS,q1e,q40,by decide+kernel⟩
def qX1:a9d:=⟨aAv.q3b,q44,2845,1977094433,3001,6000,970,0,50,870,13076501193376228795380734970342,54041066286024870,28401335571202282032891440⟩
theorem qZ7:qX1.aEg:=⟨q41,aAv.qVB.dLS,q1f,q40,by decide+kernel⟩
def qX2:a9d:=⟨aAv.q3c,q44,2845,1977094433,3001,6000,970,0,50,870,13061987155614586435117008692760,54041066286024870,40460658760553406088122368⟩
theorem qZ8:qX2.aEg:=⟨q41,aAv.qVC.dLS,q1g,q40,by decide+kernel⟩
def qX3:a9d:=⟨aAv.q3d,q44,2845,1977094433,3001,6000,970,0,50,870,13300564763359785256146936581724,54041066286024870,30724355071989214921383840⟩
theorem qZ9:qX3.aEg:=⟨q41,aAv.qVD.dLS,q1h,q40,by decide+kernel⟩
def qX4:a9d:=⟨aAv.q3e,q44,2845,1977094433,3001,6000,970,0,50,870,13490067339690966264519787072896,54041066286024870,31376182756499770846143744⟩
theorem q0a:qX4.aEg:=⟨q41,aAv.qVE.dLS,q1i,q40,by decide+kernel⟩
def qX5:a9d:=⟨aAv.q3f,q44,2845,1977094433,3001,6000,970,0,50,870,13521861823759345828301921929458,54041066286024870,31278470728687798728873600⟩
theorem q0b:qX5.aEg:=⟨q41,aAv.qVF.dLS,q1j,q40,by decide+kernel⟩
def qX6:a9d:=⟨aAv.q3g,q44,2845,1977094433,3001,6000,970,0,50,870,13542019803047598978014765512236,54041066286024870,42771038081581984832286720⟩
theorem q0c:qX6.aEg:=⟨q41,aAv.qVG.dLS,q1k,q40,by decide+kernel⟩
def qX7:a9d:=⟨aAv.q3h,q44,2845,1977094433,3001,6000,970,0,50,1050,13564817530827727711233761922456,54041066286024870,43140351271505467143049216⟩
theorem q0d:qX7.aEg:=⟨q41,aAv.qVH.dLS,q1l,q40,by decide+kernel⟩
def qX8:a9d:=⟨aAv.q3i,q44,2845,1977094433,3001,6000,970,0,50,1050,13804429256287730454606296192640,54041066286024870,42620732161353964709693952⟩
theorem q0e:qX8.aEg:=⟨q41,aAv.qVI.dLS,q1m,q40,by decide+kernel⟩
theorem kDP:dQB 970 1336 0 50 870 1050 3001 6000:=
 ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single qZL) (Row.extend 2 (Row.single qZM) (Row.single qZN))) (Row.extend 5 (Row.extend 4 (Row.single qZO) (Row.single qZP)) (Row.extend 6 (Row.single qZQ) (Row.single qZR)))) (Row.extend 10 (Row.extend 8 (Row.single qZS) (Row.extend 9 (Row.single qZT) (Row.single qZU))) (Row.extend 12 (Row.extend 11 (Row.single qZV) (Row.single qZW)) (Row.extend 14 (Row.single qZX) (Row.single qZY))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single qZZ) (Row.extend 20 (Row.single qZ0) (Row.single qZ1))) (Row.extend 32 (Row.extend 28 (Row.single qZ2) (Row.single qZ3)) (Row.extend 40 (Row.single qZ4) (Row.single qZ5)))) (Row.extend 68 (Row.extend 56 (Row.single qZ6) (Row.extend 64 (Row.single qZ7) (Row.single qZ8))) (Row.extend 76 (Row.extend 72 (Row.single qZ9) (Row.single q0a)) (Row.extend 78 (Row.single q0b) (Row.single q0c)))))),
  (Row.extend 90 (Row.single q0d) (Row.single q0e))⟩
def qX9:a9d:=⟨aAv.q3j,q45,2827,1977094433,3001,6000,1000,0,0,870,41566048281004412302041467705448,54041066286024870,46792901783093942309337468⟩
theorem q0f:qX9.aEg:=⟨q42,aAv.qVJ.dLS,q1n,q40,by decide+kernel⟩
def qYa:a9d:=⟨aAv.q3k,q45,2827,1977094433,3001,6000,1000,0,0,870,39452867901138823064527943490384,54041066286024870,41812474716739107001754256⟩
theorem q0g:qYa.aEg:=⟨q42,aAv.qVK.dLS,q1o,q40,by decide+kernel⟩
def qYb:a9d:=⟨aAv.q3l,q45,2827,1977094433,3001,6000,1000,0,0,870,37339809729648518845036946400552,54041066286024870,39142898154942935344930680⟩
theorem q0h:qYb.aEg:=⟨q42,aAv.qVL.dLS,q1p,q40,by decide+kernel⟩
def qYc:a9d:=⟨aAv.q3m,q45,2827,1977094433,3001,6000,1000,0,0,870,36670643512150702561703933926800,54041066286024870,38948281375868218873881840⟩
theorem q0i:qYc.aEg:=⟨q42,aAv.qVM.dLS,q1q,q40,by decide+kernel⟩
def qYd:a9d:=⟨aAv.q3n,q45,2827,1977094433,3001,6000,1000,0,0,870,36001477294652886278370921453048,54041066286024870,38997765232859927141160704⟩
theorem q0j:qYd.aEg:=⟨q42,aAv.qVN.dLS,q1r,q40,by decide+kernel⟩
def qYe:a9d:=⟨aAv.q3o,q45,2827,1977094433,3001,6000,1000,0,0,870,35332433285530355013060436104528,54041066286024870,38725643250619459705240064⟩
theorem q0k:qYe.aEg:=⟨q42,aAv.qVO.dLS,q1s,q40,by decide+kernel⟩
def qYf:a9d:=⟨aAv.q3p,q45,2827,1977094433,3001,6000,1000,0,0,870,34663267068032538729727423630776,54041066286024870,37119679267422072928165888⟩
theorem q0l:qYf.aEg:=⟨q42,aAv.qVP.dLS,q1t,q40,by decide+kernel⟩
def qYg:a9d:=⟨aAv.q3q,q45,2827,1977094433,3001,6000,1000,0,0,870,34174602620830694065666975124688,54041066286024870,37108107033778705004877312⟩
theorem q0m:qYg.aEg:=⟨q42,aAv.qVQ.dLS,q1u,q40,by decide+kernel⟩
def qYh:a9d:=⟨aAv.q3r,q45,2827,1977094433,3001,6000,1000,0,0,870,33685938173628849401606526618600,54041066286024870,38395205584587153643166208⟩
theorem q0n:qYh.aEg:=⟨q42,aAv.qVR.dLS,q1v,q40,by decide+kernel⟩
def qYi:a9d:=⟨aAv.q3s,q45,2827,1977094433,3001,6000,1000,0,0,870,33197273726427004737546078112512,54041066286024870,39716317945653000131510784⟩
theorem q0o:qYi.aEg:=⟨q42,aAv.qVS.dLS,q1w,q40,by decide+kernel⟩
def qYj:a9d:=⟨aAv.q3t,q45,2827,1977094433,3001,6000,1000,0,0,870,32708609279225160073485629606424,54041066286024870,41059310243557133108805120⟩
theorem q0p:qYj.aEg:=⟨q42,aAv.qVT.dLS,q1x,q40,by decide+kernel⟩
def qYk:a9d:=⟨aAv.q3u,q45,2827,1977094433,3001,6000,1000,0,0,870,30234547567142912615449504581264,54041066286024870,38042014168483286834515968⟩
theorem q0q:qYk.aEg:=⟨q42,aAv.qVU.dLS,q1y,q40,by decide+kernel⟩
def qYl:a9d:=⟨aAv.q3v,q45,2827,1977094433,3001,6000,1000,0,0,870,27760485855060665157413379556104,54041066286024870,33243180620181333081673920⟩
theorem q0r:qYl.aEg:=⟨q42,aAv.qVV.dLS,q1z,q40,by decide+kernel⟩
def qYm:a9d:=⟨aAv.q3w,q45,2827,1977094433,3001,6000,1000,0,0,870,22812362430896170241341129505784,54041066286024870,28083172793056126300938240⟩
theorem q0s:qYm.aEg:=⟨q42,aAv.qVW.dLS,q1A,q40,by decide+kernel⟩
def qYn:a9d:=⟨aAv.q3x,q45,2827,1977094433,3001,6000,1000,0,0,870,20752145123091936215607375812856,54041066286024870,26600179319552198946666384⟩
theorem q0t:qYn.aEg:=⟨q42,aAv.qVX.dLS,q1B,q40,by decide+kernel⟩
def qYo:a9d:=⟨aAv.q3y,q45,2827,1977094433,3001,6000,1000,0,0,870,18691805606912417171851094994696,54041066286024870,27403398222951156480626880⟩
theorem q0u:qYo.aEg:=⟨q42,aAv.qVY.dLS,q1C,q40,by decide+kernel⟩
def qYp:a9d:=⟨aAv.q3z,q45,2827,1977094433,3001,6000,1000,0,0,870,16632909371665820486338680751380,54041066286024870,25248154463966925405063168⟩
theorem q0v:qYp.aEg:=⟨q42,aAv.qVZ.dLS,q1D,q40,by decide+kernel⟩
def qYq:a9d:=⟨aAv.q3A,q45,2827,1977094433,3001,6000,1000,0,0,870,15437419982968571683609063454604,54041066286024870,28401504428249980008741504⟩
theorem q0w:qYq.aEg:=⟨q42,aAv.qV0.dLS,q1E,q40,by decide+kernel⟩
def qYr:a9d:=⟨aAv.q3B,q45,2827,1977094433,3001,6000,1000,0,0,870,14330172050479877482972951755696,54041066286024870,31187277411125013224972288⟩
theorem q0x:qYr.aEg:=⟨q42,aAv.qV1.dLS,q1F,q40,by decide+kernel⟩
def qYs:a9d:=⟨aAv.q3C,q45,2827,1977094433,3001,6000,1000,0,0,870,13495095572733750752189682032106,54041066286024870,31273582504740031915184640⟩
theorem q0y:qYs.aEg:=⟨q42,aAv.qV2.dLS,q1G,q40,by decide+kernel⟩
def qYt:a9d:=⟨aAv.q3D,q45,2827,1977094433,3001,6000,1000,0,0,870,12195609584901056331178015968822,54041066286024870,37292338585340133783857712⟩
theorem q0z:qYt.aEg:=⟨q42,aAv.qV3.dLS,q1d,q40,by decide+kernel⟩
def qYu:a9d:=⟨aAv.q3E,q45,2827,1977094433,3001,6000,1000,0,0,870,13648215476535075578092249401480,54041066286024870,40396487356053084587042304⟩
theorem q0A:qYu.aEg:=⟨q42,aAv.qV4.dLS,q1e,q40,by decide+kernel⟩
def qYv:a9d:=⟨aAv.q3F,q45,2827,1977094433,3001,6000,1000,0,0,870,13076501193376228795380734970342,54041066286024870,47227267609458066286932048⟩
theorem q0B:qYv.aEg:=⟨q42,aAv.qV5.dLS,q1f,q40,by decide+kernel⟩
def qYw:a9d:=⟨aAv.q3G,q45,2827,1977094433,3001,6000,1000,0,0,870,13061987155614586435117008692760,54041066286024870,53482793903325754587665280⟩
theorem q0C:qYw.aEg:=⟨q42,aAv.qV6.dLS,q1g,q40,by decide+kernel⟩
def qYx:a9d:=⟨aAv.q3H,q45,2827,1977094433,3001,6000,1000,0,0,870,13300564763359785256146936581724,54041066286024870,55538349256126701697402368⟩
theorem q0D:qYx.aEg:=⟨q42,aAv.qV7.dLS,q1h,q40,by decide+kernel⟩
def qYy:a9d:=⟨aAv.q3I,q45,2827,1977094433,3001,6000,1000,0,0,870,13490067339690966264519787072896,54041066286024870,57407268740379380726593536⟩
theorem q0E:qYy.aEg:=⟨q42,aAv.qV8.dLS,q1i,q40,by decide+kernel⟩
def qYz:a9d:=⟨aAv.q3J,q45,2827,1977094433,3001,6000,1000,0,0,870,13521861823759345828301921929458,54041066286024870,55867148933398520509690416⟩
theorem q0F:qYz.aEg:=⟨q42,aAv.qV9.dLS,q1j,q40,by decide+kernel⟩
def qYA:a9d:=⟨aAv.q3K,q45,2827,1977094433,3001,6000,1000,0,0,870,13542019803047598978014765512236,54041066286024870,55808740446129901329619968⟩
theorem q0G:qYA.aEg:=⟨q42,aAv.qWa.dLS,q1k,q40,by decide+kernel⟩
def qYB:a9d:=⟨aAv.q3L,q45,2827,1977094433,3001,6000,1000,0,0,1050,13564817530827727711233761922456,54041066286024870,53442057498279281583694592⟩
theorem q0H:qYB.aEg:=⟨q42,aAv.qWb.dLS,q1l,q40,by decide+kernel⟩
def qYC:a9d:=⟨aAv.q3M,q45,2827,1977094433,3001,6000,1000,0,0,1050,13804429256287730454606296192640,54041066286024870,58369623978479602381056288⟩
theorem q0I:qYC.aEg:=⟨q42,aAv.qWc.dLS,q1m,q40,by decide+kernel⟩
theorem kDQ:dQB 1000 1861 0 0 870 1050 3001 6000:=
 ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single q0f) (Row.extend 2 (Row.single q0g) (Row.single q0h))) (Row.extend 5 (Row.extend 4 (Row.single q0i) (Row.single q0j)) (Row.extend 6 (Row.single q0k) (Row.single q0l)))) (Row.extend 10 (Row.extend 8 (Row.single q0m) (Row.extend 9 (Row.single q0n) (Row.single q0o))) (Row.extend 12 (Row.extend 11 (Row.single q0p) (Row.single q0q)) (Row.extend 14 (Row.single q0r) (Row.single q0s))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single q0t) (Row.extend 20 (Row.single q0u) (Row.single q0v))) (Row.extend 32 (Row.extend 28 (Row.single q0w) (Row.single q0x)) (Row.extend 40 (Row.single q0y) (Row.single q0z)))) (Row.extend 68 (Row.extend 56 (Row.single q0A) (Row.extend 64 (Row.single q0B) (Row.single q0C))) (Row.extend 76 (Row.extend 72 (Row.single q0D) (Row.single q0E)) (Row.extend 78 (Row.single q0F) (Row.single q0G)))))),
  (Row.extend 90 (Row.single q0H) (Row.single q0I))⟩
def qYD:a9d:=⟨aAv.q3N,q46,2545,1977094433,3001,6000,1468,0,0,870,41566048281004412302041467705448,54041066286024870,146784757932225656971802688⟩
theorem q0J:qYD.aEg:=⟨q43,aAv.qWd.dLS,q1n,q40,by decide+kernel⟩
def qYE:a9d:=⟨aAv.q3O,q46,2545,1977094433,3001,6000,1468,0,0,870,39452867901138823064527943490384,54041066286024870,141250872302444800235349120⟩
theorem q0K:qYE.aEg:=⟨q43,aAv.qWe.dLS,q1o,q40,by decide+kernel⟩
def qYF:a9d:=⟨aAv.q3P,q46,2545,1977094433,3001,6000,1468,0,0,870,37339809729648518845036946400552,54041066286024870,138934278781184032939876992⟩
theorem q0L:qYF.aEg:=⟨q43,aAv.qWf.dLS,q1p,q40,by decide+kernel⟩
def qYG:a9d:=⟨aAv.q3Q,q46,2545,1977094433,3001,6000,1468,0,0,870,36670643512150702561703933926800,54041066286024870,143845232517046928793433728⟩
theorem q0M:qYG.aEg:=⟨q43,aAv.qWg.dLS,q1q,q40,by decide+kernel⟩
def qYH:a9d:=⟨aAv.q3R,q46,2545,1977094433,3001,6000,1468,0,0,870,36001477294652886278370921453048,54041066286024870,145109748986883853593506304⟩
theorem q0N:qYH.aEg:=⟨q43,aAv.qWh.dLS,q1r,q40,by decide+kernel⟩
def qYI:a9d:=⟨aAv.q3S,q46,2545,1977094433,3001,6000,1468,0,0,870,35332433285530355013060436104528,54041066286024870,136126730391504030707244544⟩
theorem q0O:qYI.aEg:=⟨q43,aAv.qWi.dLS,q1s,q40,by decide+kernel⟩
def qYJ:a9d:=⟨aAv.q3T,q46,2545,1977094433,3001,6000,1468,0,0,870,34663267068032538729727423630776,54041066286024870,137058936412968524005319168⟩
theorem q0P:qYJ.aEg:=⟨q43,aAv.qWj.dLS,q1t,q40,by decide+kernel⟩
def qYK:a9d:=⟨aAv.q3U,q46,2545,1977094433,3001,6000,1468,0,0,870,34174602620830694065666975124688,54041066286024870,114581448027482666409371088⟩
theorem q0Q:qYK.aEg:=⟨q43,aAv.qWk.dLS,q1u,q40,by decide+kernel⟩
def qYL:a9d:=⟨aAv.q3V,q46,2545,1977094433,3001,6000,1468,0,0,870,33685938173628849401606526618600,54041066286024870,120358657049308322281216848⟩
theorem q0R:qYL.aEg:=⟨q43,aAv.qWl.dLS,q1v,q40,by decide+kernel⟩
def qYM:a9d:=⟨aAv.q3W,q46,2545,1977094433,3001,6000,1468,0,0,870,33197273726427004737546078112512,54041066286024870,126388588832229751689790224⟩
theorem q0S:qYM.aEg:=⟨q43,aAv.qWm.dLS,q1w,q40,by decide+kernel⟩
def qYN:a9d:=⟨aAv.q3X,q46,2545,1977094433,3001,6000,1468,0,0,870,32708609279225160073485629606424,54041066286024870,132594905582255982269133792⟩
theorem q0T:qYN.aEg:=⟨q43,aAv.qWn.dLS,q1x,q40,by decide+kernel⟩
def qYO:a9d:=⟨aAv.q3Y,q46,2545,1977094433,3001,6000,1468,0,0,870,30234547567142912615449504581264,54041066286024870,127702386400795716300074496⟩
theorem q0U:qYO.aEg:=⟨q43,aAv.qWo.dLS,q1y,q40,by decide+kernel⟩
def qYP:a9d:=⟨aAv.q3Z,q46,2545,1977094433,3001,6000,1468,0,0,870,27760485855060665157413379556104,54041066286024870,126724175199253616073573312⟩
theorem q0V:qYP.aEg:=⟨q43,aAv.qWp.dLS,q1z,q40,by decide+kernel⟩
def qYQ:a9d:=⟨aAv.q30,q46,2545,1977094433,3001,6000,1468,0,0,870,22812362430896170241341129505784,54041066286024870,100192871680651835413403904⟩
theorem q0W:qYQ.aEg:=⟨q43,aAv.qWq.dLS,q1A,q40,by decide+kernel⟩
def qYR:a9d:=⟨aAv.q31,q46,2545,1977094433,3001,6000,1468,0,0,870,20752145123091936215607375812856,54041066286024870,98873692530913229661366624⟩
theorem q0X:qYR.aEg:=⟨q43,aAv.qWr.dLS,q1B,q40,by decide+kernel⟩
def qYS:a9d:=⟨aAv.q32,q46,2545,1977094433,3001,6000,1468,0,0,870,18691805606912417171851094994696,54041066286024870,100248340897398652572562272⟩
theorem q0Y:qYS.aEg:=⟨q43,aAv.qWs.dLS,q1C,q40,by decide+kernel⟩
def qYT:a9d:=⟨aAv.q33,q46,2545,1977094433,3001,6000,1468,0,0,870,16632909371665820486338680751380,54041066286024870,80057689626038858367988608⟩
theorem q0Z:qYT.aEg:=⟨q43,aAv.qWt.dLS,q1D,q40,by decide+kernel⟩
def qYU:a9d:=⟨aAv.q34,q46,2545,1977094433,3001,6000,1468,0,0,870,15437419982968571683609063454604,54041066286024870,94658877537343545896668224⟩
theorem q00:qYU.aEg:=⟨q43,aAv.qWu.dLS,q1E,q40,by decide+kernel⟩
def qYV:a9d:=⟨aAv.q35,q46,2545,1977094433,3001,6000,1468,0,0,870,14330172050479877482972951755696,54041066286024870,104166888491068787308943808⟩
theorem q01:qYV.aEg:=⟨q43,aAv.qWv.dLS,q1F,q40,by decide+kernel⟩
def qYW:a9d:=⟨aAv.q36,q46,2545,1977094433,3001,6000,1468,0,0,870,13495095572733750752189682032106,54041066286024870,84824502887483925182738432⟩
theorem q02:qYW.aEg:=⟨q43,aAv.qWw.dLS,q1G,q40,by decide+kernel⟩
def qYX:a9d:=⟨aAv.q37,q46,2545,1977094433,3001,6000,1468,0,0,870,12195609584901056331178015968822,54041066286024870,111710206264426049855147904⟩
theorem q03:qYX.aEg:=⟨q43,aAv.qWx.dLS,q1d,q40,by decide+kernel⟩
def qYY:a9d:=⟨aAv.q38,q46,2545,1977094433,3001,6000,1468,0,0,870,13648215476535075578092249401480,54041066286024870,136156825537681499300574720⟩
theorem q04:qYY.aEg:=⟨q43,aAv.qWy.dLS,q1e,q40,by decide+kernel⟩
def qYZ:a9d:=⟨aAv.q39,q46,2545,1977094433,3001,6000,1468,0,0,870,13076501193376228795380734970342,54041066286024870,138194451348221016768725568⟩
theorem q05:qYZ.aEg:=⟨q43,aAv.qWz.dLS,q1f,q40,by decide+kernel⟩
def qY0:a9d:=⟨aAv.q4a,q46,2545,1977094433,3001,6000,1468,0,0,870,13061987155614586435117008692760,54041066286024870,147687883898347640629533312⟩
theorem q06:qY0.aEg:=⟨q43,aAv.qWA.dLS,q1g,q40,by decide+kernel⟩
def qY1:a9d:=⟨aAv.q4b,q46,2545,1977094433,3001,6000,1468,0,0,870,13300564763359785256146936581724,54041066286024870,153471182155876213138797120⟩
theorem q07:qY1.aEg:=⟨q43,aAv.qWB.dLS,q1h,q40,by decide+kernel⟩
def qY2:a9d:=⟨aAv.q4c,q46,2545,1977094433,3001,6000,1468,0,0,870,13490067339690966264519787072896,54041066286024870,161603989290564411897838080⟩
theorem q08:qY2.aEg:=⟨q43,aAv.qWC.dLS,q1i,q40,by decide+kernel⟩
def qY3:a9d:=⟨aAv.q4d,q46,2545,1977094433,3001,6000,1468,0,0,870,13521861823759345828301921929458,54041066286024870,157722350762251434678431616⟩
theorem q09:qY3.aEg:=⟨q43,aAv.qWD.dLS,q1j,q40,by decide+kernel⟩
def qY4:a9d:=⟨aAv.q4e,q46,2545,1977094433,3001,6000,1468,0,0,870,13542019803047598978014765512236,54041066286024870,158178804113523818451154176⟩
theorem q1a:qY4.aEg:=⟨q43,aAv.qWE.dLS,q1k,q40,by decide+kernel⟩
def qY5:a9d:=⟨aAv.q4f,q46,2545,1977094433,3001,6000,1468,0,0,1050,13564817530827727711233761922456,54041066286024870,151695050574042331887217536⟩
theorem q1b:qY5.aEg:=⟨q43,aAv.qWF.dLS,q1l,q40,by decide+kernel⟩
def qY6:a9d:=⟨aAv.q4g,q46,2545,1977094433,3001,6000,1468,0,0,1050,13804429256287730454606296192640,54041066286024870,164713723603201601773115184⟩
theorem q1c:qY6.aEg:=⟨q43,aAv.qWG.dLS,q1m,q40,by decide+kernel⟩
theorem kDR:dQB 1468 5588 0 0 870 1050 3001 6000:=
 ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single q0J) (Row.extend 2 (Row.single q0K) (Row.single q0L))) (Row.extend 5 (Row.extend 4 (Row.single q0M) (Row.single q0N)) (Row.extend 6 (Row.single q0O) (Row.single q0P)))) (Row.extend 10 (Row.extend 8 (Row.single q0Q) (Row.extend 9 (Row.single q0R) (Row.single q0S))) (Row.extend 12 (Row.extend 11 (Row.single q0T) (Row.single q0U)) (Row.extend 14 (Row.single q0V) (Row.single q0W))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single q0X) (Row.extend 20 (Row.single q0Y) (Row.single q0Z))) (Row.extend 32 (Row.extend 28 (Row.single q00) (Row.single q01)) (Row.extend 40 (Row.single q02) (Row.single q03)))) (Row.extend 68 (Row.extend 56 (Row.single q04) (Row.extend 64 (Row.single q05) (Row.single q06))) (Row.extend 76 (Row.extend 72 (Row.single q07) (Row.single q08)) (Row.extend 78 (Row.single q09) (Row.single q1a)))))),
  (Row.extend 90 (Row.single q1b) (Row.single q1c))⟩
end ahk.Geo.ahm.ahl.dQA
end
section
noncomputable section
namespace ahk.Geo.ahm
section
open Gauss MvPolynomial abk.Geometry Module aiS.Graph
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
namespace dRh
/-- Clear once at the smaller of the two available vertical degrees. -/
def d4p(d w j δ:ℕ):=min w (d+j+δ)
def width(d w j δ:ℕ):=min (w-2*j+(δ-j)) (d-j+2*δ)
theorem kcl{d w j δ:ℕ}(hj:j≤d)(hw:2*j≤w):
  2*j≤d4p d w j δ∧d4p d w j δ-2*j+(δ-j)≤width d w j δ:=by
 unfold d4p width
 omega
def increment(a b:ℕ):Fin 3→ℕ:= ![11,2*a,2*b]
def divisor(a b:ℕ):Fin 3→ℕ:= ![5,a,b]
def af6(d w A B a b:ℕ):Fin 3→ℕ:= ![d+5*w,A+a*w,B+b*w]
theorem size{d w j δ:ℕ}(hj:j≤d)(hw:2*j≤w)(A B a b:ℕ)(x:Fin 3):
  af6 d (d4p d w j δ) A B a b x-j*increment a b x+(δ-j)*divisor a b x ≤
   af6 (d-j) (width d w j δ) A B a b x:=by
 obtain⟨hle,hwid⟩:=kcl (δ:=δ) hj hw
 have one (n:ℕ):
   n*d4p d w j δ+(δ-j)*n≤j*(2*n)+n*width d w j δ:=by
  have hm:=Nat.mul_le_mul_left n hwid
  rw[Nat.mul_add,Nat.mul_sub] at hm
  have hs:=Nat.mul_le_mul_left n hle
  rw[mul_comm (δ-j),show j*(2*n)=n*(2*j) by ring]
  omega
 fin_cases x
 · simp[af6,increment,divisor]
   omega
 · simp[af6,increment,divisor]
   have hone:=one a
   have:=Nat.mul_le_mul_left a hle
   rw[show a*(2*j)=j*(2*a) by ring] at this
   omega
 · simp[af6,increment,divisor]
   have hone:=one b
   have:=Nat.mul_le_mul_left b hle
   rw[show b*(2*j)=j*(2*b) by ring] at this
   omega
/-- The two tag coordinates use a single base-p expansion. -/
theorem kcA{A B p:ℕ}(ha:A<p)(x:ℕ)(hb:B<x):
  A+p*B<p*x:=by
 have h:p*(B+1)≤p*x:=Nat.mul_le_mul_left p hb
 rw[Nat.mul_add,mul_one] at h
 omega
theorem agd{n τ C j k m cut:ℕ}(hc:0<C)
  (ht:n<τ*m+C*j)(hk:τ*cut+C*k≤n)(hj:j≤k):
  C*(k-j)<τ*(m-cut):=by
 rw[Nat.mul_sub,Nat.mul_sub]
 have hh:=Nat.mul_le_mul_left C hj
 omega
end dRh
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Finset
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
section
namespace dRh
variable{L T:V₃}{Q F:R}{d w A B a b j δ U k:ℕ}
def atom(L T:V₃)(U:ℕ)(e:Fin 5 →₀ ℕ):=
 MvPolynomial.X 0^e 0*T^e 1*MvPolynomial.X 1^e 3*MvPolynomial.X 2^e 4*L^(U-(e 1+2*e 2))
def project(L T:V₃)(U:ℕ):R →ₗ[Ω] Polynomial V₃:=
 (MvPolynomial.basisMonomials (Fin 5) Ω).constr Ω fun e=>
  Polynomial.C (atom L T U e)*Polynomial.X^(e 2)
theorem keP(L T:V₃)(U:ℕ)(e:Fin 5 →₀ ℕ)(c:Ω):
  project L T U (monomial e c) =
   Polynomial.C (C c*atom L T U e)*Polynomial.X^(e 2):=by
 have he:monomial e c=c•(monomial e 1:R):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 have h:project L T U (monomial e 1)=Polynomial.C (atom L T U e)*Polynomial.X^(e 2):=by
  simpa only[project,coe_basisMonomials] using
   (MvPolynomial.basisMonomials (Fin 5) Ω).constr_basis Ω
    (fun e=>Polynomial.C (atom L T U e)*Polynomial.X^(e 2)) e
 rw[he,map_smul,h,Algebra.smul_def,map_mul,mul_assoc]
 rfl
theorem d4y(L T:V₃)(U:ℕ)(Q:R):
  (project L T U Q).natDegree≤degreeOf 2 Q:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro n hn
 conv_lhs=>rw[as_sum Q,map_sum,Polynomial.finsetSum_coeff]
 refine sum_eq_zero fun e he=> ?_
 rw[keP,Polynomial.coeff_C_mul_X_pow]
 have h:e 2<n:=lt_of_le_of_lt (monomial_le_degreeOf 2 he) hn
 split<;>first | rfl | omega
def kg8(a b:ℕ):Fin 3→ℕ:= ![6,a,b]
theorem kb2{e:Fin 5 →₀ ℕ}(c:Ω)(x:Fin 3)
  (hl:∀x,degreeOf x L≤divisor a b x)(ht:∀x,degreeOf x T≤kg8 a b x)
  (he:e 0+e 1+e 2≤d)(hw:e 1+2*e 2≤U)(ha:e 3≤A)(hb:e 4≤B):
  degreeOf x (C c*atom L T U e)+e 2*increment a b x≤af6 d U A B a b x:=by
 unfold atom
 refine(Nat.add_le_add ((degreeOf_mul_le x _ _).trans (Nat.add_le_add (degreeOf_C _ _).le
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
    (degreeOf_pow_le _ _ _) ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (ht x)))))
    (degreeOf_pow_le _ _ _))) (degreeOf_pow_le _ _ _)))
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hl x))))))) (le_refl _)).trans ?_
 · have hmul (n:ℕ):e 1*n+(U-(e 1+2*e 2))*n+e 2*(2*n)=n*U:=by
    rw[show e 2*(2*n)=(2*e 2)*n by ring,←Nat.add_mul,←Nat.add_mul,
     show e 1+(U-(e 1+2*e 2))+2*e 2=U by omega,mul_comm]
   have h₁:=hmul a
   have h₂:=hmul b
   fin_cases x<;>simp[degreeOf_X,divisor,kg8,increment,af6]<;>omega
theorem d4x(hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)
  (hl:∀x,degreeOf x L≤divisor a b x)(ht:∀x,degreeOf x T≤kg8 a b x)
  (x:Fin 3)(n:ℕ)
  (hn:(project L T (d4p d w j δ) Q).coeff n≠0):
  degreeOf x ((project L T (d4p d w j δ) Q).coeff n)+n*increment a b x ≤
   af6 d (d4p d w j δ) A B a b x:=by
 let U:=d4p d w j δ
 have formula:(project L T U Q).coeff n =
   ∑e∈Q.support,(project L T U (monomial e (Q.coeff e))).coeff n:=by
  conv_lhs=>rw[as_sum Q,map_sum,Polynomial.finsetSum_coeff]
 rw[formula] at hn ⊢
 have hterm (e:Fin 5 →₀ ℕ) (he:e∈Q.support):
   degreeOf x (C (Q.coeff e)*atom L T U e)+e 2*increment a b x≤af6 d U A B a b x:=by
  obtain⟨h₁,h₂,h₃,h₄⟩:=hq e he
  have hz:=(monomial_le_degreeOf 2 he).trans hk
  exact kb2 _ _ hl ht h₁ (le_min h₂ (by omega)) h₃ h₄
 obtain⟨e,he,he'⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
 rw[keP,Polynomial.coeff_C_mul_X_pow] at he'
 have hz:n=e 2:=by split at he'<;>first | contradiction | omega
 have hm:n*increment a b x≤af6 d U A B a b x:=by
  rw[hz]
  exact le_trans (Nat.le_add_left _ _) (hterm _ he)
 refine(Nat.le_sub_iff_add_le hm).mp ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
 intro f hf
 rw[keP,Polynomial.coeff_C_mul_X_pow]
 split
 · have h:f 2=n:=by omega
   have h':=hterm f hf
   rw[h] at h'
   exact Nat.le_sub_of_add_le h'
 simp
end dRh
end
section
namespace dRh
variable{F Q:R}{L T:V₃}{d w A B j δ U:ℕ}
def kdP(F:R):V₃ →+* Root F:=(AdjoinRoot.of (plane F)).comp η
theorem kdQ[Fact (Irreducible (plane F))](hl:L≠0):kdP F L≠0:=by
 exact(map_ne_zero_iff (AdjoinRoot.of (plane F)) (AdjoinRoot.of (plane F)).injective).mpr
  ((map_ne_zero_iff η (IsFractionRing.injective V₃ Scalar)).mpr hl)
theorem kho(F:R)(i:Fin 5):
  vertical F (MvPolynomial.X i)= ![Polynomial.C (kdP F (MvPolynomial.X 0)),Polynomial.C (AdjoinRoot.root (plane F)),
   Polynomial.X,Polynomial.C (kdP F (MvPolynomial.X 1)),Polynomial.C (kdP F (MvPolynomial.X 2))] i:=by
 by_cases hi:i=2
 · subst i
   change (unpack 2 (MvPolynomial.X 2)).map (residue F)=Polynomial.X
   rw[unpack,aeval_X,if_pos rfl,Polynomial.map_X]
 rw[bcm _ (degreeOf_X_of_ne (Ne.symm hi))]
 change Polynomial.C (AdjoinRoot.mk (plane F) (plane (MvPolynomial.X i)))=_
 rw[kfh]
 fin_cases i<;>first | rfl | exact False.elim (hi rfl)
theorem khm(F:R)(c:Ω):
  vertical F (C c)=Polynomial.C (kdP F (C c)):=by
 rw[bcm _ (degreeOf_C ..)]
 change Polynomial.C (AdjoinRoot.mk (plane F) (plane (algebraMap Ω R c)))=_
 rw[plane.commutes]
 change Polynomial.C (AdjoinRoot.of (plane F) (algebraMap Ω Scalar c))=_
 rw[IsScalarTower.algebraMap_apply Ω V₃ Scalar]
 rfl
theorem khn(F:R)(e:Fin 5 →₀ ℕ)(c:Ω):
  vertical F (monomial e c) =
   Polynomial.C (kdP F (C c)*kdP F (MvPolynomial.X 0)^e 0*AdjoinRoot.root (plane F)^e 1 *
    kdP F (MvPolynomial.X 1)^e 3*kdP F (MvPolynomial.X 2)^e 4)*Polynomial.X^e 2:=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_five]
 simp only[map_mul,map_pow,kho,khm,Matrix.cons_val_zero,
  Matrix.cons_val_one,Matrix.cons_val,Matrix.cons_val_succ]
 ring
private theorem kfP{E:Type} [Field E](l t y:E)(hl:l≠0)(h:l*y=t)
  (r s:ℕ)(hs:r+2*s≤U):
  t^r*l^(U-(r+2*s))=l^U*y^r*((l^2)⁻¹)^s:=by
 have hh:l^U=l^(U-(r+2*s))*l^r*(l^2)^s:=by
  rw[←pow_mul,←pow_add,←pow_add,show U-(r+2*s)+r+2*s=U by omega]
 have hn:=pow_ne_zero s (pow_ne_zero 2 hl)
 rw[←h,hh,mul_pow,inv_pow]
 field_simp
theorem kfB[Fact (Irreducible (plane F))]
  (e:Fin 5 →₀ ℕ)(c:Ω)(hl:L≠0)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F T)
  (hu:e 1+2*e 2≤U):
  ((project L T U (monomial e c)).map η).map (AdjoinRoot.of (plane F)) =
   Polynomial.C (kdP F L^U) *
   (vertical F (monomial e c)).comp (Polynomial.C ((kdP F L^2)⁻¹)*Polynomial.X):=by
 rw[keP,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
  Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,khn,
  Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp]
 change Polynomial.C (kdP F (C c*atom L T U e))*Polynomial.X^(e 2)=_
 have key:=kfP _ _ _ (kdQ hl) hr (e 1) (e 2) hu
 rw[atom]
 simp only[map_mul,map_pow,mul_pow]
 have h:=congrArg (Polynomial.C:Root F →+* Polynomial (Root F)) key
 simp only[map_mul,map_pow] at h
 linear_combination Polynomial.C (kdP F (C c))*Polynomial.C (kdP F (MvPolynomial.X 0))^e 0 *
  Polynomial.C (kdP F (MvPolynomial.X 1))^e 3*Polynomial.C (kdP F (MvPolynomial.X 2))^e 4*Polynomial.X^e 2*h
theorem d4z[Fact (Irreducible (plane F))]
  (hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)(hl:L≠0)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F T):
  ((project L T (d4p d w j δ) Q).map η).map (AdjoinRoot.of (plane F)) =
   Polynomial.C (kdP F L^d4p d w j δ) *
   (vertical F Q).comp (Polynomial.C ((kdP F L^2)⁻¹)*Polynomial.X):=by
 rw[as_sum Q,map_sum,Polynomial.map_sum,Polynomial.map_sum,map_sum,Polynomial.sum_comp,Finset.mul_sum]
 refine Finset.sum_congr rfl fun e he=>kfB e _ hl hr ?_
 have h:=(hq e he).1
 have hz:=(monomial_le_degreeOf 2 he).trans hk
 exact le_min (hq e he).2.1 (by omega)
end dRh
end
end
section
open Gauss MvPolynomial abk.Geometry baw.baA
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace dRh
variable{F Q:R}{L T U W:V₃}{a b:ℕ}
def pull:R →ₐ[Ω] V₃:=
 aeval ![MvPolynomial.X 0,0,0,MvPolynomial.X 1,MvPolynomial.X 2]
lemma kfD(h₁:degreeOf 1 Q=0)(h₂:degreeOf 2 Q=0):
  rename kb3 (pull Q)=Q:=by
 apply MvPolynomial.hom_congr_vars (f₁:=((rename kb3).comp pull).toRingHom)
  (f₂:=RingHom.id R) (p₁:=Q) _ _ rfl
 · ext c:1
   exact((rename kb3).comp pull).commutes c
 intro i hi _
 have hi':=mem_vars_iff_degreeOf_ne_zero.mp hi
 change rename kb3 (pull (MvPolynomial.X i))=MvPolynomial.X i
 rw[pull,aeval_X]
 fin_cases i
 · exact rename_X _ 0
 · exact(hi' h₁).elim
 · exact(hi' h₂).elim
 · exact rename_X _ 1
 exact rename_X _ 2
theorem kgs(h:d4n Q 6 1 a b):
  ∃L T:V₃,Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T ∧
   (∀x,degreeOf x L≤divisor a b x)∧(∀x,degreeOf x T≤kg8 a b x):=by
 let f:=unpack 1 Q
 let v:=fun i=>pull (f.coeff i)
 have hv (i):rename kb3 (v i)=f.coeff i:=
  kfD (bcf ..) (Nat.eq_zero_of_le_zero ((h.khg (i:=i)).bound.trans (by omega)))
 have hx:f.natDegree≤1:=(bcg ..).trans
  (degreeOf_le_iff.mpr fun e he=>by have:=(h e he).2.1;omega)
 have dim (i:ℕ) (x:Fin 3):degreeOf x (v i)≤(![6-i,a,b]:Fin 3→ℕ) x:=by
  rw[←degreeOf_rename_of_injective aEo,hv,degreeOf_le_iff]
  intro e he
  obtain⟨hd,_,ha,hb⟩:=h.khg (i:=i) e he
  fin_cases x
  · change e 0≤6-i
    omega
  · exact ha
  exact hb
 refine⟨v 1,v 0,?_,dim 1,dim 0⟩
 have hp:=congrArg (Polynomial.eval (MvPolynomial.X (1:Fin 5):R))
  (Polynomial.eq_X_add_C_of_natDegree_le_one hx)
 rw[hv,hv]
 simpa only[f,khh,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
  Polynomial.eval_X] using hp
lemma kfM(F:R)(v:V₃):
  residue F (rename kb3 v)=kdP F v:=by
 induction v using MvPolynomial.induction_on with
 | C c=>
  rw[rename_C]
  exact Polynomial.C_injective (by rw[←bcm _ (degreeOf_C ..),khm])
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg]
 | mul_X f i hf=>
  rw[map_mul,map_mul,hf,map_mul,rename_X]
  congr 1
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X _))=_
  rw[kfh]
  fin_cases i<;>rfl
lemma aCd(z:Fin 5→Ω)(v:V₃):
  aeval z (rename kb3 v)=aeval (d4o z) v:=by
 have h:(aeval z).comp (rename (R:=Ω) kb3)=aeval (d4o z):=by
  ext i:1
  rw[AlgHom.comp_apply,rename_X,aeval_X,aeval_X]
  fin_cases i<;>rfl
 exact DFunLike.congr_fun h v
lemma kfe(v:V₃):pderiv 1 (rename kb3 v)=0:=by
 induction v using MvPolynomial.induction_on with
 | C c=>rw[rename_C,pderiv_C]
 | add f g hf hg=>rw[map_add,map_add,hf,hg,add_zero]
 | mul_X f i hf=>
  have h:kb3 i≠1:=by fin_cases i<;>decide
  rw[map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne h,zero_mul,mul_zero,add_zero]
lemma kb4(h:Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  pderiv 1 Q=rename kb3 L:=by
 rw[h,map_add,pderiv_mul,pderiv_X_self,kfe,kfe]
 ring
lemma kc5(hp:F∣Q)(h:Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  kdP F L*AdjoinRoot.root (plane F)=kdP F (-T):=by
 have he:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
 have hh:=map_dvd (residue F) hp
 rw[he,zero_dvd_iff,h,map_add,map_mul,kfM,kfM] at hh
 rw[map_neg]
 have hx:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
  rw[kfh]
  rfl
 exact eq_neg_of_add_eq_zero_left (by rw[←hx];exact hh)
end dRh
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Flow baE
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace dRh
variable{F:R}{H:Raw}{G:Root F}{L T U W:V₃}{a b:ℕ}
/-- If the lifted plane is L Y₁ + T, its coefficient derivative is U Y₁ + W. -/
def abE(L T U W:V₃):=
 T*L*U+T*L*pderiv 0 T-W*L^2-T^2*pderiv 0 L
lemma kcR(ht:∀x,degreeOf x T≤kg8 a b x)(x:Fin 3):
  degreeOf x (pderiv 0 T)≤divisor a b x:=by
 fin_cases x
 · have h:degreeOf 0 T≤6:=ht 0
   exact(degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_le_sub_right h 1)
 · exact(bb0 1 0 T).trans (ht 1)
 exact(bb0 2 0 T).trans (ht 2)
theorem keY(hl:∀x,degreeOf x L≤divisor a b x)
  (ht:∀x,degreeOf x T≤kg8 a b x)
  (hu:∀x,degreeOf x U≤divisor a b x)(hw:∀x,degreeOf x W≤kg8 a b x)(x:Fin 3):
  degreeOf x (abE L T U W)≤degreeOf x L+increment a b x:=by
 have key:kg8 a b x+divisor a b x=increment a b x:=by
  fin_cases x<;>simp[divisor,kg8,increment,two_mul]
 have hmid (v:V₃) (hv:degreeOf x v≤divisor a b x):
   degreeOf x (T*L*v)≤degreeOf x L+increment a b x:=by
  have hh:=degreeOf_mul_le x T L
  have:=ht x
  exact(degreeOf_mul_le x _ _).trans (by omega)
 refine(degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le
  ((degreeOf_add_le _ _ _).trans (max_le (hmid _ (hu x)) (hmid _ (kcR ht x)))) ?_)) ?_)
 · have h₀:=hl x
   have h₁:=hw x
   have h₂:=degreeOf_pow_le x L 2
   exact(degreeOf_mul_le x _ _).trans (by omega)
 · by_cases h:degreeOf 0 L=0
   · have hz:pderiv 0 L=0:=
      pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
     simp[hz]
   have h₀:=ht x
   have h₁:=degreeOf_pow_le x T 2
   have h₂:=bb0 x 0 L
   have h₃:=degreeOf_pderiv_le_sub_one 0 L
   refine(degreeOf_mul_le x _ _).trans ?_
   fin_cases x<;>simp[kg8,increment] at h₀ h₁ h₂ ⊢<;>omega
lemma kb7(h:bb4 H=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  dZ5 H=rename kb3 (2*L):=by
 have he:dZ5 H=2*pderiv 1 (bb4 H):=by
  rw[dZ5,Flow.slope,map_mul,map_ofNat,bb4,pderiv_map]
 rw[he,kb4 h,map_mul,map_ofNat]
theorem keZ[Fact (Irreducible (plane F))]
  (h:bb4 H=rename kb3 L*MvPolynomial.X 1+rename kb3 T)
  (h':bb4 (kff H)=rename kb3 U*MvPolynomial.X 1+rename kb3 W)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F (-T)):
  kdP F (abE L T U W)= -(kdP F L^2*residue F (d0l H)):=by
 have hd:d0l H=bb4 (kff H)+MvPolynomial.X 1*pderiv 0 (bb4 H):=by
  rw[d0l,aaE,map_add,map_mul,show bb4 (MvPolynomial.X 1)=MvPolynomial.X 1 from map_X ..,
   bb4,pderiv_map]
 have hx:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
  rw[kfh]
  rfl
 have d₀ (v:V₃):pderiv 0 (rename kb3 v)=rename kb3 (pderiv 0 v):=
  pderiv_rename aEo 0 v
 rw[hd,h',h,map_add (pderiv 0),pderiv_mul,d₀,d₀,pderiv_X_of_ne (by decide:(1:Fin 5)≠0)]
 rw[map_neg] at hr
 have he:kdP F T= -(kdP F L*AdjoinRoot.root (plane F)):=by rw[hr,neg_neg]
 simp only[abE,map_mul,map_pow,map_sub,map_add,map_zero,kfM,hx,he]
 ring
structure Data(F:R) [Fact (Irreducible (plane F))] (H:Raw) (G:Root F) (a b:ℕ) (L T den num:V₃):Prop where
 aGe:L≠0
 akE:den≠0
 cop:IsRelPrime den num
 root:kdP F L*AdjoinRoot.root (plane F)=kdP F T
 graph:(kdP F L^2)⁻¹*AdjoinRoot.of (plane F) (η num/η den)=G
 regular:∀z,Regular F (dZ8 H) (dZ5 H) z→aeval (d4o z) den≠0
 d4v:∀x,degreeOf x L≤divisor a b x
 d4F:∀x,degreeOf x T≤kg8 a b x
 d4q:∀x,degreeOf x den≤divisor a b x
 d4w:∀x,degreeOf x num≤degreeOf x den+increment a b x
theorem kfF[Fact (Irreducible (plane F))]
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(hf:F∣bb4 H)(hh:Flow.ajh H 6 1 a b):
  ∃L T den num:V₃,Data F H G a b L T den num:=by
 obtain⟨L,T,h,hl,ht⟩:=kgs (kcT hh)
 have h':Flow.ajh (kff H) 6 1 a b:=fun e he=>hh e (kgD _ he)
 obtain⟨U,W,hs,hu,hw⟩:=kgs (kcT h')
 have hr:=kc5 hf h
 have hn:=keZ h hs hr
 have hb:=kb7 h
 have hd:=law.kb8
 rw[hb,kfM] at hd
 have hm:(2:V₃)*L≠0:=by intro hz;rw[hz,map_zero] at hd;contradiction
 have hL:=right_ne_zero_of_mul hm
 have ad4:=keY hl ht hu hw
 obtain⟨den,num,g,hcop,hden,hN⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors _ hm (abE L T U W)
 have hgd:g*den≠0:=by rwa[hden]
 have hg:=left_ne_zero_of_mul hgd
 have hde:=right_ne_zero_of_mul hgd
 have hhg (x:Fin 3):degreeOf x g+degreeOf x den=degreeOf x L:=by
  rw[←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
   show(2:V₃)=C (2:Ω) by rw[map_ofNat],degreeOf_C,zero_add]
 refine⟨L,-T,den,num,hL,hde,hcop,hr,?_,?_,hl,fun x=>by rw[degreeOf_neg];exact ht x,?_,?_⟩
 · have hbal:=law.balance.equation
   rw[hb,kfM] at hbal
   have h₀:kdP F L≠0:=kdQ hL
   have h₁:kdP F den≠0:=kdQ hde
   have h₂:kdP F g≠0:=kdQ hg
   rw[map_div₀]
   change (kdP F L^2)⁻¹*(kdP F num/kdP F den)=G
   apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
   apply mul_left_cancel₀ h₂
   rw[←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
   ring
 · intro z hz
   have hactive:=hz.active
   rw[hb,aCd,←hden,map_mul] at hactive
   exact right_ne_zero_of_mul hactive
 · intro x
   have:=hhg x
   have:=hl x
   omega
 intro x
 by_cases he:num=0
 · simp[he]
 have hh':=ad4 x
 rw[←hN,degreeOf_mul_eq hg he] at hh'
 have:=hhg x
 omega
end dRh
end
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm.dRh
open Gauss Polynomial abk.Geometry baw.baA
open MvPolynomial (degreeOf)
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
private lemma khi{E:Type} [Field E]{j:ℕ}{v t a b g:E}{Q H:Polynomial E}
  (hv:v≠0)(ht:t≠0)(he:a*t*g=b)
  (hp:C v*Q.comp (C t⁻¹*Polynomial.X)=(C a*Polynomial.X-C b)^j*H):
  (Polynomial.X-C g)^j∣Q:=by
 have h:=congrArg (fun p:Polynomial E=>p.comp (C t*Polynomial.X)) hp
 have hl:C a*(C t*Polynomial.X)-C b=C (a*t)*(Polynomial.X-C g):=by
  rw[←he,map_mul,map_mul]
  ring
 have hm:C t⁻¹*(C t*Polynomial.X)=Polynomial.X:=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
 rw[mul_comp,C_comp,comp_assoc,mul_comp,C_comp,X_comp,hm,comp_X,
  mul_comp,pow_comp,sub_comp,mul_comp,C_comp,X_comp,C_comp,hl,mul_pow] at h
 refine⟨C v⁻¹*C (a*t)^j*H.comp (C t*Polynomial.X),?_⟩
 have hn:C v≠0:=(map_ne_zero_iff _ C_injective).mpr hv
 apply mul_left_cancel₀ hn
 rw[h]
 have hc:C v*C v⁻¹=(1:Polynomial E):=by rw[←map_mul,mul_inv_cancel₀ hv,map_one]
 linear_combination -(Polynomial.X-C g)^j*C (a*t)^j*H.comp (C t*Polynomial.X)*hc
variable{F Q:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B j δ k:ℕ}
theorem Data.divides(g:Data F H G a b L T den num)
  (hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)
  (hz:∀i<k,aiS.Graph.jet den num i (project L T (d4p d w j δ) Q)=0):
  (Polynomial.X-C G)^k∣vertical F Q:=by
 obtain⟨M,hM⟩:=aiS.Graph.factor (P:=project L T (d4p d w j δ) Q)
  (j:=k) g.akE g.cop hz
 have hp:=d4z hq hk g.aGe g.root
 simp only[hM,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_C,map_X] at hp
 have hl:kdP F L≠0:=kdQ g.aGe
 have hc:kdP F den*kdP F L^2*G=kdP F num:=by
  have hh:=g.graph
  rw[map_div₀] at hh
  change (kdP F L^2)⁻¹*(kdP F num/kdP F den)=G at hh
  rw[←hh,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ hl),mul_div_cancel₀ _ (kdQ g.akE)]
 exact khi (pow_ne_zero _ hl) (pow_ne_zero _ hl) hc hp.symm
end ahk.Geo.ahm.dRh
end
noncomputable section
namespace ahk.Geo.ahm
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
namespace dRh
def d4r(d w A B a b k j:ℕ):=af6 (d-j) (width d w j (k-j)) A B a b
def charge(d w A B a b k p:ℕ)(s:ℕ→ℚ):=
 ∑j∈Finset.range (k+1),let r:=d4r d w A B a b k j;
               ticket (r 0) (r 1+p*r 2) (s j)
theorem Data.slice{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {den num L T:V₃}{p i τ t c n k d w A B a b:ℕ}{μ:ℚ}
  {m:ℕ→ℕ}{u s:ℕ→ℚ}{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(hm:∀j≤k,t*i+c*j+τ*(m j-1)<n)
  (hd:k≤d)(hw:2*k≤w)
  (hfact:∀j≤k,(j.factorial:Ω)≠0)
  (Q:V →ₗ[Ω] R)(hq:∀v,d4n (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤k)
  (hon:∀v, ∃q,vertical F q=vertical F (Q v) ∧
   ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) (F^i*q) n)
  (ha:∀j≤k,A+a*width d w j (k-j)<p)
  (he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hμ:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*(d4r d w A B a b k j 0))≤u j*m j)
  (hcut:∀j≤k,let r:=d4r d w A B a b k j;
           aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  let P:=(project L T (min w (d+k))).comp Q
  (finrank Ω (LinearMap.range P):ℚ)≤charge d w A B a b k p s:=by
 let P:=(project L T (min w (d+k))).comp Q
 have hp (v):(P v).natDegree≤k:=(d4y _ _ _ (Q v)).trans (hk v)
 refine kd2 (p:=p) (s:=s) (u:=u) (m:=m) g.akE g.cop P hp (increment a b)
  (af6 d (min w (d+k)) A B a b) (divisor a b) (d4r d w A B a b k)
  g.d4q g.d4w ?_ ?_ ha he hy (fun z hz=>g.regular _ (reg z hz)) ?_
  hi hprice hμ hm' hu hl hs hcut
 · intro v x l
   simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero,Nat.zero_add] using
    d4x (j:=0) (δ:=k) (hq v) (by simpa using hk v) g.d4v g.d4F x l
 · intro j hj x
   have h:=size (δ:=k-j) (hj.trans hd) (by omega:2*j≤w) A B a b x
   rw[d4p,add_assoc d j _,Nat.add_sub_of_le hj] at h
   exact h
 intro j hj v hjets z hz
 have hk':degreeOf 2 (Q v)≤0+k:=by simpa using hk v
 obtain⟨M,hM⟩:=g.divides (j:=0) (δ:=k) (k:=j) (hq v) hk'
  (by simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero] using hjets)
 have hscale:=d4z (j:=0) (δ:=k) (hq v) hk' g.aGe g.root
 simp only[d4p,Nat.add_zero] at hscale
 obtain⟨q,heq,hwq⟩:=hon v
 rw[←heq] at hscale hM
 exact law.d4A (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
  (le_max_left (degreeOf 2 q) k) hM (hj.trans (le_max_right _ _))
  (hfact j hj) g.akE g.aGe ((hp v).trans (Nat.add_sub_of_le hj).symm.le)
  (le_min (by omega) (by omega):2*j≤ min w (d+k)) g.graph hscale
end dRh
end ahk.Geo.ahm
end
end
section
noncomputable section
namespace ahk.Geo.ahm.dRh
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
section
variable{P:Ideal R}{d w A B d₀ w₀ i j n:ℕ}{F Q J D N:R}{G:Root F}
section
structure baG where
 x:ℕ
 y:ℕ
 a:ℕ
 b:ℕ
 A:ℕ
 B:ℕ
 dQS:ℕ
 dQT:ℕ
def dRf(F:R)(A B d₀ w₀:ℕ):baG:=
 ⟨bbh F,bbi F,bbf F,bbg F,A,B,d₀,w₀⟩
def allowed(q:baG)(i j:ℕ)(e:kbU):Prop:=
 e 0+e 1+e 2+q.x*i+j≤q.dQS ∧
 e 1+2*e 2+q.y*i+2*j≤q.dQT ∧
 e 3+q.a*i<q.A∧e 4+q.b*i<q.B
def bin(q:baG)(i j:ℕ):System:=
 restrictSupport Ω {e | allowed q i j e}
variable{q:baG}{e:kbU}
theorem bbc:Q∈bin q i j↔ ∀e∈Q.support,allowed q i j e:=by
 rw[bin,mem_restrictSupport_iff]
 exact⟨fun h e he=>h he,fun h _ he=>h _ he⟩
instance kb5 (q:baG) (i j:ℕ):Module.Finite Ω (bin q i j):=by
 have:=(fyC slots Ω q.dQS q.dQT ![q.A,q.B]).2
 apply Submodule.finiteDimensional_of_le (S₂:=ba8 slots Ω q.dQS q.dQT ![q.A,q.B])
 intro Q hQ
 rw[ba8,mem_restrictSupport_iff]
 intro e he
 obtain⟨h₁,h₂,h₃,h₄⟩:=bbc.mp hQ _ he
 refine⟨show e 0+e 1+e 2≤q.dQS by omega,show e 1+2*e 2≤q.dQT by omega,?_⟩
 intro k;fin_cases k
 · exact(Nat.le_add_right (e 3) _).trans h₃.le
 exact(Nat.le_add_right (e 4) _).trans h₄.le
theorem bcv(hn:Q≠0):
  Q∈bin q i j↔wt (fsQ slots) Q+q.x*i+j≤q.dQS ∧
   wt (fsP slots) Q+q.y*i+2*j≤q.dQT ∧
   degreeOf 3 Q+q.a*i<q.A∧degreeOf 4 Q+q.b*i<q.B:=by
 rw[bbc]
 constructor
 · intro h
   have he:=support_nonempty.mpr hn
   obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ he (fsQ slots)
   obtain⟨v,hv,ev⟩:=exists_mem_eq_sup _ he (fsP slots)
   obtain⟨s,hs,es⟩:=exists_mem_eq_sup _ he (fun e:kbU=>e 3)
   obtain⟨t,ht,et⟩:=exists_mem_eq_sup _ he (fun e:kbU=>e 4)
   rw[wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
   exact⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
 rintro ⟨hx,hy,ha,hb⟩ e he
 exact⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=fsQ slots) he) _) _) hx,
  le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=fsP slots) he) _) _) hy,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem d8c(p:baC P F d):
  F*Q∈bin (dRf F A B d₀ w₀) i j↔Q∈bin (dRf F A B d₀ w₀) (i+1) j:=by
 by_cases h:Q=0
 · simp[h]
 rw[bcv (mul_ne_zero p.prime.ne_zero h),bcv h,wt,wt,
  bcA _ (bcs slots) p.prime.ne_zero h,
  bcA _ (bcr slots) p.prime.ne_zero h,
  degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
 simp only[dRf,bbh,bbf,bbg,wt,Nat.mul_succ]
 have hi:=p.index
 unfold wt at hi
 omega
end
section
variable{q:baG}{e:kbU}{U:System}
/- SexticSplit -/
section
def bcq(q:baG)(i j:ℕ):System:=
 bin q i 0⊓restrictSupport Ω {e | e 2<j}
instance kdr (q:baG) (i j:ℕ):Module.Finite Ω (bcq q i j):=
 Submodule.finiteDimensional_of_le (show bcq q i j≤bin q i 0 from inf_le_left)
theorem bct(hn:Q≠0)(h:Q∈bcq q i j):degreeOf 2 Q<j:=by
 rw[degreeOf_eq_sup]
 obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e:kbU=>e 2)
 rw[eu]
 exact(mem_restrictSupport_iff Ω).mp h.2 hu
theorem bcp(q:baG)(i j:ℕ)(U:System):
  bcq q i j⊓times (MvPolynomial.X 2^j) U= ⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨h,Q,hQ,rfl⟩
 by_cases hn:MvPolynomial.X 2^j*Q=0
 · exact hn
 have he:=bct hn h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
  degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X,ite_eq_left rfl,mul_one] at he
 omega
theorem kbW:
  allowed q i 0 (e+Finsupp.single 2 j)↔allowed q i j e:=by
 simp[allowed]
 omega
theorem keO(h:allowed q i j e)(c:Ω):monomial e c∈bin q i j:=by
 intro d hd
 have:=support_monomial_subset hd
 rwa[mem_singleton.mp this]
theorem anw(q:baG)(i j:ℕ):
  bcq q i j⊔times (MvPolynomial.X 2^j) (bin q i j)=bin q i 0:=by
 apply le_antisymm
 · refine sup_le inf_le_left ?_
   rintro _ ⟨Q,hQ,rfl⟩
   rw[LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
   apply Submodule.sum_mem
   intro e he
   rw[mul_comm,←monomial_add_single]
   exact keO (kbW.mpr (bbc.mp hQ e he)) _
 intro Q hQ
 rw[as_sum Q]
 apply Submodule.sum_mem
 intro e he
 have ha:=bbc.mp hQ e he
 by_cases hl:e 2<j
 · refine Submodule.mem_sup_left ⟨keO ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
   intro d hd
   rwa[mem_singleton.mp (support_monomial_subset hd)]
 apply Submodule.mem_sup_right
 let e':=e-Finsupp.single 2 j
 have hd:e'+Finsupp.single 2 j=e:=tsub_add_cancel_of_le
  (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
 have h':allowed q i j e':=kbW.mp (by rwa[hd])
 refine⟨_,keO h' (Q.coeff e),?_⟩
 rw[LinearMap.mulLeft_apply,mul_comm,←monomial_add_single,hd]
end
/- SexticRank -/
section
theorem d4V(p:baC P F d)(hu:U≤bin (dRf F A B d₀ w₀) 0 0)(i:ℕ):
  bbj U F i≤bin (dRf F A B d₀ w₀) i 0:=by
 induction i with
 | zero=>rwa[d4W]
 | succ i ih=>exact fun _ h=>(d8c p).mp (ih (kgx.mp h))
end
end
end
/- IrisRadialMass -/
section
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
def kbO(q:baG)(i j:ℕ):=
 Shelf (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)×Fin (q.A-q.a*i)×Fin (q.B-q.b*i)
instance (q:baG) (i j:ℕ):Fintype (kbO q i j):=by
 unfold kbO;infer_instance
def toShelf(q:baG)(i j:ℕ)(e: ↥({e | allowed q i j e}:Set kbU)):kbO q i j:=by
 have h:allowed q i j e.val:=e.property
 unfold allowed at h
 refine⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
  ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
 · omega
 omega
def ke1(q:baG)(i j:ℕ)(z:kbO q i j): ↥({e | allowed q i j e}:Set kbU):=by
 rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
 refine⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
 change u+v+w+q.x*i+j≤q.dQS∧v+2*w+q.y*i+2*j≤q.dQT ∧
  a+q.a*i<q.A∧b+q.b*i<q.B
 dsimp only at hv hu
 omega
def kf2(q:baG)(i j:ℕ):
  ↥({e | allowed q i j e}:Set kbU) ≃ kbO q i j where
 toFun:=toShelf q i j
 invFun:=ke1 q i j
 left_inv:=by
  intro e
  apply Subtype.ext
  ext k
  fin_cases k<;>rfl
 right_inv:=by
  rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rfl
theorem d48(q:baG)(i j:ℕ):
  6*finrank Ω (bin q i j)=baq (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i):=by
 let:=Fintype.ofEquiv _ (kf2 q i j).symm
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
  Fintype.card_congr (kf2 q i j)]
 unfold kbO
 rw[Fintype.card_prod,kf3,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,bbD]
 ring
end
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Module
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
lemma take_left(S T U:System)(hd:S⊓T= ⊥)(hu:U≤S⊔T):
  ∃Q:U →ₗ[Ω] R, ∀v,Q v∈S∧(v:R)-Q v∈T:=by
 have pick (v:U):∃q:R,q∈S∧(v:R)-q∈T:=by
  obtain⟨q,hq,r,hr,he⟩:=Submodule.mem_sup.mp (hu v.property)
  exact⟨q,hq,by rw[←he,add_sub_cancel_left];exact hr⟩
 choose q hq hr using pick
 have unique (v:U) (r:R) (h:r∈S) (h':(v:R)-r∈T):q v=r:=by
  have hm:q v-r∈S⊓T:=
   ⟨S.sub_mem (hq v) h,by have ha:=T.sub_mem h' (hr v);rw[sub_sub_sub_cancel_left] at ha;exact ha⟩
  rw[hd,Submodule.mem_bot] at hm
  exact sub_eq_zero.mp hm
 have add (x y:U):q (x+y)=q x+q y:=by
  apply unique _ _ (S.add_mem (hq x) (hq y))
  rw[Submodule.coe_add,add_sub_add_comm]
  exact T.add_mem (hr x) (hr y)
 have smul (c:Ω) (x:U):q (c•x)=c•q x:=by
  apply unique _ _ (S.smul_mem c (hq x))
  rw[Submodule.coe_smul_of_tower,←smul_sub]
  exact T.smul_mem c (hr x)
 exact⟨⟨⟨q,add⟩,smul⟩,fun v=>⟨hq v,hr v⟩⟩
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B k i:ℕ}
theorem Data.kfA(g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  {Q:R}(hq:d4n Q d w A B)(hk:degreeOf 2 Q≤k)
  (hz:project L T (min w (d+k)) Q=0):F∣Q:=by
 have hp:=d4z (j:=0) (δ:=k) hq (by simpa using hk) g.aGe g.root
 simp only[d4p,Nat.add_zero,hz,Polynomial.map_zero] at hp
 have hl:kdP F L≠0:=kdQ g.aGe
 have hc:=(map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr
  (pow_ne_zero (min w (d+k)) hl)
 have he:=(mul_eq_zero.mp hp.symm).resolve_left hc
 have eq:=congrArg (fun f:Polynomial (Root F)=>
  f.comp (Polynomial.C (kdP F L^2)*Polynomial.X)) he
 have hm:Polynomial.C ((kdP F L^2)⁻¹) *
   (Polynomial.C (kdP F L^2)*Polynomial.X)=Polynomial.X:=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ hl),map_one,one_mul]
 simp only[Polynomial.comp_assoc,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,
  hm,Polynomial.comp_X,Polynomial.zero_comp] at eq
 exact bcl law.prime law.free law.balance.positive eq
lemma d8j{v q:R}{V:System}(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (h:v-q∈times F V):vertical F v=vertical F q:=by
 obtain⟨r,_,hr⟩:=h
 change F*r=v-q at hr
 have hzero:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
 rw[←sub_eq_zero,←map_sub,←hr,map_mul,bcm _ law.free,hzero,map_zero,zero_mul]
end
section
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B k i j n d₀ w₀:ℕ}
variable{U:System}{P:Ideal R}
theorem Data.d8v(g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (S:System)[Module.Finite Ω S][Module.Finite Ω (bbj U F (i+1))]
  (hs:S≤bbj U F i)
  (Q:S →ₗ[Ω] R)(hq:∀v,d4n (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤k)
  (he:∀v:S,vertical F (v:R)=vertical F (Q v)):
  let φ:=(project L T (min w (d+k))).comp Q
  finrank Ω S≤finrank Ω (bbj U F (i+1))+finrank Ω (LinearMap.range φ):=by
 let φ:=(project L T (min w (d+k))).comp Q
 have hc:(LinearMap.ker φ).map S.subtype≤times F (bbj U F (i+1)):=by
  rintro _ ⟨v,hv,rfl⟩
  have hz:=g.kfA law (hq v) (hk v) (show φ v=0 from hv)
  have hv₀:vertical F (v:R)=0:=by
   obtain⟨r,hr⟩:=hz
   have hf:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
   rw[he,hr,map_mul,bcm _ law.free,hf,map_zero,zero_mul]
  obtain⟨q,hq'⟩:=bcl law.prime law.free law.balance.positive hv₀
  exact⟨q,kgx.mpr (by rw[←hq'];exact hs v.property),hq'.symm⟩
 have hu:=Submodule.finrank_mono hc
 rw[bcx law.prime.ne_zero,←(Submodule.equivMapOfInjective S.subtype
  S.subtype_injective (LinearMap.ker φ)).finrank_eq] at hu
 change _≤_+finrank Ω (LinearMap.range φ)
 rw[←φ.finrank_range_add_finrank_ker,add_comm]
 exact Nat.add_le_add_right hu _
theorem kgv(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hu:U≤bin (dRf F A B d₀ w₀) 0 0)(i j:ℕ)(M:ℚ)
  (ad3:∀(S:System)[Module.Finite Ω S],S≤bbj U F i →
   ∀Q:S →ₗ[Ω] R,(∀v,Q v∈bcq (dRf F A B d₀ w₀) i j) →
   (∀v:S,vertical F (v:R)=vertical F (Q v)) →
   (finrank Ω S:ℚ)≤finrank Ω (bbj U F (i+1))+M):
  let q:=dRf F A B d₀ w₀
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M:=by
 let q:=dRf F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 let T:=bcq q i j⊔times F V
 let B₀:=bin q i 0
 have hi:=d4V l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (d4V l hu (i+1))
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(d8c l).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔bbj U F i≤B₀:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (anw q i j)) hi
 have h₂:=Submodule.finrank_mono h₁
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T (bbj U F i)
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have h₇:=le_antisymm ((inf_le_inf_left (bcq q i j) h₀).trans_eq
  (bcp _ _ _ _)) bot_le
 let S:=T⊓bbj U F i
 obtain⟨Q,hQ⟩:=take_left _ _ S h₇ inf_le_left
 have h₃:=ad3 S inf_le_right Q (fun v=>(hQ v).1) (fun v=>d8j law (hQ v).2)
 rw[h₇,finrank_bot,add_zero,bcx law.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[bcp,finrank_bot,add_zero,anw,bcx hw] at h₆
 dsimp only[V] at h₅
 rw[bcx hw] at h₅
 have hdim:finrank Ω (bbj U F i)+finrank Ω (bin q (i+1) j) ≤
   finrank Ω S+finrank Ω (bin q i j):=by
  dsimp only[S,T,B₀,V,q] at *
  omega
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hr
 change (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M
 linarith only[hr,h₃]
end
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
def baG.depth(q:baG)(i:ℕ):=q.dQS-q.x*i
def baG.agE(q:baG)(i:ℕ):=q.dQT-q.y*i
def baG.left(q:baG)(i:ℕ):=q.A-q.a*i-1
def baG.right(q:baG)(i:ℕ):=q.B-q.b*i-1
def baG.sizes(q:baG)(i k j:ℕ):=
 d4r (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b k j
def aha(q:baG)(i j:ℕ):ℚ:=(finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)
/-- The numerical tests use only the tag and jet dimensions, the two lower
bounds on the tag orders, the common tangent weight and the point price. -/
structure Row(q:baG) (i τ t c n p M:ℕ) (μ:ℚ) where
 k:ℕ
 m:ℕ→ℕ
 u:ℕ→ℚ
 s:ℕ→ℚ
 hd:k≤q.depth i
 hw:2*k≤q.agE i
 hx:∀j≤k,(j.factorial:Ω)≠0
 ht:∀j≤k,t*i+c*j+τ*(m j-1)<n
 ha:∀j≤k,q.sizes i k j 1<p
 hm:∀j≤k,0< m j
 hu:∀j≤k,0≤u j
 hl:∀j≤k,u j<1
 hs:∀j≤k,μ*((1-(s j)^2)*(q.sizes i k j 0))≤u j*m j
 cut:∀j≤k,let r:=q.sizes i k j;
  aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def Row.pay(r:Row q i τ t c n p M μ):=
 charge (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b r.k p r.s
lemma d8a{v:R}(hv:v∈bcq q i (k+1)):
  d4n v (q.depth i) (q.agE i) (q.left i) (q.right i)∧degreeOf 2 v≤k:=by
 constructor
 · intro e he
   obtain⟨h₁,h₂,h₃,h₄⟩:=bbc.mp hv.1 e he
   unfold baG.depth baG.agE baG.left baG.right
   omega
 rw[degreeOf_le_iff]
 intro e he
 exact Nat.le_of_lt_succ ((mem_restrictSupport_iff Ω).mp hv.2 he)
theorem Data.step(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v n)
  (r:Row (dRf F A B d₀ w₀) i τ t c n p Δ.card μ):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   aha (dRf F A B d₀ w₀) i (r.k+1)+r.pay:=by
 have hfin:=Submodule.finiteDimensional_of_le (d4V l hU (i+1))
 refine kgv law l hU i (r.k+1) r.pay ?_
 intro S inst hs Q hq hv
 have hd:=fun v=>(d8a (hq v)).1
 have hk:=fun v=>(d8a (hq v)).2
 have hproj:=g.slice law reg tag ht hc r.ht r.hd r.hw r.hx Q hd hk
  (fun v=>⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs r.cut
 have hker:=Nat.cast_le (α:=ℚ) |>.mpr (g.d8v law S hs Q hd hk hv)
 rw[Nat.cast_add] at hker
 exact hker.trans (add_le_add (le_refl _) hproj)
lemma d4S(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)(i:ℕ):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   aha (dRf F A B d₀ w₀) i 0:=by
 have hfin:=Submodule.finiteDimensional_of_le (d4V l hU (i+1))
 rw[←add_zero (aha _ _ _)]
 refine kgv law l hU i 0 0 ?_
 intro S inst hs Q hq hv
 have hsub:S≤times F (bbj U F (i+1)):=by
  intro f hf
  let v:S:=⟨f,hf⟩
  have h₀:Q v=0:=by
   by_contra hn
   exact Nat.not_lt_zero _ (bct hn (hq v))
  have hh:vertical F f=0:=(hv v).trans (by rw[h₀,map_zero])
  obtain⟨u,hu⟩:=bcl law.prime law.free law.balance.positive hh
  exact⟨u,kgx.mpr (by rw[←hu];exact hs hf),hu.symm⟩
 have h:=Submodule.finrank_mono hsub
 rw[bcx law.prime.ne_zero] at h
 rw[add_zero]
 exact_mod_cast h
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Module Finset
open scoped Classical
theorem bco{i j k l:ℕ}(q:baG)(hi:i≤k)(hj:j≤l):bin q k l≤bin q i j:=by
 intro Q hQ
 refine bbc.mpr ?_
 intro e he
 obtain⟨hx,hy,ha,hb⟩:=bbc.mp hQ _ he
 have hx':=Nat.mul_le_mul_left q.x hi
 have hy':=Nat.mul_le_mul_left q.y hi
 have ha':=Nat.mul_le_mul_left q.a hi
 have hb':=Nat.mul_le_mul_left q.b hi
 unfold allowed
 omega
lemma dZM(q:baG)(i j:ℕ):0≤aha q i j:=
 sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono (bco q (Nat.le_succ i) le_rfl)))
lemma dQL{q:baG}{i j:ℕ}
  (h:q.dQS<q.x*i+j∨q.dQT<q.y*i+2*j∨q.A≤q.a*i∨q.B≤q.b*i):
  bin q i j= ⊥ := by
 refine le_bot_iff.mp ?_
 intro f hf
 rw[Submodule.mem_bot]
 by_contra hn
 obtain⟨e,he⟩:=support_nonempty.mpr hn
 obtain⟨h₀,h₁,h₂,h₃⟩:=bbc.mp hf e he
 omega
def limit(q:baG)(i:ℕ):=min (q.depth i) (q.agE i/2)
lemma dZL(q:baG)(i k:ℕ)(h:limit q i≤k):aha q i (k+1)=0:=by
 have he:bin q i (k+1)= ⊥ := by
  apply dQL
  unfold limit baG.depth baG.agE at h
  omega
 have he':=le_bot_iff.mp ((bco q (Nat.le_succ i) (le_refl (k+1))).trans_eq he)
 rw[aha,he,he',sub_self]
def aNd(a b n j:ℕ)(x:ℚ):ℚ:=
 if a+b*j≤n∧n<a+b*(j+1) then x else 0
lemma dZH{x:ℚ}(hx:0≤x)(a b n j:ℕ):0≤aNd a b n j x:=by
 unfold aNd
 split<;>first | assumption | exact le_rfl
lemma dZI{x:ℚ}(hx:0≤x)(a b N j:ℕ):
  (∑n∈range N,aNd a b n j x)≤b*x:=by
 unfold aNd
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hx
 have h:=card_le_card (show(range N).filter (fun n=>a+b*j≤n∧n<a+b*(j+1)) ⊆
   Ico (a+b*j) (a+b*(j+1)) from fun n hn=>mem_Ico.mpr (mem_filter.mp hn).2)
 rw[Nat.card_Ico] at h
 rw[Nat.mul_succ] at h ⊢
 omega
def dZz(a b N n:ℕ)(x:ℕ→ℚ):ℚ:= ∑j∈range N,aNd a b n j (x j)
lemma dZB{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b n:ℕ):
  0≤dZz a b N n x:=
 sum_nonneg fun j hj=>dZH (hx j (mem_range.mp hj)) _ _ _ _
lemma dZC{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b H:ℕ):
  (∑n∈range H,dZz a b N n x)≤b * ∑j∈range N,x j:=by
 unfold dZz
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>dZI (hx j (mem_range.mp hj)) a b H j
lemma dZA{a b n j N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)
  (hj:j<N)(hl:a+b*j≤n)(hu:n<a+b*(j+1)):x j≤dZz a b N n x:=by
 have hh:=single_le_sum (f:=fun t=>aNd a b n t (x t))
  (fun t ht=>dZH (hx t (mem_range.mp ht)) _ _ _ _) (mem_range.mpr hj)
 exact le_trans (by simp[aNd,hl,hu]) hh
def khj(q:baG)(i a c n:ℕ):=
 aNd 0 a n 0 (aha q i 0)+dZz a c (limit q i) n (fun j=>aha q i (j+1))
lemma a4b{q:baG}{i a c n:ℕ}(h:n<a):
  aha q i 0≤khj q i a c n:=by
 unfold khj
 have h₁:=dZB (N:=limit q i) (x:=fun j=>aha q i (j+1))
  (fun _ _=>dZM _ _ _) a c n
 exact le_add_of_le_of_nonneg (by simp[aNd,h]) h₁
lemma hLi{q:baG}{i a c n:ℕ}(hc:0<c)(h:a≤n):
  aha q i (min (limit q i) ((n-a)/c)+1)≤khj q i a c n:=by
 unfold khj
 refine le_add_of_nonneg_of_le (dZH (dZM ..) ..) ?_
 by_cases h₀:limit q i≤(n-a)/c
 · rw[min_eq_left h₀,dZL q i _ le_rfl]
   exact dZB (fun _ _=>dZM _ _ _) _ _ _
 rw[min_eq_right (le_of_not_ge h₀)]
 refine dZA (fun _ _=>dZM _ _ _) (lt_of_not_ge h₀) ?_ ?_
 · have:=Nat.mul_div_le (n-a) c
   omega
 have ha:=Nat.mod_add_div (n-a) c
 have hb:=Nat.mod_lt (n-a) hc
 rw[Nat.mul_succ]
 omega
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
def start(i τ t cut:ℕ):=t*i+τ*cut
def residual(q:baG)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1),dZz (start i τ t cut+c*j) τ R₀ n (B j)
structure dQG(q:baG) (i τ t c cut p M R₀:ℕ) (μ:ℚ) (B:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤B j m
 rows:∀n,start i τ t cut≤n→ ∃r:Row q i τ t c (n+1) p M μ,
  r.k=min (limit q i) ((n-start i τ t cut)/c)∧r.pay≤residual q i τ t c cut R₀ n B
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k cut R₀ I₀:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def aas(q:baG)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 khj q i (start i τ t cut) c n+residual q i τ t c cut R₀ n B
theorem Data.level(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)):
  (finrank Ω U:ℚ)≤ ∑i∈range I₀,aas (dRf F A B d₀ w₀) i τ t c cut R₀ n (b i):=by
 have hs:=le_bot_iff.mp ((d4V l hU I₀).trans_eq hend)
 let rank:=fun i=>(finrank Ω (bbj U F i):ℚ)
 have ht₀:(finrank Ω U:ℚ)= ∑i∈range I₀,(rank i-rank (i+1)):=by
  rw[sum_range_sub']
  unfold rank
  rw[d4W,hs,finrank_bot,Nat.cast_zero,sub_zero]
 rw[ht₀]
 apply sum_le_sum
 intro i hi'
 have pr:=hpay i (mem_range.mp hi')
 unfold aas
 by_cases h:n<start i τ t cut
 · refine(d4S law l hU i).trans (le_add_of_le_of_nonneg (a4b h) ?_)
   exact sum_nonneg fun j hj=>
    dZB (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
 obtain⟨r,hk',hr⟩:=pr.rows n (le_of_not_gt h)
 refine(g.step law l reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
 rw[hk']
 exact hLi hc₀ (le_of_not_gt h)
end
section
def dZJ(q:baG)(i j:ℕ):=(finrank Ω (bin q i j):ℚ)
def volume(q:baG)(i R₀:ℕ)(b:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1), ∑m∈range R₀,b j m
lemma kbX{q:baG}{i τ t c cut p M R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℚ}
  (pr:dQG q i τ t c cut p M R₀ μ b)(H₀:ℕ):
  (∑n∈range H₀,aas q i τ t c cut R₀ n b) ≤
   (start i τ t cut:ℚ)*aha q i 0 +
   c*(∑j∈range (limit q 0),aha q i (j+1))+τ*volume q i R₀ b:=by
 have hlim:limit q i≤limit q 0:=by unfold limit baG.depth baG.agE;omega
 unfold aas khj residual volume
 rw[sum_add_distrib,sum_add_distrib]
 refine add_le_add (add_le_add (dZI (dZM ..) ..) ?_) ?_
 · refine(dZC (x:=fun j=>aha q i (j+1)) (N:=limit q i)
    (fun _ _=>dZM ..) _ _ _).trans ?_
   exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hlim) (fun _ _ _=>dZM ..)) (Nat.cast_nonneg _)
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>
  dZC (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
lemma tail_sum(q:baG)(I₀ j:ℕ):
  ∑i∈range I₀,aha q i j≤dZJ q 0 j:=by
 change (∑i∈range I₀,(dZJ q i j-dZJ q (i+1) j))≤_
 rw[sum_range_sub']
 exact sub_le_self _ (Nat.cast_nonneg _)
lemma dZO(q:baG)(I₀:ℕ):
  ∑i∈range I₀,(i:ℚ)*aha q i 0≤ ∑i∈range I₀,dZJ q (i+1) 0:=by
 let f:=fun i=>dZJ q i 0
 have h: ∑i∈range I₀,(i:ℚ)*aha q i 0 =
   ∑i∈range I₀,((i:ℚ)*f i-((i+1:ℕ):ℚ)*f (i+1)+f (i+1)):=by
  apply sum_congr rfl
  intro i _
  change (i:ℚ)*(f i-f (i+1))=_
  push_cast
  ring
 rw[h,sum_add_distrib,sum_range_sub' (fun i=>(i:ℚ)*f i),Nat.cast_zero,zero_mul]
 exact add_le_of_nonpos_left (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
def aav(q:baG)(τ t c cut I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℚ):=
 t*(∑i∈range I₀,dZJ q (i+1) 0)+(τ:ℚ)*cut*dZJ q 0 0 +
 c*(∑j∈range (limit q 0),dZJ q 0 (j+1))+τ * ∑i∈range I₀,volume q i R₀ (b i)
lemma kcg{q:baG}{τ t c cut p M I₀ R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℕ→ℚ}
  (pr:∀i<I₀,dQG q i τ t c cut p M R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀, ∑i∈range I₀,aas q i τ t c cut R₀ n (b i)) ≤
   aav q τ t c cut I₀ R₀ b:=by
 rw[sum_comm]
 refine(sum_le_sum (fun i hi=>kbX (pr i (mem_range.mp hi)) H₀)).trans ?_
 unfold aav start
 simp only[Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
 refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
 · exact mul_le_mul_of_nonneg_left (dZO ..) (Nat.cast_nonneg _)
 · exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
 rw[sum_comm]
 exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _=>tail_sum ..) (Nat.cast_nonneg _)
theorem total{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)(graph:bay P F H)
  (hx:bbh F=6)(hy:bbi F=1)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hY:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀,(finrank Ω (U n):ℚ))≤aav (dRf F A B d₀ w₀) τ t c cut I₀ R₀ b:=by
 have h:=graph.lift.fits law.free
 rw[hx,hy] at h
 obtain⟨L,T,den,num,g⟩:=kfF law graph.dS9 h
 refine le_trans (sum_le_sum ?_) (kcg hpay H₀)
 intro n _
 exact g.level law l reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end
end
end ahk.Geo.ahm.dRh
end
noncomputable section
namespace ahk.Geo.ahm
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{d:ℕ}{F Q J D N:R}{G:Root F}
variable{g:a5j}{s:K}{t Γ:Finset K}{h:ℕ}
variable{H:Raw}
/-- Add the first label derivative to the exceptional equation, so that
removing the plane costs only two pole powers at every other point. -/
theorem t4k(q:baC P F d)(p:bay P F H)(h:dQI P)
  (l:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (hx:bbh F=6)(hy:bbi F=1)
  (ha:0<bbf F)(ha':bbf F≤11000):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0 ∧
   degreeOf 0 f≤8*(bbf F+bb9*bbg F)∧degreeOf 1 f≤43 ∧
   ∀z:Fin 5→Ω,z 4=z 3^bb9→aeval z F=0→aeval z (dZ8 H)=0 →
    ¬Smooth F (dZ8 H) (dZ5 H) z→f∈afE ![z 3,z 0] 1:=by
 have hn:pderiv 3 F≠0:=by
  apply pderiv_ne_zero_of_natCast_ne_zero
  change (bbf F:Ω)≠0
  rw[Ne,CharP.cast_eq_zero_iff Ω bb9]
  exact fun hz=>(show bbf F<bb9 by unfold bb9;omega).not_ge (Nat.le_of_dvd ha hz)
 have hp:¬ F∣kc8 F (d0l H) (dZ5 H)*pderiv 3 F:=by
  intro hh
  have:=(l.prime.dvd_or_dvd hh).resolve_left (kdb q p h l)
  exact(kfc hn).not_ge (totalDegree_le_of_dvd_of_isDomain this hn)
 have he:=kdp l.kda (kcQ l.free 3)
 have hd:=l.kc9.mul ((kcS l.free).partial 3)
 rw[hx,hy] at hd
 obtain⟨f,hf,hb,ho⟩:=kep l.prime l.free l.balance.positive l.balance.ordered
  he hp hd (by decide)
 have h₁:degreeOf 1 f≤8*bbf F:=(hb 1).trans_eq (by
  simp[gxn,hy];ring)
 have h₂:degreeOf 2 f≤8*bbg F:=(hb 2).trans_eq (by
  simp[gxn,hy];ring)
 obtain⟨h₀,hh,hy'⟩:=kcx hf (h₁.trans_lt (show 8*bbf F<bb9 by unfold bb9;omega))
 refine⟨_,h₀,hh.trans ?_,hy'.trans ((hb 0).trans_eq ?_),?_⟩
 · exact(Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by ring)
 · simp[gxn,hx,hy]
 intro z hz hx' hj he'
 apply kcz hz (ho z hx' ?_)
 rw[map_mul]
 by_cases hreg:Regular F (dZ8 H) (dZ5 H) z
 · exact mul_eq_zero_of_right _ (by by_contra hs;exact he' ⟨hreg,hs⟩)
 exact mul_eq_zero_of_left (kdc p l hx' hj hreg) _
theorem nnb{μ:ℚ}(agx:dQF (pair g s) t μ)
  (hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆t)(q:baC P F d)(p:bay P F H)
  (l:Law F (dZ8 H) (d0l H) (dZ5 H) G)(asH:dQI P)
  (on₀:On g s P Γ)(nz:∀z∈Γ, ¬Smooth F (dZ8 H) (dZ5 H) (point g s z))
  (hx:bbh F=6)(hy:bbi F=1)
  (ha:0<bbf F)(ha':bbf F≤11000)(hb:0<bbg F):
  (Γ.card:ℚ)≤5000*bb9*bbg F:=by
 obtain⟨f,hf,he,hd,hz⟩:=t4k q p asH l hx hy ha ha'
 have hc:=kfK (d:=43) (m:=1) (e:=8*(bbf F+bb9*bbg F))
  (u:=1/100) (pair_injective g s).injOn (d0f agx hs) hμ (by decide) (by norm_num)
  (by simpa using hr) hf he hd
  (fun z he=>hz _ (d0g g s z) (on₀ z he F q.mem) (on₀ z he (dZ8 H) p.graph.law) (nz z he))
 have hu:cost (1/100)≤9:=by norm_num[cost]
 have hk:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (show(0:ℚ)≤43 by norm_num))
  (show(0:ℚ)≤8*((bbf F:ℚ)+bb9*bbg F) by positivity)
 have ha₁:(bbf F:ℚ)≤11000:=by exact_mod_cast ha'
 have hb₁:1≤(bbg F:ℚ):=by exact_mod_cast hb
 push_cast at hc
 norm_num[bb9] at hk hc ⊢
 linarith only[hk,hc,ha₁,hb₁]
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm.dRh
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ:Finset K}
variable{d A B τ t c d₀ w₀ cut R₀ I₀ M:ℕ}{μ:ℚ}
/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=6)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Γ,dZ2 (dZ9 τ t c) (point g s z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)(b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut bb9 M R₀ μ (b i))(H₀:ℕ)
  (hsurplus:aav (dRf F A B d₀ w₀) τ t c cut I₀ R₀ b < ∑n∈range H₀,(finrank Ω (U n):ℚ)):
  Γ.card<M+5000*bb9*bbg F:=by
 obtain⟨G,law⟩:=bbb l graph (by omega)
 letI:Fact (Irreducible (plane F)):=⟨law.dZ7⟩
 let ok (z:K):=Smooth F (dZ8 H) (dZ5 H) (point g s z)
 let good:=Γ.filter ok
 let bad:=Γ.filter fun z=> ¬ok z
 have hbad':=nnb hprice hμ hr (show bad⊆Γ from filter_subset _ _) l graph
  law asH (fun z hz=>on₀ z (mem_filter.mp hz).1) (fun z hz=>(mem_filter.mp hz).2) hx hy ha ha' hb
 have hbad:bad.card≤5000*bb9*bbg F:=by exact_mod_cast hbad'
 have hcount:good.card+bad.card=Γ.card:=card_filter_add_card_filter_not ok
 by_contra! hh
 obtain⟨Δ,hsub,hcard⟩:=exists_subset_card_eq (show M≤good.card by omega)
 have hΓ:Δ⊆Γ:=hsub.trans (filter_subset _ _)
 have hok (z:K) (hz:z∈Δ):Smooth F (dZ8 H) (dZ5 H) (point g s z):=
  (mem_filter.mp (hsub hz)).2
 apply hsurplus.not_ge
 exact total (Z₅:=point g s) (Y₂:=pair g s) (p:=bb9) law l graph hx hy
  (fun z hz=>(hok z hz).1) (fun z hz=>(hok z hz).2) hc₀ ht hc (fun z _=>d0g g s z)
  (fun z _=>rfl) (pair_injective g s).injOn (d0f hprice hΓ) hμ U hU
  (fun n v hv z hz=>hon n v hv z (hΓ hz)) hend b (by rw[hcard];exact hpay) H₀
end ahk.Geo.ahm.dRh
end
end
section
noncomputable section
namespace baw.avW.Mixed
open baw.baA ahk.Geo ahk.Geo.ahm ahk.Geo.ahm.dRh
open dRp.dRn dRo.dRq
open dZX.dZY (dZ1)
open K1 (I K p)
open a6C (L)
open abk.a5m abk.a5m.Orbit
open abk.Geometry MvPolynomial Module Finset
open scoped Classical
variable{A B h i D₀ W₀ H₀ τ C₀ C₁:ℕ}{U:Submodule L dZ1}{R₀:ℤ}
variable{g:a5j}{w:K}{t:Finset K}
set_option maxHeartbeats 250000 in
private lemma t4l{F:R}{e:kbU}(ha:0<A)(hb:0<B)
  (hc:e∈box slots D₀ W₀ ![A-1,B-1]):
  dRh.allowed (dRh.dRf F A B D₀ W₀) 0 0 e:=by
 have ha':e 3≤A-1:=hc.2.2 0
 have hb':e 4≤B-1:=hc.2.2 1
 exact⟨hc.1,hc.2.1,lt_of_le_of_lt ha' (Nat.sub_lt ha Nat.one_pos),
  lt_of_le_of_lt hb' (Nat.sub_lt hb Nat.one_pos)⟩
set_option maxHeartbeats 250000 in
theorem dRi(F:R)(ha:0<A)(hb:0<B):
  aLv g w t A B D₀ W₀ τ C₀ C₁ i≤dRh.bin (dRh.dRf F A B D₀ W₀) 0 0:=by
 apply le_trans (kev D₀ W₀ slots ![A-1,B-1] (f2w g w t) (dZ9 τ C₀ C₁) (i+1))
 apply restrictSupport_mono
 intro e he
 exact t4l (F:=F) ha hb he
end baw.avW.Mixed
end
noncomputable section
namespace ahk.Geo.ahm.dRh
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
section
variable{i j k τ t c cut p M m n R₀ d e:ℕ}{μ:ℚ}{q:baG}
/-- One rank test for a fixed slice, independent of the remaining normal orders. -/
def aiT(μ:ℚ)(d e m M:ℕ)(pay:ℚ):Prop:=
 ∃u s:ℚ,0≤u∧u<1∧μ*((1-s^2)*d)≤u*m ∧
  aiS.aiR d e m s (cost u) M u∧ticket d e s≤pay
structure Table(q:baG) (i τ c cut p M R₀:ℕ) (μ:ℚ) (b:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤b j m
 agx:∀j k m:ℕ,j≤k→k≤limit q i→c*(k-j)<τ*(m+1) →
  let r:=q.sizes i k j
  r 1<p∧aiT μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m<R₀ then b j m else 0)
lemma kfs(hc:0<c)(hu:0<τ)(hx:start i τ t cut≤n)
  (hj:j≤ min (limit q i) ((n-start i τ t cut)/c)):
  let k:=min (limit q i) ((n-start i τ t cut)/c)
  let m:=(n-(start i τ t cut+c*j))/τ
  start i τ t cut+c*j+τ*m≤n∧n<start i τ t cut+c*j+τ*(m+1) ∧
   c*(k-j)<τ*(m+1)∧t*i+c*j+τ*(cut+m+1-1)<n+1:=by
 intro k m
 have hk:c*k≤n-start i τ t cut:=by
  rw[mul_comm];exact(Nat.le_div_iff_mul_le hc).mp (min_le_right _ _)
 have hj':c*j≤c*k:=Nat.mul_le_mul_left _ hj
 have hm:τ*m≤n-(start i τ t cut+c*j):=Nat.mul_div_le _ _
 have hm':n-(start i τ t cut+c*j)<τ*(m+1):=by
  rw[mul_comm τ (m+1)];exact(Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
 rw[Nat.mul_sub,Nat.add_sub_cancel,Nat.mul_add τ cut m]
 unfold start at *
 omega
theorem Table.dQ5{b:ℕ→ℕ→ℚ}(tab:Table q i τ c cut bb9 M R₀ μ b)
  (hc:0<c)(hu:0<τ)(hw:q.dQT<bb9)(t:ℕ):
  dQG q i τ t c cut bb9 M R₀ μ b:=by
 refine⟨tab.nonneg,?_⟩
 intro n hn
 let k:=min (limit q i) ((n-start i τ t cut)/c)
 let m:=fun j=>(n-(start i τ t cut+c*j))/τ
 have hk:k≤limit q i:=min_le_left _ _
 have hh (j:ℕ) (hj:j≤k):=kfs (q:=q) hc hu hn hj
 have hp (j:ℕ) (hj:j≤k):=tab.agx j k (m j) hj hk (hh j hj).2.2.1
 have hprice (j:ℕ) (hj:j≤k):=(hp j hj).2
 unfold aiT at hprice
 choose! u s hs using hprice
 have hkd:k≤q.depth i:=hk.trans (min_le_left _ _)
 have hkw:2*k≤q.agE i:=by unfold limit at hk;omega
 let row:Row q i τ t c (n+1) bb9 M μ:=
  ⟨k,fun j=>cut+m j+1,u,s,hkd,hkw,fun j hj=>d4K
   (by unfold baG.agE at hkw;omega),fun j hj=>(hh j hj).2.2.2,
   fun j hj=>(hp j hj).1,fun _ _=>Nat.succ_pos _,fun j hj=>(hs j hj).1,
   fun j hj=>(hs j hj).2.1,fun j hj=>(hs j hj).2.2.1,fun j hj=>(hs j hj).2.2.2.1⟩
 refine⟨row,rfl,?_⟩
 unfold Row.pay charge residual
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
  (fun j hj _=>dZB (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
 apply sum_le_sum
 intro j hj
 have hj':j≤k:=Nat.le_of_lt_succ (mem_range.mp hj)
 refine(hs j hj').2.2.2.2.trans ?_
 have hn':=tab.nonneg j (hj'.trans hk)
 split
 next h=>exact dZA hn' h (hh j hj').1 (hh j hj').2.1
 exact dZB hn' _ _ _
end
section
variable{μ μ' u s v z x y:ℚ}{D E M d e m n p:ℕ}
/-- After the largest shift is reached a single zero-price test suffices
for the entire infinite tail. -/
private lemma kcE{a b L m n:ℚ}(ha:0≤a)(hL:0≤L)(hm:0< m)
  (hmn:m≤n)(hc:a+m*b<L*m^2):a+n*b<L*n^2:=by
 have hb:b<L*m:=by
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only[ha,hc]
 have ht:=mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr hb.le)
 have hn:=mul_nonneg (mul_nonneg hL (hm.le.trans hmn)) (sub_nonneg.mpr hmn)
 linarith only[ht,hn,hc]
structure a4y(μ:ℚ) (D E m M:ℕ) (v u s z:ℚ):Prop where
 positive:0< m
 lo:0≤ s
 hi:s≤1
 start:0≤u
 stop:u<1
 kcI:cost u≤z
 small:μ*((1-s^2)*D)≤u*m
 test:((D:ℚ)*E*(1-s)*(z+2*s)+m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2 ∨
  (D:ℚ)*E*(1-s)*(z+1127/1000*s)+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2) ∨
  (u≤17/250∧0<s ∧
   (D:ℚ)*E*aiS.aiU.factor s+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2)
 pay:ticket D E s≤v
lemma a4y.apply(a:a4y μ D E m M v u s z)(hn:m≤n)(hd:d≤D)(he:e≤E)
  (h0:0≤μ')(hμ:μ'≤μ):aiT μ' d e n M v:=by
 have hμ₀:=h0.trans hμ
 have hx:=a.lo
 have hy:=a.hi
 have hu:=a.start
 have hw:0≤1-s:=sub_nonneg.mpr hy
 have hw':0≤1-s^2:=by nlinarith
 have hz:0≤cost u:=le_trans (by norm_num:(0:ℚ)≤89/10) (le_max_left _ _)
 have hz':=hz.trans a.kcI
 have hn':(m:ℚ)≤n:=Nat.cast_le.mpr hn
 have hd':(d:ℚ)≤D:=Nat.cast_le.mpr hd
 have he':(e:ℚ)≤E:=Nat.cast_le.mpr he
 refine⟨u,s,hu,a.stop,?_,?_,?_⟩
 · refine le_trans ?_ (a.small.trans (mul_le_mul_of_nonneg_left hn' hu))
   gcongr
 · have:=a.kcI
   rcases a.test with (old|dXF)|⟨hsmall,hpos,cut⟩
   · left
     left
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' old)
     gcongr
   · refine Or.inl (Or.inr ⟨le_max_left _ _,hx,hy,?_⟩)
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at dXF
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' dXF)
     gcongr
   · refine Or.inr ⟨hsmall,hpos,hy,Or.inl ?_⟩
     have hf:0≤aiS.aiU.factor s:=mul_nonneg hw (by nlinarith [sq_nonneg s])
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at cut
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' cut)
     gcongr
 · apply le_trans _ a.pay
   unfold ticket
   split
   · exact le_rfl
   gcongr
end
section
variable{D T m M p h l q K:ℕ}
def rate(p h:ℕ):ℚ:=((10002+bee h:ℚ)*1000)/(129*p)
def units(D T l:ℕ):ℕ:=
 if l=0 then 0 else D*T*l*l+(T+1)*1024^2
/-- The angular parameters are on lattices of denominators 1024 and 10000.
The price checks are natural-number inequalities throughout. -/
structure apZ(D T m M p h l q K:ℕ):Prop where
 positive:0< m
 power:D<p
 angle:l≤1024
 distance:q<10000
 floor:8900≤K
 ceil:10000*(4000*10000+4001*(10000-q))≤K*(10000-q)^2
 small:(10002+bee h)*1000*D*(1024^2-l^2)*10000≤q*129*p*m*1024^2
 test:(D*T*(1024-l)*(K*1024+2000*l)+(T+1)*m*1000*1024^2<M*m*m*1000*1024^2 ∨
  D*T*(1024-l)*(K*1024+1127*l)+(T+1)*m*3000*1024^2<M*m*m*1000*1024^2) ∨
  (q≤680∧0<l ∧
   D*T*(1024-l)*(8900*1024^2+1000*l^2)+3*((T+1)*m*1000*1024^2)*1024 <
    M*m*m*1000*1024^2*1024+D*T*(1024-l)*(5200*l*1024))
lemma apZ.kcI(a:apZ D T m M p h l q K):
  cost (q/10000)≤(K:ℚ)/1000:=by
 have hd:(q:ℚ)<10000:=by exact_mod_cast a.distance
 have hf:(8900:ℚ)≤K:=by exact_mod_cast a.floor
 have hc:=Nat.cast_le (α:=ℚ) |>.mpr a.ceil
 push_cast [Nat.cast_sub a.distance.le] at hc
 have hh:0<1-(q:ℚ)/10000:=by linarith
 unfold cost
 refine max_le (by linarith) ?_
 field_simp
 linarith only[hc]
lemma apZ.kga(a:apZ D T m M p h l q K):
  rate p h*((1-((l:ℚ)/1024)^2)*D)≤(q:ℚ)/10000*m:=by
 have hp:=Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr a.small
 have hs:l^2≤1048576:=Nat.pow_le_pow_left a.angle 2
 push_cast [Nat.cast_sub hs] at hh
 unfold rate
 field_simp
 linarith only[hh]
lemma apZ.khv(a:apZ D T m M p h l q K):
  a4y (rate p h) D (p*T) m (p*M) ((p:ℚ)*units D T l/1024^2) (q/10000) (l/1024) (K/1000):=by
 have hd:(q:ℚ)<10000:=by exact_mod_cast a.distance
 have hD:(D:ℚ)+1≤p:=by exact_mod_cast a.power
 have hl:(l:ℚ)≤1024:=by exact_mod_cast a.angle
 refine⟨a.positive,by positivity,by linarith,by positivity,by linarith,a.kcI,a.kga,?_,?_⟩
 · have hp:=Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
   have h₂:=mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℚ) m)
   rcases a.test with (ht|ht)|⟨hu,hs,ht⟩
   · left
     left
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     push_cast
     linarith only[h₁,h₂]
   · left
     right
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     push_cast
     linarith only[h₁,h₂]
   · have hq:(q:ℚ)≤680:=by exact_mod_cast hu
     have hs':(0:ℚ)<l:=by exact_mod_cast hs
     refine Or.inr ⟨by linarith,by positivity,?_⟩
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     unfold aiS.aiU.factor
     push_cast
     linarith only[h₁,h₂]
 · unfold ticket units
   by_cases h:l=0
   · simp[h]
   simp only[div_eq_zero_iff,Nat.cast_eq_zero,h,false_or,OfNat.ofNat_ne_zero,ite_false]
   push_cast
   linarith only[hD]
end
section
section
variable{i j i₀ j₀ k m τ c c₀ τ₀ p lo hi δ b g:ℕ}{q:baG}
/-- Maximal shift in a rectangle whose normal level is at most m.
The right endpoint is open, which saves one at exact quotients. -/
def shift(τ₀ c₀ m:ℕ):=(τ₀*(m+1)-1)/c₀
def aL8(q:baG)(i j δ:ℕ):=
 width (q.depth i) (q.agE i) j (min (limit q i-j) δ)
def kgE(B lo hi i g:ℕ):=
 B+hi*(g-i)-lo*(i-g)
def kdS(q:baG)(i j δ:ℕ):=q.depth i-j+5*aL8 q i j δ
theorem shift_le(hratio:τ*c₀≤τ₀*c)(hc:0<c)(h₀:0<c₀)
  (ht:c*(k-j)<τ*(m+1)):k-j≤ shift τ₀ c₀ m:=by
 unfold shift
 apply(Nat.le_div_iff_mul_le h₀).mpr
 have hx:=Nat.mul_lt_mul_of_pos_right ht h₀
 have hy:=Nat.mul_le_mul_right (m+1) hratio
 have hz:(k-j)*c₀<τ₀*(m+1):=by
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only[hx,hy]
 omega
theorem kgF{B:ℕ}(hl:lo≤b)(hu:b≤hi)(hi₀:i₀≤ i)
  (hB:b*i<B)(hg:g≤δ):
  B-b*i-1+b*g+1≤kgE B lo hi i₀ δ:=by
 have h₁:=Nat.mul_le_mul_left b hi₀
 have h₂:=Nat.mul_le_mul_left b hg
 have hB':B-b*i-1+(b*i+1)=B:=by
  rw[Nat.sub_sub,Nat.sub_add_cancel hB]
 unfold kgE
 by_cases h:i₀≤δ
 · have hh:=Nat.mul_le_mul_right (δ-i₀) hu
   rw[Nat.mul_sub] at hh
   rw[Nat.sub_eq_zero_of_le h,mul_zero]
   omega
 · have hh:=Nat.mul_le_mul_right (i₀-δ) hl
   have hx:=Nat.mul_le_mul_left b (by omega:δ≤ i₀)
   rw[Nat.mul_sub b] at hh
   rw[Nat.sub_eq_zero_of_le (by omega:δ≤ i₀),mul_zero,add_zero]
   apply Nat.le_sub_of_add_le
   omega
private lemma kgw{a b c d:ℕ}(h:a≤b)(k:c≤d):a-d≤b-c:=by omega
theorem kf8(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.dQT+q.dQT/2)≤p)(hb:q.b*i<q.B)
  (hi₀:i₀≤ i)(hj₀:j₀≤j)(hk:k≤limit q i)(hδ:k-j≤δ):
  let r:=q.sizes i k j
  r 1<p∧r 0≤kdS q i₀ j₀ δ∧r 1+p*r 2≤p*kgE q.B lo hi i₀ (aL8 q i₀ j₀ δ):=by
 have hw:q.agE i≤q.agE i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.dQT
 have hd:q.depth i≤q.depth i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.dQS
 let g:=width (q.depth i) (q.agE i) j (k-j)
 have hlim:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
 have hk':k≤limit q i₀:=hk.trans hlim
 have hle:k-j≤ min (limit q i₀-j₀) δ:=le_min (kgw hk' hj₀) hδ
 have hg:g≤aL8 q i₀ j₀ δ:=by
  unfold g aL8 width
  exact min_le_min
   (Nat.add_le_add (kgw hw (Nat.mul_le_mul_left _ hj₀)) (kgw hle hj₀))
   (Nat.add_le_add (kgw hd hj₀) (Nat.mul_le_mul_left _ hle))
 have hg':g≤q.dQT+q.dQT/2:=by
  have hw':q.agE i≤q.dQT:=Nat.sub_le _ _
  have hk'':k≤q.dQT/2:=(le_trans hk (min_le_right _ _)).trans (Nat.div_le_div_right hw')
  exact le_trans (min_le_left _ _) (Nat.add_le_add ((Nat.sub_le _ _).trans hw')
   ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hk'')))
 have hc:=Nat.mul_le_mul_left q.a hg'
 have ht:=kgF hl hu hi₀ hb hg
 have hr:q.left i+q.a*g<p:=by unfold baG.left;omega
 change q.left i+q.a*g<p∧q.depth i-j+5*g≤kdS q i₀ j₀ δ ∧
  q.left i+q.a*g+p*(q.right i+q.b*g)≤_
 refine⟨hr,?_,?_⟩
 · exact Nat.add_le_add (kgw hd hj₀) (Nat.mul_le_mul_left _ hg)
 refine le_trans ?_ (Nat.mul_le_mul_left p ht)
 rw[Nat.mul_succ]
 unfold baG.right
 omega
end
section
variable{i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h:ℕ}{q:baG}{μ:ℚ}
def dQ8(p x:ℕ):ℚ:=(p:ℚ)*x/1024^2
/-- A test at the bottom left corner of one cell, with any safe upper
bound on the vertical displacement. The zero-angle continuation can cover
all remaining normal orders. -/
def Covers(q:baG)(lo hi τ₀ c₀ cut p M h i j m v:ℕ):Prop:=
 ∃i₀ j₀ m₀ δ l u K:ℕ,i₀≤ i∧j₀≤j∧m₀≤ m ∧
  (shift τ₀ c₀ m≤δ∨limit q i₀-j₀≤δ) ∧
  let d:=kdS q i₀ j₀ δ
  let e:=kgE q.B lo hi i₀ (aL8 q i₀ j₀ δ)
  apZ d e (cut+m₀+1) M p h l u K∧units d e l≤v
theorem dQ4(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.dQT+q.dQT/2)≤p)(hb:q.b*i<q.B)
  (hc₀:0<c₀)(hc:0<c)(ht:τ*c₀≤τ₀*c)
  (hm:0≤μ)(hr:μ≤rate p h)(b:ℕ→ℕ→ℕ)
  (hcell:∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p M h i j m
   (if m<R₀ then b j m else 0)):
  Table q i τ c cut p (p*M) R₀ μ (fun j m=>dQ8 p (b j m)):=by
 refine⟨fun _ _ _ _=>by unfold dQ8;positivity,?_⟩
 intro j k m hj hk ad3
 obtain⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩:=hcell j (hj.trans hk) m
 have hs:k-j≤δ:=by
  rcases hδ with hδ|hδ
  · exact(shift_le ht hc hc₀ ad3).trans hδ
  · have hd:q.depth i≤q.depth i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.dQS
    have hw:q.agE i≤q.agE i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.dQT
    have hx:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
    omega
 obtain⟨hA,hD,hE⟩:=kf8 hl hu ha ha' hb hi₀ hj₀ hk hs
 refine⟨hA,?_⟩
 obtain⟨u',s',hu',hl',ha'',hc',hpay⟩:=
  a.khv.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
 refine⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hv
 have h₂:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
  (by norm_num:(0:ℚ)≤1024^2)
 by_cases hh:m<R₀
 · simpa[hh,dQ8] using h₂
 simpa[hh] using h₂
end
end
end
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical
variable{q:baG}{i j p I₀ R₀ τ t c cut:ℕ}
def dQO(q:baG)(i j:ℕ):=
 baq (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i)
def dQW(q:baG)(I₀:ℕ):= ∑i∈range I₀,dQO q (i+1) 0
def dRd(q:baG):= ∑j∈range (limit q 0),dQO q 0 (j+1)
def kgy(q:baG)(I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 ∑i∈range I₀, ∑j∈range (limit q i+1), ∑m∈range R₀,b i j m
def dQ9(q:baG)(τ t c cut p I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 1024^2*(t*dQW q I₀+τ*cut*dQO q 0 0+c*dRd q)+6*τ*p*kgy q I₀ R₀ b
lemma hHY(q:baG)(i j:ℕ):(dQO q i j:ℚ)=6*dZJ q i j:=by
 unfold dQO dZJ
 rw[←d48];push_cast;rfl
lemma aqa(b:ℕ→ℕ→ℕ→ℕ)(q:baG)(I₀ R₀ p:ℕ):
  (p:ℚ)*kgy q I₀ R₀ b =
   1024^2 * ∑i∈range I₀,volume q i R₀ (fun j m=>dQ8 p (b i j m)):=by
 unfold kgy volume dQ8
 push_cast
 simp only[Finset.mul_sum]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun m _=> ?_
 ring
lemma kgq(b:ℕ→ℕ→ℕ→ℕ)(q:baG)(τ t c cut p I₀ R₀:ℕ):
  (dQ9 q τ t c cut p I₀ R₀ b:ℚ) =
  6*1024^2*aav q τ t c cut I₀ R₀ (fun i j m=>dQ8 p (b i j m)):=by
 have h₁:(dQW q I₀:ℚ)=6*∑i∈range I₀,dZJ q (i+1) 0:=by
  unfold dQW
  simp only[Nat.cast_sum,hHY,mul_sum]
 have h₂:(dRd q:ℚ)=6*∑j∈range (limit q 0),dZJ q 0 (j+1):=by
  unfold dRd
  simp only[Nat.cast_sum,hHY,mul_sum]
 unfold dQ9 aav
 push_cast
 rw[h₁,h₂,hHY]
 linear_combination 6*(τ:ℚ)*aqa b q I₀ R₀ p
lemma bhu{R:ℤ}{b:ℕ→ℕ→ℕ→ℕ}
  (h:36*(dQ9 q τ t c cut p I₀ R₀ b:ℤ)<6*1024^2*R):
  36*aav q τ t c cut I₀ R₀ (fun i j m=>dQ8 p (b i j m))<(R:ℚ):=by
 have hh:36*(dQ9 q τ t c cut p I₀ R₀ b:ℚ)<6*1024^2*(R:ℚ):=by exact_mod_cast h
 rw[kgq] at hh
 linarith only[hh]
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
variable{τ₀ c₀ lo hi top fee:ℕ}
structure dQH(q:baG) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<6*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 agt:0<c
 af6:τ*c₀≤τ₀*c
 cost:bb9*M+5000*bb9*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut bb9 M top i j m
  (if m<R₀ then b i j m else 0)
 bhu:36*(dQ9 q τ t c cut bb9 I₀ R₀ b:ℤ) <
  6*1024^2*aaP S q.dQS q.dQT J (q.A-1) (q.B-1) h
end
end ahk.Geo.ahm.dRh
end
noncomputable section
namespace ahk.Geo.ahm.dRh.Page
section
section
open baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry ProximityPrize.Benchmark
open scoped Classical
variable{a:Page}{q:baG}{D T m l i j i₀ j₀ n δ:ℕ}
theorem kcW(x y:ℕ)(hy:0<y):x≤kcV x y*y:=by
 unfold kcV
 have h:=(Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
 rw[Nat.succ_mul] at h
 omega
theorem kgu(hm:0< m)(ht:a.kgt D T m l=true):
  ∃q K:ℕ,apZ D T m a.M bb9 a.top l q K:=by
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 simp only[kgt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨hd,hl⟩,hq⟩,ht⟩:=ht
 rw[or_comm] at ht
 refine⟨q,K,hm,hd,hl,hq,le_max_left _ _,?_,?_,?_⟩
 · have hy:0<y:=Nat.sub_pos_of_lt hq
   exact le_trans (kcW _ (y^2) (by positivity)) (Nat.mul_le_mul_right _ (le_max_right _ _))
 · have hx:=kcW ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000)
    (129*2130706433*m*1024^2) (by positivity)
   change _≤q*129*2130706433*m*1024^2
   simpa only[q,mul_assoc] using hx
 · rcases ht with (h|h)|h
   · exact Or.inl (Or.inl h)
   · left
     right
     change D*T*(1024-l)*(K*1024+1127*l)+3*((T+1)*m*1000*1024^2)<a.M*m*m*1000*1024^2 at h
     linarith only[h]
   · exact Or.inr h
structure Matches(a:Page) (q:baG):Prop where
 six:q.x=6
 linear:q.y=1
 total:q.dQS=a.D
 agE:q.dQT=a.W
 tags:q.B=a.B
def cap(a:Page)(i:ℕ):=min (a.D-6*i) ((a.W-i)/2)
theorem Matches.max(h:a.Matches q)(i:ℕ):limit q i=a.cap i:=by
 simp only[limit,cap,baG.depth,baG.agE,h.six,h.linear,h.total,h.agE,one_mul]
def kfd(a:Page)(q:baG)(i j n v:ℕ):=
 Covers q a.lo a.hi a.τ a.c a.cut bb9 a.M a.top i j n v
theorem kf9(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(hm:m≤n)
  (hd:δ≤a.cap i₀-j₀)(hd':shift a.τ a.c n≤δ∨a.cap i₀-j₀≤δ)
  (ht:a.anp i₀ j₀ m δ l<aPM):
  a.kfd q i j n (a.anp i₀ j₀ m δ l):=by
 let x:=a.D-6*i₀-j₀
 let y:=a.W-i₀-2*j₀
 let g:=min (y+(δ-j₀)) (x+2*δ)
 let D:=x+5*g
 let T:=a.B+a.hi*(g-i₀)-a.lo*(i₀-g)
 have hx:aL8 q i₀ j₀ δ=g:=by
  simp only[aL8,h.max,min_eq_right hd,width,baG.agE,baG.depth,h.total,h.agE,h.six,h.linear,one_mul]
  rfl
 have hy:kdS q i₀ j₀ δ=D:=by rw[kdS,hx,baG.depth,h.total,h.six]
 have hz:kgE q.B a.lo a.hi i₀ (aL8 q i₀ j₀ δ)=T:=by rw[hx,h.tags];rfl
 have ht':a.kgt D T (a.cut+m+1) l=true:=by
  change (if a.kgt D T (a.cut+m+1) l then units D T l else aPM)<aPM at ht
  split at ht
  · assumption
  exact False.elim ((lt_irrefl aPM) ht)
 obtain⟨u,K,hs⟩:=kgu (Nat.succ_pos _) ht'
 refine⟨i₀,j₀,m,δ,l,u,K,hi,hj,hm,by rw[h.max];exact hd',?_⟩
 dsimp only
 rw[hy,hz]
 refine⟨hs,?_⟩
 change units D T l≤ if a.kgt D T (a.cut+m+1) l then units D T l else aPM
 rw[ite_eq_left ht']
end
section
open Finset
open scoped Classical
variable{a:Page}{q:baG}{i j i₀ j₀ m n u v:ℕ}
def length(a:Page):=144*a.step
def gaW(a:Page)(q:baG)(i j m v:ℕ):Prop:=
 ∃b:ℕ→ℕ,(∑k∈range a.length,b k)≤v ∧
  ∀k,m≤k→a.kfd q i j k (if k<a.length then b k else 0)
theorem kfd.mono(h:a.kfd q i j n u)(hu:u≤v):a.kfd q i j n v:=by
 obtain⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩:=h
 exact⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩
theorem gaW.extend(h:a.gaW q i j (m+a.step) v)(hm:m+a.step≤a.length)
  (hs:∀k,m≤k→k< m+a.step→a.kfd q i j k u):
  a.gaW q i j m (a.step*u+v):=by
 obtain⟨b,hb,hd⟩:=h
 let r:=fun k=>if k∈Ico m (m+a.step) then u else 0
 refine⟨fun k=>r k+b k,?_,?_⟩
 · rw[sum_add_distrib]
   refine Nat.add_le_add ?_ hb
   unfold r
   rw[←sum_filter]
   have hx:(range a.length).filter (fun k=>k∈Ico m (m+a.step))=Ico m (m+a.step):=by
    ext k
    simp only[mem_filter,mem_range,mem_Ico]
    omega
   rw[hx,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left]
 intro k hk
 by_cases h:k< m+a.step
 · rw[ite_eq_left (h.trans_le hm)]
   apply(hs k hk h).mono
   dsimp only[r]
   rw[ite_eq_left (mem_Ico.mpr ⟨hk,h⟩)]
   omega
 refine(hd k (by omega)).mono ?_
 split
 · exact Nat.le_add_left _ _
 · exact le_rfl
theorem aSh(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(ha:0<a.step)
  (f m z aE7:ℕ)(hm:m+f*a.step≤a.length)
  (ht:a.scan i₀ j₀ f m z aE7<aPM):
  a.gaW q i j m (a.scan i₀ j₀ f m z aE7):=by
 induction f generalizing m z aE7 with
 | zero=>rw[scan] at ht;exact False.elim ((lt_irrefl _) ht)
 | succ f ih=>
  let t:=a.cap i₀-j₀
  let δ:=min t ((a.τ*(m+a.step)-1)/a.c)
  rw[scan] at ht ⊢
  by_cases hz:z=1
  · simp only[hz,ite_true] at ht ⊢
    refine⟨fun _=>0,by simp,?_⟩
    intro k hk
    simp only[ite_self]
    have hy:=kf9 h hi hj hk (le_rfl:t≤a.cap i₀-j₀) (Or.inr le_rfl) ht
    have he:a.anp i₀ j₀ m t 0=0:=by
     change a.anp i₀ j₀ m t 0<aPM at ht
     simp only[anp,ite_true] at ht ⊢
     split at ht
     next hx=>simp only[hx,ite_true]
     exact False.elim ((lt_irrefl _) ht)
    rwa[he] at hy
  · simp only[hz,ite_false] at ht ⊢
    rw[Nat.succ_mul] at hm
    have hs:a.anp i₀ j₀ m δ (z%2048)<aPM:=
     lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
    refine gaW.extend (ih (m+a.step) (advance z aE7) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
     (by omega) ?_
    intro k hk hk'
    refine kf9 h hi hj hk (min_le_left _ _) ?_ hs
    have hh:shift a.τ a.c k≤(a.τ*(m+a.step)-1)/a.c:=
     Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
    unfold cap
    omega
end
end
section
open Finset
open scoped Classical
section
variable{a:Page}{q:baG}{i j x m v:ℕ}
def least(a:Page)(q:baG)(i j:ℕ):=
 sInf {v | a.gaW q i j 0 v∨aPM≤v}
theorem kd8(h:a.least q i j<aPM):a.gaW q i j 0 (a.least q i j):=by
 have hne:{v | a.gaW q i j 0 v∨aPM≤v}.Nonempty:=⟨aPM,Or.inr le_rfl⟩
 exact(show a.gaW q i j 0 (a.least q i j)∨aPM≤a.least q i j from
  Nat.sInf_mem hne).resolve_right h.not_ge
theorem least_le(h:a.Matches q)(ha:0<a.step)(hi:i≤x){y:ℕ}(hj:j≤y)(z:ℕ):
  a.least q x y≤a.scan i j 144 0 z 0:=by
 apply Nat.sInf_le
 by_cases hn:a.scan i j 144 0 z 0<aPM
 · exact Or.inl (aSh h hi hj ha 144 0 z 0 (by unfold length;omega) hn)
 exact Or.inr (le_of_not_gt hn)
theorem kgH{n j r w u:ℕ}(f:ℕ→ℕ)(hn:n≤u)
  (h:∀y,j≤y→f y≤w):
  ∑y∈Ico j n,f y≤w*min r (u-j) + ∑y∈Ico (j+r) n,f y:=by
 by_cases hj:j≤n
 · let b:=min (j+r) n
   have hb:j≤b:=le_min (Nat.le_add_right _ _) hj
   have hc:b≤n:=min_le_right _ _
   rw[←sum_Ico_consecutive _ hb hc]
   apply Nat.add_le_add
   · calc
      _≤ ∑_∈Ico j b,w:=sum_le_sum fun _ hy=>h _ (mem_Ico.mp hy).1
      _=w*(b-j):=by rw[sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
      _≤_:=Nat.mul_le_mul_left w (by unfold b;omega)
   · by_cases ht:j+r≤n
     · simp[b,min_eq_left ht]
     simp[b,min_eq_right (le_of_not_ge ht)]
 · rw[Ico_eq_empty_of_le (by omega:n≤j),sum_empty]
   exact Nat.zero_le _
theorem kcd(a:Page)(hi:i≤x):a.cap x≤a.cap i:=by
 unfold cap;omega
theorem kfN(h:a.Matches q)(ha:0<a.step)(hi:i≤x)(w:List ℕ)(j:ℕ)
  (hr:a.row i j w<aPM):
  (∑y∈Ico j (a.cap x+1),a.least q x y)*min a.di (a.stop-i)≤a.row i j w:=by
 induction w generalizing j with
 | nil=>
  rw[row] at hr ⊢
  split at hr
  next hh=>
   have hx:a.cap i<j:=hh
   rw[Ico_eq_empty_of_le (Nat.succ_le_of_lt ((kcd a hi).trans_lt hx)),sum_empty,zero_mul]
   exact Nat.zero_le _
  exact False.elim ((lt_irrefl _) hr)
 | cons z zs ih=>
  rw[row] at hr ⊢
  have hh:=kgH (r:=a.dj) (a.least q x) (Nat.succ_le_succ (kcd a hi))
   (fun y hy=>least_le h ha hi (j:=j) hy z)
  refine le_trans (Nat.mul_le_mul_right _ hh) ?_
  rw[Nat.add_mul]
  exact Nat.add_le_add (by unfold cap;apply le_of_eq;ring)
   (ih _ ((Nat.le_add_left _ _).trans_lt hr))
end
section
variable{a:Page}{q:baG}{i j k u v:ℕ}
def line(a:Page)(q:baG)(i:ℕ):= ∑y∈range (a.cap i+1),a.least q i y
theorem ked(h:a.Matches q)(ha:0<a.step)(w:List ℕ)(i:ℕ)
  (hr:a.row i 0 w<aPM):
  ∑x∈Ico i (min a.stop (i+a.di)),a.line q x≤a.row i 0 w:=by
 let n:=min a.di (a.stop-i)
 have hn: #(Ico i (min a.stop (i+a.di)))=n:=by rw[Nat.card_Ico];unfold n;omega
 by_cases h₀:n=0
 · rw[card_eq_zero.mp (hn.trans h₀),sum_empty];exact Nat.zero_le _
 apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
 rw[Finset.sum_mul]
 calc
  _≤ ∑_∈Ico i (min a.stop (i+a.di)),a.row i 0 w:=by
   apply sum_le_sum
   intro x hx
   have hh:=kfN h ha (mem_Ico.mp hx).1 w 0 hr
   have he:Ico 0 (a.cap x+1)=range (a.cap x+1):=by ext;simp
   rw[he] at hh
   exact hh
  _=_:=by rw[sum_const,hn,smul_eq_mul,mul_comm]
theorem kfO(h:a.Matches q)(ha:0<a.step)(w:List (List ℕ))(i:ℕ)
  (hr:a.rows i w<aPM):
  ∑x∈Ico i (min a.stop (i+a.di*w.length)),a.line q x≤a.rows i w:=by
 induction w generalizing i with
 | nil=>
  rw[List.length_nil,mul_zero,add_zero,Ico_eq_empty_of_le (min_le_right _ _),sum_empty]
  exact Nat.zero_le _
 | cons w ws ih=>
  rw[rows] at hr ⊢
  have h₁:=ked h ha w i ((Nat.le_add_right _ _).trans_lt hr)
  have h₂:=ih (i+a.di) ((Nat.le_add_left _ _).trans_lt hr)
  rw[List.length_cons,Nat.mul_succ,show i+(a.di*ws.length+a.di)=i+a.di+a.di*ws.length by omega]
  by_cases ht:i+a.di≤a.stop
  · rw[min_eq_right ht] at h₁
    rw[←sum_Ico_consecutive _ (Nat.le_add_right i a.di) (le_min ht (Nat.le_add_right _ _))]
    exact Nat.add_le_add h₁ h₂
  · rw[min_eq_left (by omega:a.stop≤ i+a.di+a.di*ws.length)]
    rw[min_eq_left (by omega:a.stop≤ i+a.di)] at h₁
    exact h₁.trans (Nat.le_add_right _ _)
def dQz(a:Page)(i j v:ℕ):Prop:=
 i≤j∧ ∀q,a.Matches q→ ∑x∈Ico i j,a.line q x≤v
theorem gather(w:List (List ℕ))
  (ht:a.rows i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
  a.dQz i j v:=by
 obtain⟨h,hv,ha,hij,hj,hk⟩:=ht
 refine⟨hij,fun q hq=>le_trans ?_ ((kfO hq ha w i (h.trans_lt hv)).trans h)⟩
 apply sum_le_sum_of_subset
 intro x hx
 simp only[mem_Ico,lt_min_iff] at hx ⊢
 omega
theorem dQz.append(h:a.dQz i j u)(h':a.dQz j k v):a.dQz i k (u+v):=by
 refine⟨h.1.trans h'.1,fun q hq=> ?_⟩
 rw[←sum_Ico_consecutive _ h.1 h'.1]
 exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)
theorem d06.dLS(h:a.d06 i j v):a.dQz i j v:=by
 induction h with
 | gather w ht=>exact Page.gather w ht
 | append _ _ hl hr=>exact hl.append hr
end
section
variable{a:Page}{q:baG}{i j k u v I₀:ℕ}
theorem dQz.aEm(h:a.dQz 0 a.stop v)(hv:v<aPM)
  (hq:a.Matches q)(hi:I₀≤a.stop):
  ∃b:ℕ→ℕ→ℕ→ℕ,kgy q I₀ a.length b≤v ∧
   ∀i<I₀, ∀j≤limit q i, ∀m,a.kfd q i j m (if m<a.length then b i j m else 0):=by
 have hh: ∑x∈range I₀,a.line q x≤v:=by
  refine le_trans ?_ (h.2 q hq)
  apply sum_le_sum_of_subset
  intro x hx
  exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
 have aKV (i:ℕ) (hi:i<I₀) (j:ℕ) (hj:j≤limit q i):
   a.gaW q i j 0 (a.least q i j):=by
  rw[hq.max] at hj
  have hx:a.line q i≤ ∑x∈range I₀,a.line q x:=
   single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr hi)
  have hy:a.least q i j≤a.line q i:=
   single_le_sum (f:=a.least q i) (fun _ _=>Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  exact kd8 (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
 unfold gaW at aKV
 choose! b hb hc using aKV
 refine⟨b,?_,fun i hi j hj m=>hc i hi j hj m (Nat.zero_le _)⟩
 apply le_trans _ hh
 apply sum_le_sum
 intro i hi
 unfold line
 rw[←hq.max]
 exact sum_le_sum fun j hj=>hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))
open baw.avW.Mixed baw.avW ProximityPrize.Benchmark
variable{h J S τ c fee:ℕ}
structure Within(a:Page) (q:baG) (τ c I₀ fee:ℕ):Prop where
 dQ2:a.Matches q
 positive:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:a.lo≤q.b
 high:q.b≤a.hi
 bound:I₀≤a.stop
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<6*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<a.c
 agt:0<c
 af6:τ*a.c≤a.τ*c
 cost:bb9*a.M+5000*bb9*q.b≤fee*100000000000000
def dRe(a:Page)(q:baG)(τ t c I₀ v:ℕ):=
 1024^2*(t*dQW q I₀+τ*a.cut*dQO q 0 0+c*dRd q)+6*τ*bb9*v
theorem dQz.dHd(ok:a.dQz 0 a.stop v)(hv:v<aPM)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.dRe q τ (2*h) c I₀ v:ℤ) <
   6*1024^2*baw.avW.Mixed.aaP S q.dQS q.dQT J (q.A-1) (q.B-1) h):
  ∃b,dQH q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.aEm hv fit.dQ2 fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.dQY,
  fit.steps,fit.agt,fit.af6,fit.cost,hc,?_⟩
 have hh:dQ9 q τ (2*h) c a.cut bb9 I₀ a.length b≤a.dRe q τ (2*h) c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end
end
end ahk.Geo.ahm.dRh.Page
end
end
section
namespace ahk.Geo.ahm.ahl.dQA
open baw.avW.Mixed.dQE
theorem qIX:dQV 88021 28892=443663901883923216 :=Kq
private theorem qIl:hIS 88021 28892 2091702233 5 1 5417 727698742552170226844884824 1708669217819840791308750423180:=
 hIS.extend (hIS.zero 88021 28892 2091702233 5 1) 5417 727698742552170226844884824 1708669217819840791308750423180 Kq Kq
private theorem qIm:hIS 88021 28892 2091702233 5 1 5502 734875917667328362462058928 1747855828452197308475220767520:=
 hIS.extend qIl 85 7177175115158135617174104 39186610632356517166470344340 Kq Kq
private theorem qIn:hIS 88021 28892 2091702233 5 1 5731 753679507889676106742130468 1853460879054162410681648528388:=
 hIS.extend qIm 229 18803590222347744280071540 105605050601965102206427760868 Kq Kq
private theorem qIo:hIS 88021 28892 2091702233 5 1 5769 756725572555177772832176376 1870977207702771830243968653948:=
 hIS.extend qIn 38 3046064665501666090045908 17516328648609419562320125560 Kq Kq
private theorem qIp:hIS 88021 28892 2091702233 5 1 5777 757364185894560749711788128 1874664241210685700689669106264:=
 hIS.extend qIo 8 638613339382976879611752 3687033507913870445700452316 Kq Kq
private theorem qIq:hIS 88021 28892 2091702233 5 1 5808 759830087236911896552484720 1888949171921772502851060771096:=
 hIS.extend qIp 31 2465901342351146840696592 14284930711086802161391664832 Kq Kq
private theorem qIr:hIS 88021 28892 2091702233 5 1 5821 760860054719912514466493424 1894938430217134409070389551104:=
 hIS.extend qIq 13 1029967483000617914008704 5989258295361906219328780008 Kq Kq
private theorem qIs:hIS 88021 28892 2091702233 5 1 5848 762991459060396227344227176 1907375151031692848618900838372:=
 hIS.extend qIr 27 2131404340483712877733752 12436720814558439548511287268 Kq Kq
private theorem qIt:hIS 88021 28892 2091702233 5 1 5889 766208066750372815703568624 1926253339482922597802378311536:=
 hIS.extend qIs 41 3216607689976588359341448 18878188451229749183477473164 Kq Kq
private theorem qIu:hIS 88021 28892 2091702233 5 1 5898 766910937425660839752536496 1930396058387471245837180378092:=
 hIS.extend qIt 9 702870675288024048967872 4142718904548648034802066556 Kq Kq
private theorem qIv:hIS 88021 28892 2091702233 5 1 5931 769478261536379827592762148 1945581737936611324043733001368:=
 hIS.extend qIu 33 2567324110718987840225652 15185679549140078206552623276 Kq Kq
private theorem qIw:hIS 88021 28892 2091702233 5 1 5965 772107209847591966960890112 1961219990583973650161143735224:=
 hIS.extend qIv 34 2628948311212139368127964 15638252647362326117410733856 Kq Kq
private theorem qIx:hIS 88021 28892 2091702233 5 1 5974 772800368075746048744412856 1965358144357709510954551645548:=
 hIS.extend qIw 9 693158228154081783522744 4138153773735860793407910324 Kq Kq
private theorem qIy:hIS 88021 28892 2091702233 5 1 6018 776172685394235567257457864 1985580145139646233964909133920:=
 hIS.extend qIx 44 3372317318489518513045008 20222000781936723010357488372 Kq Kq
private theorem qIz:hIS 88021 28892 2091702233 5 1 6035 777468327551303754029353860 1993388974688426038497420562092:=
 hIS.extend qIy 17 1295642157068186771895996 7808829548779804532511428172 Kq Kq
private theorem qIA:hIS 88021 28892 2091702233 5 1 6064 779669183350462718449602672 2006704123828334147172599610264:=
 hIS.extend qIz 29 2200855799158964420248812 13315149139908108675179048172 Kq Kq
private theorem qIB:hIS 88021 28892 2091702233 5 1 6110 783136079705448547123887504 2027808742264621045639233131184:=
 hIS.extend qIA 46 3466896354985828674284832 21104618436286898466633520920 Kq Kq
private theorem qIC:hIS 88021 28892 2091702233 5 1 6111 783211119416339405284578960 2028267309937875079859218618800:=
 hIS.extend qIB 1 75039710890858160691456 458567673254034219985487616 Kq Kq
private theorem qID:hIS 88021 28892 2091702233 5 1 6144 785679632851787343853246464 2043394318713642971984373881856:=
 hIS.extend qIC 33 2468513435447938568667504 15127008775767892125155263056 Kq Kq
private theorem qIE:hIS 88021 28892 2091702233 5 1 6213 790792351457443239708773832 2074985429023448345080534818324:=
 hIS.extend qID 69 5112718605655895855527368 31591110309805373096160936468 Kq Kq
private theorem qIF:hIS 88021 28892 2091702233 5 1 6275 795330514625102876411040996 2103323716776060128521051721268:=
 hIS.extend qIE 62 4538163167659636702267164 28338287752611783440516902944 Kq Kq
private theorem qIG:hIS 88021 28892 2091702233 5 1 6287 796202793087234554871723792 2108802931984192412053899803208:=
 hIS.extend qIF 12 872278462131678460682796 5479215208132283532848081940 Kq Kq
private theorem qIH:hIS 88021 28892 2091702233 5 1 6365 801824849842182347468118672 2144370337160462611069191131184:=
 hIS.extend qIG 78 5622056754947792596394880 35567405176270199015291327976 Kq Kq
private theorem qII:hIS 88021 28892 2091702233 5 1 6536 813863364981413759505602328 2222025221109796806413348774940:=
 hIS.extend qIH 171 12038515139231412037483656 77654883949334195344157643756 Kq Kq
private theorem qIJ:hIS 88021 28892 2091702233 5 1 6602 818405733553758510297827568 2251865995214734255873488531660:=
 hIS.extend qII 66 4542368572344750792225240 29840774104937449460139756720 Kq Kq
private theorem qIK:hIS 88021 28892 2091702233 5 1 6877 836720607995283452412417168 2375285820250938305361141517104:=
 hIS.extend qIJ 275 18314874441524942114589600 123419825036204049487652985444 Kq Kq
private theorem qIL:hIS 88021 28892 2091702233 5 1 7027 846302654393504983706258628 2441901448614950082090943936764:=
 hIS.extend qIK 150 9582046398221531293841460 66615628364011776729802419660 Kq Kq
private theorem qIM:hIS 88021 28892 2091702233 5 1 7320 864212468963670059828369448 2570360699174371457403756154308:=
 hIS.extend qIL 293 17909814570165076122110820 128459250559421375312812217544 Kq Kq
private theorem qIN:hIS 88021 28892 2091702233 5 1 7408 869387454662314606219542960 2608471199553886174297614782136:=
 hIS.extend qIM 88 5174985698644546391173512 38110500379514716893858627828 Kq Kq
private theorem qIO:hIS 88021 28892 2091702233 5 1 7480 873552698645791763573798472 2639478988634039649215334049812:=
 hIS.extend qIN 72 4165243983477157354255512 31007789080153474917719267676 Kq Kq
private theorem qIP:hIS 88021 28892 2091702233 5 1 7707 886285618406228763447517380 2736161403827115707993512923456:=
 hIS.extend qIO 227 12732919760436999873718908 96682415193076058778178873644 Kq Kq
private theorem qIQ:hIS 88021 28892 2091702233 5 1 7716 886778114600010826978292280 2739959533783461510007664241012:=
 hIS.extend qIP 9 492496193782063530774900 3798129956345802014151317556 Kq Kq
private theorem qIR:hIS 88021 28892 2091702233 5 1 7791 890846139301041303658883472 2771502595153942448895382643832:=
 hIS.extend qIQ 75 4068024701030476680591192 31543061370480938887718402820 Kq Kq
private theorem qIS:hIS 88021 28892 2091702233 5 1 8028 903282930513783374382336528 2869865168973622342726207655664:=
 hIS.extend qIR 237 12436791212742070723453056 98362573819679893830825011832 Kq Kq
private theorem qIT:hIS 88021 28892 2091702233 5 1 8454 924089622196888169036960808 3041274254305514427152591421300:=
 hIS.extend qIS 426 20806691683104794654624280 171409085331892084426383765636 Kq Kq
private theorem qIU:hIS 88021 28892 2091702233 5 1 8806 939845526958468948478021256 3177218464565693063152451706948:=
 hIS.extend qIT 352 15755904761580779441060448 135944210260178635999860285648 Kq Kq
private theorem qIV:hIS 88021 28892 2091702233 5 1 9381 962950613002826049109081128 3387184142057665432375973282148:=
 hIS.extend qIU 575 23105086044357100631059872 209965677491972369223521575200 Kq Kq
private theorem qIW:hIS 88021 28892 2091702233 5 1 9772 976906340436837000506035776 3520793494141333388533674235368:=
 hIS.extend qIV 391 13955727434010951396954648 133609352083667956157700953220 Kq Kq
private theorem qIf:hIS 88021 28892 2091702233 5 1 10593 1001962844049610736352720144 3775565584371340717375830517536:=
 hIS.extend qIW 821 25056503612773735846684368 254772090230007328842156282168 Kq Kq
private theorem qIg:hIS 88021 28892 2091702233 5 1 11034 1013235142564614405778063200 3897411030287485968816843933492:=
 hIS.extend qIf 441 11272298515003669425343056 121845445916145251441013415956 Kq Kq
private theorem qIh:hIS 88021 28892 2091702233 5 1 12800 1045337505341309424389521920 4277144979336021215242833880320:=
 hIS.extend qIg 1766 32102362776695018611458720 379733949048535246425989946828 Kq Kq
private theorem qIi:hIS 88021 28892 2091702233 5 1 13913 1056747303500608579635918312 4429002871400950802749246512804:=
 hIS.extend qIh 1113 11409798159299155246396392 151857892064929587506412632484 Kq Kq
private theorem qIj:hIS 88021 28892 2091702233 5 1 15238 1063636375529776040455825896 4528717948692662114617894983444:=
 hIS.extend qIi 1325 6889072029167460819907584 99715077291711311868648470640 Kq Kq
private theorem qIk:hIS 88021 28892 2091702233 5 1 17605 1065539502522892753471140024 4558655868583201072703698690584:=
 hIS.extend qIj 2367 1903126993116713015314128 29937919890538958085803707140 Kq Kq
theorem qDo:aaE 88021 28892 2091702233 580000 5 1 1 17605=613454255594694595940557515229416:=hIS.close qIk Kq
theorem nmN:aaE 88021 28892 2091702233 555000 5 1 2 17605=582257112163039076031075315938832:=hIS.close qIk Kq
theorem qDx:aaE 88021 28892 2091702233 530000 5 1 3 17605=551059968731383556121593116648248:=hIS.close qIk Kq
theorem qDH:aaE 88021 28892 2091702233 525000 5 1 4 17605=541173615350185891281533717837664:=hIS.close qIk Kq
theorem qDS:aaE 88021 28892 2091702233 520000 5 1 5 17605=531287261968988226441474319027080:=hIS.close qIk Kq
theorem nmR:aaE 88021 28892 2091702233 515000 5 1 6 17605=521400908587790561601414920216496:=hIS.close qIk Kq
theorem qDZ:aaE 88021 28892 2091702233 510000 5 1 7 17605=511514555206592896761355521405912:=hIS.close qIk Kq
theorem kUv:aaE 88021 28892 2091702233 507500 5 1 8 17605=504292050581702463804973972655328:=hIS.close qIk Kq
theorem kWt:aaE 88021 28892 2091702233 505000 5 1 9 17605=497069545956812030848592423904744:=hIS.close qIk Kq
theorem nmS:aaE 88021 28892 2091702233 502500 5 1 10 17605=489847041331921597892210875154160:=hIS.close qIk Kq
theorem qDp:aaE 88021 28892 2091702233 500000 5 1 11 17605=482624536707031164935829326403576:=hIS.close qIk Kq
theorem qDq:aaE 88021 28892 2091702233 470000 5 1 12 17605=446099695762761181258991426992992:=hIS.close qIk Kq
theorem qDr:aaE 88021 28892 2091702233 440000 5 1 13 17605=409574854818491197582153527582408:=hIS.close qIk Kq
theorem nmO:aaE 88021 28892 2091702233 410000 5 1 14 17605=373050013874221213905315628171824:=hIS.close qIk Kq
theorem qDs:aaE 88021 28892 2091702233 380000 5 1 15 17605=336525172929951230228477728761240:=hIS.close qIk Kq
theorem qDt:aaE 88021 28892 2091702233 370000 5 1 16 17605=321311122036139101621062629830656:=hIS.close qIk Kq
theorem qDu:aaE 88021 28892 2091702233 360000 5 1 17 17605=306097071142326973013647530900072:=hIS.close qIk Kq
theorem nmP:aaE 88021 28892 2091702233 350000 5 1 18 17605=290883020248514844406232431969488:=hIS.close qIk Kq
theorem qDv:aaE 88021 28892 2091702233 340000 5 1 19 17605=275668969354702715798817333038904:=hIS.close qIk Kq
theorem qDw:aaE 88021 28892 2091702233 320000 5 1 21 15239=245260563246982428538888492067676:=hIS.close qIj Kq
theorem qDy:aaE 88021 28892 2091702233 320000 5 1 23 13914=236292071077972877020261190045508:=hIS.close qIi Kq
theorem nmQ:aaE 88021 28892 2091702233 320000 5 1 25 12800=227579377225818485423576167392000:=hIS.close qIh Kq
theorem qDz:aaE 88021 28892 2091702233 320000 5 1 29 11035=211210325742339516753291749928732:=hIS.close qIg Kq
theorem qDA:aaE 88021 28892 2091702233 322500 5 1 33 9773=198866109484215930841585287992856:=hIS.close qIW Kq
theorem qDB:aaE 88021 28892 2091702233 325833 5 1 37 8807=188675604396528169552798386749172:=hIS.close qIU Kq
theorem qDC:aaE 88021 28892 2091702233 329167 5 1 41 8029=179666460460512015943536054029952:=hIS.close qIS Kq
theorem qDD:aaE 88021 28892 2091702233 350625 5 1 45 7792=187635310810500196895103798397560:=hIS.close qIR Kq
theorem qDE:aaE 88021 28892 2091702233 378125 5 1 49 7717=201054957427739479960791220565412:=hIS.close qIQ Kq
theorem qDF:aaE 88021 28892 2091702233 388000 5 1 53 7321=199085320901662295971008269645676:=hIS.close qIM Kq
theorem qDG:aaE 88021 28892 2091702233 392000 5 1 57 6878=192603186579847629940082463381072:=hIS.close qIK Kq
theorem qDI:aaE 88021 28892 2091702233 398750 5 1 61 6537=188984478298641131411644653018660:=hIS.close qII Kq
theorem qDJ:aaE 88021 28892 2091702233 413750 5 1 65 6366=192370959706772876545436677013040:=hIS.close qIH Kq
theorem qDK:aaE 88021 28892 2091702233 421250 5 1 67 6288=194110630145056664632102360565064:=hIS.close qIG Kq
theorem qDL:aaE 88021 28892 2091702233 428750 5 1 69 6214=195878226084760853214579878005644:=hIS.close qIE Kq
theorem qDM:aaE 88021 28892 2091702233 436250 5 1 71 6145=197671743202923577745088224308224:=hIS.close qID Kq
theorem qDN:aaE 88021 28892 2091702233 440000 5 1 72 6112=198577646227662332575351001846400:=hIS.close qIC Kq
theorem qDO:aaE 88021 28892 2091702233 442692 5 1 73 6065=198663909076314649012291734523752:=hIS.close qIA Kq
theorem qDP:aaE 88021 28892 2091702233 445385 5 1 74 6019=198762740743977786809559594847560:=hIS.close qIy Kq
theorem qDQ:aaE 88021 28892 2091702233 448077 5 1 75 5975=198872209699447848961658905861812:=hIS.close qIx Kq
theorem qDR:aaE 88021 28892 2091702233 450769 5 1 76 5932=198992734391309937876838092587844:=hIS.close qIv Kq
theorem qDT:aaE 88021 28892 2091702233 453462 5 1 77 5890=199124735224572517723788505388016:=hIS.close qIt Kq
theorem qDU:aaE 88021 28892 2091702233 456154 5 1 78 5849=199266344235763938495704337848088:=hIS.close qIs Kq
theorem qDV:aaE 88021 28892 2091702233 458846 5 1 79 5809=199418011626488048360287602916536:=hIS.close qIq Kq
theorem qDW:aaE 88021 28892 2091702233 461538 5 1 80 5770=199579430689749892497899527910448:=hIS.close qIo Kq
theorem qDX:aaE 88021 28892 2091702233 464231 5 1 81 5732=199751060423745073443792438490680:=hIS.close qIn Kq
theorem qDY:aaE 88021 28892 2091702233 493000 5 1 91 5418=203266581256614409825431929722620:=hIS.close qIl Kq
theorem qD0:aaE 88021 28892 2091702233 649600 5 1 1 17605=687615804970287931582148860899816:=hIS.close qIk Kq
def b0:a9d:=⟨aAv.kWB,qI2,4817,2091702233,1,900,1165,883,0,730,687615804970287931582148860899816,443663901883923216,558996131537598611117428560⟩
theorem c0:b0.aEg:=⟨qIZ,aAv.qtR.dLS,qD0,qIX,by decide+kernel⟩
theorem qD1:aaE 88021 28892 2091702233 621600 5 1 2 17605=653222043031063733412253241537232:=hIS.close qIk Kq
def b1:a9d:=⟨aAv.kUC,qI2,4817,2091702233,1,900,1165,883,0,730,653222043031063733412253241537232,443663901883923216,520940013186242555863589280⟩
theorem c1:b1.aEg:=⟨qIZ,aAv.nmH.dLS,qD1,qIX,by decide+kernel⟩
theorem qEc:aaE 88021 28892 2091702233 620100 5 1 3 17605=647065077908696193209342832810648:=hIS.close qIk Kq
def b2:a9d:=⟨aAv.kUP,qI2,4817,2091702233,1,900,1165,883,0,730,647065077908696193209342832810648,443663901883923216,526206432970070980660986336⟩
theorem c2:b2.aEg:=⟨qIZ,aAv.quK.dLS,qEc,qIX,by decide+kernel⟩
theorem qEn:aaE 88021 28892 2091702233 588000 5 1 4 17605=608302604009128134750215539349664:=hIS.close qIk Kq
def b3:a9d:=⟨aAv.kU4,qI2,4817,2091702233,1,900,1165,883,0,730,608302604009128134750215539349664,443663901883923216,482219152614655418386592640⟩
theorem c3:b3.aEg:=⟨qIZ,aAv.qvB.dLS,qEn,qIX,by decide+kernel⟩
theorem qEy:aaE 88021 28892 2091702233 582400 5 1 5 17605=597776926926416734258073456524680:=hIS.close qIk Kq
def b4:a9d:=⟨aAv.kVi,qI2,4817,2091702233,1,900,1165,883,0,730,597776926926416734258073456524680,443663901883923216,479646754132033925230175712⟩
theorem c4:b4.aEg:=⟨qIZ,aAv.qv4.dLS,qEy,qIX,by decide+kernel⟩
theorem qEF:aaE 88021 28892 2091702233 576800 5 1 6 17605=587251249843705333765931373699696:=hIS.close qIk Kq
def b5:a9d:=⟨aAv.kVy,qI2,4817,2091702233,1,900,1165,883,0,730,587251249843705333765931373699696,443663901883923216,472697896580072386346076672⟩
theorem c5:b5.aEg:=⟨qIZ,aAv.nmL.dLS,qEF,qIX,by decide+kernel⟩
theorem qEG:aaE 88021 28892 2091702233 571200 5 1 7 17605=576725572760993933273789290874712:=hIS.close qIk Kq
def b6:a9d:=⟨aAv.kVO,qI2,4817,2091702233,1,900,1165,883,0,730,576725572760993933273789290874712,443663901883923216,463216292294599521657138240⟩
theorem c6:b6.aEg:=⟨qIZ,aAv.qxp.dLS,qEG,qIX,by decide+kernel⟩
theorem qEH:aaE 88021 28892 2091702233 568400 5 1 8 17605=569183406285346632491366400116928:=hIS.close qIk Kq
def b7:a9d:=⟨aAv.kV3,qI2,4817,2091702233,1,900,1165,883,0,730,569183406285346632491366400116928,443663901883923216,480531069349154018223158016⟩
theorem c7:b7.aEg:=⟨qIZ,aAv.qxq.dLS,qEH,qIX,by decide+kernel⟩
theorem qEI:aaE 88021 28892 2091702233 565600 5 1 9 17605=561641239809699331708943509359144:=hIS.close qIk Kq
def b8:a9d:=⟨aAv.kWj,qI2,4817,2091702233,1,900,1165,883,0,730,561641239809699331708943509359144,443663901883923216,482591815902383069600591208⟩
theorem c8:b8.aEg:=⟨qIZ,aAv.qxr.dLS,qEI,qIX,by decide+kernel⟩
theorem qEJ:aaE 88021 28892 2091702233 562800 5 1 10 17605=554099073334052030926520618601360:=hIS.close qIk Kq
def b9:a9d:=⟨aAv.nmY,qI2,4817,2091702233,1,900,1165,883,0,730,554099073334052030926520618601360,443663901883923216,501305105944714432075570944⟩
theorem c9:b9.aEg:=⟨qIZ,aAv.nmM.dLS,qEJ,qIX,by decide+kernel⟩
theorem qD2:aaE 88021 28892 2091702233 500000 5 1 11 17605=482624536707031164935829326403576:=hIS.close qIk Kq
def b10:a9d:=⟨aAv.qEK,qI2,4817,2091702233,1,900,1165,883,0,730,482624536707031164935829326403576,443663901883923216,381247123617526906986508960⟩
theorem c10:b10.aEg:=⟨qIZ,aAv.qtS.dLS,qD2,qIX,by decide+kernel⟩
theorem qD3:aaE 88021 28892 2091702233 470000 5 1 12 17605=446099695762761181258991426992992:=hIS.close qIk Kq
def b11:a9d:=⟨aAv.qEL,qI2,4817,2091702233,1,900,1165,883,0,730,446099695762761181258991426992992,443663901883923216,343752142946906003016891200⟩
theorem c11:b11.aEg:=⟨qIZ,aAv.qtT.dLS,qD3,qIX,by decide+kernel⟩
theorem qD4:aaE 88021 28892 2091702233 492800 5 1 13 17605=465835340551699934965429720849608:=hIS.close qIk Kq
def b12:a9d:=⟨aAv.qEM,qI2,4817,2091702233,1,900,1165,883,0,730,465835340551699934965429720849608,443663901883923216,442600769231975835893482540⟩
theorem c12:b12.aEg:=⟨qIZ,aAv.qtU.dLS,qD4,qIX,by decide+kernel⟩
theorem qD5:aaE 88021 28892 2091702233 459200 5 1 14 17605=425474557398347537376095717352624:=hIS.close qIk Kq
def b13:a9d:=⟨aAv.nmV,qI2,4817,2091702233,1,900,1165,883,0,730,425474557398347537376095717352624,443663901883923216,404981523626781673867744800⟩
theorem c13:b13.aEg:=⟨qIZ,aAv.nmI.dLS,qD5,qIX,by decide+kernel⟩
theorem qD6:aaE 88021 28892 2091702233 425600 5 1 15 17605=385113774244995139786761713855640:=hIS.close qIk Kq
def b14:a9d:=⟨aAv.qEZ,qI2,4817,2091702233,1,900,1165,883,0,730,385113774244995139786761713855640,443663901883923216,359514680876125660602573060⟩
theorem c14:b14.aEg:=⟨qIZ,aAv.qt7.dLS,qD6,qIX,by decide+kernel⟩
theorem qD7:aaE 88021 28892 2091702233 414400 5 1 16 17605=368621075948155539875181246896256:=hIS.close qIk Kq
def b15:a9d:=⟨aAv.qFa,qI2,4817,2091702233,1,900,1165,883,0,730,368621075948155539875181246896256,443663901883923216,344367211906891214810930688⟩
theorem c15:b15.aEg:=⟨qIZ,aAv.qui.dLS,qD7,qIX,by decide+kernel⟩
theorem qD8:aaE 88021 28892 2091702233 403200 5 1 17 17605=352128377651315939963600779936872:=hIS.close qIk Kq
def b16:a9d:=⟨aAv.qFl,qI2,4817,2091702233,1,900,1165,883,0,730,352128377651315939963600779936872,443663901883923216,354320945741026285431108096⟩
theorem c16:b16.aEg:=⟨qIZ,aAv.qut.dLS,qD8,qIX,by decide+kernel⟩
theorem qD9:aaE 88021 28892 2091702233 392000 5 1 18 17605=335635679354476340052020312977488:=hIS.close qIk Kq
def b17:a9d:=⟨aAv.nmW,qI2,4817,2091702233,1,900,1165,883,0,730,335635679354476340052020312977488,443663901883923216,334053058999691103618185408⟩
theorem c17:b17.aEg:=⟨qIZ,aAv.nmJ.dLS,qD9,qIX,by decide+kernel⟩
theorem qEa:aaE 88021 28892 2091702233 380800 5 1 19 17605=319142981057636740140439846018104:=hIS.close qIk Kq
def b18:a9d:=⟨aAv.qFA,qI2,4817,2091702233,1,900,1165,883,0,730,319142981057636740140439846018104,443663901883923216,353346756834680346072177024⟩
theorem c18:b18.aEg:=⟨qIZ,aAv.quI.dLS,qEa,qIX,by decide+kernel⟩
theorem qEb:aaE 88021 28892 2091702233 320000 5 1 21 15239=245260563246982428538888492067676:=hIS.close qIj Kq
def b19:a9d:=⟨aAv.qFB,qI2,4817,2091702233,1,900,1165,883,0,730,245260563246982428538888492067676,443663901883923216,259872449734385156429583488⟩
theorem c19:b19.aEg:=⟨qIZ,aAv.quJ.dLS,qEb,qIX,by decide+kernel⟩
theorem qEd:aaE 88021 28892 2091702233 320000 5 1 23 13914=236292071077972877020261190045508:=hIS.close qIi Kq
def b20:a9d:=⟨aAv.qFC,qI2,4817,2091702233,1,900,1165,883,0,730,236292071077972877020261190045508,443663901883923216,270043554677235849481536640⟩
theorem c20:b20.aEg:=⟨qIZ,aAv.dFK.dLS,qEd,qIX,by decide+kernel⟩
theorem qEe:aaE 88021 28892 2091702233 320000 5 1 25 12800=227579377225818485423576167392000:=hIS.close qIh Kq
def b21:a9d:=⟨aAv.nmX,qI2,4817,2091702233,1,900,1165,883,0,730,227579377225818485423576167392000,443663901883923216,274632403952521387996975680⟩
theorem c21:b21.aEg:=⟨qIZ,aAv.nmK.dLS,qEe,qIX,by decide+kernel⟩
theorem qEf:aaE 88021 28892 2091702233 307200 5 1 29 10594=198311583745271537403656543228256:=hIS.close qIf Kq
def b22:a9d:=⟨aAv.qFD,qI2,4817,2091702233,1,900,1165,883,0,730,198311583745271537403656543228256,443663901883923216,282759861057996925260506880⟩
theorem c22:b22.aEg:=⟨qIZ,aAv.quL.dLS,qEf,qIX,by decide+kernel⟩
theorem qEg:aaE 88021 28892 2091702233 309600 5 1 33 9382=186352433097771985535764398917916:=hIS.close qIV Kq
def b23:a9d:=⟨aAv.qFE,qI2,4817,2091702233,1,900,1165,883,0,730,186352433097771985535764398917916,443663901883923216,304964375125652829127207680⟩
theorem c23:b23.aEg:=⟨qIZ,aAv.quM.dLS,qEg,qIX,by decide+kernel⟩
theorem qEh:aaE 88021 28892 2091702233 312800 5 1 37 8455=176528086413882585470115458154300:=hIS.close qIT Kq
def b24:a9d:=⟨aAv.qFF,qI2,4817,2091702233,1,900,1165,883,0,730,176528086413882585470115458154300,443663901883923216,349601395411336865278651392⟩
theorem c24:b24.aEg:=⟨qIZ,aAv.quN.dLS,qEh,qIX,by decide+kernel⟩
theorem qEi:aaE 88021 28892 2091702233 316000 5 1 41 7708=167883637859456545221681462218304:=hIS.close qIP Kq
def b25:a9d:=⟨aAv.qFG,qI2,4817,2091702233,1,900,1165,883,0,730,167883637859456545221681462218304,443663901883923216,300037542406257306405500928⟩
theorem c25:b25.aEg:=⟨qIZ,aAv.quO.dLS,qEi,qIX,by decide+kernel⟩
theorem qEj:aaE 88021 28892 2091702233 336600 5 1 45 7480=175261283875641723404250533433660:=hIS.close qIO Kq
def b26:a9d:=⟨aAv.qFL,qI2,4817,2091702233,1,900,1165,883,0,730,175261283875641723404250533433660,443663901883923216,399312811989878184166067200⟩
theorem c26:b26.aEg:=⟨qIZ,aAv.quT.dLS,qEj,qIX,by decide+kernel⟩
theorem qEk:aaE 88021 28892 2091702233 363000 5 1 49 7409=187772557264279779517110970155336:=hIS.close qIN Kq
def b27:a9d:=⟨aAv.qFW,qI2,4817,2091702233,1,900,1165,883,0,730,187772557264279779517110970155336,443663901883923216,410452776494773988914197760⟩
theorem c27:b27.aEg:=⟨qIZ,aAv.qu4.dLS,qEk,qIX,by decide+kernel⟩
theorem qEl:aaE 88021 28892 2091702233 372480 5 1 53 7028=185810035931900381980087185108948:=hIS.close qIL Kq
def b28:a9d:=⟨aAv.qF7,qI2,4817,2091702233,1,900,1165,883,0,730,185810035931900381980087185108948,443663901883923216,437121717817570343589513728⟩
theorem c28:b28.aEg:=⟨qIZ,aAv.qvf.dLS,qEl,qIX,by decide+kernel⟩
theorem qEm:aaE 88021 28892 2091702233 376320 5 1 57 6603=179626083923710550010489624085140:=hIS.close qIJ Kq
def b29:a9d:=⟨aAv.qGi,qI2,4817,2091702233,1,900,1165,883,0,730,179626083923710550010489624085140,443663901883923216,444431203446238909487175360⟩
theorem c29:b29.aEg:=⟨qIZ,aAv.qvq.dLS,qEm,qIX,by decide+kernel⟩
theorem qEo:aaE 88021 28892 2091702233 382800 5 1 61 6276=176149774275149713250362338271452:=hIS.close qIF Kq
def b30:a9d:=⟨aAv.qGt,qI2,4817,2091702233,1,900,1165,883,0,730,176149774275149713250362338271452,443663901883923216,489454483475987428423014400⟩
theorem c30:b30.aEg:=⟨qIZ,aAv.qvC.dLS,qEo,qIX,by decide+kernel⟩
theorem qEp:aaE 88021 28892 2091702233 397200 5 1 65 6111=179254082611803794951057963061840:=hIS.close qIB Kq
def b31:a9d:=⟨aAv.qGw,qI2,4817,2091702233,1,900,1165,883,0,730,179254082611803794951057963061840,443663901883923216,509852867178234259727684864⟩
theorem c31:b31.aEg:=⟨qIZ,aAv.qvF.dLS,qEp,qIX,by decide+kernel⟩
theorem qEq:aaE 88021 28892 2091702233 404400 5 1 67 6036=180851130357622693550143523323836:=hIS.close qIz Kq
def b32:a9d:=⟨aAv.qGx,qI2,4817,2091702233,1,900,1165,883,0,730,180851130357622693550143523323836,443663901883923216,507026793713280555899271168⟩
theorem c32:b32.aEg:=⟨qIZ,aAv.qvG.dLS,qEq,qIX,by decide+kernel⟩
theorem qEr:aaE 88021 28892 2091702233 411600 5 1 69 5966=182475148222974671739983452368744:=hIS.close qIw Kq
def b33:a9d:=⟨aAv.qGy,qI2,4817,2091702233,1,900,1165,883,0,730,182475148222974671739983452368744,443663901883923216,510453604862588323821589504⟩
theorem c33:b33.aEg:=⟨qIZ,aAv.qvH.dLS,qEr,qIX,by decide+kernel⟩
theorem qEs:aaE 88021 28892 2091702233 418800 5 1 71 5899=184124180448356301233922477680268:=hIS.close qIu Kq
def b34:a9d:=⟨aAv.qGz,qI2,4817,2091702233,1,900,1165,883,0,730,184124180448356301233922477680268,443663901883923216,521826602540175409948339968⟩
theorem c34:b34.aEg:=⟨qIZ,aAv.qvI.dLS,qEs,qIX,by decide+kernel⟩
theorem qEt:aaE 88021 28892 2091702233 440000 5 1 72 6112=198577646227662332575351001846400:=hIS.close qIC Kq
def b35:a9d:=⟨aAv.qGA,qI2,4817,2091702233,1,900,1165,883,0,730,198577646227662332575351001846400,443663901883923216,655962341118334560731528192⟩
theorem c35:b35.aEg:=⟨qIZ,aAv.qvJ.dLS,qEt,qIX,by decide+kernel⟩
theorem qEu:aaE 88021 28892 2091702233 424984 5 1 73 5822=185022844089236488185889804074624:=hIS.close qIr Kq
def b36:a9d:=⟨aAv.qGB,qI2,4817,2091702233,1,900,1165,883,0,730,185022844089236488185889804074624,443663901883923216,518165593696372086758210560⟩
theorem c36:b36.aEg:=⟨qIZ,aAv.qvK.dLS,qEu,qIX,by decide+kernel⟩
theorem qEv:aaE 88021 28892 2091702233 427570 5 1 74 5778=185101051113346597903233736025424:=hIS.close qIp Kq
def b37:a9d:=⟨aAv.qGC,qI2,4817,2091702233,1,900,1165,883,0,730,185101051113346597903233736025424,443663901883923216,520459195267245789997327872⟩
theorem c37:b37.aEg:=⟨qIZ,aAv.qvL.dLS,qEv,qIX,by decide+kernel⟩
theorem qEw:aaE 88021 28892 2091702233 448077 5 1 75 5975=198872209699447848961658905861812:=hIS.close qIx Kq
def b38:a9d:=⟨aAv.qGD,qI2,4817,2091702233,1,900,1165,883,0,730,198872209699447848961658905861812,443663901883923216,644597093192075825752275744⟩
theorem c38:b38.aEg:=⟨qIZ,aAv.qvM.dLS,qEw,qIX,by decide+kernel⟩
theorem qEx:aaE 88021 28892 2091702233 450769 5 1 76 5932=198992734391309937876838092587844:=hIS.close qIv Kq
def b39:a9d:=⟨aAv.qGK,qI2,4817,2091702233,1,900,1165,883,0,730,198992734391309937876838092587844,443663901883923216,640040551793576007116297024⟩
theorem c39:b39.aEg:=⟨qIZ,aAv.qvT.dLS,qEx,qIX,by decide+kernel⟩
theorem qEz:aaE 88021 28892 2091702233 453462 5 1 77 5890=199124735224572517723788505388016:=hIS.close qIt Kq
def b40:a9d:=⟨aAv.qGV,qI2,4817,2091702233,1,900,1165,883,0,730,199124735224572517723788505388016,443663901883923216,643990484669473777480880576⟩
theorem c40:b40.aEg:=⟨qIZ,aAv.qv5.dLS,qEz,qIX,by decide+kernel⟩
theorem qEA:aaE 88021 28892 2091702233 456154 5 1 78 5849=199266344235763938495704337848088:=hIS.close qIs Kq
def b41:a9d:=⟨aAv.qG6,qI2,4817,2091702233,1,900,1165,883,0,730,199266344235763938495704337848088,443663901883923216,641771582205515265426756288⟩
theorem c41:b41.aEg:=⟨qIZ,aAv.qwg.dLS,qEA,qIX,by decide+kernel⟩
theorem qEB:aaE 88021 28892 2091702233 458846 5 1 79 5809=199418011626488048360287602916536:=hIS.close qIq Kq
def b42:a9d:=⟨aAv.qHh,qI2,4817,2091702233,1,900,1165,883,0,730,199418011626488048360287602916536,443663901883923216,636773172546924368611268224⟩
theorem c42:b42.aEg:=⟨qIZ,aAv.qwr.dLS,qEB,qIX,by decide+kernel⟩
theorem qEC:aaE 88021 28892 2091702233 461538 5 1 80 5770=199579430689749892497899527910448:=hIS.close qIo Kq
def b43:a9d:=⟨aAv.qHs,qI2,4817,2091702233,1,900,1165,883,0,730,199579430689749892497899527910448,443663901883923216,630973868798764156000755200⟩
theorem c43:b43.aEg:=⟨qIZ,aAv.qwC.dLS,qEC,qIX,by decide+kernel⟩
theorem qED:aaE 88021 28892 2091702233 445662 5 1 81 5502=185929949114828910685073223801216:=hIS.close qIm Kq
def b44:a9d:=⟨aAv.qHt,qI2,4817,2091702233,1,900,1165,883,0,980,185929949114828910685073223801216,443663901883923216,572816295836452091631763776⟩
theorem c44:b44.aEg:=⟨qIZ,aAv.qwD.dLS,qED,qIX,by decide+kernel⟩
theorem qEE:aaE 88021 28892 2091702233 493000 5 1 91 5418=203266581256614409825431929722620:=hIS.close qIl Kq
def b45:a9d:=⟨aAv.qHu,qI2,4817,2091702233,1,900,1165,883,0,980,203266581256614409825431929722620,443663901883923216,733408640246430594747528192⟩
theorem c45:b45.aEg:=⟨qIZ,aAv.qwE.dLS,qEE,qIX,by decide+kernel⟩
theorem kDD:dQB 1165 1336 883 0 730 980 1 900:=
 ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single c0) (Row.single c1)) (Row.extend 3 (Row.single c2) (Row.extend 4 (Row.single c3) (Row.single c4)))) (Row.extend 8 (Row.extend 6 (Row.single c5) (Row.extend 7 (Row.single c6) (Row.single c7))) (Row.extend 9 (Row.single c8) (Row.extend 10 (Row.single c9) (Row.single c10))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single c11) (Row.single c12)) (Row.extend 14 (Row.single c13) (Row.extend 15 (Row.single c14) (Row.single c15)))) (Row.extend 20 (Row.extend 17 (Row.single c16) (Row.extend 18 (Row.single c17) (Row.single c18))) (Row.extend 22 (Row.single c19) (Row.extend 24 (Row.single c20) (Row.single c21)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single c22) (Row.single c23)) (Row.extend 40 (Row.single c24) (Row.extend 44 (Row.single c25) (Row.single c26)))) (Row.extend 60 (Row.extend 52 (Row.single c27) (Row.extend 56 (Row.single c28) (Row.single c29))) (Row.extend 64 (Row.single c30) (Row.extend 66 (Row.single c31) (Row.single c32))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single c33) (Row.single c34)) (Row.extend 72 (Row.single c35) (Row.extend 73 (Row.single c36) (Row.single c37)))) (Row.extend 77 (Row.extend 75 (Row.single c38) (Row.extend 76 (Row.single c39) (Row.single c40))) (Row.extend 78 (Row.single c41) (Row.extend 79 (Row.single c42) (Row.single c43))))))),
  (Row.extend 90 (Row.single c44) (Row.single c45))⟩
def qxs:a9d:=⟨aAv.qEN,qI2,4817,2091702233,1,900,970,820,21,785,613454255594694595940557515229416,443663901883923216,454132356629160449561952324⟩
theorem qAq:qxs.aEg:=⟨qIZ,aAv.qtV.dLS,qDo,qIX,by decide+kernel⟩
def qxt:a9d:=⟨aAv.qEO,qI2,4817,2091702233,1,900,970,820,21,785,582257112163039076031075315938832,443663901883923216,408468545998234562000222464⟩
theorem qAr:qxt.aEg:=⟨qIZ,aAv.qtW.dLS,nmN,qIX,by decide+kernel⟩
def qxu:a9d:=⟨aAv.qEP,qI2,4817,2091702233,1,900,970,820,21,785,551059968731383556121593116648248,443663901883923216,374369051949397594371043536⟩
theorem qAs:qxu.aEg:=⟨qIZ,aAv.qtX.dLS,qDx,qIX,by decide+kernel⟩
def qxv:a9d:=⟨aAv.qEQ,qI2,4817,2091702233,1,900,970,820,21,785,541173615350185891281533717837664,443663901883923216,370913458401733125893548800⟩
theorem qAt:qxv.aEg:=⟨qIZ,aAv.qtY.dLS,qDH,qIX,by decide+kernel⟩
def qxw:a9d:=⟨aAv.qER,qI2,4817,2091702233,1,900,970,820,21,785,531287261968988226441474319027080,443663901883923216,358406280484196055204796896⟩
theorem qAu:qxw.aEg:=⟨qIZ,aAv.qtZ.dLS,qDS,qIX,by decide+kernel⟩
def qxx:a9d:=⟨aAv.qES,qI2,4817,2091702233,1,900,970,820,21,785,521400908587790561601414920216496,443663901883923216,345632013232630761051857856⟩
theorem qAv:qxx.aEg:=⟨qIZ,aAv.qt0.dLS,nmR,qIX,by decide+kernel⟩
def qxy:a9d:=⟨aAv.qET,qI2,4817,2091702233,1,900,970,820,21,785,511514555206592896761355521405912,443663901883923216,341905428893777586542048256⟩
theorem qAw:qxy.aEg:=⟨qIZ,aAv.qt1.dLS,qDZ,qIX,by decide+kernel⟩
def qxz:a9d:=⟨aAv.qEU,qI2,4817,2091702233,1,900,970,820,21,785,504292050581702463804973972655328,443663901883923216,362409232949525256082805952⟩
theorem qAx:qxz.aEg:=⟨qIZ,aAv.qt2.dLS,kUv,qIX,by decide+kernel⟩
def qxA:a9d:=⟨aAv.qEV,qI2,4817,2091702233,1,900,970,820,21,785,497069545956812030848592423904744,443663901883923216,384546089242617683166063680⟩
theorem qAy:qxA.aEg:=⟨qIZ,aAv.qt3.dLS,kWt,qIX,by decide+kernel⟩
def qxB:a9d:=⟨aAv.qEW,qI2,4817,2091702233,1,900,970,820,21,785,489847041331921597892210875154160,443663901883923216,367165092048031853797835520⟩
theorem qAz:qxB.aEg:=⟨qIZ,aAv.qt4.dLS,nmS,qIX,by decide+kernel⟩
def qxC:a9d:=⟨aAv.qEX,qI2,4817,2091702233,1,900,970,820,21,785,482624536707031164935829326403576,443663901883923216,387563473118323301972859008⟩
theorem qAA:qxC.aEg:=⟨qIZ,aAv.qt5.dLS,qDp,qIX,by decide+kernel⟩
def qxD:a9d:=⟨aAv.qEY,qI2,4817,2091702233,1,900,970,820,21,785,446099695762761181258991426992992,443663901883923216,349316454221429284290930480⟩
theorem qAB:qxD.aEg:=⟨qIZ,aAv.qt6.dLS,qDq,qIX,by decide+kernel⟩
def qxE:a9d:=⟨aAv.qE0,qI2,4817,2091702233,1,900,970,820,21,785,409574854818491197582153527582408,443663901883923216,317287487273947147290942848⟩
theorem qAC:qxE.aEg:=⟨qIZ,aAv.qt8.dLS,qDr,qIX,by decide+kernel⟩
def qxF:a9d:=⟨aAv.qE1,qI2,4817,2091702233,1,900,970,820,21,785,373050013874221213905315628171824,443663901883923216,277866226680429197070700416⟩
theorem qAD:qxF.aEg:=⟨qIZ,aAv.qt9.dLS,nmO,qIX,by decide+kernel⟩
def qxG:a9d:=⟨aAv.qE2,qI2,4817,2091702233,1,900,970,820,21,785,336525172929951230228477728761240,443663901883923216,241430940589797420211534720⟩
theorem qAE:qxG.aEg:=⟨qIZ,aAv.qua.dLS,qDs,qIX,by decide+kernel⟩
def qxH:a9d:=⟨aAv.qE3,qI2,4817,2091702233,1,900,970,820,21,785,321311122036139101621062629830656,443663901883923216,242566153165580355690139200⟩
theorem qAF:qxH.aEg:=⟨qIZ,aAv.qub.dLS,qDt,qIX,by decide+kernel⟩
def qxI:a9d:=⟨aAv.qE4,qI2,4817,2091702233,1,900,970,820,21,785,306097071142326973013647530900072,443663901883923216,244413353717293380726314520⟩
theorem qAG:qxI.aEg:=⟨qIZ,aAv.quc.dLS,qDu,qIX,by decide+kernel⟩
def qxJ:a9d:=⟨aAv.qE5,qI2,4817,2091702233,1,900,970,820,21,785,290883020248514844406232431969488,443663901883923216,246649065686272659828919200⟩
theorem qAH:qxJ.aEg:=⟨qIZ,aAv.qud.dLS,nmP,qIX,by decide+kernel⟩
def qxK:a9d:=⟨aAv.qE6,qI2,4817,2091702233,1,900,970,820,21,785,275668969354702715798817333038904,443663901883923216,243113494005739607049817992⟩
theorem qAI:qxK.aEg:=⟨qIZ,aAv.que.dLS,qDv,qIX,by decide+kernel⟩
def qxL:a9d:=⟨aAv.qE7,qI2,4817,2091702233,1,900,970,820,21,785,245260563246982428538888492067676,443663901883923216,236216330674043738441658368⟩
theorem qAJ:qxL.aEg:=⟨qIZ,aAv.quf.dLS,qDw,qIX,by decide+kernel⟩
def qxM:a9d:=⟨aAv.qE8,qI2,4817,2091702233,1,900,970,820,21,785,236292071077972877020261190045508,443663901883923216,266446362488569753374102528⟩
theorem qAK:qxM.aEg:=⟨qIZ,aAv.qug.dLS,qDy,qIX,by decide+kernel⟩
def qxN:a9d:=⟨aAv.qE9,qI2,4817,2091702233,1,900,970,820,21,785,227579377225818485423576167392000,443663901883923216,291763753495528385631232000⟩
theorem qAL:qxN.aEg:=⟨qIZ,aAv.quh.dLS,nmQ,qIX,by decide+kernel⟩
def qxO:a9d:=⟨aAv.qFb,qI2,4817,2091702233,1,900,970,820,21,785,211210325742339516753291749928732,443663901883923216,328179555022005868956001280⟩
theorem qAM:qxO.aEg:=⟨qIZ,aAv.quj.dLS,qDz,qIX,by decide+kernel⟩
def qxP:a9d:=⟨aAv.qFc,qI2,4817,2091702233,1,900,970,820,21,785,198866109484215930841585287992856,443663901883923216,284675611775795373575458368⟩
theorem qAN:qxP.aEg:=⟨qIZ,aAv.quk.dLS,qDA,qIX,by decide+kernel⟩
def qxQ:a9d:=⟨aAv.qFd,qI2,4817,2091702233,1,900,970,820,21,785,188675604396528169552798386749172,443663901883923216,310198259325148438491679456⟩
theorem qAO:qxQ.aEg:=⟨qIZ,aAv.qul.dLS,qDB,qIX,by decide+kernel⟩
def qxR:a9d:=⟨aAv.qFe,qI2,4817,2091702233,1,900,970,820,21,785,179666460460512015943536054029952,443663901883923216,414392653424086025127069696⟩
theorem qAP:qxR.aEg:=⟨qIZ,aAv.qum.dLS,qDC,qIX,by decide+kernel⟩
def qxS:a9d:=⟨aAv.qFf,qI2,4817,2091702233,1,900,970,820,21,785,187635310810500196895103798397560,443663901883923216,441617808546884476381342464⟩
theorem qAQ:qxS.aEg:=⟨qIZ,aAv.qun.dLS,qDD,qIX,by decide+kernel⟩
def qxT:a9d:=⟨aAv.qFg,qI2,4817,2091702233,1,900,970,820,21,785,201054957427739479960791220565412,443663901883923216,458070885206914459501891584⟩
theorem qAR:qxT.aEg:=⟨qIZ,aAv.quo.dLS,qDE,qIX,by decide+kernel⟩
def qxU:a9d:=⟨aAv.qFh,qI2,4817,2091702233,1,900,970,820,21,785,199085320901662295971008269645676,443663901883923216,475950988205677252415312640⟩
theorem qAS:qxU.aEg:=⟨qIZ,aAv.qup.dLS,qDF,qIX,by decide+kernel⟩
def qxV:a9d:=⟨aAv.qFi,qI2,4817,2091702233,1,900,970,820,21,785,192603186579847629940082463381072,443663901883923216,539316782805096195182055424⟩
theorem qAT:qxV.aEg:=⟨qIZ,aAv.quq.dLS,qDG,qIX,by decide+kernel⟩
def qxW:a9d:=⟨aAv.qFj,qI2,4817,2091702233,1,900,970,820,21,785,188984478298641131411644653018660,443663901883923216,518061227080237333645075200⟩
theorem qAU:qxW.aEg:=⟨qIZ,aAv.qur.dLS,qDI,qIX,by decide+kernel⟩
def qxX:a9d:=⟨aAv.qFk,qI2,4817,2091702233,1,900,970,820,21,785,192370959706772876545436677013040,443663901883923216,561844449089504844013830144⟩
theorem qAV:qxX.aEg:=⟨qIZ,aAv.qus.dLS,qDJ,qIX,by decide+kernel⟩
def qxY:a9d:=⟨aAv.qFm,qI2,4817,2091702233,1,900,970,820,21,785,194110630145056664632102360565064,443663901883923216,579424827723906929648121152⟩
theorem qAW:qxY.aEg:=⟨qIZ,aAv.quu.dLS,qDK,qIX,by decide+kernel⟩
def qxZ:a9d:=⟨aAv.qFn,qI2,4817,2091702233,1,900,970,820,21,785,195878226084760853214579878005644,443663901883923216,581512022678953897577076928⟩
theorem qAX:qxZ.aEg:=⟨qIZ,aAv.quv.dLS,qDL,qIX,by decide+kernel⟩
def qx0:a9d:=⟨aAv.qFo,qI2,4817,2091702233,1,900,970,820,21,785,197671743202923577745088224308224,443663901883923216,595500027669163632524326080⟩
theorem qAY:qx0.aEg:=⟨qIZ,aAv.quw.dLS,qDM,qIX,by decide+kernel⟩
def qx1:a9d:=⟨aAv.qFp,qI2,4817,2091702233,1,900,970,820,21,785,198577646227662332575351001846400,443663901883923216,589169548110584161840156672⟩
theorem qAZ:qx1.aEg:=⟨qIZ,aAv.qux.dLS,qDN,qIX,by decide+kernel⟩
def qx2:a9d:=⟨aAv.qFq,qI2,4817,2091702233,1,900,970,820,21,785,198663909076314649012291734523752,443663901883923216,595809702292887902511936640⟩
theorem qA0:qx2.aEg:=⟨qIZ,aAv.quy.dLS,qDO,qIX,by decide+kernel⟩
def qx3:a9d:=⟨aAv.qFr,qI2,4817,2091702233,1,900,970,820,21,785,198762740743977786809559594847560,443663901883923216,556837347245742296066069568⟩
theorem qA1:qx3.aEg:=⟨qIZ,aAv.quz.dLS,qDP,qIX,by decide+kernel⟩
def qx4:a9d:=⟨aAv.qFs,qI2,4817,2091702233,1,900,970,820,21,785,198872209699447848961658905861812,443663901883923216,549185602306696210028169072⟩
theorem qA2:qx4.aEg:=⟨qIZ,aAv.quA.dLS,qDQ,qIX,by decide+kernel⟩
def qx5:a9d:=⟨aAv.qFt,qI2,4817,2091702233,1,900,970,820,21,785,198992734391309937876838092587844,443663901883923216,584785167005954950972257920⟩
theorem qA3:qx5.aEg:=⟨qIZ,aAv.quB.dLS,qDR,qIX,by decide+kernel⟩
def qx6:a9d:=⟨aAv.qFu,qI2,4817,2091702233,1,900,970,820,21,785,199124735224572517723788505388016,443663901883923216,575980122492347340818947968⟩
theorem qA4:qx6.aEg:=⟨qIZ,aAv.quC.dLS,qDT,qIX,by decide+kernel⟩
def qx7:a9d:=⟨aAv.qFv,qI2,4817,2091702233,1,900,970,820,21,785,199266344235763938495704337848088,443663901883923216,563845874639047249644813824⟩
theorem qA5:qx7.aEg:=⟨qIZ,aAv.quD.dLS,qDU,qIX,by decide+kernel⟩
def qx8:a9d:=⟨aAv.qFw,qI2,4817,2091702233,1,900,970,820,21,785,199418011626488048360287602916536,443663901883923216,562163479008286407822203904⟩
theorem qA6:qx8.aEg:=⟨qIZ,aAv.quE.dLS,qDV,qIX,by decide+kernel⟩
def qx9:a9d:=⟨aAv.qFx,qI2,4817,2091702233,1,900,970,820,21,785,199579430689749892497899527910448,443663901883923216,637340244552214616066098176⟩
theorem qA7:qx9.aEg:=⟨qIZ,aAv.quF.dLS,qDW,qIX,by decide+kernel⟩
def qya:a9d:=⟨aAv.qFy,qI2,4817,2091702233,1,900,970,820,21,1050,199751060423745073443792438490680,443663901883923216,444980716171078238028658176⟩
theorem qA8:qya.aEg:=⟨qIZ,aAv.quG.dLS,qDX,qIX,by decide+kernel⟩
def qyb:a9d:=⟨aAv.qFz,qI2,4817,2091702233,1,900,970,820,21,1050,203266581256614409825431929722620,443663901883923216,619235669468319888020544000⟩
theorem qA9:qyb.aEg:=⟨qIZ,aAv.quH.dLS,qDY,qIX,by decide+kernel⟩
theorem kDE:dQB 970 1336 820 21 785 1050 1 900:=
 ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single qAq) (Row.single qAr)) (Row.extend 3 (Row.single qAs) (Row.extend 4 (Row.single qAt) (Row.single qAu)))) (Row.extend 8 (Row.extend 6 (Row.single qAv) (Row.extend 7 (Row.single qAw) (Row.single qAx))) (Row.extend 9 (Row.single qAy) (Row.extend 10 (Row.single qAz) (Row.single qAA))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single qAB) (Row.single qAC)) (Row.extend 14 (Row.single qAD) (Row.extend 15 (Row.single qAE) (Row.single qAF)))) (Row.extend 20 (Row.extend 17 (Row.single qAG) (Row.extend 18 (Row.single qAH) (Row.single qAI))) (Row.extend 22 (Row.single qAJ) (Row.extend 24 (Row.single qAK) (Row.single qAL)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single qAM) (Row.single qAN)) (Row.extend 40 (Row.single qAO) (Row.extend 44 (Row.single qAP) (Row.single qAQ)))) (Row.extend 60 (Row.extend 52 (Row.single qAR) (Row.extend 56 (Row.single qAS) (Row.single qAT))) (Row.extend 64 (Row.single qAU) (Row.extend 66 (Row.single qAV) (Row.single qAW))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single qAX) (Row.single qAY)) (Row.extend 72 (Row.single qAZ) (Row.extend 73 (Row.single qA0) (Row.single qA1)))) (Row.extend 77 (Row.extend 75 (Row.single qA2) (Row.extend 76 (Row.single qA3) (Row.single qA4))) (Row.extend 78 (Row.single qA5) (Row.extend 79 (Row.single qA6) (Row.single qA7))))))),
  (Row.extend 90 (Row.single qA8) (Row.single qA9))⟩
def qyc:a9d:=⟨aAv.qFH,qI2,4817,2091702233,1,900,970,0,50,785,613454255594694595940557515229416,443663901883923216,488271228495173104487769108⟩
theorem qBa:qyc.aEg:=⟨qIZ,aAv.quP.dLS,qDo,qIX,by decide+kernel⟩
def qyd:a9d:=⟨aAv.qFI,qI2,4817,2091702233,1,900,970,0,50,785,582257112163039076031075315938832,443663901883923216,442715087363310609846113728⟩
theorem qBb:qyd.aEg:=⟨qIZ,aAv.quQ.dLS,nmN,qIX,by decide+kernel⟩
def qye:a9d:=⟨aAv.qFJ,qI2,4817,2091702233,1,900,970,0,50,785,551059968731383556121593116648248,443663901883923216,406294056631519918613055360⟩
theorem qBc:qye.aEg:=⟨qIZ,aAv.quR.dLS,qDx,qIX,by decide+kernel⟩
def qyf:a9d:=⟨aAv.qFK,qI2,4817,2091702233,1,900,970,0,50,785,541173615350185891281533717837664,443663901883923216,398241171304595097328166240⟩
theorem qBd:qyf.aEg:=⟨qIZ,aAv.quS.dLS,qDH,qIX,by decide+kernel⟩
def qyg:a9d:=⟨aAv.qFM,qI2,4817,2091702233,1,900,970,0,50,785,531287261968988226441474319027080,443663901883923216,383764447316326586390432505⟩
theorem qBe:qyg.aEg:=⟨qIZ,aAv.quU.dLS,qDS,qIX,by decide+kernel⟩
def qyh:a9d:=⟨aAv.qFN,qI2,4817,2091702233,1,900,970,0,50,785,521400908587790561601414920216496,443663901883923216,367440551769569514355772420⟩
theorem qBf:qyh.aEg:=⟨qIZ,aAv.quV.dLS,nmR,qIX,by decide+kernel⟩
def qyi:a9d:=⟨aAv.qFO,qI2,4817,2091702233,1,900,970,0,50,785,511514555206592896761355521405912,443663901883923216,364338936462876315118488144⟩
theorem qBg:qyi.aEg:=⟨qIZ,aAv.quW.dLS,qDZ,qIX,by decide+kernel⟩
def qyj:a9d:=⟨aAv.qFP,qI2,4817,2091702233,1,900,970,0,50,785,504292050581702463804973972655328,443663901883923216,379882706229044807767496640⟩
theorem qBh:qyj.aEg:=⟨qIZ,aAv.quX.dLS,kUv,qIX,by decide+kernel⟩
def qyk:a9d:=⟨aAv.qFQ,qI2,4817,2091702233,1,900,970,0,50,785,497069545956812030848592423904744,443663901883923216,395844476724244207511471700⟩
theorem qBi:qyk.aEg:=⟨qIZ,aAv.quY.dLS,kWt,qIX,by decide+kernel⟩
def qyl:a9d:=⟨aAv.qFR,qI2,4817,2091702233,1,900,970,0,50,785,489847041331921597892210875154160,443663901883923216,412215262939443048197622624⟩
theorem qBj:qyl.aEg:=⟨qIZ,aAv.quZ.dLS,nmS,qIX,by decide+kernel⟩
def qym:a9d:=⟨aAv.qFS,qI2,4817,2091702233,1,900,970,0,50,785,482624536707031164935829326403576,443663901883923216,423095254818961085438039590⟩
theorem qBk:qym.aEg:=⟨qIZ,aAv.qu0.dLS,qDp,qIX,by decide+kernel⟩
def qyn:a9d:=⟨aAv.qFT,qI2,4817,2091702233,1,900,970,0,50,785,446099695762761181258991426992992,443663901883923216,387654227935003506123914328⟩
theorem qBl:qyn.aEg:=⟨qIZ,aAv.qu1.dLS,qDq,qIX,by decide+kernel⟩
def qyo:a9d:=⟨aAv.qFU,qI2,4817,2091702233,1,900,970,0,50,785,409574854818491197582153527582408,443663901883923216,344425697988961325938536600⟩
theorem qBm:qyo.aEg:=⟨qIZ,aAv.qu2.dLS,qDr,qIX,by decide+kernel⟩
def qyp:a9d:=⟨aAv.qFV,qI2,4817,2091702233,1,900,970,0,50,785,373050013874221213905315628171824,443663901883923216,302204430436691874251218600⟩
theorem qBn:qyp.aEg:=⟨qIZ,aAv.qu3.dLS,nmO,qIX,by decide+kernel⟩
def qyq:a9d:=⟨aAv.qFX,qI2,4817,2091702233,1,900,970,0,50,785,336525172929951230228477728761240,443663901883923216,271685814947633874660804080⟩
theorem qBo:qyq.aEg:=⟨qIZ,aAv.qu5.dLS,qDs,qIX,by decide+kernel⟩
def qyr:a9d:=⟨aAv.qFY,qI2,4817,2091702233,1,900,970,0,50,785,321311122036139101621062629830656,443663901883923216,256311179641629421372864512⟩
theorem qBp:qyr.aEg:=⟨qIZ,aAv.qu6.dLS,qDt,qIX,by decide+kernel⟩
def qys:a9d:=⟨aAv.qFZ,qI2,4817,2091702233,1,900,970,0,50,785,306097071142326973013647530900072,443663901883923216,254611020165915529964959776⟩
theorem qBq:qys.aEg:=⟨qIZ,aAv.qu7.dLS,qDu,qIX,by decide+kernel⟩
def qyt:a9d:=⟨aAv.qF0,qI2,4817,2091702233,1,900,970,0,50,785,290883020248514844406232431969488,443663901883923216,253102310362339274539663680⟩
theorem qBr:qyt.aEg:=⟨qIZ,aAv.qu8.dLS,nmP,qIX,by decide+kernel⟩
def qyu:a9d:=⟨aAv.qF1,qI2,4817,2091702233,1,900,970,0,50,785,275668969354702715798817333038904,443663901883923216,244760033692014430233025536⟩
theorem qBs:qyu.aEg:=⟨qIZ,aAv.qu9.dLS,qDv,qIX,by decide+kernel⟩
def qyv:a9d:=⟨aAv.qF2,qI2,4817,2091702233,1,900,970,0,50,785,245260563246982428538888492067676,443663901883923216,245122194674615980081790016⟩
theorem qBt:qyv.aEg:=⟨qIZ,aAv.qva.dLS,qDw,qIX,by decide+kernel⟩
def qyw:a9d:=⟨aAv.qF3,qI2,4817,2091702233,1,900,970,0,50,785,236292071077972877020261190045508,443663901883923216,261934506233819785191494656⟩
theorem qBu:qyw.aEg:=⟨qIZ,aAv.qvb.dLS,qDy,qIX,by decide+kernel⟩
def qyx:a9d:=⟨aAv.qF4,qI2,4817,2091702233,1,900,970,0,50,785,227579377225818485423576167392000,443663901883923216,265577060606525046135193600⟩
theorem qBv:qyx.aEg:=⟨qIZ,aAv.qvc.dLS,nmQ,qIX,by decide+kernel⟩
def qyy:a9d:=⟨aAv.qF5,qI2,4817,2091702233,1,900,970,0,50,785,211210325742339516753291749928732,443663901883923216,296025636963564163427260416⟩
theorem qBw:qyy.aEg:=⟨qIZ,aAv.qvd.dLS,qDz,qIX,by decide+kernel⟩
def qyz:a9d:=⟨aAv.qF6,qI2,4817,2091702233,1,900,970,0,50,785,198866109484215930841585287992856,443663901883923216,321134128397715754672920512⟩
theorem qBx:qyz.aEg:=⟨qIZ,aAv.qve.dLS,qDA,qIX,by decide+kernel⟩
def qyA:a9d:=⟨aAv.qF8,qI2,4817,2091702233,1,900,970,0,50,785,188675604396528169552798386749172,443663901883923216,343125325483925768222228864⟩
theorem qBy:qyA.aEg:=⟨qIZ,aAv.qvg.dLS,qDB,qIX,by decide+kernel⟩
def qyB:a9d:=⟨aAv.qF9,qI2,4817,2091702233,1,900,970,0,50,785,179666460460512015943536054029952,443663901883923216,350696946443285572101347376⟩
theorem qBz:qyB.aEg:=⟨qIZ,aAv.qvh.dLS,qDC,qIX,by decide+kernel⟩
def qyC:a9d:=⟨aAv.qGa,qI2,4817,2091702233,1,900,970,0,50,785,187635310810500196895103798397560,443663901883923216,365161306091764239943288416⟩
theorem qBA:qyC.aEg:=⟨qIZ,aAv.qvi.dLS,qDD,qIX,by decide+kernel⟩
def qyD:a9d:=⟨aAv.qGb,qI2,4817,2091702233,1,900,970,0,50,785,201054957427739479960791220565412,443663901883923216,378697209223360495927924080⟩
theorem qBB:qyD.aEg:=⟨qIZ,aAv.qvj.dLS,qDE,qIX,by decide+kernel⟩
def qyE:a9d:=⟨aAv.qGc,qI2,4817,2091702233,1,900,970,0,50,785,199085320901662295971008269645676,443663901883923216,394780307231855125753699968⟩
theorem qBC:qyE.aEg:=⟨qIZ,aAv.qvk.dLS,qDF,qIX,by decide+kernel⟩
def qyF:a9d:=⟨aAv.qGd,qI2,4817,2091702233,1,900,970,0,50,785,192603186579847629940082463381072,443663901883923216,422556307035350747578629120⟩
theorem qBD:qyF.aEg:=⟨qIZ,aAv.qvl.dLS,qDG,qIX,by decide+kernel⟩
def qyG:a9d:=⟨aAv.qGe,qI2,4817,2091702233,1,900,970,0,50,785,188984478298641131411644653018660,443663901883923216,567500243645515583248834560⟩
theorem qBE:qyG.aEg:=⟨qIZ,aAv.qvm.dLS,qDI,qIX,by decide+kernel⟩
def qyH:a9d:=⟨aAv.qGf,qI2,4817,2091702233,1,900,970,0,50,785,192370959706772876545436677013040,443663901883923216,453924668342493138496449024⟩
theorem qBF:qyH.aEg:=⟨qIZ,aAv.qvn.dLS,qDJ,qIX,by decide+kernel⟩
def qyI:a9d:=⟨aAv.qGg,qI2,4817,2091702233,1,900,970,0,50,785,194110630145056664632102360565064,443663901883923216,595954934944287957598563072⟩
theorem qBG:qyI.aEg:=⟨qIZ,aAv.qvo.dLS,qDK,qIX,by decide+kernel⟩
def qyJ:a9d:=⟨aAv.qGh,qI2,4817,2091702233,1,900,970,0,50,785,195878226084760853214579878005644,443663901883923216,591862757538153229395046272⟩
theorem qBH:qyJ.aEg:=⟨qIZ,aAv.qvp.dLS,qDL,qIX,by decide+kernel⟩
def qyK:a9d:=⟨aAv.qGj,qI2,4817,2091702233,1,900,970,0,50,785,197671743202923577745088224308224,443663901883923216,601269650376077414101916448⟩
theorem qBI:qyK.aEg:=⟨qIZ,aAv.qvr.dLS,qDM,qIX,by decide+kernel⟩
def qyL:a9d:=⟨aAv.qGk,qI2,4817,2091702233,1,900,970,0,50,785,198577646227662332575351001846400,443663901883923216,599333742953947490621921280⟩
theorem qBJ:qyL.aEg:=⟨qIZ,aAv.qvs.dLS,qDN,qIX,by decide+kernel⟩
def qyM:a9d:=⟨aAv.qGl,qI2,4817,2091702233,1,900,970,0,50,785,198663909076314649012291734523752,443663901883923216,606232561154272737704654256⟩
theorem qBK:qyM.aEg:=⟨qIZ,aAv.qvt.dLS,qDO,qIX,by decide+kernel⟩
def qyN:a9d:=⟨aAv.qGm,qI2,4817,2091702233,1,900,970,0,50,785,198762740743977786809559594847560,443663901883923216,623040335730632835266571840⟩
theorem qBL:qyN.aEg:=⟨qIZ,aAv.qvu.dLS,qDP,qIX,by decide+kernel⟩
def qyO:a9d:=⟨aAv.qGn,qI2,4817,2091702233,1,900,970,0,50,785,198872209699447848961658905861812,443663901883923216,619842182623518067799592800⟩
theorem qBM:qyO.aEg:=⟨qIZ,aAv.qvv.dLS,qDQ,qIX,by decide+kernel⟩
def qyP:a9d:=⟨aAv.qGo,qI2,4817,2091702233,1,900,970,0,50,785,198992734391309937876838092587844,443663901883923216,611103007895010846288571648⟩
theorem qBN:qyP.aEg:=⟨qIZ,aAv.qvw.dLS,qDR,qIX,by decide+kernel⟩
def qyQ:a9d:=⟨aAv.qGp,qI2,4817,2091702233,1,900,970,0,50,785,199124735224572517723788505388016,443663901883923216,579084322683287065529647680⟩
theorem qBO:qyQ.aEg:=⟨qIZ,aAv.qvx.dLS,qDT,qIX,by decide+kernel⟩
def qyR:a9d:=⟨aAv.qGq,qI2,4817,2091702233,1,900,970,0,50,785,199266344235763938495704337848088,443663901883923216,571942025554618756994600544⟩
theorem qBP:qyR.aEg:=⟨qIZ,aAv.qvy.dLS,qDU,qIX,by decide+kernel⟩
def qyS:a9d:=⟨aAv.qGr,qI2,4817,2091702233,1,900,970,0,50,785,199418011626488048360287602916536,443663901883923216,568134811010418230971729152⟩
theorem qBQ:qyS.aEg:=⟨qIZ,aAv.qvz.dLS,qDV,qIX,by decide+kernel⟩
def qyT:a9d:=⟨aAv.qGs,qI2,4817,2091702233,1,900,970,0,50,785,199579430689749892497899527910448,443663901883923216,589921849607776532758298880⟩
theorem qBR:qyT.aEg:=⟨qIZ,aAv.qvA.dLS,qDW,qIX,by decide+kernel⟩
def qyU:a9d:=⟨aAv.qGu,qI2,4817,2091702233,1,900,970,0,50,1050,199751060423745073443792438490680,443663901883923216,464316391101086528820752160⟩
theorem qBS:qyU.aEg:=⟨qIZ,aAv.qvD.dLS,qDX,qIX,by decide+kernel⟩
def qyV:a9d:=⟨aAv.qGv,qI2,4817,2091702233,1,900,970,0,50,1050,203266581256614409825431929722620,443663901883923216,656583937774230636968990976⟩
theorem qBT:qyV.aEg:=⟨qIZ,aAv.qvE.dLS,qDY,qIX,by decide+kernel⟩
theorem kDF:dQB 970 1336 0 50 785 1050 1 900:=
 ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single qBa) (Row.single qBb)) (Row.extend 3 (Row.single qBc) (Row.extend 4 (Row.single qBd) (Row.single qBe)))) (Row.extend 8 (Row.extend 6 (Row.single qBf) (Row.extend 7 (Row.single qBg) (Row.single qBh))) (Row.extend 9 (Row.single qBi) (Row.extend 10 (Row.single qBj) (Row.single qBk))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single qBl) (Row.single qBm)) (Row.extend 14 (Row.single qBn) (Row.extend 15 (Row.single qBo) (Row.single qBp)))) (Row.extend 20 (Row.extend 17 (Row.single qBq) (Row.extend 18 (Row.single qBr) (Row.single qBs))) (Row.extend 22 (Row.single qBt) (Row.extend 24 (Row.single qBu) (Row.single qBv)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single qBw) (Row.single qBx)) (Row.extend 40 (Row.single qBy) (Row.extend 44 (Row.single qBz) (Row.single qBA)))) (Row.extend 60 (Row.extend 52 (Row.single qBB) (Row.extend 56 (Row.single qBC) (Row.single qBD))) (Row.extend 64 (Row.single qBE) (Row.extend 66 (Row.single qBF) (Row.single qBG))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single qBH) (Row.single qBI)) (Row.extend 72 (Row.single qBJ) (Row.extend 73 (Row.single qBK) (Row.single qBL)))) (Row.extend 77 (Row.extend 75 (Row.single qBM) (Row.extend 76 (Row.single qBN) (Row.single qBO))) (Row.extend 78 (Row.single qBP) (Row.extend 79 (Row.single qBQ) (Row.single qBR))))))),
  (Row.extend 90 (Row.single qBS) (Row.single qBT))⟩
def qyW:a9d:=⟨aAv.qGE,qI3,4786,2091702233,1,900,1000,0,0,785,613454255594694595940557515229416,443663901883923216,705284105326030188277271808⟩
theorem qBU:qyW.aEg:=⟨qI0,aAv.qvN.dLS,qDo,qIX,by decide+kernel⟩
def qyX:a9d:=⟨aAv.qGF,qI3,4786,2091702233,1,900,1000,0,0,785,582257112163039076031075315938832,443663901883923216,648704386812617129791034880⟩
theorem qBV:qyX.aEg:=⟨qI0,aAv.qvO.dLS,nmN,qIX,by decide+kernel⟩
def qyY:a9d:=⟨aAv.qGG,qI3,4786,2091702233,1,900,1000,0,0,785,551059968731383556121593116648248,443663901883923216,605687649586113659204606400⟩
theorem qBW:qyY.aEg:=⟨qI0,aAv.qvP.dLS,qDx,qIX,by decide+kernel⟩
def qyZ:a9d:=⟨aAv.qGH,qI3,4786,2091702233,1,900,1000,0,0,785,541173615350185891281533717837664,443663901883923216,599366143866568368034534656⟩
theorem qBX:qyZ.aEg:=⟨qI0,aAv.qvQ.dLS,qDH,qIX,by decide+kernel⟩
def qy0:a9d:=⟨aAv.qGI,qI3,4786,2091702233,1,900,1000,0,0,785,531287261968988226441474319027080,443663901883923216,577885988112176229885504384⟩
theorem qBY:qy0.aEg:=⟨qI0,aAv.qvR.dLS,qDS,qIX,by decide+kernel⟩
def qy1:a9d:=⟨aAv.qGJ,qI3,4786,2091702233,1,900,1000,0,0,785,521400908587790561601414920216496,443663901883923216,561145568448442790698167552⟩
theorem qBZ:qy1.aEg:=⟨qI0,aAv.qvS.dLS,nmR,qIX,by decide+kernel⟩
def qy2:a9d:=⟨aAv.qGL,qI3,4786,2091702233,1,900,1000,0,0,785,511514555206592896761355521405912,443663901883923216,555812194430992603736909440⟩
theorem qB0:qy2.aEg:=⟨qI0,aAv.qvU.dLS,qDZ,qIX,by decide+kernel⟩
def qy3:a9d:=⟨aAv.qGM,qI3,4786,2091702233,1,900,1000,0,0,785,504292050581702463804973972655328,443663901883923216,577244640138142186890436608⟩
theorem qB1:qy3.aEg:=⟨qI0,aAv.qvV.dLS,kUv,qIX,by decide+kernel⟩
def qy4:a9d:=⟨aAv.qGN,qI3,4786,2091702233,1,900,1000,0,0,785,497069545956812030848592423904744,443663901883923216,599124344813769158867181952⟩
theorem qB2:qy4.aEg:=⟨qI0,aAv.qvW.dLS,kWt,qIX,by decide+kernel⟩
def qy5:a9d:=⟨aAv.qGO,qI3,4786,2091702233,1,900,1000,0,0,785,489847041331921597892210875154160,443663901883923216,596493656726619375153188352⟩
theorem qB3:qy5.aEg:=⟨qI0,aAv.qvX.dLS,nmS,qIX,by decide+kernel⟩
def qy6:a9d:=⟨aAv.qGP,qI3,4786,2091702233,1,900,1000,0,0,785,482624536707031164935829326403576,443663901883923216,616402258013653905974888304⟩
theorem qB4:qy6.aEg:=⟨qI0,aAv.qvY.dLS,qDp,qIX,by decide+kernel⟩
def qy7:a9d:=⟨aAv.qGQ,qI3,4786,2091702233,1,900,1000,0,0,785,446099695762761181258991426992992,443663901883923216,544120359035723120475648000⟩
theorem qB5:qy7.aEg:=⟨qI0,aAv.qvZ.dLS,qDq,qIX,by decide+kernel⟩
def qy8:a9d:=⟨aAv.qGR,qI3,4786,2091702233,1,900,1000,0,0,785,409574854818491197582153527582408,443663901883923216,512279231749442656711247040⟩
theorem qB6:qy8.aEg:=⟨qI0,aAv.qv0.dLS,qDr,qIX,by decide+kernel⟩
def qy9:a9d:=⟨aAv.qGS,qI3,4786,2091702233,1,900,1000,0,0,785,373050013874221213905315628171824,443663901883923216,451901628836311616556011520⟩
theorem qB7:qy9.aEg:=⟨qI0,aAv.qv1.dLS,nmO,qIX,by decide+kernel⟩
def qza:a9d:=⟨aAv.qGT,qI3,4786,2091702233,1,900,1000,0,0,785,336525172929951230228477728761240,443663901883923216,396564418849859455503657600⟩
theorem qB8:qza.aEg:=⟨qI0,aAv.qv2.dLS,qDs,qIX,by decide+kernel⟩
def qzb:a9d:=⟨aAv.qGU,qI3,4786,2091702233,1,900,1000,0,0,785,321311122036139101621062629830656,443663901883923216,387614246196596050228172800⟩
theorem qB9:qzb.aEg:=⟨qI0,aAv.qv3.dLS,qDt,qIX,by decide+kernel⟩
def qzc:a9d:=⟨aAv.qGW,qI3,4786,2091702233,1,900,1000,0,0,785,306097071142326973013647530900072,443663901883923216,399566597327365285363970016⟩
theorem qCa:qzc.aEg:=⟨qI0,aAv.qv6.dLS,qDu,qIX,by decide+kernel⟩
def qzd:a9d:=⟨aAv.qGX,qI3,4786,2091702233,1,900,1000,0,0,785,290883020248514844406232431969488,443663901883923216,391403633406820904791531008⟩
theorem qCb:qzd.aEg:=⟨qI0,aAv.qv7.dLS,nmP,qIX,by decide+kernel⟩
def qze:a9d:=⟨aAv.qGY,qI3,4786,2091702233,1,900,1000,0,0,785,275668969354702715798817333038904,443663901883923216,383480608076005705727283200⟩
theorem qCc:qze.aEg:=⟨qI0,aAv.qv8.dLS,qDv,qIX,by decide+kernel⟩
def qzf:a9d:=⟨aAv.qGZ,qI3,4786,2091702233,1,900,1000,0,0,785,245260563246982428538888492067676,443663901883923216,370675903401117857411255616⟩
theorem qCd:qzf.aEg:=⟨qI0,aAv.qv9.dLS,qDw,qIX,by decide+kernel⟩
def qzg:a9d:=⟨aAv.qG0,qI3,4786,2091702233,1,900,1000,0,0,785,236292071077972877020261190045508,443663901883923216,421212714405653493976250880⟩
theorem qCe:qzg.aEg:=⟨qI0,aAv.qwa.dLS,qDy,qIX,by decide+kernel⟩
def qzh:a9d:=⟨aAv.qG1,qI3,4786,2091702233,1,900,1000,0,0,785,227579377225818485423576167392000,443663901883923216,410901339252813942373478400⟩
theorem qCf:qzh.aEg:=⟨qI0,aAv.qwb.dLS,nmQ,qIX,by decide+kernel⟩
def qzi:a9d:=⟨aAv.qG2,qI3,4786,2091702233,1,900,1000,0,0,785,211210325742339516753291749928732,443663901883923216,477563667269909405329175040⟩
theorem qCg:qzi.aEg:=⟨qI0,aAv.qwc.dLS,qDz,qIX,by decide+kernel⟩
def qzj:a9d:=⟨aAv.qG3,qI3,4786,2091702233,1,900,1000,0,0,785,198866109484215930841585287992856,443663901883923216,510509349121932872913334656⟩
theorem qCh:qzj.aEg:=⟨qI0,aAv.qwd.dLS,qDA,qIX,by decide+kernel⟩
def qzk:a9d:=⟨aAv.qG4,qI3,4786,2091702233,1,900,1000,0,0,785,188675604396528169552798386749172,443663901883923216,531520228565658459468534592⟩
theorem qCi:qzk.aEg:=⟨qI0,aAv.qwe.dLS,qDB,qIX,by decide+kernel⟩
def qzl:a9d:=⟨aAv.qG5,qI3,4786,2091702233,1,900,1000,0,0,785,179666460460512015943536054029952,443663901883923216,551273448871432611089970048⟩
theorem qCj:qzl.aEg:=⟨qI0,aAv.qwf.dLS,qDC,qIX,by decide+kernel⟩
def qzm:a9d:=⟨aAv.qG7,qI3,4786,2091702233,1,900,1000,0,0,785,187635310810500196895103798397560,443663901883923216,581821212137925871312054016⟩
theorem qCk:qzm.aEg:=⟨qI0,aAv.qwh.dLS,qDD,qIX,by decide+kernel⟩
def qzn:a9d:=⟨aAv.qG8,qI3,4786,2091702233,1,900,1000,0,0,785,201054957427739479960791220565412,443663901883923216,620869057965472163713876864⟩
theorem qCl:qzn.aEg:=⟨qI0,aAv.qwi.dLS,qDE,qIX,by decide+kernel⟩
def qzo:a9d:=⟨aAv.qG9,qI3,4786,2091702233,1,900,1000,0,0,785,199085320901662295971008269645676,443663901883923216,687460250654934332980428864⟩
theorem qCm:qzo.aEg:=⟨qI0,aAv.qwj.dLS,qDF,qIX,by decide+kernel⟩
def qzp:a9d:=⟨aAv.qHa,qI3,4786,2091702233,1,900,1000,0,0,785,192603186579847629940082463381072,443663901883923216,696249069638077419189578496⟩
theorem qCn:qzp.aEg:=⟨qI0,aAv.qwk.dLS,qDG,qIX,by decide+kernel⟩
def qzq:a9d:=⟨aAv.qHb,qI3,4786,2091702233,1,900,1000,0,0,785,188984478298641131411644653018660,443663901883923216,751018389579376047860564736⟩
theorem qCo:qzq.aEg:=⟨qI0,aAv.qwl.dLS,qDI,qIX,by decide+kernel⟩
def qzr:a9d:=⟨aAv.qHc,qI3,4786,2091702233,1,900,1000,0,0,785,192370959706772876545436677013040,443663901883923216,799113220394092868823842304⟩
theorem qCp:qzr.aEg:=⟨qI0,aAv.qwm.dLS,qDJ,qIX,by decide+kernel⟩
def qzs:a9d:=⟨aAv.qHd,qI3,4786,2091702233,1,900,1000,0,0,785,194110630145056664632102360565064,443663901883923216,811388912652295109740497456⟩
theorem qCq:qzs.aEg:=⟨qI0,aAv.qwn.dLS,qDK,qIX,by decide+kernel⟩
def qzt:a9d:=⟨aAv.qHe,qI3,4786,2091702233,1,900,1000,0,0,785,195878226084760853214579878005644,443663901883923216,790234850903782980265174080⟩
theorem qCr:qzt.aEg:=⟨qI0,aAv.qwo.dLS,qDL,qIX,by decide+kernel⟩
def qzu:a9d:=⟨aAv.qHf,qI3,4786,2091702233,1,900,1000,0,0,785,197671743202923577745088224308224,443663901883923216,837178691083796941605568080⟩
theorem qCs:qzu.aEg:=⟨qI0,aAv.qwp.dLS,qDM,qIX,by decide+kernel⟩
def qzv:a9d:=⟨aAv.qHg,qI3,4786,2091702233,1,900,1000,0,0,785,198577646227662332575351001846400,443663901883923216,848473191300865839346778112⟩
theorem qCt:qzv.aEg:=⟨qI0,aAv.qwq.dLS,qDN,qIX,by decide+kernel⟩
def qzw:a9d:=⟨aAv.qHi,qI3,4786,2091702233,1,900,1000,0,0,785,198663909076314649012291734523752,443663901883923216,847976362719695568784543680⟩
theorem qCu:qzw.aEg:=⟨qI0,aAv.qws.dLS,qDO,qIX,by decide+kernel⟩
def qzx:a9d:=⟨aAv.qHj,qI3,4786,2091702233,1,900,1000,0,0,785,198762740743977786809559594847560,443663901883923216,857562358490707582221387776⟩
theorem qCv:qzx.aEg:=⟨qI0,aAv.qwt.dLS,qDP,qIX,by decide+kernel⟩
def qzy:a9d:=⟨aAv.qHk,qI3,4786,2091702233,1,900,1000,0,0,785,198872209699447848961658905861812,443663901883923216,855248810790306152226292288⟩
theorem qCw:qzy.aEg:=⟨qI0,aAv.qwu.dLS,qDQ,qIX,by decide+kernel⟩
def qzz:a9d:=⟨aAv.qHl,qI3,4786,2091702233,1,900,1000,0,0,785,198992734391309937876838092587844,443663901883923216,864962186078773465085587968⟩
theorem qCx:qzz.aEg:=⟨qI0,aAv.qwv.dLS,qDR,qIX,by decide+kernel⟩
def qzA:a9d:=⟨aAv.qHm,qI3,4786,2091702233,1,900,1000,0,0,785,199124735224572517723788505388016,443663901883923216,785214961295710682695570920⟩
theorem qCy:qzA.aEg:=⟨qI0,aAv.qww.dLS,qDT,qIX,by decide+kernel⟩
def qzB:a9d:=⟨aAv.qHn,qI3,4786,2091702233,1,900,1000,0,0,785,199266344235763938495704337848088,443663901883923216,793716957433825912162475856⟩
theorem qCz:qzB.aEg:=⟨qI0,aAv.qwx.dLS,qDU,qIX,by decide+kernel⟩
def qzC:a9d:=⟨aAv.qHo,qI3,4786,2091702233,1,900,1000,0,0,785,199418011626488048360287602916536,443663901883923216,836244327942839225661815808⟩
theorem qCA:qzC.aEg:=⟨qI0,aAv.qwy.dLS,qDV,qIX,by decide+kernel⟩
def qzD:a9d:=⟨aAv.qHp,qI3,4786,2091702233,1,900,1000,0,0,785,199579430689749892497899527910448,443663901883923216,844978089457009239209813760⟩
theorem qCB:qzD.aEg:=⟨qI0,aAv.qwz.dLS,qDW,qIX,by decide+kernel⟩
def qzE:a9d:=⟨aAv.qHq,qI3,4786,2091702233,1,900,1000,0,0,1050,199751060423745073443792438490680,443663901883923216,852838999004940054628034328⟩
theorem qCC:qzE.aEg:=⟨qI0,aAv.qwA.dLS,qDX,qIX,by decide+kernel⟩
def qzF:a9d:=⟨aAv.qHr,qI3,4786,2091702233,1,900,1000,0,0,1050,203266581256614409825431929722620,443663901883923216,907931274187175567233798656⟩
theorem qCD:qzF.aEg:=⟨qI0,aAv.qwB.dLS,qDY,qIX,by decide+kernel⟩
theorem kDG:dQB 1000 1861 0 0 785 1050 1 900:=
 ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single qBU) (Row.single qBV)) (Row.extend 3 (Row.single qBW) (Row.extend 4 (Row.single qBX) (Row.single qBY)))) (Row.extend 8 (Row.extend 6 (Row.single qBZ) (Row.extend 7 (Row.single qB0) (Row.single qB1))) (Row.extend 9 (Row.single qB2) (Row.extend 10 (Row.single qB3) (Row.single qB4))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single qB5) (Row.single qB6)) (Row.extend 14 (Row.single qB7) (Row.extend 15 (Row.single qB8) (Row.single qB9)))) (Row.extend 20 (Row.extend 17 (Row.single qCa) (Row.extend 18 (Row.single qCb) (Row.single qCc))) (Row.extend 22 (Row.single qCd) (Row.extend 24 (Row.single qCe) (Row.single qCf)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single qCg) (Row.single qCh)) (Row.extend 40 (Row.single qCi) (Row.extend 44 (Row.single qCj) (Row.single qCk)))) (Row.extend 60 (Row.extend 52 (Row.single qCl) (Row.extend 56 (Row.single qCm) (Row.single qCn))) (Row.extend 64 (Row.single qCo) (Row.extend 66 (Row.single qCp) (Row.single qCq))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single qCr) (Row.single qCs)) (Row.extend 72 (Row.single qCt) (Row.extend 73 (Row.single qCu) (Row.single qCv)))) (Row.extend 77 (Row.extend 75 (Row.single qCw) (Row.extend 76 (Row.single qCx) (Row.single qCy))) (Row.extend 78 (Row.single qCz) (Row.extend 79 (Row.single qCA) (Row.single qCB))))))),
  (Row.extend 90 (Row.single qCC) (Row.single qCD))⟩
def qzG:a9d:=⟨aAv.qHv,qI1,4166,2091702233,1,900,1468,0,0,785,613454255594694595940557515229416,443663901883923216,1965051036632250857897114760⟩
theorem qCE:qzG.aEg:=⟨qIY,aAv.qwF.dLS,qDo,qIX,by decide+kernel⟩
def qzH:a9d:=⟨aAv.qHw,qI1,4166,2091702233,1,900,1468,0,0,785,582257112163039076031075315938832,443663901883923216,1899972481096665447311989968⟩
theorem qCF:qzH.aEg:=⟨qIY,aAv.qwG.dLS,nmN,qIX,by decide+kernel⟩
def qzI:a9d:=⟨aAv.qHx,qI1,4166,2091702233,1,900,1468,0,0,785,551059968731383556121593116648248,443663901883923216,1862044496308798237286166456⟩
theorem qCG:qzI.aEg:=⟨qIY,aAv.qwH.dLS,qDx,qIX,by decide+kernel⟩
def qzJ:a9d:=⟨aAv.qHy,qI1,4166,2091702233,1,900,1468,0,0,785,541173615350185891281533717837664,443663901883923216,1919591495458369281644624928⟩
theorem qCH:qzJ.aEg:=⟨qIY,aAv.qwI.dLS,qDH,qIX,by decide+kernel⟩
def qzK:a9d:=⟨aAv.qHz,qI1,4166,2091702233,1,900,1468,0,0,785,531287261968988226441474319027080,443663901883923216,1951906205384926136747300928⟩
theorem qCI:qzK.aEg:=⟨qIY,aAv.qwJ.dLS,qDS,qIX,by decide+kernel⟩
def qzL:a9d:=⟨aAv.qHA,qI1,4166,2091702233,1,900,1468,0,0,785,521400908587790561601414920216496,443663901883923216,1983518716802139039221193600⟩
theorem qCJ:qzL.aEg:=⟨qIY,aAv.qwK.dLS,nmR,qIX,by decide+kernel⟩
def qzM:a9d:=⟨aAv.qHB,qI1,4166,2091702233,1,900,1468,0,0,785,511514555206592896761355521405912,443663901883923216,2041074708777980122347009168⟩
theorem qCK:qzM.aEg:=⟨qIY,aAv.qwL.dLS,qDZ,qIX,by decide+kernel⟩
def qzN:a9d:=⟨aAv.qHC,qI1,4166,2091702233,1,900,1468,0,0,785,504292050581702463804973972655328,443663901883923216,2053724702933480232002327232⟩
theorem qCL:qzN.aEg:=⟨qIY,aAv.qwM.dLS,kUv,qIX,by decide+kernel⟩
def qzO:a9d:=⟨aAv.qHD,qI1,4166,2091702233,1,900,1468,0,0,785,497069545956812030848592423904744,443663901883923216,1624672710160784308978962624⟩
theorem qCM:qzO.aEg:=⟨qIY,aAv.qwN.dLS,kWt,qIX,by decide+kernel⟩
def qzP:a9d:=⟨aAv.qHE,qI1,4166,2091702233,1,900,1468,0,0,785,489847041331921597892210875154160,443663901883923216,1708476983655908590572731136⟩
theorem qCN:qzP.aEg:=⟨qIY,aAv.qwO.dLS,nmS,qIX,by decide+kernel⟩
def qzQ:a9d:=⟨aAv.qHF,qI1,4166,2091702233,1,900,1468,0,0,785,482624536707031164935829326403576,443663901883923216,1794642587161580320925988528⟩
theorem qCO:qzQ.aEg:=⟨qIY,aAv.qwP.dLS,qDp,qIX,by decide+kernel⟩
def qzR:a9d:=⟨aAv.qHG,qI1,4166,2091702233,1,900,1468,0,0,785,446099695762761181258991426992992,443663901883923216,1696003755780253385375683200⟩
theorem qCP:qzR.aEg:=⟨qIY,aAv.qwQ.dLS,qDq,qIX,by decide+kernel⟩
def qzS:a9d:=⟨aAv.qHH,qI1,4166,2091702233,1,900,1468,0,0,785,409574854818491197582153527582408,443663901883923216,1600129885289810412182558256⟩
theorem qCQ:qzS.aEg:=⟨qIY,aAv.qwR.dLS,qDr,qIX,by decide+kernel⟩
def qzT:a9d:=⟨aAv.qHI,qI1,4166,2091702233,1,900,1468,0,0,785,373050013874221213905315628171824,443663901883923216,1486289774798383515251935392⟩
theorem qCR:qzT.aEg:=⟨qIY,aAv.qwS.dLS,nmO,qIX,by decide+kernel⟩
def qzU:a9d:=⟨aAv.qHJ,qI1,4166,2091702233,1,900,1468,0,0,785,336525172929951230228477728761240,443663901883923216,1398654843019585711031714256⟩
theorem qCS:qzU.aEg:=⟨qIY,aAv.qwT.dLS,qDs,qIX,by decide+kernel⟩
def qzV:a9d:=⟨aAv.qHK,qI1,4166,2091702233,1,900,1468,0,0,785,321311122036139101621062629830656,443663901883923216,1404942846123154821753699072⟩
theorem qCT:qzV.aEg:=⟨qIY,aAv.qwU.dLS,qDt,qIX,by decide+kernel⟩
def qzW:a9d:=⟨aAv.qHL,qI1,4166,2091702233,1,900,1468,0,0,785,306097071142326973013647530900072,443663901883923216,1410628868295525485092022544⟩
theorem qCU:qzW.aEg:=⟨qIY,aAv.qwV.dLS,qDu,qIX,by decide+kernel⟩
def qzX:a9d:=⟨aAv.qHM,qI1,4166,2091702233,1,900,1468,0,0,785,290883020248514844406232431969488,443663901883923216,1417604710807501557730613280⟩
theorem qCV:qzX.aEg:=⟨qIY,aAv.qwW.dLS,nmP,qIX,by decide+kernel⟩
def qzY:a9d:=⟨aAv.qHN,qI1,4166,2091702233,1,900,1468,0,0,785,275668969354702715798817333038904,443663901883923216,1417528218406292073534378240⟩
theorem qCW:qzY.aEg:=⟨qIY,aAv.qwX.dLS,qDv,qIX,by decide+kernel⟩
def qzZ:a9d:=⟨aAv.qHO,qI1,4166,2091702233,1,900,1468,0,0,785,245260563246982428538888492067676,443663901883923216,1352229150622391684437147488⟩
theorem qCX:qzZ.aEg:=⟨qIY,aAv.qwY.dLS,qDw,qIX,by decide+kernel⟩
def qz0:a9d:=⟨aAv.qHP,qI1,4166,2091702233,1,900,1468,0,0,785,236292071077972877020261190045508,443663901883923216,1341540739693363501867486464⟩
theorem qCY:qz0.aEg:=⟨qIY,aAv.qwZ.dLS,qDy,qIX,by decide+kernel⟩
def qz1:a9d:=⟨aAv.qHQ,qI1,4166,2091702233,1,900,1468,0,0,785,227579377225818485423576167392000,443663901883923216,1453990855805153939903938560⟩
theorem qCZ:qz1.aEg:=⟨qIY,aAv.qw0.dLS,nmQ,qIX,by decide+kernel⟩
def qz2:a9d:=⟨aAv.qHR,qI1,4166,2091702233,1,900,1468,0,0,785,211210325742339516753291749928732,443663901883923216,1436702030766180108429516288⟩
theorem qC0:qz2.aEg:=⟨qIY,aAv.qw1.dLS,qDz,qIX,by decide+kernel⟩
def qz3:a9d:=⟨aAv.qHS,qI1,4166,2091702233,1,900,1468,0,0,785,198866109484215930841585287992856,443663901883923216,1440581584732754436580305600⟩
theorem qC1:qz3.aEg:=⟨qIY,aAv.qw2.dLS,qDA,qIX,by decide+kernel⟩
def qz4:a9d:=⟨aAv.qHT,qI1,4166,2091702233,1,900,1468,0,0,785,188675604396528169552798386749172,443663901883923216,1471282689315724367836898160⟩
theorem qC2:qz4.aEg:=⟨qIY,aAv.qw3.dLS,qDB,qIX,by decide+kernel⟩
def qz5:a9d:=⟨aAv.qHU,qI1,4166,2091702233,1,900,1468,0,0,785,179666460460512015943536054029952,443663901883923216,1502527193446203587296084752⟩
theorem qC3:qz5.aEg:=⟨qIY,aAv.qw4.dLS,qDC,qIX,by decide+kernel⟩
def qz6:a9d:=⟨aAv.qHV,qI1,4166,2091702233,1,900,1468,0,0,785,187635310810500196895103798397560,443663901883923216,1593940624599273897970012248⟩
theorem qC4:qz6.aEg:=⟨qIY,aAv.qw5.dLS,qDD,qIX,by decide+kernel⟩
def qz7:a9d:=⟨aAv.qHW,qI1,4166,2091702233,1,900,1468,0,0,785,201054957427739479960791220565412,443663901883923216,1714874237517021594030777024⟩
theorem qC5:qz7.aEg:=⟨qIY,aAv.qw6.dLS,qDE,qIX,by decide+kernel⟩
def qz8:a9d:=⟨aAv.qHX,qI1,4166,2091702233,1,900,1468,0,0,785,199085320901662295971008269645676,443663901883923216,1800690143205746881193754240⟩
theorem qC6:qz8.aEg:=⟨qIY,aAv.qw7.dLS,qDF,qIX,by decide+kernel⟩
def qz9:a9d:=⟨aAv.qHY,qI1,4166,2091702233,1,900,1468,0,0,785,192603186579847629940082463381072,443663901883923216,1896921810952650309672162432⟩
theorem qC7:qz9.aEg:=⟨qIY,aAv.qw8.dLS,qDG,qIX,by decide+kernel⟩
def qAa:a9d:=⟨aAv.qHZ,qI1,4166,2091702233,1,900,1468,0,0,785,188984478298641131411644653018660,443663901883923216,2008810551607801363181724048⟩
theorem qC8:qAa.aEg:=⟨qIY,aAv.qw9.dLS,qDI,qIX,by decide+kernel⟩
def qAb:a9d:=⟨aAv.qH0,qI1,4166,2091702233,1,900,1468,0,0,785,192370959706772876545436677013040,443663901883923216,2015715654999554060830289472⟩
theorem qC9:qAb.aEg:=⟨qIY,aAv.qxa.dLS,qDJ,qIX,by decide+kernel⟩
def qAc:a9d:=⟨aAv.qH1,qI1,4166,2091702233,1,900,1468,0,0,785,194110630145056664632102360565064,443663901883923216,2049991155224900618679015264⟩
theorem qDa:qAc.aEg:=⟨qIY,aAv.qxb.dLS,qDK,qIX,by decide+kernel⟩
def qAd:a9d:=⟨aAv.qH2,qI1,4166,2091702233,1,900,1468,0,0,785,195878226084760853214579878005644,443663901883923216,2106665634881331819645703056⟩
theorem qDb:qAd.aEg:=⟨qIY,aAv.qxc.dLS,qDL,qIX,by decide+kernel⟩
def qAe:a9d:=⟨aAv.qH3,qI1,4166,2091702233,1,900,1468,0,0,785,197671743202923577745088224308224,443663901883923216,2109999910734581579769911904⟩
theorem qDc:qAe.aEg:=⟨qIY,aAv.qxd.dLS,qDM,qIX,by decide+kernel⟩
def qAf:a9d:=⟨aAv.qH4,qI1,4166,2091702233,1,900,1468,0,0,785,198577646227662332575351001846400,443663901883923216,2138095383840060231456099072⟩
theorem qDd:qAf.aEg:=⟨qIY,aAv.qxe.dLS,qDN,qIX,by decide+kernel⟩
def qAg:a9d:=⟨aAv.qH5,qI1,4166,2091702233,1,900,1468,0,0,785,198663909076314649012291734523752,443663901883923216,2161473678902765873051141616⟩
theorem qDe:qAg.aEg:=⟨qIY,aAv.qxf.dLS,qDO,qIX,by decide+kernel⟩
def qAh:a9d:=⟨aAv.qH6,qI1,4166,2091702233,1,900,1468,0,0,785,198762740743977786809559594847560,443663901883923216,2183471353382631047974290072⟩
theorem qDf:qAh.aEg:=⟨qIY,aAv.qxg.dLS,qDP,qIX,by decide+kernel⟩
def qAi:a9d:=⟨aAv.qH7,qI1,4166,2091702233,1,900,1468,0,0,785,198872209699447848961658905861812,443663901883923216,2180736596791558592291393280⟩
theorem qDg:qAi.aEg:=⟨qIY,aAv.qxh.dLS,qDQ,qIX,by decide+kernel⟩
def qAj:a9d:=⟨aAv.qH8,qI1,4166,2091702233,1,900,1468,0,0,785,198992734391309937876838092587844,443663901883923216,2203080269417198419401720000⟩
theorem qDh:qAj.aEg:=⟨qIY,aAv.qxi.dLS,qDR,qIX,by decide+kernel⟩
def qAk:a9d:=⟨aAv.qH9,qI1,4166,2091702233,1,900,1468,0,0,785,199124735224572517723788505388016,443663901883923216,2225020104767002794065579808⟩
theorem qDi:qAk.aEg:=⟨qIY,aAv.qxj.dLS,qDT,qIX,by decide+kernel⟩
def qAl:a9d:=⟨aAv.qIa,qI1,4166,2091702233,1,900,1468,0,0,785,199266344235763938495704337848088,443663901883923216,2246844531483892872398021760⟩
theorem qDj:qAl.aEg:=⟨qIY,aAv.qxk.dLS,qDU,qIX,by decide+kernel⟩
def qAm:a9d:=⟨aAv.qIb,qI1,4166,2091702233,1,900,1468,0,0,785,199418011626488048360287602916536,443663901883923216,2244263242646564461728751104⟩
theorem qDk:qAm.aEg:=⟨qIY,aAv.qxl.dLS,qDV,qIX,by decide+kernel⟩
def qAn:a9d:=⟨aAv.qIc,qI1,4166,2091702233,1,900,1468,0,0,785,199579430689749892497899527910448,443663901883923216,2265575557024125365586048864⟩
theorem qDl:qAn.aEg:=⟨qIY,aAv.qxm.dLS,qDW,qIX,by decide+kernel⟩
def qAo:a9d:=⟨aAv.qId,qI1,4166,2091702233,1,900,1468,0,0,1050,199751060423745073443792438490680,443663901883923216,1912105004174241277804407000⟩
theorem qDm:qAo.aEg:=⟨qIY,aAv.qxn.dLS,qDX,qIX,by decide+kernel⟩
def qAp:a9d:=⟨aAv.qIe,qI1,4166,2091702233,1,900,1468,0,0,1050,203266581256614409825431929722620,443663901883923216,2070926716082195180415428352⟩
theorem qDn:qAp.aEg:=⟨qIY,aAv.qxo.dLS,qDY,qIX,by decide+kernel⟩
theorem kDH:dQB 1468 5588 0 0 785 1050 1 900:=
 ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single qCE) (Row.single qCF)) (Row.extend 3 (Row.single qCG) (Row.extend 4 (Row.single qCH) (Row.single qCI)))) (Row.extend 8 (Row.extend 6 (Row.single qCJ) (Row.extend 7 (Row.single qCK) (Row.single qCL))) (Row.extend 9 (Row.single qCM) (Row.extend 10 (Row.single qCN) (Row.single qCO))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single qCP) (Row.single qCQ)) (Row.extend 14 (Row.single qCR) (Row.extend 15 (Row.single qCS) (Row.single qCT)))) (Row.extend 20 (Row.extend 17 (Row.single qCU) (Row.extend 18 (Row.single qCV) (Row.single qCW))) (Row.extend 22 (Row.single qCX) (Row.extend 24 (Row.single qCY) (Row.single qCZ)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single qC0) (Row.single qC1)) (Row.extend 40 (Row.single qC2) (Row.extend 44 (Row.single qC3) (Row.single qC4)))) (Row.extend 60 (Row.extend 52 (Row.single qC5) (Row.extend 56 (Row.single qC6) (Row.single qC7))) (Row.extend 64 (Row.single qC8) (Row.extend 66 (Row.single qC9) (Row.single qDa))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single qDb) (Row.single qDc)) (Row.extend 72 (Row.single qDd) (Row.extend 73 (Row.single qDe) (Row.single qDf)))) (Row.extend 77 (Row.extend 75 (Row.single qDg) (Row.extend 76 (Row.single qDh) (Row.single qDi))) (Row.extend 78 (Row.single qDj) (Row.extend 79 (Row.single qDk) (Row.single qDl))))))),
  (Row.extend 90 (Row.single qDm) (Row.single qDn))⟩
end ahk.Geo.ahm.ahl.dQA
end
section
namespace ahk.Geo.ahm.ahl.dQA
open baw.avW.Mixed.dQE
theorem rbR:dQV 37000 12145=13854749722921008 :=Kq
private theorem rbA:hIS 37000 12145 1930319433 5 6001 2277 20905744363604779277540304 20612864808528239577416442192:=
 hIS.extend (hIS.zero 37000 12145 1930319433 5 6001) 2277 20905744363604779277540304 20612864808528239577416442192 Kq Kq
private theorem rbB:hIS 37000 12145 1930319433 5 6001 2312 21106939924341129053242728 21074599907422478647802714196:=
 hIS.extend rbA 35 201195560736349775702424 461735098894239070386272004 Kq Kq
private theorem rbC:hIS 37000 12145 1930319433 5 6001 2409 21649070868451658742448008 22354388676923029057163286180:=
 hIS.extend rbB 97 542130944110529689205280 1279788769500550409360571984 Kq Kq
private theorem rbD:hIS 37000 12145 1930319433 5 6001 2549 22392400238919565243233984 24196942602832900788623633400:=
 hIS.extend rbC 140 743329370467906500785976 1842553925909871731460347220 Kq Kq
private theorem rbE:hIS 37000 12145 1930319433 5 6001 2568 22489799286705565771780200 24446185470133564998684962772:=
 hIS.extend rbD 19 97399047786000528546216 249242867300664210061329372 Kq Kq
private theorem rbF:hIS 37000 12145 1930319433 5 6001 2675 23023145038104623508474384 25844389917117245659683123912:=
 hIS.extend rbE 107 533345751399057736694184 1398204446983680660998161140 Kq Kq
private theorem rbG:hIS 37000 12145 1930319433 5 6001 2775 23498794577866180731768774 27140591808848755540014450012:=
 hIS.extend rbF 100 475649539761557223294390 1296201891731509880331326100 Kq Kq
private theorem rbH:hIS 37000 12145 1930319433 5 6001 2890 24019358881009511619801396 28615083518160422023180767660:=
 hIS.extend rbG 115 520564303143330888032622 1474491709311666483166317648 Kq Kq
private theorem rbI:hIS 37000 12145 1930319433 5 6001 3114 24955458708764713632061572 31423844115906418748893474332:=
 hIS.extend rbH 224 936099827755202012260176 2808760597745996725712706672 Kq Kq
private theorem rbJ:hIS 37000 12145 1930319433 5 6001 3239 25435071890377218501590430 32947265071122169045280149620:=
 hIS.extend rbI 125 479613181612504869528858 1523420955215750296386675288 Kq Kq
private theorem rbK:hIS 37000 12145 1930319433 5 6001 3243 25449931143165278533784580 32995431329690303439566645916:=
 hIS.extend rbJ 4 14859252788060032194150 48166258568134394286496296 Kq Kq
private theorem rbL:hIS 37000 12145 1930319433 5 6001 3374 25920266424022068446024586 34551427776454273303825997112:=
 hIS.extend rbK 131 470335280856789912240006 1555996446763969864259351196 Kq Kq
private theorem rbM:hIS 37000 12145 1930319433 5 6001 3943 27621539090051581469525310 40751193593617978800873325716:=
 hIS.extend rbL 569 1701272666029513023500724 6199765817163705497047328604 Kq Kq
private theorem rbN:hIS 37000 12145 1930319433 5 6001 4108 28020247529712783371545896 42355850550272510318286869052:=
 hIS.extend rbM 165 398708439661201902020586 1604656956654531517413543336 Kq Kq
private theorem rbO:hIS 37000 12145 1930319433 5 6001 5380 29962702114241618933586432 51380425113103484373192199920:=
 hIS.extend rbN 1272 1942454584528835562040536 9024574562830974054905330868 Kq Kq
private theorem rbP:hIS 37000 12145 1930319433 5 6001 6405 30480950335663771366901808 54375186834724442928976725216:=
 hIS.extend rbO 1025 518248221422152433315376 2994761721620958555784525296 Kq Kq
private theorem rbQ:hIS 37000 12145 1930319433 5 6001 7401 30534721903329930017087472 54730749494919993471872433468:=
 hIS.extend rbP 996 53771567666158650185664 355562660195550542895708252 Kq Kq
theorem q9t:aaE 37000 12145 1930319433 243805 5 6001 1 7401=7389787124146433594344138677492:=hIS.close rbQ Kq
theorem q9u:aaE 37000 12145 1930319433 222788 5 6001 3 7401=6638577374914308468231266411532:=hIS.close rbQ Kq
theorem q9v:aaE 37000 12145 1930319433 218584 5 6001 5 7401=6400747905042869455495685812308:=hIS.close rbQ Kq
theorem q9w:aaE 37000 12145 1930319433 214381 5 6001 7 7401=6162948969893333772690122300556:=hIS.close rbQ Kq
theorem q9x:aaE 37000 12145 1930319433 212279 5 6001 9 7401=5989303485462694272850459567476:=hIS.close rbQ Kq
theorem q9y:aaE 37000 12145 1930319433 210177 5 6001 11 7401=5815658001032054773010796834396:=hIS.close rbQ Kq
theorem q9z:aaE 37000 12145 1930319433 184956 5 6001 13 7401=4936080280918330621106088836148:=hIS.close rbQ Kq
theorem q9A:aaE 37000 12145 1930319433 151328 5 6001 17 7401=3690335654773471760603981593860:=hIS.close rbQ Kq
theorem q9B:aaE 37000 12145 1930319433 134513 5 6001 21 6406=2958205148971927576367551669968:=hIS.close rbP Kq
theorem q9C:aaE 37000 12145 1930319433 134513 5 6001 25 5381=2745862321665395778283706729616:=hIS.close rbO Kq
theorem q9D:aaE 37000 12145 1930319433 135564 5 6001 33 4108=2400793767958990924476781166628:=hIS.close rbN Kq
theorem q9E:aaE 37000 12145 1930319433 138367 5 6001 41 3375=2169900965458036339214218009470:=hIS.close rbL Kq
theorem q9F:aaE 37000 12145 1930319433 158946 5 6001 49 3244=2428388620326723493292158202796:=hIS.close rbK Kq
theorem q9G:aaE 37000 12145 1930319433 164779 5 6001 57 2891=2326826176518722259877950474864:=hIS.close rbH Kq
theorem q9H:aaE 37000 12145 1930319433 173922 5 6001 65 2676=2324346086704611361961478759768:=hIS.close rbF Kq
theorem q9I:aaE 37000 12145 1930319433 186087 5 6001 73 2550=2400557773253023379848157142408:=hIS.close rbD Kq
theorem q9J:aaE 37000 12145 1930319433 195141 5 6001 81 2410=2413915855509759785029820548548:=hIS.close rbC Kq
theorem q9K:aaE 37000 12145 1930319433 207235 5 6001 91 2278=2456631235615566632036168659968:=hIS.close rbA Kq
theorem q9L:aaE 37000 12145 1930319433 273062 5 6001 1 7401=8283141482872157356854066845796:=hIS.close rbQ Kq
def q6z:a9d:=⟨aAv.q93,rbU,2025,1930319433,6001,11000,1165,883,0,919,8283141482872157356854066845796,13854749722921008,6545034987295672705222602⟩
theorem q71:q6z.aEg:=⟨rbS,aAv.q47.dLS,q9L,rbR,by decide+kernel⟩
theorem q9M:aaE 37000 12145 1930319433 249523 5 6001 3 7401=7454923164999834147238099975452:=hIS.close rbQ Kq
def q6A:a9d:=⟨aAv.q94,rbU,2025,1930319433,6001,11000,1165,883,0,919,7454923164999834147238099975452,13854749722921008,5927926428263977987760628⟩
theorem q72:q6A.aEg:=⟨rbS,aAv.q48.dLS,q9M,rbR,by decide+kernel⟩
theorem q9N:aaE 37000 12145 1930319433 244814 5 6001 5 7401=7201673660567213519843890202868:=hIS.close rbQ Kq
def q6B:a9d:=⟨aAv.q95,rbU,2025,1930319433,6001,11000,1165,883,0,919,7201673660567213519843890202868,13854749722921008,5611961767908386335906728⟩
theorem q73:q6B.aEg:=⟨rbS,aAv.q49.dLS,q9N,rbR,by decide+kernel⟩
theorem q9O:aaE 37000 12145 1930319433 240107 5 6001 7 7401=6948485225578399552309714605228:=hIS.close rbQ Kq
def q6C:a9d:=⟨aAv.q96,rbU,2025,1930319433,6001,11000,1165,883,0,919,6948485225578399552309714605228,13854749722921008,5438849777404444773537120⟩
theorem q74:q6C.aEg:=⟨rbS,aAv.q5a.dLS,q9O,rbR,by decide+kernel⟩
theorem q9P:aaE 37000 12145 1930319433 212279 5 6001 9 7401=5989303485462694272850459567476:=hIS.close rbQ Kq
def q6D:a9d:=⟨aAv.q97,rbU,2025,1930319433,6001,11000,1165,883,0,919,5989303485462694272850459567476,13854749722921008,4233068121435340216573248⟩
theorem q75:q6D.aEg:=⟨rbS,aAv.q5b.dLS,q9P,rbR,by decide+kernel⟩
theorem q9Q:aaE 37000 12145 1930319433 201770 5 6001 11 7401=5558952593990760051357142457292:=hIS.close rbQ Kq
def q6E:a9d:=⟨aAv.q98,rbU,2025,1930319433,6001,11000,1165,883,0,919,5558952593990760051357142457292,13854749722921008,4026399320460943635150352⟩
theorem q76:q6E.aEg:=⟨rbS,aAv.q5c.dLS,q9Q,rbR,by decide+kernel⟩
theorem q9R:aaE 37000 12145 1930319433 184956 5 6001 13 7401=4936080280918330621106088836148:=hIS.close rbQ Kq
def q6F:a9d:=⟨aAv.q99,rbU,2025,1930319433,6001,11000,1165,883,0,919,4936080280918330621106088836148,13854749722921008,3756386003008542041743728⟩
theorem q77:q6F.aEg:=⟨rbS,aAv.q5d.dLS,q9R,rbR,by decide+kernel⟩
theorem q9S:aaE 37000 12145 1930319433 169487 5 6001 17 7401=4244815669816039959784272997908:=hIS.close rbQ Kq
def q6G:a9d:=⟨aAv.raa,rbU,2025,1930319433,6001,11000,1165,883,0,919,4244815669816039959784272997908,13854749722921008,4133385731726212609464656⟩
theorem q78:q6G.aEg:=⟨rbS,aAv.q5e.dLS,q9S,rbR,by decide+kernel⟩
theorem q9T:aaE 37000 12145 1930319433 134513 5 6001 21 6406=2958205148971927576367551669968:=hIS.close rbP Kq
def q6H:a9d:=⟨aAv.rab,rbU,2025,1930319433,6001,11000,1165,883,0,919,2958205148971927576367551669968,13854749722921008,3089608964753387839707104⟩
theorem q79:q6H.aEg:=⟨rbS,aAv.q5f.dLS,q9T,rbR,by decide+kernel⟩
theorem q9U:aaE 37000 12145 1930319433 134513 5 6001 25 5381=2745862321665395778283706729616:=hIS.close rbO Kq
def q6I:a9d:=⟨aAv.rac,rbU,2025,1930319433,6001,11000,1165,883,0,919,2745862321665395778283706729616,13854749722921008,3418582101878949989418976⟩
theorem q8a:q6I.aEg:=⟨rbS,aAv.q5g.dLS,q9U,rbR,by decide+kernel⟩
theorem q9V:aaE 37000 12145 1930319433 130141 5 6001 33 3944=2249905330129009563596673620082:=hIS.close rbM Kq
def q6J:a9d:=⟨aAv.rae,rbU,2025,1930319433,6001,11000,1165,883,0,919,2249905330129009563596673620082,13854749722921008,3135023587411327761986800⟩
theorem q8b:q6J.aEg:=⟨rbS,aAv.q5h.dLS,q9V,rbR,by decide+kernel⟩
theorem q9W:aaE 37000 12145 1930319433 132832 5 6001 41 3240=2027753601426577757146773863340:=hIS.close rbJ Kq
def q6K:a9d:=⟨aAv.raf,rbU,2025,1930319433,6001,11000,1165,883,0,919,2027753601426577757146773863340,13854749722921008,3559868133139855522660608⟩
theorem q8c:q6K.aEg:=⟨rbS,aAv.q5i.dLS,q9W,rbR,by decide+kernel⟩
theorem q9X:aaE 37000 12145 1930319433 152588 5 6001 49 3115=2268135171773575604993230906068:=hIS.close rbI Kq
def q6L:a9d:=⟨aAv.rag,rbU,2025,1930319433,6001,11000,1165,883,0,919,2268135171773575604993230906068,13854749722921008,3934110723475715337116160⟩
theorem q8d:q6L.aEg:=⟨rbS,aAv.q5j.dLS,q9X,rbR,by decide+kernel⟩
theorem q9Y:aaE 37000 12145 1930319433 158188 5 6001 57 2776=2170213583579116331816215170828:=hIS.close rbG Kq
def q6M:a9d:=⟨aAv.rah,rbU,2025,1930319433,6001,11000,1165,883,0,919,2170213583579116331816215170828,13854749722921008,4338476475199390855292160⟩
theorem q8e:q6M.aEg:=⟨rbS,aAv.q5k.dLS,q9Y,rbR,by decide+kernel⟩
theorem q9Z:aaE 37000 12145 1930319433 166965 5 6001 65 2569=2166007282346113064170758512820:=hIS.close rbE Kq
def q6N:a9d:=⟨aAv.rai,rbU,2025,1930319433,6001,11000,1165,883,0,919,2166007282346113064170758512820,13854749722921008,6499646462487495512813184⟩
theorem q8f:q6N.aEg:=⟨rbS,aAv.q5l.dLS,q9Z,rbR,by decide+kernel⟩
theorem q90:aaE 37000 12145 1930319433 186087 5 6001 73 2550=2400557773253023379848157142408:=hIS.close rbD Kq
def q6O:a9d:=⟨aAv.raj,rbU,2025,1930319433,6001,11000,1165,883,0,919,2400557773253023379848157142408,13854749722921008,6263837047602483264476288⟩
theorem q8g:q6O.aEg:=⟨rbS,aAv.q5m.dLS,q90,rbR,by decide+kernel⟩
theorem q91:aaE 37000 12145 1930319433 187335 5 6001 81 2313=2247025998225224640717206600004:=hIS.close rbB Kq
def q6P:a9d:=⟨aAv.rak,rbU,2025,1930319433,6001,11000,1165,883,0,980,2247025998225224640717206600004,13854749722921008,6761357158118152527835200⟩
theorem q8h:q6P.aEg:=⟨rbS,aAv.q5n.dLS,q91,rbR,by decide+kernel⟩
theorem q92:aaE 37000 12145 1930319433 207235 5 6001 91 2278=2456631235615566632036168659968:=hIS.close rbA Kq
def q6Q:a9d:=⟨aAv.ral,rbU,2025,1930319433,6001,11000,1165,883,0,980,2456631235615566632036168659968,13854749722921008,8198001593770758120877312⟩
theorem q8i:q6Q.aEg:=⟨rbS,aAv.q5o.dLS,q92,rbR,by decide+kernel⟩
theorem kDS:dQB 1165 1336 883 0 919 980 6001 11000:=
 ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single q71) (Row.single q72)) (Row.extend 6 (Row.single q73) (Row.single q74))) (Row.extend 12 (Row.extend 10 (Row.single q75) (Row.single q76)) (Row.extend 16 (Row.single q77) (Row.single q78)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single q79) (Row.single q8a)) (Row.extend 40 (Row.single q8b) (Row.single q8c))) (Row.extend 64 (Row.extend 56 (Row.single q8d) (Row.single q8e)) (Row.extend 72 (Row.single q8f) (Row.single q8g))))),
  (Row.extend 90 (Row.single q8h) (Row.single q8i))⟩
def q6R:a9d:=⟨aAv.ram,rbU,2025,1930319433,6001,11000,970,820,21,960,7389787124146433594344138677492,13854749722921008,5128426077923070403700640⟩
theorem q8j:q6R.aEg:=⟨rbS,aAv.q5p.dLS,q9t,rbR,by decide+kernel⟩
def q6S:a9d:=⟨aAv.rao,rbU,2025,1930319433,6001,11000,970,820,21,960,6638577374914308468231266411532,13854749722921008,4115077576088562767393280⟩
theorem q8k:q6S.aEg:=⟨rbS,aAv.q5q.dLS,q9u,rbR,by decide+kernel⟩
def q6T:a9d:=⟨aAv.rap,rbU,2025,1930319433,6001,11000,970,820,21,960,6400747905042869455495685812308,13854749722921008,3965228404881207978875584⟩
theorem q8l:q6T.aEg:=⟨rbS,aAv.q5r.dLS,q9v,rbR,by decide+kernel⟩
def q6U:a9d:=⟨aAv.raq,rbU,2025,1930319433,6001,11000,970,820,21,960,6162948969893333772690122300556,13854749722921008,3848977145652351551100192⟩
theorem q8m:q6U.aEg:=⟨rbS,aAv.q5s.dLS,q9w,rbR,by decide+kernel⟩
def q6V:a9d:=⟨aAv.rar,rbU,2025,1930319433,6001,11000,970,820,21,960,5989303485462694272850459567476,13854749722921008,4370695810763356005554720⟩
theorem q8n:q6V.aEg:=⟨rbS,aAv.q5t.dLS,q9x,rbR,by decide+kernel⟩
def q6W:a9d:=⟨aAv.ras,rbU,2025,1930319433,6001,11000,970,820,21,960,5815658001032054773010796834396,13854749722921008,4893474849750843467697792⟩
theorem q8o:q6W.aEg:=⟨rbS,aAv.q5u.dLS,q9y,rbR,by decide+kernel⟩
def q6X:a9d:=⟨aAv.rau,rbU,2025,1930319433,6001,11000,970,820,21,960,4936080280918330621106088836148,13854749722921008,3820731323587618641197568⟩
theorem q8p:q6X.aEg:=⟨rbS,aAv.q5v.dLS,q9z,rbR,by decide+kernel⟩
def q6Y:a9d:=⟨aAv.rav,rbU,2025,1930319433,6001,11000,970,820,21,960,3690335654773471760603981593860,13854749722921008,2929366152816113244165184⟩
theorem q8q:q6Y.aEg:=⟨rbS,aAv.q5w.dLS,q9A,rbR,by decide+kernel⟩
def q6Z:a9d:=⟨aAv.rax,rbU,2025,1930319433,6001,11000,970,820,21,960,2958205148971927576367551669968,13854749722921008,3068131233755993241087792⟩
theorem q8r:q6Z.aEg:=⟨rbS,aAv.q5x.dLS,q9B,rbR,by decide+kernel⟩
def q60:a9d:=⟨aAv.raz,rbU,2025,1930319433,6001,11000,970,820,21,960,2745862321665395778283706729616,13854749722921008,3334863108878786984892096⟩
theorem q8s:q60.aEg:=⟨rbS,aAv.q5y.dLS,q9C,rbR,by decide+kernel⟩
def q61:a9d:=⟨aAv.raA,rbU,2025,1930319433,6001,11000,970,820,21,960,2400793767958990924476781166628,13854749722921008,3423945782568762870487488⟩
theorem q8t:q61.aEg:=⟨rbS,aAv.q5z.dLS,q9D,rbR,by decide+kernel⟩
def q62:a9d:=⟨aAv.raB,rbU,2025,1930319433,6001,11000,970,820,21,960,2169900965458036339214218009470,13854749722921008,3856984995027356171925504⟩
theorem q8u:q62.aEg:=⟨rbS,aAv.q5A.dLS,q9E,rbR,by decide+kernel⟩
def q63:a9d:=⟨aAv.raC,rbU,2025,1930319433,6001,11000,970,820,21,960,2428388620326723493292158202796,13854749722921008,4274357896875410541597456⟩
theorem q8v:q63.aEg:=⟨rbS,aAv.q5B.dLS,q9F,rbR,by decide+kernel⟩
def q64:a9d:=⟨aAv.raD,rbU,2025,1930319433,6001,11000,970,820,21,960,2326826176518722259877950474864,13854749722921008,4660843418688475564186572⟩
theorem q8w:q64.aEg:=⟨rbS,aAv.q5C.dLS,q9G,rbR,by decide+kernel⟩
def q65:a9d:=⟨aAv.raE,rbU,2025,1930319433,6001,11000,970,820,21,960,2324346086704611361961478759768,13854749722921008,5224179507420420891397504⟩
theorem q8x:q65.aEg:=⟨rbS,aAv.q5D.dLS,q9H,rbR,by decide+kernel⟩
def q66:a9d:=⟨aAv.raF,rbU,2025,1930319433,6001,11000,970,820,21,960,2400557773253023379848157142408,13854749722921008,7240892523738149689669120⟩
theorem q8y:q66.aEg:=⟨rbS,aAv.q5E.dLS,q9I,rbR,by decide+kernel⟩
def q67:a9d:=⟨aAv.raG,rbU,2025,1930319433,6001,11000,970,820,21,1050,2413915855509759785029820548548,13854749722921008,7368030888034455647822736⟩
theorem q8z:q67.aEg:=⟨rbS,aAv.q5F.dLS,q9J,rbR,by decide+kernel⟩
def q68:a9d:=⟨aAv.raH,rbU,2025,1930319433,6001,11000,970,820,21,1050,2456631235615566632036168659968,13854749722921008,7254227797656236974449792⟩
theorem q8A:q68.aEg:=⟨rbS,aAv.q5G.dLS,q9K,rbR,by decide+kernel⟩
theorem kDT:dQB 970 1336 820 21 960 1050 6001 11000:=
 ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single q8j) (Row.single q8k)) (Row.extend 6 (Row.single q8l) (Row.single q8m))) (Row.extend 12 (Row.extend 10 (Row.single q8n) (Row.single q8o)) (Row.extend 16 (Row.single q8p) (Row.single q8q)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single q8r) (Row.single q8s)) (Row.extend 40 (Row.single q8t) (Row.single q8u))) (Row.extend 64 (Row.extend 56 (Row.single q8v) (Row.single q8w)) (Row.extend 72 (Row.single q8x) (Row.single q8y))))),
  (Row.extend 90 (Row.single q8z) (Row.single q8A))⟩
def q69:a9d:=⟨aAv.raI,rbU,2025,1930319433,6001,11000,970,0,50,960,7389787124146433594344138677492,13854749722921008,5685696032294429723914590⟩
theorem q8B:q69.aEg:=⟨rbS,aAv.q5H.dLS,q9t,rbR,by decide+kernel⟩
def q7a:a9d:=⟨aAv.raJ,rbU,2025,1930319433,6001,11000,970,0,50,960,6638577374914308468231266411532,13854749722921008,4894491954191612348612336⟩
theorem q8C:q7a.aEg:=⟨rbS,aAv.q5I.dLS,q9u,rbR,by decide+kernel⟩
def q7b:a9d:=⟨aAv.raK,rbU,2025,1930319433,6001,11000,970,0,50,960,6400747905042869455495685812308,13854749722921008,4601899033356441628086960⟩
theorem q8D:q7b.aEg:=⟨rbS,aAv.q5J.dLS,q9v,rbR,by decide+kernel⟩
def q7c:a9d:=⟨aAv.raL,rbU,2025,1930319433,6001,11000,970,0,50,960,6162948969893333772690122300556,13854749722921008,4376017973236655833450160⟩
theorem q8E:q7c.aEg:=⟨rbS,aAv.q5K.dLS,q9w,rbR,by decide+kernel⟩
def q7d:a9d:=⟨aAv.raM,rbU,2025,1930319433,6001,11000,970,0,50,960,5989303485462694272850459567476,13854749722921008,4775226808507100061349880⟩
theorem q8F:q7d.aEg:=⟨rbS,aAv.q5L.dLS,q9x,rbR,by decide+kernel⟩
def q7e:a9d:=⟨aAv.raN,rbU,2025,1930319433,6001,11000,970,0,50,960,5815658001032054773010796834396,13854749722921008,5190616151162270186196640⟩
theorem q8G:q7e.aEg:=⟨rbS,aAv.q5M.dLS,q9y,rbR,by decide+kernel⟩
def q7f:a9d:=⟨aAv.raO,rbU,2025,1930319433,6001,11000,970,0,50,960,4936080280918330621106088836148,13854749722921008,4165412646315049600864230⟩
theorem q8H:q7f.aEg:=⟨rbS,aAv.q5N.dLS,q9z,rbR,by decide+kernel⟩
def q7g:a9d:=⟨aAv.raP,rbU,2025,1930319433,6001,11000,970,0,50,960,3690335654773471760603981593860,13854749722921008,3038032629061693461517968⟩
theorem q8I:q7g.aEg:=⟨rbS,aAv.q5O.dLS,q9A,rbR,by decide+kernel⟩
def q7h:a9d:=⟨aAv.raQ,rbU,2025,1930319433,6001,11000,970,0,50,960,2958205148971927576367551669968,13854749722921008,3034113249095672561610636⟩
theorem q8J:q7h.aEg:=⟨rbS,aAv.q5P.dLS,q9B,rbR,by decide+kernel⟩
def q7i:a9d:=⟨aAv.raR,rbU,2025,1930319433,6001,11000,970,0,50,960,2745862321665395778283706729616,13854749722921008,3220895500172929880523024⟩
theorem q8K:q7i.aEg:=⟨rbS,aAv.q5Q.dLS,q9C,rbR,by decide+kernel⟩
def q7j:a9d:=⟨aAv.raS,rbU,2025,1930319433,6001,11000,970,0,50,960,2400793767958990924476781166628,13854749722921008,3846451493055151823066112⟩
theorem q8L:q7j.aEg:=⟨rbS,aAv.q5R.dLS,q9D,rbR,by decide+kernel⟩
def q7k:a9d:=⟨aAv.raT,rbU,2025,1930319433,6001,11000,970,0,50,960,2169900965458036339214218009470,13854749722921008,4223695004902840987444464⟩
theorem q8M:q7k.aEg:=⟨rbS,aAv.q5S.dLS,q9E,rbR,by decide+kernel⟩
def q7l:a9d:=⟨aAv.raU,rbU,2025,1930319433,6001,11000,970,0,50,960,2428388620326723493292158202796,13854749722921008,4697098541686807949947584⟩
theorem q8N:q7l.aEg:=⟨rbS,aAv.q5T.dLS,q9F,rbR,by decide+kernel⟩
def q7m:a9d:=⟨aAv.raV,rbU,2025,1930319433,6001,11000,970,0,50,960,2326826176518722259877950474864,13854749722921008,5115700376912427079945128⟩
theorem q8O:q7m.aEg:=⟨rbS,aAv.q5U.dLS,q9G,rbR,by decide+kernel⟩
def q7n:a9d:=⟨aAv.raW,rbU,2025,1930319433,6001,11000,970,0,50,960,2324346086704611361961478759768,13854749722921008,5499089098824366801469296⟩
theorem q8P:q7n.aEg:=⟨rbS,aAv.q5V.dLS,q9H,rbR,by decide+kernel⟩
def q7o:a9d:=⟨aAv.raX,rbU,2025,1930319433,6001,11000,970,0,50,960,2400557773253023379848157142408,13854749722921008,5580988001184937677496640⟩
theorem q8Q:q7o.aEg:=⟨rbS,aAv.q5W.dLS,q9I,rbR,by decide+kernel⟩
def q7p:a9d:=⟨aAv.raY,rbU,2025,1930319433,6001,11000,970,0,50,1050,2413915855509759785029820548548,13854749722921008,7523927224396373112519360⟩
theorem q8R:q7p.aEg:=⟨rbS,aAv.q5X.dLS,q9J,rbR,by decide+kernel⟩
def q7q:a9d:=⟨aAv.raZ,rbU,2025,1930319433,6001,11000,970,0,50,1050,2456631235615566632036168659968,13854749722921008,7175982569555504353420800⟩
theorem q8S:q7q.aEg:=⟨rbS,aAv.q5Y.dLS,q9K,rbR,by decide+kernel⟩
theorem kDU:dQB 970 1336 0 50 960 1050 6001 11000:=
 ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single q8B) (Row.single q8C)) (Row.extend 6 (Row.single q8D) (Row.single q8E))) (Row.extend 12 (Row.extend 10 (Row.single q8F) (Row.single q8G)) (Row.extend 16 (Row.single q8H) (Row.single q8I)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single q8J) (Row.single q8K)) (Row.extend 40 (Row.single q8L) (Row.single q8M))) (Row.extend 64 (Row.extend 56 (Row.single q8N) (Row.single q8O)) (Row.extend 72 (Row.single q8P) (Row.single q8Q))))),
  (Row.extend 90 (Row.single q8R) (Row.single q8S))⟩
def q7r:a9d:=⟨aAv.ra0,rbU,2013,1930319433,6001,11000,1000,0,0,960,7389787124146433594344138677492,13854749722921008,7981553228262840244899648⟩
theorem q8T:q7r.aEg:=⟨rbS,aAv.q5Z.dLS,q9t,rbR,by decide+kernel⟩
def q7s:a9d:=⟨aAv.ra1,rbU,2013,1930319433,6001,11000,1000,0,0,960,6638577374914308468231266411532,13854749722921008,6795300529248090465268800⟩
theorem q8U:q7s.aEg:=⟨rbS,aAv.q50.dLS,q9u,rbR,by decide+kernel⟩
def q7t:a9d:=⟨aAv.ra2,rbU,2013,1930319433,6001,11000,1000,0,0,960,6400747905042869455495685812308,13854749722921008,6858344976061859379876840⟩
theorem q8V:q7t.aEg:=⟨rbS,aAv.q51.dLS,q9v,rbR,by decide+kernel⟩
def q7u:a9d:=⟨aAv.ra3,rbU,2013,1930319433,6001,11000,1000,0,0,960,6162948969893333772690122300556,13854749722921008,6340830857163907328941152⟩
theorem q8W:q7u.aEg:=⟨rbS,aAv.q52.dLS,q9w,rbR,by decide+kernel⟩
def q7v:a9d:=⟨aAv.ra4,rbU,2013,1930319433,6001,11000,1000,0,0,960,5989303485462694272850459567476,13854749722921008,6838486658969052590567040⟩
theorem q8X:q7v.aEg:=⟨rbS,aAv.q53.dLS,q9x,rbR,by decide+kernel⟩
def q7w:a9d:=⟨aAv.ra5,rbU,2013,1930319433,6001,11000,1000,0,0,960,5815658001032054773010796834396,13854749722921008,7353501055258873559154144⟩
theorem q8Y:q7w.aEg:=⟨rbS,aAv.q54.dLS,q9y,rbR,by decide+kernel⟩
def q7x:a9d:=⟨aAv.ra6,rbU,2013,1930319433,6001,11000,1000,0,0,960,4936080280918330621106088836148,13854749722921008,6257996497922504877969312⟩
theorem q8Z:q7x.aEg:=⟨rbS,aAv.q55.dLS,q9z,rbR,by decide+kernel⟩
def q7y:a9d:=⟨aAv.ra7,rbU,2013,1930319433,6001,11000,1000,0,0,960,3690335654773471760603981593860,13854749722921008,4678407642250977613479360⟩
theorem q80:q7y.aEg:=⟨rbS,aAv.q56.dLS,q9A,rbR,by decide+kernel⟩
def q7z:a9d:=⟨aAv.ra8,rbU,2013,1930319433,6001,11000,1000,0,0,960,2958205148971927576367551669968,13854749722921008,4296382813903471891918080⟩
theorem q81:q7z.aEg:=⟨rbS,aAv.q57.dLS,q9B,rbR,by decide+kernel⟩
def q7A:a9d:=⟨aAv.ra9,rbU,2013,1930319433,6001,11000,1000,0,0,960,2745862321665395778283706729616,13854749722921008,4914584152293198358975008⟩
theorem q82:q7A.aEg:=⟨rbS,aAv.q58.dLS,q9C,rbR,by decide+kernel⟩
def q7B:a9d:=⟨aAv.rba,rbU,2013,1930319433,6001,11000,1000,0,0,960,2400793767958990924476781166628,13854749722921008,5827479850919671245130240⟩
theorem q83:q7B.aEg:=⟨rbS,aAv.q59.dLS,q9D,rbR,by decide+kernel⟩
def q7C:a9d:=⟨aAv.rbb,rbU,2013,1930319433,6001,11000,1000,0,0,960,2169900965458036339214218009470,13854749722921008,6374796835700903695557120⟩
theorem q84:q7C.aEg:=⟨rbS,aAv.q6a.dLS,q9E,rbR,by decide+kernel⟩
def q7D:a9d:=⟨aAv.rbc,rbU,2013,1930319433,6001,11000,1000,0,0,960,2428388620326723493292158202796,13854749722921008,7148443794182406042991360⟩
theorem q85:q7D.aEg:=⟨rbS,aAv.q6b.dLS,q9F,rbR,by decide+kernel⟩
def q7E:a9d:=⟨aAv.rbd,rbU,2013,1930319433,6001,11000,1000,0,0,960,2326826176518722259877950474864,13854749722921008,7835676609023609688784640⟩
theorem q86:q7E.aEg:=⟨rbS,aAv.q6c.dLS,q9G,rbR,by decide+kernel⟩
def q7F:a9d:=⟨aAv.rbe,rbU,2013,1930319433,6001,11000,1000,0,0,960,2324346086704611361961478759768,13854749722921008,9037894721669705395045152⟩
theorem q87:q7F.aEg:=⟨rbS,aAv.q6d.dLS,q9H,rbR,by decide+kernel⟩
def q7G:a9d:=⟨aAv.rbf,rbU,2013,1930319433,6001,11000,1000,0,0,960,2400557773253023379848157142408,13854749722921008,9830277940938868040601600⟩
theorem q88:q7G.aEg:=⟨rbS,aAv.q6e.dLS,q9I,rbR,by decide+kernel⟩
def q7H:a9d:=⟨aAv.rbg,rbU,2013,1930319433,6001,11000,1000,0,0,1050,2413915855509759785029820548548,13854749722921008,10596460322174883857548800⟩
theorem q89:q7H.aEg:=⟨rbS,aAv.q6f.dLS,q9J,rbR,by decide+kernel⟩
def q7I:a9d:=⟨aAv.rbh,rbU,2013,1930319433,6001,11000,1000,0,0,1050,2456631235615566632036168659968,13854749722921008,10576415533386756713397840⟩
theorem q9a:q7I.aEg:=⟨rbS,aAv.q6g.dLS,q9K,rbR,by decide+kernel⟩
theorem kDV:dQB 1000 1861 0 0 960 1050 6001 11000:=
 ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single q8T) (Row.single q8U)) (Row.extend 6 (Row.single q8V) (Row.single q8W))) (Row.extend 12 (Row.extend 10 (Row.single q8X) (Row.single q8Y)) (Row.extend 16 (Row.single q8Z) (Row.single q80)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single q81) (Row.single q82)) (Row.extend 40 (Row.single q83) (Row.single q84))) (Row.extend 64 (Row.extend 56 (Row.single q85) (Row.single q86)) (Row.extend 72 (Row.single q87) (Row.single q88))))),
  (Row.extend 90 (Row.single q89) (Row.single q9a))⟩
def q7J:a9d:=⟨aAv.rbi,rbV,1811,1930319433,6001,11000,1468,0,0,960,7389787124146433594344138677492,13854749722921008,26231373827945289132516672⟩
theorem q9b:q7J.aEg:=⟨rbT,aAv.q6h.dLS,q9t,rbR,by decide+kernel⟩
def q7K:a9d:=⟨aAv.rbj,rbV,1811,1930319433,6001,11000,1468,0,0,960,6638577374914308468231266411532,13854749722921008,24844865090783364608929792⟩
theorem q9c:q7K.aEg:=⟨rbT,aAv.q6i.dLS,q9u,rbR,by decide+kernel⟩
def q7L:a9d:=⟨aAv.rbk,rbV,1811,1930319433,6001,11000,1468,0,0,960,6400747905042869455495685812308,13854749722921008,21657831672362395710536640⟩
theorem q9d:q7L.aEg:=⟨rbT,aAv.q6j.dLS,q9v,rbR,by decide+kernel⟩
def q7M:a9d:=⟨aAv.rbl,rbV,1811,1930319433,6001,11000,1468,0,0,960,6162948969893333772690122300556,13854749722921008,22031732551650157173951072⟩
theorem q9e:q7M.aEg:=⟨rbT,aAv.q6k.dLS,q9w,rbR,by decide+kernel⟩
def q7N:a9d:=⟨aAv.rbm,rbV,1811,1930319433,6001,11000,1468,0,0,960,5989303485462694272850459567476,13854749722921008,24271397445124276094227104⟩
theorem q9f:q7N.aEg:=⟨rbT,aAv.q6l.dLS,q9x,rbR,by decide+kernel⟩
def q7O:a9d:=⟨aAv.rbn,rbV,1811,1930319433,6001,11000,1468,0,0,960,5815658001032054773010796834396,13854749722921008,23235241987741209917771520⟩
theorem q9g:q7O.aEg:=⟨rbT,aAv.q6m.dLS,q9y,rbR,by decide+kernel⟩
def q7P:a9d:=⟨aAv.rbo,rbV,1811,1930319433,6001,11000,1468,0,0,960,4936080280918330621106088836148,13854749722921008,19365105322084407721001280⟩
theorem q9h:q7P.aEg:=⟨rbT,aAv.q6n.dLS,q9z,rbR,by decide+kernel⟩
def q7Q:a9d:=⟨aAv.rbp,rbV,1811,1930319433,6001,11000,1468,0,0,960,3690335654773471760603981593860,13854749722921008,16299470212701211144836096⟩
theorem q9i:q7Q.aEg:=⟨rbT,aAv.q6o.dLS,q9A,rbR,by decide+kernel⟩
def q7R:a9d:=⟨aAv.rbq,rbV,1811,1930319433,6001,11000,1468,0,0,960,2958205148971927576367551669968,13854749722921008,14454963692643985630764672⟩
theorem q9j:q7R.aEg:=⟨rbT,aAv.q6p.dLS,q9B,rbR,by decide+kernel⟩
def q7S:a9d:=⟨aAv.rbr,rbV,1811,1930319433,6001,11000,1468,0,0,960,2745862321665395778283706729616,13854749722921008,16283197117766377030506432⟩
theorem q9k:q7S.aEg:=⟨rbT,aAv.q6q.dLS,q9C,rbR,by decide+kernel⟩
def q7T:a9d:=⟨aAv.rbs,rbV,1811,1930319433,6001,11000,1468,0,0,960,2400793767958990924476781166628,13854749722921008,15279143724241730241152000⟩
theorem q9l:q7T.aEg:=⟨rbT,aAv.q6r.dLS,q9D,rbR,by decide+kernel⟩
def q7U:a9d:=⟨aAv.rbt,rbV,1811,1930319433,6001,11000,1468,0,0,960,2169900965458036339214218009470,13854749722921008,19466440212594880341331200⟩
theorem q9m:q7U.aEg:=⟨rbT,aAv.q6s.dLS,q9E,rbR,by decide+kernel⟩
def q7V:a9d:=⟨aAv.rbu,rbV,1811,1930319433,6001,11000,1468,0,0,960,2428388620326723493292158202796,13854749722921008,22094431051881805349807424⟩
theorem q9n:q7V.aEg:=⟨rbT,aAv.q6t.dLS,q9F,rbR,by decide+kernel⟩
def q7W:a9d:=⟨aAv.rbv,rbV,1811,1930319433,6001,11000,1468,0,0,960,2326826176518722259877950474864,13854749722921008,23629330754508815650028160⟩
theorem q9o:q7W.aEg:=⟨rbT,aAv.q6u.dLS,q9G,rbR,by decide+kernel⟩
def q7X:a9d:=⟨aAv.rbw,rbV,1811,1930319433,6001,11000,1468,0,0,960,2324346086704611361961478759768,13854749722921008,26469035414020372718037504⟩
theorem q9p:q7X.aEg:=⟨rbT,aAv.q6v.dLS,q9H,rbR,by decide+kernel⟩
def q7Y:a9d:=⟨aAv.rbx,rbV,1811,1930319433,6001,11000,1468,0,0,960,2400557773253023379848157142408,13854749722921008,28275170190929732301431040⟩
theorem q9q:q7Y.aEg:=⟨rbT,aAv.q6w.dLS,q9I,rbR,by decide+kernel⟩
def q7Z:a9d:=⟨aAv.rby,rbV,1811,1930319433,6001,11000,1468,0,0,1050,2413915855509759785029820548548,13854749722921008,30604016684114186346964224⟩
theorem q9r:q7Z.aEg:=⟨rbT,aAv.q6x.dLS,q9J,rbR,by decide+kernel⟩
def q70:a9d:=⟨aAv.rbz,rbV,1811,1930319433,6001,11000,1468,0,0,1050,2456631235615566632036168659968,13854749722921008,32701508156668919403401856⟩
theorem q9s:q70.aEg:=⟨rbT,aAv.q6y.dLS,q9K,rbR,by decide+kernel⟩
theorem kDW:dQB 1468 5588 0 0 960 1050 6001 11000:=
 ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single q9b) (Row.single q9c)) (Row.extend 6 (Row.single q9d) (Row.single q9e))) (Row.extend 12 (Row.extend 10 (Row.single q9f) (Row.single q9g)) (Row.extend 16 (Row.single q9h) (Row.single q9i)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single q9j) (Row.single q9k)) (Row.extend 40 (Row.single q9l) (Row.single q9m))) (Row.extend 64 (Row.extend 56 (Row.single q9n) (Row.single q9o)) (Row.extend 72 (Row.single q9p) (Row.single q9q))))),
  (Row.extend 90 (Row.single q9r) (Row.single q9s))⟩
end ahk.Geo.ahm.ahl.dQA
end
section
open ahk.Geo.ahm.ahl (aaE dQV dQM)
namespace ahk.Geo.ahm.dRh
open Finset ProximityPrize.Benchmark baw.avW.Mixed.dQE
open baw.avW
open scoped Classical
structure a9d where
 p:Page
 x:cfs
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 dRc:ℕ
 V:ℕ
namespace a9d
def aSZ(r:a9d)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def ak5(r:a9d)(a b:ℕ):baG:=⟨6,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47284+h-2*m
def dQP(r:a9d)(h:ℕ):=3*(h-r.save)
def full(r:a9d):=baq (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:a9d):=r.dRc*r.A*r.p.B
def aEZ(r:a9d)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*r.x.dQK r.J r.A r.p.B h -
  36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*bb9*r.V)
def dcu(r:a9d):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<bb9∧r.A+r.ah*(r.p.W+r.p.W/2)≤bb9 ∧
 (r.p.D<6*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47284+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 bb9*r.p.M+5000*bb9*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5588∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178276+r.p.W ∧
 r.V<Page.aPM∧0<r.aEZ (max r.lo (if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else 1248):ℕ)∧0<r.aEZ r.p.top∧(if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else 1248)<r.p.top
instance (r:a9d):Decidable r.dcu:=by unfold dcu;infer_instance
structure aEg(r:a9d):Prop where
 atj:r.x.dQJ
 dLS:r.p.dQz 0 r.p.stop r.V
 aaE:ahl.aaE r.p.D r.p.W r.A r.p.B 6 r.al r.p.lo r.p.stop=r.F
 tails:dQV r.p.D r.p.W=r.dRc
 ready:r.dcu
variable{r:a9d}{a b h m:ℕ}
theorem interpolate(r:a9d)(l t h:ℤ):
  (t-l)*r.aEZ h=(t-h)*r.aEZ l+(h-l)*r.aEZ t:=by
 unfold aEZ cfs.dQK
 ring
theorem dQ7(ok:r.aEg)(low:r.lo≤h)(cut:(if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else 1248)≤h)(high:h≤r.p.top):0<r.aEZ h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo (if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else 1248):ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo (if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else 1248):ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo (if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else 1248):ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo (if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else 1248):ℕ):ℤ))*r.aEZ h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)
theorem dQX(ok:r.aEg)(ha:r.al≤a)(hb:r.p.lo≤b):
  dQW (r.ak5 a b) (r.aSZ b)≤r.F:=by
 rw[←ok.aaE,aaE,dQM]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold dQW
 apply sum_le_sum
 intro i _
 simp only[dQO,ak5,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)
theorem aen(ok:r.aEg)(a b:ℕ):
  dRd (r.ak5 a b)=r.tail:=by
 rw[tail,←ok.tails,dQV,dQM]
 simp only[dRd,limit,baG.depth,baG.agE,ak5,dQO,mul_zero,Nat.sub_zero,sum_mul]
end a9d
end ahk.Geo.ahm.dRh
namespace ahk.Geo.ahm.dRh.a9d
open Finset ProximityPrize.Benchmark baw.avW.Mixed.dQE
open baw.avW
open scoped Classical
variable{r:a9d}{a b h m:ℕ}
section
structure aj0(r:a9d) (a b h m:ℕ):Prop where
 low:r.lo≤h
 ahw:(if r.lo=1000 then 1337 else if r.lo=1468 then 1862 else 1248)≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem fits(ok:r.aEg)(w:r.aj0 a b h m):Mixed.ajh r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase
theorem height(ok:r.aEg)(w:r.aj0 a b h m):
  2*h≤r.dQP h∧tangent h m≤r.p.τ+(h-r.lo)∧r.dQP h=r.p.c+3*(h-r.lo) ∧
  tangent h m*r.p.c≤r.p.τ*r.dQP h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.dQP h=r.p.c+3*(h-r.lo):=by unfold dQP;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]
theorem adG(ok:r.aEg)(w:r.aj0 a b h m):
  r.p.Within (r.ak5 a b) (tangent h m) (r.dQP h) (r.aSZ b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
  (by omega),hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold aSZ at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[ak5]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold aSZ
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (5000*bb9) hb') (bb9*r.p.M)) hfee
end
section
theorem a4T(ok:r.aEg)(w:r.aj0 a b h m):
  36*(r.p.dRe (r.ak5 a b) (tangent h m) (2*h) (r.dQP h) (r.aSZ b) r.V:ℤ) <
   6*1024^2*Mixed.aaP r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h:=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=dQ7 ok w.low w.ahw w.high
 have hs:=cfs.hHX ok.atj r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.dRe (r.ak5 a b) (tangent h m) (2*h) (r.dQP h) (r.aSZ b) r.V:ℤ) ≤
   1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*bb9*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.dQP h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
  have h₃:=dQX ok w.tags.1 w.tags.2.2.1
  have h₄:dQO (r.ak5 a b) 0 0=r.full:=by simp[ak5,dQO,full]
  rw[Page.dRe,h₄,aen ok]
  push_cast
  rw[h₂]
  gcongr
 unfold aEZ at hx
 dsimp only at hx
 linarith only[hh,hx,hs]
theorem dQ6(ok:r.aEg)(w:r.aj0 a b h m):
  ∃f,dQH (r.ak5 a b) (tangent h m) (2*h) (r.dQP h) r.x.S r.J h r.p.cut (r.aSZ b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact ok.dLS.dHd hv (adG ok w) (a4T ok w)
end
end ahk.Geo.ahm.dRh.a9d
namespace ahk.Geo.ahm.dRh.dQA
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:a9d,r.aEg∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem Row.single{r:a9d}(ok:r.aEg):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩
variable{l t s k f A B x y:ℕ}
theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'
def charge(a:ℕ):ℕ:=
 if a≤900 then 760 else if a≤3000 then 810 else if a≤6000 then 860 else 930
def dQD(l t s k:ℕ):Prop:=
 Row l t s k 760 1 900 1 24∧Row l t s k 810 901 3000 1 24 ∧
 Row l t s k 860 3001 6000 1 24∧Row l t s k 930 6001 11000 1 24
theorem dQD.find(u:dQD l t s k){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:0<b)(hb':b≤24):
  ∃r:a9d,r.aEg∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=charge a∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold charge
 split_ifs with r n q
 · exact u.1 a b ha r hb hb'
 · exact u.2.1 a b (by omega) n hb hb'
 · exact u.2.2.1 a b (by omega) q hb hb'
 · exact u.2.2.2 a b (by omega) ha' hb hb'
end ahk.Geo.ahm.dRh.dQA
noncomputable section
namespace ahk.Geo.ahm.dRh
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
section
/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem dQU(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=6)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<6*I₀∨w₀<I₀∨A≤bbf F*I₀∨B≤bbg F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ (2*h) c cut bb9 M R₀ μ (b i))
  (hsurplus:36*aav (dRf F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b <
   (aaP S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+5000*bb9*bbg F:=by
 obtain⟨nh,U,u⟩:=ke0 (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound l graph asH hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
  (aLv g s U₀ A B d₀ w₀ τ (2*h) c) (fun _=>dRi F hA hB)
  (fun _ _ hv _ hz=>dQR _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply dQL
   simpa only[dRf,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.dRb) (by norm_num)
end
section
variable{τ₀ c₀ lo hi top fee:ℕ}
theorem dRa(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=6)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate bb9 top)
  (rc:dQH (dRf F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.agt
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine dQU l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.dQY (fun i j m=>dQ8 bb9 (b i j m)) ?_ (bhu rc.bhu)
 intro i hi'
 exact(dQ4 rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.agt rc.af6
  hμ hprice' (b i) (rc.cover i hi')).dQ5 hc hτ rc.char (2*h)
end
section
variable{dQN:a9d}{m:ℕ}
/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem a9d.dQ1(ok:dQN.aEg)(win:dQN.aj0 (bbf F) (bbg F) h m)
  (hx:bbh F=6)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h (a9d.tangent h m) (dQN.dQP h))
  (l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hprice':μ≤rate bb9 dQN.p.top):
  Γ.card<dQN.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=a9d.dQ6 ok win
 have hf:dRf F dQN.A dQN.p.B dQN.p.D dQN.p.W=dQN.ak5 (bbf F) (bbg F):=by
  simp only[dRf,hx,hy,a9d.ak5]
 rw[←hf] at hb'
 exact dRa l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (a9d.fits ok win) (a9d.height ok win).1 b hprice' hb'
end
end ahk.Geo.ahm.dRh
end
noncomputable section
namespace ahk.Geo.ahm.dRh.dQA
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
section
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem dQD.agx(u:dQD l t j k)(ahw:(if l=1000 then 1337 else if l=1468 then 1862 else 1248)≤h)
  (hl:l≤h)(hu:h≤t)(hm:j≤ m)(hm':m≤h)(hk:3*k+m≤h)
  (hx:bbh F=6)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(hb':bbg F≤24)(on₀:On g s P Γ)
  (hp:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→dQC g s U₀ h τ C)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hw:μ≤rate bb9 h):
  Γ.card<charge (bbf F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.aj0 (bbf F) (bbg F) h m:=⟨by omega,by rw[h₀];exact ahw,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:dQC g s U₀ h (a9d.tangent h m) (b.dQP h):=by
  unfold a9d.tangent a9d.dQP
  apply lif<;>omega
 rw[←h₄]
 apply a9d.dQ1 hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph asH
 apply hw.trans
 have hprice:=beg hi
 unfold rate
 gcongr
end
section
variable{d h m:ℕ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem dRm(h:ℕ):dV9 h=rate bb9 h:=by
 unfold dV9 rate
 norm_num[bb9]
<;>ring
theorem dRk(hu:h≤5588):dV9 h*43≤1/100:=by
 have hx:(bee h:ℚ)≤5588:=by exact_mod_cast (bef h).trans hu
 unfold dV9
 norm_num[bb9]
 linarith
def dRg(g:a5j)(s:K)(U₀:Finset K)(h m:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {Γ:Finset K} {d:ℕ},
  Γ⊆U₀→ bbh F=6→ bbi F=1→0<bbf F→ bbf F≤11000 →
  0<bbg F→ bbg F≤24→On g s P Γ →
  baC P F d→ bay P F H→dQI P →
  Γ.card<charge (bbf F)*100000000000000
theorem dQD.components(u:dQD 1165 1336 883 0)
  (hl:1248≤h)(hu:h≤1336)(hm:m≤h)(hs:883≤ m)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→dQC g s U₀ h τ C):
  dRg g s U₀ h m:=by
 intro P F H Γ d hsub hx hy ha ha' hb hb' on₀ law graph asH
 exact u.agx (by norm_num<;>omega) (by omega) hu hs hm (by omega) hx hy ha ha' hb hb' on₀
  (dRj ch agree he (by omega) (by omega) hsub) (dRl h) (dRk (by omega))
  hsub ch agree he lif law graph asH (dRm h).le
end
end ahk.Geo.ahm.dRh.dQA
end
end
section
namespace ahk.Geo.ahm.dRh.aAv
def kWB:Page:=⟨88021,28892,493000,1,1,35663921,1336,46683,3495,20,8,3888,3186,14671⟩
private theorem re7:kWB.d06 0 14671 542722880476508436098692800:=
 Page.d06.fit20 0x20a04000000000000000006 4 Kq
theorem qtR:kWB.d06 0 kWB.stop 542722880476508436098692800:=
 re7
def kU4:Page:=⟨88021,28892,446250,4,4,35648921,1336,46683,3495,26,6,3540,2905,14671⟩
private theorem rkK:kU4.d06 0 14671 450583819023665893320985800:=
 Page.d06.fit20 4 5 Kq
theorem qvB:kU4.d06 0 kU4.stop 450583819023665893320985800:=
 rkK
def kWj:Page:=⟨88021,28892,429250,9,9,35623921,1336,46683,3495,32,8,3207,2631,14671⟩
private theorem roG:kWj.d06 0 14671 475218686664671497159828752:=
 Page.d06.fit20 4 5 Kq
theorem qxr:kWj.d06 0 kWj.stop 475218686664671497159828752:=
 roG
def nmY:Page:=⟨88021,28892,427125,10,10,35618921,1336,46683,3495,32,8,2554,2092,14671⟩
private theorem nnE:nmY.d06 0 14671 446393191745073082594480544:=
 Page.d06.fit20 4 6 Kq
theorem nmM:nmY.d06 0 nmY.stop 446393191745073082594480544:=
 nnE
def qEL:Page:=⟨88021,28892,399500,12,12,35608921,1336,46683,3495,34,10,2770,2274,14671⟩
private theorem rgL:qEL.d06 0 14671 462772073771289293734647600:=
 Page.d06.fit20 5 6 Kq
theorem qtT:qEL.d06 0 qEL.stop 462772073771289293734647600:=
 rgL
def nmV:Page:=⟨88021,28892,348500,14,14,35598921,1336,46683,3495,40,6,2588,2124,14671⟩
private theorem nnk:nmV.d06 0 14671 352969542227136883197972096:=
 Page.d06.fit20 0 6 Kq
theorem nmI:nmV.d06 0 nmV.stop 352969542227136883197972096:=
 nnk
def qFl:Page:=⟨88021,28892,345600,17,17,35583921,1336,46683,3495,46,8,2954,1212,14671⟩
private theorem rgS:qFl.d06 0 14671 344260816679184346791704064:=
 Page.d06.fit20 0 5 Kq
theorem qut:qFl.d06 0 qFl.stop 344260816679184346791704064:=
 rgS
def qFB:Page:=⟨88021,28892,454400,21,22,35558921,1336,46683,3495,68,8,2788,2646,14671⟩
private theorem rkl:qFB.d06 0 14671 434196190338497703891659904:=
 Page.d06.fit20 0 6 Kq
theorem quJ:qFB.d06 0 qFB.stop 434196190338497703891659904:=
 rkl
def qSZ:Page:=⟨75000,24618,401964,2,2,38005560,1336,46683,3495,19,8,3498,2886,12501⟩
private theorem rlJ:qSZ.d06 0 12501 226393669602701032374737088:=
 Page.d06.fit20 0x1258b900c0000000000006 4 Kq
theorem qKI:qSZ.d06 0 qSZ.stop 226393669602701032374737088:=
 rlJ
def qS2:Page:=⟨75000,24618,376615,5,5,37990560,1336,46683,3495,24,6,2940,2408,12501⟩
private theorem rh8:qS2.d06 0 12501 189282245172814710612981216:=
 Page.d06.fit20 4 5 Kq
theorem qKL:qS2.d06 0 qS2.stop 189282245172814710612981216:=
 rh8
def qS6:Page:=⟨75000,24618,365751,9,9,37970560,1336,46683,3495,27,6,3414,1870,12501⟩
private theorem rny:qS6.d06 0 12501 207315431233330925701079388:=
 Page.d06.fit20 3 4 Kq
theorem qKP:qS6.d06 0 qS6.stop 207315431233330925701079388:=
 rny
def qS7:Page:=⟨75000,24618,363940,10,10,37965560,1336,46683,3495,27,8,2276,1870,12501⟩
private theorem rmE:qS7.d06 0 12501 197704373270378617025338496:=
 Page.d06.fit20 4 6 Kq
theorem qKQ:qS7.d06 0 qS7.stop 197704373270378617025338496:=
 rmE
def qTl:Page:=⟨75000,24618,340402,12,12,37955560,1336,46683,3495,30,4,2646,2174,12501⟩
private theorem rhp:qTl.d06 0 12501 190481993254636130409035328:=
 Page.d06.fit20 0 5 Kq
theorem qK4:qTl.d06 0 qTl.stop 190481993254636130409035328:=
 rhp
def qTL:Page:=⟨75000,24618,294475,17,18,37925560,1336,46683,3495,39,5,2504,1027,12501⟩
private theorem rk1:qTL.d06 0 12501 148883351686532070031337135:=
 Page.d06.fit20 0 5 Kq
theorem qLu:qTL.d06 0 qTL.stop 148883351686532070031337135:=
 rk1
def q4h:Page:=⟨52000,17068,291249,1,1,40357200,1336,46683,3495,12,3,2948,2432,8667⟩
private theorem rip:q4h.d06 0 8667 39127456048444393311665964:=
 Page.d06.fit20 0x5d4b36ee5bb25894e131200000000000000000002 3 Kq
theorem qWH:q4h.d06 0 q4h.stop 39127456048444393311665964:=
 rip
def q4k:Page:=⟨52000,17068,263630,4,4,40342200,1336,46683,3495,15,3,2469,2025,8667⟩
private theorem rkb:q4k.d06 0 8667 31503399264878467124031840:=
 Page.d06.fit20 0x1648a9424384820000000000000000000002 4 Kq
theorem qWK:q4k.d06 0 q4k.stop 31503399264878467124031840:=
 rkb
def q4o:Page:=⟨52000,17068,254843,8,8,40322200,1336,46683,3495,19,6,2280,1250,8667⟩
private theorem ris:q4o.d06 0 8667 29971320329196665576309700:=
 Page.d06.fit20 3 4 Kq
theorem qWO:q4o.d06 0 q4o.stop 29971320329196665576309700:=
 ris
def q4q:Page:=⟨52000,17068,252332,10,10,40312200,1336,46683,3495,19,3,2020,1658,8667⟩
private theorem rnJ:q4q.d06 0 8667 31828947391047608256828672:=
 Page.d06.fit20 0 5 Kq
theorem qWQ:q4q.d06 0 q4q.stop 31828947391047608256828672:=
 rnJ
def q4u:Page:=⟨52000,17068,190818,15,16,40282200,1336,46683,3495,25,4,1684,692,8667⟩
private theorem rit:q4u.d06 0 8667 19941204110678703852064512:=
 Page.d06.fit20 0 6 Kq
theorem qWU:q4u.d06 0 q4u.stop 19941204110678703852064512:=
 rit
def q93:Page:=⟨37000,12145,207234,1,2,43637495,1336,46683,3495,9,3,1632,1338,6167⟩
private theorem rkc:q93.d06 0 6167 6112851544686724192566834:=
 Page.d06.fit20 0x95cfa1c174c11960e0000000000002 4 Kq
theorem q47:q93.d06 0 q93.stop 6112851544686724192566834:=
 rkc
def q96:Page:=⟨37000,12145,182224,7,8,43607495,1336,46683,3495,14,4,1689,1389,6167⟩
private theorem rgK:q96.d06 0 6167 5473249867863199266862248:=
 Page.d06.fit20 2 4 Kq
theorem q5a:q96.d06 0 q96.stop 5473249867863199266862248:=
 rgK
def rab:Page:=⟨37000,12145,191008,21,24,43527495,1336,46683,3495,28,4,1412,670,6167⟩
private theorem rhA:rab.d06 0 6167 4589443622427668934938912:=
 Page.d06.fit20 0 5 Kq
theorem q5f:rab.d06 0 rab.stop 4589443622427668934938912:=
 rhA
end ahk.Geo.ahm.dRh.aAv
end
section
namespace ahk.Geo.ahm.dRh.aAv
def kUC:Page:=⟨88021,28892,471750,2,2,35658921,1336,46683,3495,22,8,3678,3024,14671⟩
private theorem nnd:kUC.d06 0 14671 501796879860875059200810208:=
 Page.d06.fit20 6 4 Kq
theorem nmH:kUC.d06 0 kUC.stop 501796879860875059200810208:=
 nnd
def kVi:Page:=⟨88021,28892,442000,5,5,35643921,1336,46683,3495,28,6,3730,3060,14671⟩
private theorem rns:kVi.d06 0 14671 463119579254406839218520784:=
 Page.d06.fit20 4 4 Kq
theorem qv4:kVi.d06 0 kVi.stop 463119579254406839218520784:=
 rns
def kV3:Page:=⟨88021,28892,431375,8,8,35628921,1336,46683,3495,32,9,2961,2430,14671⟩
private theorem rhy:kV3.d06 0 14671 444775354712670829445699454:=
 Page.d06.fit20 6 5 Kq
theorem qxq:kV3.d06 0 kV3.stop 444775354712670829445699454:=
 rhy
def qEK:Page:=⟨88021,28892,425000,11,11,35613921,1336,46683,3495,32,8,2854,2342,14671⟩
private theorem rmR:qEK.d06 0 14671 494049300667392076010197184:=
 Page.d06.fit20 4 6 Kq
theorem qtS:qEK.d06 0 qEK.stop 494049300667392076010197184:=
 rmR
def qEM:Page:=⟨88021,28892,374000,13,13,35603921,1336,46683,3495,37,5,2854,2342,14671⟩
private theorem rjm:qEM.d06 0 14671 406276945766675847833329720:=
 Page.d06.fit20 0 6 Kq
theorem qtU:qEM.d06 0 qEM.stop 406276945766675847833329720:=
 rjm
def qFa:Page:=⟨88021,28892,314500,16,16,35588921,1336,46683,3495,44,6,2996,1231,14671⟩
private theorem rjp:qFa.d06 0 14671 302500087437095132143237800:=
 Page.d06.fit20 0 5 Kq
theorem qui:qFa.d06 0 qFa.stop 302500087437095132143237800:=
 rjp
def nmW:Page:=⟨88021,28892,458500,18,18,35578921,1336,46683,3495,45,8,3420,1404,14671⟩
private theorem nnq:nmW.d06 0 14671 545252570979362316874727424:=
 Page.d06.fit20 0 5 Kq
theorem nmJ:nmW.d06 0 nmW.stop 545252570979362316874727424:=
 nnq
def qFC:Page:=⟨88021,28892,454400,23,24,35548921,1336,46683,3495,71,10,2490,2586,14671⟩
private theorem rg0:qFC.d06 0 14671 438020492549306769366974880:=
 Page.d06.fit20 0 6 Kq
theorem dFK:qFC.d06 0 qFC.stop 438020492549306769366974880:=
 rg0
def qS0:Page:=⟨75000,24618,383857,3,3,38000560,1336,46683,3495,21,8,3378,2778,12501⟩
private theorem rmx:qS0.d06 0 12501 208428789092529623525803104:=
 Page.d06.fit20 0x3088d060000000000006 4 Kq
theorem qKJ:qS0.d06 0 qS0.stop 208428789092529623525803104:=
 rmx
def qS3:Page:=⟨75000,24618,372994,6,6,37985560,1336,46683,3495,26,6,3232,2652,12501⟩
private theorem rpj:qS3.d06 0 12501 197722475474324790311110896:=
 Page.d06.fit20 4 4 Kq
theorem qKM:qS3.d06 0 qS3.stop 197722475474324790311110896:=
 rpj
def qS5:Page:=⟨75000,24618,367561,8,8,37975560,1336,46683,3495,27,9,2793,2295,12501⟩
private theorem ros:qS5.d06 0 12501 201520613547047516231793798:=
 Page.d06.fit20 6 5 Kq
theorem qKO:qS5.d06 0 qS5.stop 201520613547047516231793798:=
 ros
def qTa:Page:=⟨75000,24618,362130,11,11,37960560,1336,46683,3495,27,10,2292,1884,12501⟩
private theorem rlQ:qTa.d06 0 12501 212732695344659369405488800:=
 Page.d06.fit20 5 6 Kq
theorem qKT:qTa.d06 0 qTa.stop 212732695344659369405488800:=
 rlQ
def qTH:Page:=⟨75000,24618,296946,14,14,37945560,1336,46683,3495,34,6,2284,1876,12501⟩
private theorem rj6:qTH.d06 0 12501 153663958242637036711599936:=
 Page.d06.fit20 0 6 Kq
theorem qLq:qTH.d06 0 qTH.stop 153663958242637036711599936:=
 rj6
def qTM:Page:=⟨75000,24618,411380,19,20,37915560,1336,46683,3495,55,5,3370,1383,12501⟩
private theorem rik:qTM.d06 0 12501 184140693746565196425670140:=
 Page.d06.fit20 0 4 Kq
theorem qLv:qTM.d06 0 qTM.stop 184140693746565196425670140:=
 rik
def qTN:Page:=⟨75000,24618,387180,21,24,37895560,1336,46683,3495,58,6,2492,1181,12501⟩
private theorem ril:qTN.d06 0 12501 167417411354794590055819200:=
 Page.d06.fit20 0 6 Kq
theorem qLw:qTN.d06 0 qTN.stop 167417411354794590055819200:=
 ril
def q4j:Page:=⟨52000,17068,266141,3,3,40347200,1336,46683,3495,14,6,2248,1840,8667⟩
private theorem rhz:q4j.d06 0 8667 32055696288007821397559400:=
 Page.d06.fit20 0x754a83c3c00000000004 4 Kq
theorem qWJ:q4j.d06 0 q4j.stop 32055696288007821397559400:=
 rhz
def q4m:Page:=⟨52000,17068,258609,6,6,40332200,1336,46683,3495,18,6,2289,1887,8667⟩
private theorem rir:q4m.d06 0 8667 31257514622120601655551672:=
 Page.d06.fit20 4 4 Kq
theorem qWM:q4m.d06 0 q4m.stop 31257514622120601655551672:=
 rir
def q4n:Page:=⟨52000,17068,256098,7,7,40327200,1336,46683,3495,19,6,2280,1875,8667⟩
private theorem roF:q4n.d06 0 8667 31295102828526520915449600:=
 Page.d06.fit20 4 4 Kq
theorem qWN:q4n.d06 0 q4n.stop 31295102828526520915449600:=
 roF
def q4s:Page:=⟨52000,17068,236012,12,12,40302200,1336,46683,3495,20,4,2058,844,8667⟩
private theorem rnK:q4s.d06 0 8667 27908078744001876227991936:=
 Page.d06.fit20 0 5 Kq
theorem qWS:q4s.d06 0 q4s.stop 27908078744001876227991936:=
 rnK
def q4v:Page:=⟨52000,17068,204170,17,18,40272200,1336,46683,3495,27,4,2084,856,8667⟩
private theorem rmP:q4v.d06 0 8667 24636237943151647853933056:=
 Page.d06.fit20 0 5 Kq
theorem qWV:q4v.d06 0 q4v.stop 24636237943151647853933056:=
 rmP
def q4w:Page:=⟨52000,17068,285223,19,20,40262200,1336,46683,3495,38,6,2292,940,8667⟩
private theorem rgE:q4w.d06 0 8667 28252525746249790937229600:=
 Page.d06.fit20 0 4 Kq
theorem qWW:q4w.d06 0 q4w.stop 28252525746249790937229600:=
 rgE
def q94:Page:=⟨37000,12145,189370,3,4,43627495,1336,46683,3495,10,3,1620,1332,6167⟩
private theorem rgI:q94.d06 0 6167 5573702343215479254191250:=
 Page.d06.fit20 0x26a99335ea0e91080000000000002 4 Kq
theorem q48:q94.d06 0 q94.stop 5573702343215479254191250:=
 rgI
def q97:Page:=⟨37000,12145,180437,9,10,43597495,1336,46683,3495,14,2,1526,1254,6167⟩
private theorem rl1:q97.d06 0 6167 5402781497146840858193884:=
 Page.d06.fit20 0 5 Kq
theorem q5b:q97.d06 0 q97.stop 5402781497146840858193884:=
 rl1
def raa:Page:=⟨37000,12145,198240,17,20,43547495,1336,46683,3495,18,2,1574,646,6167⟩
private theorem rkd:raa.d06 0 6167 6845645857958061892694788:=
 Page.d06.fit20 0 4 Kq
theorem q5e:raa.d06 0 raa.stop 6845645857958061892694788:=
 rkd
end ahk.Geo.ahm.dRh.aAv
end
section
namespace ahk.Geo.ahm.dRh.aAv
def kUP:Page:=⟨88021,28892,450500,3,3,35653921,1336,46683,3495,24,8,3540,2910,14671⟩
private theorem rjz:kUP.d06 0 14671 461773356798182004275346720:=
 Page.d06.fit20 6 5 Kq
theorem quK:kUP.d06 0 kUP.stop 461773356798182004275346720:=
 rjz
def kVy:Page:=⟨88021,28892,437750,6,6,35638921,1336,46683,3495,30,6,3875,3175,14671⟩
private theorem nnw:kVy.d06 0 14671 470929731693332654064261048:=
 Page.d06.fit20 4 4 Kq
theorem nmL:kVy.d06 0 kVy.stop 470929731693332654064261048:=
 nnw
def kVO:Page:=⟨88021,28892,433500,7,7,35633921,1336,46683,3495,32,9,3575,2935,14671⟩
private theorem rhw:kVO.d06 0 14671 466263767976031259337186963:=
 Page.d06.fit20 6 5 Kq
theorem qxp:kVO.d06 0 kVO.stop 466263767976031259337186963:=
 rhw
def qEZ:Page:=⟨88021,28892,323000,15,15,35593921,1336,46683,3495,42,5,2892,1187,14671⟩
private theorem rk8:qEZ.d06 0 14671 299678837772006400470597120:=
 Page.d06.fit20 0 6 Kq
theorem qt7:qEZ.d06 0 qEZ.stop 299678837772006400470597120:=
 rk8
def qFA:Page:=⟨88021,28892,482800,19,20,35568921,1336,46683,3495,64,6,3420,1404,14671⟩
private theorem rkk:qFA.d06 0 14671 414244930682227238262859680:=
 Page.d06.fit20 0 5 Kq
theorem quI:qFA.d06 0 qFA.stop 414244930682227238262859680:=
 rkk
def qSU:Page:=⟨75000,24618,420070,1,1,38010560,1336,46683,3495,17,8,3660,3000,12501⟩
private theorem ri4:qSU.d06 0 12501 246239459650156172427655680:=
 Page.d06.fit20 0x2e7ce940e0000000000006 4 Kq
theorem qKD:qSU.d06 0 qSU.stop 246239459650156172427655680:=
 ri4
def qS1:Page:=⟨75000,24618,380236,4,4,37995560,1336,46683,3495,22,6,3550,2905,12501⟩
private theorem rol:qS1.d06 0 12501 210530481561655859230354680:=
 Page.d06.fit20 4 4 Kq
theorem qKK:qS1.d06 0 qS1.stop 210530481561655859230354680:=
 rol
def qS4:Page:=⟨75000,24618,369372,7,7,37980560,1336,46683,3495,27,9,2860,2352,12501⟩
private theorem rnv:qS4.d06 0 12501 194673502833152933754626112:=
 Page.d06.fit20 6 5 Kq
theorem qKN:qS4.d06 0 qS4.stop 194673502833152933754626112:=
 rnv
def qTw:Page:=⟨75000,24618,318674,13,13,37950560,1336,46683,3495,31,5,2580,2116,12501⟩
private theorem rpq:qTw.d06 0 12501 181056282566827899478945680:=
 Page.d06.fit20 0 5 Kq
theorem qLf:qTw.d06 0 qTw.stop 181056282566827899478945680:=
 rpq
def qTK:Page:=⟨75000,24618,275218,15,16,37935560,1336,46683,3495,36,4,2108,1730,12501⟩
private theorem rjh:qTK.d06 0 12501 139531716090027913630946944:=
 Page.d06.fit20 0 6 Kq
theorem qLt:qTK.d06 0 qTK.stop 139531716090027913630946944:=
 rjh
def q4i:Page:=⟨52000,17068,278695,2,2,40352200,1336,46683,3495,14,6,2160,1768,8667⟩
private theorem riq:q4i.d06 0 8667 32076818268733494707742720:=
 Page.d06.fit20 0x998af485010000000004 5 Kq
theorem qWI:q4i.d06 0 q4i.stop 32076818268733494707742720:=
 riq
def q4l:Page:=⟨52000,17068,261119,5,5,40337200,1336,46683,3495,17,6,1980,1626,8667⟩
private theorem roE:q4l.d06 0 8667 28666572102409530554940816:=
 Page.d06.fit20 0x4020000000000004 5 Kq
theorem qWL:q4l.d06 0 q4l.stop 28666572102409530554940816:=
 roE
def q4p:Page:=⟨52000,17068,253587,9,9,40317200,1336,46683,3495,19,6,1770,1454,8667⟩
private theorem rlX:q4p.d06 0 8667 30144659474734578524614320:=
 Page.d06.fit20 3 5 Kq
theorem qWP:q4p.d06 0 q4p.stop 30144659474734578524614320:=
 rlX
def q4r:Page:=⟨52000,17068,251076,11,11,40307200,1336,46683,3495,19,3,2208,908,8667⟩
private theorem rjk:q4r.d06 0 8667 30379256717594862705450192:=
 Page.d06.fit20 0 4 Kq
theorem qWR:q4r.d06 0 q4r.stop 30379256717594862705450192:=
 rjk
def q4t:Page:=⟨52000,17068,220947,13,14,40292200,1336,46683,3495,22,3,1896,779,8667⟩
private theorem rmO:q4t.d06 0 8667 24738858590642214890027940:=
 Page.d06.fit20 0 5 Kq
theorem qWT:q4t.d06 0 q4t.stop 24738858590642214890027940:=
 rmO
def q4x:Page:=⟨52000,17068,268445,21,24,40242200,1336,46683,3495,40,5,1502,1422,8667⟩
private theorem rpy:q4x.d06 0 8667 27586363219301002947339960:=
 Page.d06.fit20 0 6 Kq
theorem qWX:q4x.d06 0 q4x.stop 27586363219301002947339960:=
 rpy
def q95:Page:=⟨37000,12145,185796,5,6,43617495,1336,46683,3495,12,6,1407,1155,6167⟩
private theorem rgJ:q95.d06 0 6167 5402226948981536164160544:=
 Page.d06.fit20 0x3868000000004 5 Kq
theorem q49:q95.d06 0 q95.stop 5402226948981536164160544:=
 rgJ
def q98:Page:=⟨37000,12145,178650,11,12,43587495,1336,46683,3495,14,2,1826,748,6167⟩
private theorem rk6:q98.d06 0 6167 5583576626422380244996612:=
 Page.d06.fit20 0 4 Kq
theorem q5c:q98.d06 0 q98.stop 5583576626422380244996612:=
 rk6
def q99:Page:=⟨37000,12145,157213,13,16,43567495,1336,46683,3495,15,2,1258,517,6167⟩
private theorem riw:q99.d06 0 6167 4601910179638614663291866:=
 Page.d06.fit20 0 5 Kq
theorem q5d:q99.d06 0 q99.stop 4601910179638614663291866:=
 riw
end ahk.Geo.ahm.dRh.aAv
end
section
namespace ahk.Geo.ahm.dRh.dQA
open baw.avW.Mixed.dQE
open ahk.Geo.ahm.ahl (aaE dQV)
theorem qIX:dQV 88021 28892=443663901883923216 :=Kq
open ahk.Geo.ahm.ahl (hIS)
private theorem t4e:hIS 37000 12145 1930319433 6 6001 6167 26895848189142174214356942 41665636123205151541440243972:=
 hIS.extend (hIS.zero 37000 12145 1930319433 6 6001) 6167 26895848189142174214356942 41665636123205151541440243972 Kq Kq
private theorem t4f:hIS 52000 17068 1977094433 6 3001 8667 107620201538471097557366412 234502671319911861717800741952:=
 hIS.extend (hIS.zero 52000 17068 1977094433 6 3001) 8667 107620201538471097557366412 234502671319911861717800741952 Kq Kq
private theorem t4g:hIS 75000 24618 2019925433 6 901 12501 476728141368039170614984878 1499878373679096069055438483812:=
 hIS.extend (hIS.zero 75000 24618 2019925433 6 901) 12501 476728141368039170614984878 1499878373679096069055438483812 Kq Kq
private theorem nm0:hIS 88021 28892 2091702233 6 1 14671 937861245554259506382045984 3465819887780366809391798131248:=
 hIS.extend (hIS.zero 88021 28892 2091702233 6 1) 14671 937861245554259506382045984 3465819887780366809391798131248 Kq Kq
theorem qDo:aaE 88021 28892 2091702233 493000 6 1 1 14671=458899774170469569836956871980752:=hIS.close nm0 Kq
def b0:a9d:=⟨aAv.kWB,qI2,4817,2091702233,1,900,1165,883,0,760,458899774170469569836956871980752,443663901883923216,542722880476508436098692800⟩
theorem c0:b0.aEg:=⟨qIZ,aAv.qtR.dLS,qDo,qIX,by decide+kernel⟩
theorem nmN:aaE 88021 28892 2091702233 471750 6 1 2 14671=435504402814661188516946596689504:=hIS.close nm0 Kq
def b1:a9d:=⟨aAv.kUC,qI2,4817,2091702233,1,900,1165,883,0,760,435504402814661188516946596689504,443663901883923216,501796879860875059200810208⟩
theorem c1:b1.aEg:=⟨qIZ,aAv.nmH.dLS,nmN,qIX,by decide+kernel⟩
theorem qDx:aaE 88021 28892 2091702233 450500 6 1 3 14671=412109031458852807196936321398256:=hIS.close nm0 Kq
def b2:a9d:=⟨aAv.kUP,qI2,4817,2091702233,1,900,1165,883,0,760,412109031458852807196936321398256,443663901883923216,461773356798182004275346720⟩
theorem c2:b2.aEg:=⟨qIZ,aAv.quK.dLS,qDx,qIX,by decide+kernel⟩
theorem qDH:aaE 88021 28892 2091702233 446250 6 1 4 14671=404657301277466837485420827835008:=hIS.close nm0 Kq
def b3:a9d:=⟨aAv.kU4,qI2,4817,2091702233,1,900,1165,883,0,760,404657301277466837485420827835008,443663901883923216,450583819023665893320985800⟩
theorem c3:b3.aEg:=⟨qIZ,aAv.qvB.dLS,qDH,qIX,by decide+kernel⟩
theorem qDS:aaE 88021 28892 2091702233 442000 6 1 5 14671=397205571096080867773905334271760:=hIS.close nm0 Kq
def b4:a9d:=⟨aAv.kVi,qI2,4817,2091702233,1,900,1165,883,0,760,397205571096080867773905334271760,443663901883923216,463119579254406839218520784⟩
theorem c4:b4.aEg:=⟨qIZ,aAv.qv4.dLS,qDS,qIX,by decide+kernel⟩
theorem nmR:aaE 88021 28892 2091702233 437750 6 1 6 14671=389753840914694898062389840708512:=hIS.close nm0 Kq
def b5:a9d:=⟨aAv.kVy,qI2,4817,2091702233,1,900,1165,883,0,760,389753840914694898062389840708512,443663901883923216,470929731693332654064261048⟩
theorem c5:b5.aEg:=⟨qIZ,aAv.nmL.dLS,nmR,qIX,by decide+kernel⟩
theorem qDZ:aaE 88021 28892 2091702233 433500 6 1 7 14671=382302110733308928350874347145264:=hIS.close nm0 Kq
def b6:a9d:=⟨aAv.kVO,qI2,4817,2091702233,1,900,1165,883,0,760,382302110733308928350874347145264,443663901883923216,466263767976031259337186963⟩
theorem c6:b6.aEg:=⟨qIZ,aAv.qxp.dLS,qDZ,qIX,by decide+kernel⟩
theorem kUv:aaE 88021 28892 2091702233 431375 6 1 8 14671=376843335698725760090420701298016:=hIS.close nm0 Kq
def b7:a9d:=⟨aAv.kV3,qI2,4817,2091702233,1,900,1165,883,0,760,376843335698725760090420701298016,443663901883923216,444775354712670829445699454⟩
theorem c7:b7.aEg:=⟨qIZ,aAv.qxq.dLS,kUv,qIX,by decide+kernel⟩
theorem kWt:aaE 88021 28892 2091702233 429250 6 1 9 14671=371384560664142591829967055450768:=hIS.close nm0 Kq
def b8:a9d:=⟨aAv.kWj,qI2,4817,2091702233,1,900,1165,883,0,760,371384560664142591829967055450768,443663901883923216,475218686664671497159828752⟩
theorem c8:b8.aEg:=⟨qIZ,aAv.qxr.dLS,kWt,qIX,by decide+kernel⟩
theorem nmS:aaE 88021 28892 2091702233 427125 6 1 10 14671=365925785629559423569513409603520:=hIS.close nm0 Kq
def b9:a9d:=⟨aAv.nmY,qI2,4817,2091702233,1,900,1165,883,0,760,365925785629559423569513409603520,443663901883923216,446393191745073082594480544⟩
theorem c9:b9.aEg:=⟨qIZ,aAv.nmM.dLS,nmS,qIX,by decide+kernel⟩
theorem qDp:aaE 88021 28892 2091702233 425000 6 1 11 14671=360467010594976255309059763756272:=hIS.close nm0 Kq
def b10:a9d:=⟨aAv.qEK,qI2,4817,2091702233,1,900,1165,883,0,760,360467010594976255309059763756272,443663901883923216,494049300667392076010197184⟩
theorem c10:b10.aEg:=⟨qIZ,aAv.qtS.dLS,qDp,qIX,by decide+kernel⟩
theorem qDq:aaE 88021 28892 2091702233 399500 6 1 12 14671=333085728945562271086925793033024:=hIS.close nm0 Kq
def b11:a9d:=⟨aAv.qEL,qI2,4817,2091702233,1,900,1165,883,0,760,333085728945562271086925793033024,443663901883923216,462772073771289293734647600⟩
theorem c11:b11.aEg:=⟨qIZ,aAv.qtT.dLS,qDq,qIX,by decide+kernel⟩
theorem qDr:aaE 88021 28892 2091702233 374000 6 1 13 14671=305704447296148286864791822309776:=hIS.close nm0 Kq
def b12:a9d:=⟨aAv.qEM,qI2,4817,2091702233,1,900,1165,883,0,760,305704447296148286864791822309776,443663901883923216,406276945766675847833329720⟩
theorem c12:b12.aEg:=⟨qIZ,aAv.qtU.dLS,qDr,qIX,by decide+kernel⟩
theorem nmO:aaE 88021 28892 2091702233 348500 6 1 14 14671=278323165646734302642657851586528:=hIS.close nm0 Kq
def b13:a9d:=⟨aAv.nmV,qI2,4817,2091702233,1,900,1165,883,0,760,278323165646734302642657851586528,443663901883923216,352969542227136883197972096⟩
theorem c13:b13.aEg:=⟨qIZ,aAv.nmI.dLS,nmO,qIX,by decide+kernel⟩
theorem qDs:aaE 88021 28892 2091702233 323000 6 1 15 14671=250941883997320318420523880863280:=hIS.close nm0 Kq
def b14:a9d:=⟨aAv.qEZ,qI2,4817,2091702233,1,900,1165,883,0,760,250941883997320318420523880863280,443663901883923216,299678837772006400470597120⟩
theorem c14:b14.aEg:=⟨qIZ,aAv.qt7.dLS,qDs,qIX,by decide+kernel⟩
theorem qDt:aaE 88021 28892 2091702233 314500 6 1 16 14671=239504243522328745806884691868032:=hIS.close nm0 Kq
def b15:a9d:=⟨aAv.qFa,qI2,4817,2091702233,1,900,1165,883,0,760,239504243522328745806884691868032,443663901883923216,302500087437095132143237800⟩
theorem c15:b15.aEg:=⟨qIZ,aAv.qui.dLS,qDt,qIX,by decide+kernel⟩
theorem qDu:aaE 88021 28892 2091702233 345600 6 1 17 14671=265205908371285849645974523839184:=hIS.close nm0 Kq
def b16:a9d:=⟨aAv.qFl,qI2,4817,2091702233,1,900,1165,883,0,760,265205908371285849645974523839184,443663901883923216,344260816679184346791704064⟩
theorem c16:b16.aEg:=⟨qIZ,aAv.qut.dLS,qDu,qIX,by decide+kernel⟩
theorem nmP:aaE 88021 28892 2091702233 458500 6 1 18 14671=367624623106581381107115717301536:=hIS.close nm0 Kq
def b17:a9d:=⟨aAv.nmW,qI2,4817,2091702233,1,900,1165,883,0,760,367624623106581381107115717301536,443663901883923216,545252570979362316874727424⟩
theorem c17:b17.aEg:=⟨qIZ,aAv.nmJ.dLS,nmP,qIX,by decide+kernel⟩
theorem qDv:aaE 88021 28892 2091702233 482800 6 1 19 14671=386948831485769520302807636581488:=hIS.close nm0 Kq
def b18:a9d:=⟨aAv.qFA,qI2,4817,2091702233,1,900,1165,883,0,760,386948831485769520302807636581488,443663901883923216,414244930682227238262859680⟩
theorem c18:b18.aEg:=⟨qIZ,aAv.quI.dLS,qDv,qIX,by decide+kernel⟩
theorem qDw:aaE 88021 28892 2091702233 454400 6 1 21 14671=353381932336467816702773934373392:=hIS.close nm0 Kq
def b19:a9d:=⟨aAv.qFB,qI2,4817,2091702233,1,900,1165,883,0,760,353381932336467816702773934373392,443663901883923216,434196190338497703891659904⟩
theorem c19:b19.aEg:=⟨qIZ,aAv.quJ.dLS,qDw,qIX,by decide+kernel⟩
theorem qDy:aaE 88021 28892 2091702233 454400 6 1 23 14671=346450292560907083083990338110896:=hIS.close nm0 Kq
def b20:a9d:=⟨aAv.qFC,qI2,4817,2091702233,1,900,1165,883,0,760,346450292560907083083990338110896,443663901883923216,438020492549306769366974880⟩
theorem c20:b20.aEg:=⟨qIZ,aAv.dFK.dLS,qDy,qIX,by decide+kernel⟩
theorem dGp:Row 1165 1336 883 0 760 1 900 1 24:=
 (Row.extend 10 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single c0) (Row.single c1)) (Row.extend 3 (Row.single c2) (Row.extend 4 (Row.single c3) (Row.single c4)))) (Row.extend 7 (Row.extend 6 (Row.single c5) (Row.single c6)) (Row.extend 8 (Row.single c7) (Row.extend 9 (Row.single c8) (Row.single c9))))) (Row.extend 15 (Row.extend 12 (Row.extend 11 (Row.single c10) (Row.single c11)) (Row.extend 13 (Row.single c12) (Row.extend 14 (Row.single c13) (Row.single c14)))) (Row.extend 18 (Row.extend 16 (Row.single c15) (Row.extend 17 (Row.single c16) (Row.single c17))) (Row.extend 20 (Row.single c18) (Row.extend 22 (Row.single c19) (Row.single c20))))))
theorem qUu:dQV 75000 24618=233863991549338920 :=Kq
theorem qQc:aaE 75000 24618 2019925433 420070 6 901 1 12501=198759311970793118331181259217648:=hIS.close t4g Kq
def b46:a9d:=⟨aAv.qSU,qUy,4105,2019925433,901,3000,1165,883,0,810,198759311970793118331181259217648,233863991549338920,246239459650156172427655680⟩
theorem c46:b46.aEg:=⟨qUv,aAv.qKD.dLS,qQc,qUu,by decide+kernel⟩
theorem qQd:aaE 75000 24618 2019925433 401964 6 901 2 12501=188627793869504305038970904532768:=hIS.close t4g Kq
def b47:a9d:=⟨aAv.qSZ,qUy,4105,2019925433,901,3000,1165,883,0,810,188627793869504305038970904532768,233863991549338920,226393669602701032374737088⟩
theorem c47:b47.aEg:=⟨qUv,aAv.qKI.dLS,qQd,qUu,by decide+kernel⟩
theorem qQe:aaE 75000 24618 2019925433 383857 6 901 3 12501=178495799040074123707589934863010:=hIS.close t4g Kq
def b48:a9d:=⟨aAv.qS0,qUy,4105,2019925433,901,3000,1165,883,0,810,178495799040074123707589934863010,233863991549338920,208428789092529623525803104⟩
theorem c48:b48.aEg:=⟨qUv,aAv.qKJ.dLS,qQe,qUu,by decide+kernel⟩
theorem qQf:aaE 75000 24618 2019925433 380236 6 901 4 12501=175269688066501357801737636135960:=hIS.close t4g Kq
def b49:a9d:=⟨aAv.qS1,qUy,4105,2019925433,901,3000,1165,883,0,810,175269688066501357801737636135960,233863991549338920,210530481561655859230354680⟩
theorem c49:b49.aEg:=⟨qUv,aAv.qKK.dLS,qQf,qUu,by decide+kernel⟩
theorem qQg:aaE 75000 24618 2019925433 376615 6 901 5 12501=172043577092928591895885337408910:=hIS.close t4g Kq
def b50:a9d:=⟨aAv.qS2,qUy,4105,2019925433,901,3000,1165,883,0,810,172043577092928591895885337408910,233863991549338920,189282245172814710612981216⟩
theorem c50:b50.aEg:=⟨qUv,aAv.qKL.dLS,qQg,qUu,by decide+kernel⟩
theorem qQh:aaE 75000 24618 2019925433 372994 6 901 6 12501=168817466119355825990033038681860:=hIS.close t4g Kq
def b51:a9d:=⟨aAv.qS3,qUy,4105,2019925433,901,3000,1165,883,0,810,168817466119355825990033038681860,233863991549338920,197722475474324790311110896⟩
theorem c51:b51.aEg:=⟨qUv,aAv.qKM.dLS,qQh,qUu,by decide+kernel⟩
theorem qQi:aaE 75000 24618 2019925433 369372 6 901 7 12501=165590878417641692045010124969932:=hIS.close t4g Kq
def b52:a9d:=⟨aAv.qS4,qUy,4105,2019925433,901,3000,1165,883,0,810,165590878417641692045010124969932,233863991549338920,194673502833152933754626112⟩
theorem c52:b52.aEg:=⟨qUv,aAv.qKN.dLS,qQi,qUu,by decide+kernel⟩
theorem qQj:aaE 75000 24618 2019925433 367561 6 901 8 12501=163227645379945077037970948872062:=hIS.close t4g Kq
def b53:a9d:=⟨aAv.qS5,qUy,4105,2019925433,901,3000,1165,883,0,810,163227645379945077037970948872062,233863991549338920,201520613547047516231793798⟩
theorem c53:b53.aEg:=⟨qUv,aAv.qKO.dLS,qQj,qUu,by decide+kernel⟩
theorem qQk:aaE 75000 24618 2019925433 365751 6 901 9 12501=160864889070389830070102387759070:=hIS.close t4g Kq
def b54:a9d:=⟨aAv.qS6,qUy,4105,2019925433,901,3000,1165,883,0,810,160864889070389830070102387759070,233863991549338920,207315431233330925701079388⟩
theorem c54:b54.aEg:=⟨qUv,aAv.qKP.dLS,qQk,qUu,by decide+kernel⟩
theorem qQl:aaE 75000 24618 2019925433 363940 6 901 10 12501=158501656032693215063063211661200:=hIS.close t4g Kq
def b55:a9d:=⟨aAv.qS7,qUy,4105,2019925433,901,3000,1165,883,0,810,158501656032693215063063211661200,233863991549338920,197704373270378617025338496⟩
theorem c55:b55.aEg:=⟨qUv,aAv.qKQ.dLS,qQl,qUu,by decide+kernel⟩
theorem qQm:aaE 75000 24618 2019925433 362130 6 901 11 12501=156138899723137968095194650548208:=hIS.close t4g Kq
def b56:a9d:=⟨aAv.qTa,qUy,4105,2019925433,901,3000,1165,883,0,810,156138899723137968095194650548208,233863991549338920,212732695344659369405488800⟩
theorem c56:b56.aEg:=⟨qUv,aAv.qKT.dLS,qQm,qUu,by decide+kernel⟩
theorem qQn:aaE 75000 24618 2019925433 340402 6 901 12 12501=144280672293814116927016820635212:=hIS.close t4g Kq
def b57:a9d:=⟨aAv.qTl,qUy,4105,2019925433,901,3000,1165,883,0,810,144280672293814116927016820635212,233863991549338920,190481993254636130409035328⟩
theorem c57:b57.aEg:=⟨qUv,aAv.qK4.dLS,qQn,qUu,by decide+kernel⟩
theorem qQo:aaE 75000 24618 2019925433 318674 6 901 13 12501=132422444864490265758838990722216:=hIS.close t4g Kq
def b58:a9d:=⟨aAv.qTw,qUy,4105,2019925433,901,3000,1165,883,0,810,132422444864490265758838990722216,233863991549338920,181056282566827899478945680⟩
theorem c58:b58.aEg:=⟨qUv,aAv.qLf.dLS,qQo,qUu,by decide+kernel⟩
theorem qQp:aaE 75000 24618 2019925433 296946 6 901 14 12501=120564217435166414590661160809220:=hIS.close t4g Kq
def b59:a9d:=⟨aAv.qTH,qUy,4105,2019925433,901,3000,1165,883,0,810,120564217435166414590661160809220,233863991549338920,153663958242637036711599936⟩
theorem c59:b59.aEg:=⟨qUv,aAv.qLq.dLS,qQp,qUu,by decide+kernel⟩
theorem qQq:aaE 75000 24618 2019925433 275218 6 901 15 12501=108705990005842563422483330896224:=hIS.close t4g Kq
def b60:a9d:=⟨aAv.qTK,qUy,4105,2019925433,901,3000,1165,883,0,810,108705990005842563422483330896224,233863991549338920,139531716090027913630946944⟩
theorem c60:b60.aEg:=⟨qUv,aAv.qLt.dLS,qQq,qUu,by decide+kernel⟩
theorem qQr:aaE 75000 24618 2019925433 294475 6 901 17 12501=114886587076808701592905217724246:=hIS.close t4g Kq
def b61:a9d:=⟨aAv.qTL,qUy,4105,2019925433,901,3000,1165,883,0,810,114886587076808701592905217724246,233863991549338920,148883351686532070031337135⟩
theorem c61:b61.aEg:=⟨qUv,aAv.qLu.dLS,qQr,qUu,by decide+kernel⟩
theorem qQs:aaE 75000 24618 2019925433 411380 6 901 19 12501=167618733696081128695539147919212:=hIS.close t4g Kq
def b62:a9d:=⟨aAv.qTM,qUy,4105,2019925433,901,3000,1165,883,0,810,167618733696081128695539147919212,233863991549338920,184140693746565196425670140⟩
theorem c62:b62.aEg:=⟨qUv,aAv.qLv.dLS,qQs,qUu,by decide+kernel⟩
theorem qQt:aaE 75000 24618 2019925433 387180 6 901 21 12501=153082155927616388628545636903988:=hIS.close t4g Kq
def b63:a9d:=⟨aAv.qTN,qUy,4105,2019925433,901,3000,1165,883,0,810,153082155927616388628545636903988,233863991549338920,167417411354794590055819200⟩
theorem c63:b63.aEg:=⟨qUv,aAv.qLw.dLS,qQt,qUu,by decide+kernel⟩
theorem t4j:Row 1165 1336 883 0 810 901 3000 1 24:=
 (Row.extend 9 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c46) (Row.single c47)) (Row.extend 3 (Row.single c48) (Row.single c49))) (Row.extend 6 (Row.extend 5 (Row.single c50) (Row.single c51)) (Row.extend 7 (Row.single c52) (Row.extend 8 (Row.single c53) (Row.single c54))))) (Row.extend 13 (Row.extend 11 (Row.extend 10 (Row.single c55) (Row.single c56)) (Row.extend 12 (Row.single c57) (Row.single c58))) (Row.extend 16 (Row.extend 14 (Row.single c59) (Row.single c60)) (Row.extend 18 (Row.single c61) (Row.extend 20 (Row.single c62) (Row.single c63))))))
theorem q40:dQV 52000 17068=54041066286024870 :=Kq
theorem q1n:aaE 52000 17068 1977094433 291249 6 3001 1 8667=31109773406558256830767609386636:=hIS.close t4f Kq
def b80:a9d:=⟨aAv.q4h,q44,2845,1977094433,3001,6000,1165,883,0,860,31109773406558256830767609386636,54041066286024870,39127456048444393311665964⟩
theorem c80:b80.aEg:=⟨q41,aAv.qWH.dLS,q1n,q40,by decide+kernel⟩
theorem q1o:aaE 52000 17068 1977094433 278695 6 3001 2 8667=29524206725124378810314630708436:=hIS.close t4f Kq
def b81:a9d:=⟨aAv.q4i,q44,2845,1977094433,3001,6000,1165,883,0,860,29524206725124378810314630708436,54041066286024870,32076818268733494707742720⟩
theorem c81:b81.aEg:=⟨q41,aAv.qWI.dLS,q1o,q40,by decide+kernel⟩
theorem q1p:aaE 52000 17068 1977094433 266141 6 3001 3 8667=27938640043690500789861652030236:=hIS.close t4f Kq
def b82:a9d:=⟨aAv.q4j,q44,2845,1977094433,3001,6000,1165,883,0,860,27938640043690500789861652030236,54041066286024870,32055696288007821397559400⟩
theorem c82:b82.aEg:=⟨q41,aAv.qWJ.dLS,q1p,q40,by decide+kernel⟩
theorem q1q:aaE 52000 17068 1977094433 263630 6 3001 4 8667=27433903046307488002177304227752:=hIS.close t4f Kq
def b83:a9d:=⟨aAv.q4k,q44,2845,1977094433,3001,6000,1165,883,0,860,27433903046307488002177304227752,54041066286024870,31503399264878467124031840⟩
theorem c83:b83.aEg:=⟨q41,aAv.qWK.dLS,q1q,q40,by decide+kernel⟩
theorem q1r:aaE 52000 17068 1977094433 261119 6 3001 5 8667=26929166048924475214492956425268:=hIS.close t4f Kq
def b84:a9d:=⟨aAv.q4l,q44,2845,1977094433,3001,6000,1165,883,0,860,26929166048924475214492956425268,54041066286024870,28666572102409530554940816⟩
theorem c84:b84.aEg:=⟨q41,aAv.qWL.dLS,q1r,q40,by decide+kernel⟩
theorem q1s:aaE 52000 17068 1977094433 258609 6 3001 6 8667=26424536671743000897906165989196:=hIS.close t4f Kq
def b85:a9d:=⟨aAv.q4m,q44,2845,1977094433,3001,6000,1165,883,0,860,26424536671743000897906165989196,54041066286024870,31257514622120601655551672⟩
theorem c85:b85.aEg:=⟨q41,aAv.qWM.dLS,q1s,q40,by decide+kernel⟩
theorem q1t:aaE 52000 17068 1977094433 256098 6 3001 7 8667=25919799674359988110221818186712:=hIS.close t4f Kq
def b86:a9d:=⟨aAv.q4n,q44,2845,1977094433,3001,6000,1165,883,0,860,25919799674359988110221818186712,54041066286024870,31295102828526520915449600⟩
theorem c86:b86.aEg:=⟨q41,aAv.qWN.dLS,q1t,q40,by decide+kernel⟩
theorem q1u:aaE 52000 17068 1977094433 254843 6 3001 8 8667=25550233650109295021069522597700:=hIS.close t4f Kq
def b87:a9d:=⟨aAv.q4o,q44,2845,1977094433,3001,6000,1165,883,0,860,25550233650109295021069522597700,54041066286024870,29971320329196665576309700⟩
theorem c87:b87.aEg:=⟨q41,aAv.qWO.dLS,q1u,q40,by decide+kernel⟩
theorem q1v:aaE 52000 17068 1977094433 253587 6 3001 9 8667=25180560005657063460819669642276:=hIS.close t4f Kq
def b88:a9d:=⟨aAv.q4p,q44,2845,1977094433,3001,6000,1165,883,0,860,25180560005657063460819669642276,54041066286024870,30144659474734578524614320⟩
theorem c88:b88.aEg:=⟨q41,aAv.qWP.dLS,q1v,q40,by decide+kernel⟩
theorem q1w:aaE 52000 17068 1977094433 252332 6 3001 10 8667=24810993981406370371667374053264:=hIS.close t4f Kq
def b89:a9d:=⟨aAv.q4q,q44,2845,1977094433,3001,6000,1165,883,0,860,24810993981406370371667374053264,54041066286024870,31828947391047608256828672⟩
theorem c89:b89.aEg:=⟨q41,aAv.qWQ.dLS,q1w,q40,by decide+kernel⟩
theorem q1x:aaE 52000 17068 1977094433 251076 6 3001 11 8667=24441320336954138811417521097840:=hIS.close t4f Kq
def b90:a9d:=⟨aAv.q4r,q44,2845,1977094433,3001,6000,1165,883,0,860,24441320336954138811417521097840,54041066286024870,30379256717594862705450192⟩
theorem c90:b90.aEg:=⟨q41,aAv.qWR.dLS,q1x,q40,by decide+kernel⟩
theorem q1y:aaE 52000 17068 1977094433 236012 6 3001 12 8667=22585626949658698336095552725520:=hIS.close t4f Kq
def b91:a9d:=⟨aAv.q4s,q44,2845,1977094433,3001,6000,1165,883,0,860,22585626949658698336095552725520,54041066286024870,27908078744001876227991936⟩
theorem c91:b91.aEg:=⟨q41,aAv.qWS.dLS,q1y,q40,by decide+kernel⟩
theorem q1z:aaE 52000 17068 1977094433 220947 6 3001 13 8667=20729825942161719389676026986788:=hIS.close t4f Kq
def b92:a9d:=⟨aAv.q4t,q44,2845,1977094433,3001,6000,1165,883,0,860,20729825942161719389676026986788,54041066286024870,24738858590642214890027940⟩
theorem c92:b92.aEg:=⟨q41,aAv.qWT.dLS,q1z,q40,by decide+kernel⟩
theorem q1A:aaE 52000 17068 1977094433 190818 6 3001 15 8667=17018331547369299967934532875736:=hIS.close t4f Kq
def b93:a9d:=⟨aAv.q4u,q44,2845,1977094433,3001,6000,1165,883,0,860,17018331547369299967934532875736,54041066286024870,19941204110678703852064512⟩
theorem c93:b93.aEg:=⟨q41,aAv.qWU.dLS,q1A,q40,by decide+kernel⟩
theorem q1B:aaE 52000 17068 1977094433 204170 6 3001 17 8667=17986271135671142339084887724856:=hIS.close t4f Kq
def b94:a9d:=⟨aAv.q4v,q44,2845,1977094433,3001,6000,1165,883,0,860,17986271135671142339084887724856,54041066286024870,24636237943151647853933056⟩
theorem c94:b94.aEg:=⟨q41,aAv.qWV.dLS,q1B,q40,by decide+kernel⟩
theorem q1C:aaE 52000 17068 1977094433 285223 6 3001 19 8667=26240205988329016485966506032788:=hIS.close t4f Kq
def b95:a9d:=⟨aAv.q4w,q44,2845,1977094433,3001,6000,1165,883,0,860,26240205988329016485966506032788,54041066286024870,28252525746249790937229600⟩
theorem c95:b95.aEg:=⟨q41,aAv.qWW.dLS,q1C,q40,by decide+kernel⟩
theorem q1D:aaE 52000 17068 1977094433 268445 6 3001 21 8667=23965548904276724687713410888348:=hIS.close t4f Kq
def b96:a9d:=⟨aAv.q4x,q44,2845,1977094433,3001,6000,1165,883,0,860,23965548904276724687713410888348,54041066286024870,27586363219301002947339960⟩
theorem c96:b96.aEg:=⟨q41,aAv.qWX.dLS,q1D,q40,by decide+kernel⟩
theorem t4h:Row 1165 1336 883 0 860 3001 6000 1 24:=
 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c80) (Row.single c81)) (Row.extend 3 (Row.single c82) (Row.single c83))) (Row.extend 6 (Row.extend 5 (Row.single c84) (Row.single c85)) (Row.extend 7 (Row.single c86) (Row.single c87)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c88) (Row.single c89)) (Row.extend 11 (Row.single c90) (Row.single c91))) (Row.extend 16 (Row.extend 14 (Row.single c92) (Row.single c93)) (Row.extend 18 (Row.single c94) (Row.extend 20 (Row.single c95) (Row.single c96))))))
theorem rbR:dQV 37000 12145=13854749722921008 :=Kq
theorem q9t:aaE 37000 12145 1930319433 207234 6 6001 1 6167=5532068567505484179596606274456:=hIS.close t4e Kq
def q6z:a9d:=⟨aAv.q93,rbU,2025,1930319433,6001,11000,1165,883,0,930,5532068567505484179596606274456,13854749722921008,6112851544686724192566834⟩
theorem q71:q6z.aEg:=⟨rbS,aAv.q47.dLS,q9t,rbR,by decide+kernel⟩
theorem q9u:aaE 37000 12145 1930319433 189370 6 6001 3 6167=4968269863208238076348453374624:=hIS.close t4e Kq
def q6A:a9d:=⟨aAv.q94,rbU,2025,1930319433,6001,11000,1165,883,0,930,4968269863208238076348453374624,13854749722921008,5573702343215479254191250⟩
theorem q72:q6A.aEg:=⟨rbS,aAv.q48.dLS,q9u,rbR,by decide+kernel⟩
theorem q9v:aaE 37000 12145 1930319433 185796 6 6001 5 6167=4788812829533833642623461175972:=hIS.close t4e Kq
def q6B:a9d:=⟨aAv.q95,rbU,2025,1930319433,6001,11000,1165,883,0,930,4788812829533833642623461175972,13854749722921008,5402226948981536164160544⟩
theorem q73:q6B.aEg:=⟨rbS,aAv.q49.dLS,q9v,rbR,by decide+kernel⟩
theorem q9w:aaE 37000 12145 1930319433 182224 6 6001 7 6167=4609409587555807493246897691204:=hIS.close t4e Kq
def q6C:a9d:=⟨aAv.q96,rbU,2025,1930319433,6001,11000,1165,883,0,930,4609409587555807493246897691204,13854749722921008,5473249867863199266862248⟩
theorem q74:q6C.aEg:=⟨rbS,aAv.q5a.dLS,q9w,rbR,by decide+kernel⟩
theorem q9x:aaE 37000 12145 1930319433 180437 6 6001 9 6167=4478015434595400124842961347906:=hIS.close t4e Kq
def q6D:a9d:=⟨aAv.q97,rbU,2025,1930319433,6001,11000,1165,883,0,930,4478015434595400124842961347906,13854749722921008,5402781497146840858193884⟩
theorem q75:q6D.aEg:=⟨rbS,aAv.q5b.dLS,q9x,rbR,by decide+kernel⟩
theorem q9y:aaE 37000 12145 1930319433 178650 6 6001 11 6167=4346621281634992756439025004608:=hIS.close t4e Kq
def q6E:a9d:=⟨aAv.q98,rbU,2025,1930319433,6001,11000,1165,883,0,930,4346621281634992756439025004608,13854749722921008,5583576626422380244996612⟩
theorem q76:q6E.aEg:=⟨rbS,aAv.q5c.dLS,q9y,rbR,by decide+kernel⟩
theorem q9z:aaE 37000 12145 1930319433 157213 6 6001 13 6167=3686723711757941664722974751010:=hIS.close t4e Kq
def q6F:a9d:=⟨aAv.q99,rbU,2025,1930319433,6001,11000,1165,883,0,930,3686723711757941664722974751010,13854749722921008,4601910179638614663291866⟩
theorem q77:q6F.aEg:=⟨rbS,aAv.q5d.dLS,q9z,rbR,by decide+kernel⟩
theorem q9A:aaE 37000 12145 1930319433 198240 6 6001 17 6167=4623517130921057040049636034556:=hIS.close t4e Kq
def q6G:a9d:=⟨aAv.raa,rbU,2025,1930319433,6001,11000,1165,883,0,930,4623517130921057040049636034556,13854749722921008,6845645857958061892694788⟩
theorem q78:q6G.aEg:=⟨rbS,aAv.q5e.dLS,q9A,rbR,by decide+kernel⟩
theorem q9B:aaE 37000 12145 1930319433 191008 6 6001 21 6167=4262343812324360229965645654124:=hIS.close t4e Kq
def q6H:a9d:=⟨aAv.rab,rbU,2025,1930319433,6001,11000,1165,883,0,930,4262343812324360229965645654124,13854749722921008,4589443622427668934938912⟩
theorem q79:q6H.aEg:=⟨rbS,aAv.q5f.dLS,q9B,rbR,by decide+kernel⟩
theorem t4i:Row 1165 1336 883 0 930 6001 11000 1 24:=
 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single q71) (Row.single q72)) (Row.extend 6 (Row.single q73) (Row.single q74))) (Row.extend 12 (Row.extend 10 (Row.single q75) (Row.single q76)) (Row.extend 16 (Row.single q77) (Row.extend 20 (Row.single q78) (Row.single q79)))))
theorem aTI:dQD 1165 1336 883 0:=⟨dGp,t4j,t4h,t4i⟩
end ahk.Geo.ahm.dRh.dQA
end
section
namespace ahk.Geo.ahm.ahl.dQA
theorem aTI:kDB:=
 ⟨⟨kDD,kDI,kDN,kDS⟩,
  ⟨kDE,kDJ,kDO,kDT⟩,
  ⟨kDF,kDK,kDP,kDU⟩,
  ⟨kDG,kDL,kDQ,kDV⟩,
  ⟨kDH,kDM,kDR,kDW⟩⟩
end ahk.Geo.ahm.ahl.dQA
noncomputable section
namespace ahk.Geo.ahm.ahl
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift dQA
open scoped Classical
variable{g:a5j}{s:K}{U₀:Finset K}{h:ℕ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
/-- One motion index supplies both degree bounds. The sextic estimate is
only needed in the first height interval at the larger motion indices. -/
theorem kDX(hl:1248≤h)(hu:h≤5588)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h):
  ∃m≤h,kDC g s U₀ h m ∧
   (h≤1336→883≤ m→dRh.dQA.dRg g s U₀ h m) ∧
   ∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→dQC g s U₀ h τ C:=by
 obtain⟨m,hm,h5,lift⟩:=aTI.refined hl hu ch agree he
 exact⟨m,hm,h5,fun ht hs=>dRh.dQA.aTI.components hl ht hm hs ch agree he lift,lift⟩
/-- Price every light quintic in one chord, with the same motion index and price schedule. -/
theorem kDY(hl:1248≤h)(hu:h≤5588)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h):
  ∃m≤h,kDA g s U₀ h m ∧
   ∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→dQC g s U₀ h τ C:=by
 obtain⟨m,hm,h5,_,lift⟩:=kDX hl hu ch agree he
 exact⟨m,hm,h5.bld,lift⟩
end ahk.Geo.ahm.ahl
end
end
end
section
set_option backward.isDefEq.respectTransparency false
section
namespace ahk.Geo.ahm.ahl.aAv.Low
def qFH:Page:=⟨88021,28892,580000,1,1,36839341,1336,48359,2841,29,6,1367,1121,17605⟩
private theorem rn0:qFH.d06 0 17605 350356770763895032719674730:=
 Page.d06.fit20 0 13 Kq
theorem quP:qFH.d06 0 qFH.stop 350356770763895032719674730:=
 rn0
def qFI:Page:=⟨88021,28892,555000,2,2,36836441,1336,48359,2841,32,5,1290,1058,17605⟩
private theorem roV:qFI.d06 0 17605 303406265364452421743156000:=
 Page.d06.fit20 0 14 Kq
theorem quQ:qFI.d06 0 qFI.stop 303406265364452421743156000:=
 roV
def qFJ:Page:=⟨88021,28892,530000,3,3,36833541,1336,48359,2841,34,6,1186,973,17605⟩
private theorem rkt:qFJ.d06 0 17605 274929537211617654304258872:=
 Page.d06.fit20 0 15 Kq
theorem quR:qFJ.d06 0 qFJ.stop 274929537211617654304258872:=
 rkt
def qFK:Page:=⟨88021,28892,525000,4,4,36830641,1336,48359,2841,36,7,1328,1089,17605⟩
private theorem rlq:qFK.d06 0 17605 277218321150149210153288512:=
 Page.d06.fit20 0 14 Kq
theorem quS:qFK.d06 0 qFK.stop 277218321150149210153288512:=
 rlq
def qFM:Page:=⟨88021,28892,520000,5,5,36827741,1336,48359,2841,39,6,1406,1152,17605⟩
private theorem riJ:qFM.d06 0 17605 261829204724793744741931248:=
 Page.d06.fit20 0 13 Kq
theorem quU:qFM.d06 0 qFM.stop 261829204724793744741931248:=
 riJ
def qFN:Page:=⟨88021,28892,515000,6,6,36824841,1336,48359,2841,42,7,1367,1121,17605⟩
private theorem rfh:qFN.d06 0 17605 249557243449587706008866476:=
 Page.d06.fit20 0 13 Kq
theorem quV:qFN.d06 0 qFN.stop 249557243449587706008866476:=
 rfh
def qFO:Page:=⟨88021,28892,510000,7,7,36821941,1336,48359,2841,44,6,1444,1185,17605⟩
private theorem rf2:qFO.d06 0 17605 242852053698980081782991640:=
 Page.d06.fit20 0 13 Kq
theorem quW:qFO.d06 0 qFO.stop 242852053698980081782991640:=
 rf2
def qFP:Page:=⟨88021,28892,507500,8,8,36819041,1336,48359,2841,44,6,1444,1185,17605⟩
private theorem rn1:qFP.d06 0 17605 252980230497212561780451072:=
 Page.d06.fit20 0 13 Kq
theorem quX:qFP.d06 0 qFP.stop 252980230497212561780451072:=
 rn1
def qFQ:Page:=⟨88021,28892,505000,9,9,36816141,1336,48359,2841,44,6,1444,1185,17605⟩
private theorem roW:qFQ.d06 0 17605 263346396602395461164266944:=
 Page.d06.fit20 0 13 Kq
theorem quY:qFQ.d06 0 qFQ.stop 263346396602395461164266944:=
 roW
def qFR:Page:=⟨88021,28892,502500,10,10,36813241,1336,48359,2841,44,9,1926,790,17605⟩
private theorem riK:qFR.d06 0 17605 287016720982334805564687168:=
 Page.d06.fit20 0 10 Kq
theorem quZ:qFR.d06 0 qFR.stop 287016720982334805564687168:=
 riK
def qFS:Page:=⟨88021,28892,500000,11,11,36810341,1336,48359,2841,44,10,1823,747,17605⟩
private theorem roX:qFS.d06 0 17605 297538723103296874410908770:=
 Page.d06.fit20 0 10 Kq
theorem qu0:qFS.d06 0 qFS.stop 297538723103296874410908770:=
 roX
def qFT:Page:=⟨88021,28892,470000,12,12,36807441,1336,48359,2841,47,9,1978,811,17605⟩
private theorem rfi:qFT.d06 0 17605 263806400598183464940347472:=
 Page.d06.fit20 0 9 Kq
theorem qu1:qFT.d06 0 qFT.stop 263806400598183464940347472:=
 rfi
def qFU:Page:=⟨88021,28892,440000,13,13,36804541,1336,48359,2841,50,10,1926,790,17605⟩
private theorem rg4:qFU.d06 0 17605 232385855679398260634268960:=
 Page.d06.fit20 0 10 Kq
theorem qu2:qFU.d06 0 qFU.stop 232385855679398260634268960:=
 rg4
def qFV:Page:=⟨88021,28892,410000,14,14,36801641,1336,48359,2841,54,10,1978,811,17605⟩
private theorem rg5:qFV.d06 0 17605 198691913345371804709480820:=
 Page.d06.fit20 0 9 Kq
theorem qu3:qFV.d06 0 qFV.stop 198691913345371804709480820:=
 rg5
def qFX:Page:=⟨88021,28892,380000,15,15,36798741,1336,48359,2841,57,10,2029,832,17605⟩
private theorem rlr:qFX.d06 0 17605 174454720756508095928044520:=
 Page.d06.fit20 0 9 Kq
theorem qu5:qFX.d06 0 qFX.stop 174454720756508095928044520:=
 rlr
def qFY:Page:=⟨88021,28892,370000,16,16,36795841,1336,48359,2841,59,16,1674,686,17605⟩
private theorem rm4:qFY.d06 0 17605 172457753407278766146754560:=
 Page.d06.fit20 0 11 Kq
theorem qu6:qFY.d06 0 qFY.stop 172457753407278766146754560:=
 rm4
def qFZ:Page:=⟨88021,28892,360000,17,17,36792941,1336,48359,2841,61,16,1743,714,17605⟩
private theorem rf3:qFZ.d06 0 17605 168413428295345480866034976:=
 Page.d06.fit20 0 11 Kq
theorem qu7:qFZ.d06 0 qFZ.stop 168413428295345480866034976:=
 rf3
def qF0:Page:=⟨88021,28892,350000,18,18,36790041,1336,48359,2841,63,16,1812,891,17605⟩
private theorem rn2:qF0.d06 0 17605 168313478180748670597438080:=
 Page.d06.fit20 0 10 Kq
theorem qu8:qF0.d06 0 qF0.stop 168313478180748670597438080:=
 rn2
def qF1:Page:=⟨88021,28892,340000,19,20,36784241,1336,48359,2841,65,16,1617,795,17605⟩
private theorem rf4:qF1.d06 0 17605 166329647704932435231387264:=
 Page.d06.fit20 0 11 Kq
theorem qu9:qF1.d06 0 qF1.stop 166329647704932435231387264:=
 rf4
def qF2:Page:=⟨88021,28892,320000,21,22,36778441,1336,48359,2841,69,16,1686,1119,15239⟩
private theorem rjx:qF2.d06 0 15239 165556153668631348541949888:=
 Page.d06.fit20 0 10 Kq
theorem qva:qF2.d06 0 qF2.stop 165556153668631348541949888:=
 rjx
def qF3:Page:=⟨88021,28892,320000,23,24,36772641,1336,48359,2841,72,16,1703,1591,13914⟩
private theorem rl9:qF3.d06 0 13914 184901064305613158048172992:=
 Page.d06.fit20 0 9 Kq
theorem qvb:qF3.d06 0 qF3.stop 184901064305613158048172992:=
 rl9
def qF4:Page:=⟨88021,28892,320000,25,28,36761041,1336,48359,2841,76,16,1400,1422,12800⟩
private theorem rls:qF4.d06 0 12800 194236789164147022304358400:=
 Page.d06.fit20 0 10 Kq
theorem qvc:qF4.d06 0 qF4.stop 194236789164147022304358400:=
 rls
def qF5:Page:=⟨88021,28892,320000,29,32,36749441,1336,48359,2841,82,16,1437,1881,11035⟩
private theorem rn3:qF5.d06 0 11035 221824007199927564371240448:=
 Page.d06.fit20 0 8 Kq
theorem qvd:qF5.d06 0 qF5.stop 221824007199927564371240448:=
 rn3
def qF6:Page:=⟨88021,28892,322500,33,36,36737841,1336,48359,2841,84,16,1426,2107,9773⟩
private theorem rm5:qF6.d06 0 9773 266094031059164039689214976:=
 Page.d06.fit20 0 7 Kq
theorem qve:qF6.d06 0 qF6.stop 266094031059164039689214976:=
 rm5
def qF8:Page:=⟨88021,28892,325833,37,40,36726241,1336,48359,2841,89,16,1353,2219,8807⟩
private theorem rlt:qF8.d06 0 8807 285972563538886345711011200:=
 Page.d06.fit20 0 7 Kq
theorem qvg:qF8.d06 0 qF8.stop 285972563538886345711011200:=
 rlt
def qF9:Page:=⟨88021,28892,329167,41,44,36714641,1336,48359,2841,94,24,1078,1937,8029⟩
private theorem rm6:qF9.d06 0 8029 302575232654398526646198648:=
 Page.d06.fit20 0 8 Kq
theorem qvh:qF9.d06 0 qF9.stop 302575232654398526646198648:=
 rm6
def qGa:Page:=⟨88021,28892,350625,45,48,36703041,1336,48359,2841,101,24,1046,1937,7792⟩
private theorem riL:qGa.d06 0 7792 315648731028786954218151888:=
 Page.d06.fit20 0 8 Kq
theorem qvi:qGa.d06 0 qGa.stop 315648731028786954218151888:=
 riL
def qGb:Page:=⟨88021,28892,378125,49,52,36691441,1336,48359,2841,108,24,1006,1881,7717⟩
private theorem rf5:qGb.d06 0 7717 327668933324331577179817704:=
 Page.d06.fit20 0 8 Kq
theorem qvj:qGb.d06 0 qGb.stop 327668933324331577179817704:=
 rf5
def qGc:Page:=⟨88021,28892,388000,53,56,36679841,1336,48359,2841,112,24,930,1834,7321⟩
private theorem rm7:qGc.d06 0 7321 344443367170596248015244672:=
 Page.d06.fit20 0 8 Kq
theorem qvk:qGc.d06 0 qGc.stop 344443367170596248015244672:=
 rm7
def qGd:Page:=⟨88021,28892,392000,57,60,36668241,1336,48359,2841,114,16,994,2088,6878⟩
private theorem rjy:qGd.d06 0 6878 367407294631083173957944320:=
 Page.d06.fit20 0 7 Kq
theorem qvl:qGd.d06 0 qGd.stop 367407294631083173957944320:=
 rjy
def qGe:Page:=⟨88021,28892,398750,61,64,36656641,1336,48359,2841,116,24,754,1664,6537⟩
private theorem rfj:qGe.d06 0 6537 387919829762074424574849024:=
 Page.d06.fit20 0 9 Kq
theorem qvm:qGe.d06 0 qGe.stop 387919829762074424574849024:=
 rfj
def qGf:Page:=⟨88021,28892,413750,65,66,36650841,1336,48359,2841,120,16,920,2088,6366⟩
private theorem rg6:qGf.d06 0 6366 398726672116462408797060096:=
 Page.d06.fit20 0 7 Kq
theorem qvn:qGf.d06 0 qGf.stop 398726672116462408797060096:=
 rg6
def qGg:Page:=⟨88021,28892,421250,67,68,36645041,1336,48359,2841,123,24,761,1749,6288⟩
private theorem rma:qGg.d06 0 6288 400014883132112234338650144:=
 Page.d06.fit20 0 9 Kq
theorem qvo:qGg.d06 0 qGg.stop 400014883132112234338650144:=
 rma
def qGh:Page:=⟨88021,28892,428750,69,70,36639241,1336,48359,2841,125,24,719,1671,6214⟩
private theorem roY:qGh.d06 0 6214 403597553669885496538754784:=
 Page.d06.fit20 0 9 Kq
theorem qvp:qGh.d06 0 qGh.stop 403597553669885496538754784:=
 roY
def qGj:Page:=⟨88021,28892,436250,71,71,36636341,1336,48359,2841,127,24,727,1707,6145⟩
private theorem rkv:qGj.d06 0 6145 406597047325654182893071704:=
 Page.d06.fit20 0 9 Kq
theorem qvr:qGj.d06 0 qGj.stop 406597047325654182893071704:=
 rkv
def qGk:Page:=⟨88021,28892,440000,72,72,36633441,1336,48359,2841,128,24,707,1671,6112⟩
private theorem rmb:qGk.d06 0 6112 408471910563047030134151040:=
 Page.d06.fit20 0 9 Kq
theorem qvs:qGk.d06 0 qGk.stop 408471910563047030134151040:=
 rmb
def qGl:Page:=⟨88021,28892,442692,73,73,36630541,1336,48359,2841,129,24,703,1671,6065⟩
private theorem riN:qGl.d06 0 6065 413237844448476441983309952:=
 Page.d06.fit20 0 9 Kq
theorem qvt:qGl.d06 0 qGl.stop 413237844448476441983309952:=
 riN
def qGm:Page:=⟨88021,28892,445385,74,74,36627641,1336,48359,2841,130,16,780,1875,6019⟩
private theorem rfk:qGm.d06 0 6019 407942100683170803260550000:=
 Page.d06.fit20 0 8 Kq
theorem qvu:qGm.d06 0 qGm.stop 407942100683170803260550000:=
 rfk
def qGn:Page:=⟨88021,28892,448077,75,75,36624741,1336,48359,2841,132,16,775,1875,5975⟩
private theorem rkw:qGn.d06 0 5975 405242526164594989677000000:=
 Page.d06.fit20 0 8 Kq
theorem qvv:qGn.d06 0 qGn.stop 405242526164594989677000000:=
 rkw
def qGo:Page:=⟨88021,28892,450769,76,76,36621841,1336,48359,2841,133,16,742,1807,5932⟩
private theorem rhM:qGo.d06 0 5932 403419768826728495617933248:=
 Page.d06.fit20 0 8 Kq
theorem qvw:qGo.d06 0 qGo.stop 403419768826728495617933248:=
 rhM
def qGp:Page:=⟨88021,28892,453462,77,77,36618941,1336,48359,2841,134,24,615,1505,5890⟩
private theorem riO:qGp.d06 0 5890 406616685311144247240281400:=
 Page.d06.fit20 0 10 Kq
theorem qvx:qGp.d06 0 qGp.stop 406616685311144247240281400:=
 riO
def qGq:Page:=⟨88021,28892,456154,78,78,36616041,1336,48359,2841,135,24,587,1448,5849⟩
private theorem rg7:qGq.d06 0 5849 405231210659083161750797568:=
 Page.d06.fit20 0 10 Kq
theorem qvy:qGq.d06 0 qGq.stop 405231210659083161750797568:=
 rg7
def qGr:Page:=⟨88021,28892,458846,79,79,36613141,1336,48359,2841,137,24,584,1448,5809⟩
private theorem rn4:qGr.d06 0 5809 402301771704703494007170624:=
 Page.d06.fit20 0 10 Kq
theorem qvz:qGr.d06 0 qGr.stop 402301771704703494007170624:=
 rn4
def qGs:Page:=⟨88021,28892,461538,80,80,36610241,1336,48359,2841,138,16,670,1674,5770⟩
private theorem rf6:qGs.d06 0 5770 399452071322588519792396160:=
 Page.d06.fit20 0 9 Kq
theorem qvA:qGs.d06 0 qGs.stop 399452071322588519792396160:=
 rf6
def qGu:Page:=⟨88021,28892,464231,81,90,49018430,1336,48359,2841,139,24,970,2445,5732⟩
private theorem rlu:qGu.d06 0 5732 399285895574611003722487920:=
 Page.d06.fit20 0 6 Kq
theorem qvD:qGu.d06 0 qGu.stop 399285895574611003722487920:=
 rlu
def qGv:Page:=⟨88021,28892,493000,91,100,48989430,1336,48359,2841,148,24,812,2163,5418⟩
private theorem rhN:qGv.d06 0 5418 403130301701968536073435008:=
 Page.d06.fit20 0 7 Kq
theorem qvE:qGv.d06 0 qGv.stop 403130301701968536073435008:=
 rhN
def qRR:Page:=⟨75000,24618,494200,1,1,38951316,1336,48359,2841,25,6,1197,983,15001⟩
private theorem rjA:qRR.d06 0 15001 150818358697518717220933848:=
 Page.d06.fit20 0 13 Kq
theorem qJC:qRR.d06 0 qRR.stop 150818358697518717220933848:=
 rjA
def qRS:Page:=⟨75000,24618,472899,2,2,38948416,1336,48359,2841,28,6,1230,1010,15001⟩
private theorem rm8:qRS.d06 0 15001 132331868560465317162460800:=
 Page.d06.fit20 0 13 Kq
theorem qJD:qRS.d06 0 qRS.stop 132331868560465317162460800:=
 rm8
def qRT:Page:=⟨75000,24618,451597,3,3,38945516,1336,48359,2841,30,6,1230,1010,15001⟩
private theorem rjB:qRT.d06 0 15001 118793465038379622710890800:=
 Page.d06.fit20 0 13 Kq
theorem qJE:qRT.d06 0 qRT.stop 118793465038379622710890800:=
 rjB
def qRU:Page:=⟨75000,24618,447336,4,4,38942616,1336,48359,2841,31,7,1131,929,15001⟩
private theorem rhO:qRU.d06 0 15001 117989032177149403252932768:=
 Page.d06.fit20 0 14 Kq
theorem qJF:qRU.d06 0 qRU.stop 117989032177149403252932768:=
 rhO
def qRV:Page:=⟨75000,24618,443076,5,5,38939716,1336,48359,2841,34,6,1296,1064,15001⟩
private theorem rfm:qRV.d06 0 15001 111246813923108661795121152:=
 Page.d06.fit20 0 12 Kq
theorem qJG:qRV.d06 0 qRV.stop 111246813923108661795121152:=
 rfm
def qRW:Page:=⟨75000,24618,438816,6,6,38936816,1336,48359,2841,36,6,1230,1010,15001⟩
private theorem rfn:qRW.d06 0 15001 105573292072903000481788800:=
 Page.d06.fit20 0 13 Kq
theorem qJH:qRW.d06 0 qRW.stop 105573292072903000481788800:=
 rfn
def qRX:Page:=⟨75000,24618,434555,7,7,38933916,1336,48359,2841,38,6,1263,1037,15001⟩
private theorem rmc:qRX.d06 0 15001 102336709966965703939606290:=
 Page.d06.fit20 0 12 Kq
theorem qJI:qRX.d06 0 qRX.stop 102336709966965703939606290:=
 rmc
def qRY:Page:=⟨75000,24618,432425,8,8,38931016,1336,48359,2841,38,6,1263,1037,15001⟩
private theorem rm9:qRY.d06 0 15001 106707077774005328013528084:=
 Page.d06.fit20 0 12 Kq
theorem qJJ:qRY.d06 0 qRY.stop 106707077774005328013528084:=
 rm9
def qRZ:Page:=⟨75000,24618,430295,9,9,38928116,1336,48359,2841,38,7,1197,983,15001⟩
private theorem rhP:qRZ.d06 0 15001 111433171096850244465961368:=
 Page.d06.fit20 0 13 Kq
theorem qJK:qRZ.d06 0 qRZ.stop 111433171096850244465961368:=
 rhP
def qR0:Page:=⟨75000,24618,428165,10,10,38925216,1336,48359,2841,38,10,1597,655,15001⟩
private theorem rlv:qR0.d06 0 15001 122513497453148756851466250:=
 Page.d06.fit20 0 10 Kq
theorem qJL:qR0.d06 0 qR0.stop 122513497453148756851466250:=
 rlv
def qR1:Page:=⟨75000,24618,426035,11,11,38922316,1336,48359,2841,38,9,1641,808,15001⟩
private theorem rkx:qR1.d06 0 15001 128397233335225163704370766:=
 Page.d06.fit20 0 10 Kq
theorem qJM:qR1.d06 0 qR1.stop 128397233335225163704370766:=
 rkx
def qR2:Page:=⟨75000,24618,400473,12,12,38919416,1336,48359,2841,41,10,1641,673,15001⟩
private theorem rhQ:qR2.d06 0 15001 110606153607343057912336500:=
 Page.d06.fit20 0 10 Kq
theorem qJN:qR2.d06 0 qR2.stop 110606153607343057912336500:=
 rhQ
def qR3:Page:=⟨75000,24618,374911,13,13,38916516,1336,48359,2841,43,10,1685,829,15001⟩
private theorem rky:qR3.d06 0 15001 101111060190882598297557800:=
 Page.d06.fit20 0 9 Kq
theorem qJO:qR3.d06 0 qR3.stop 101111060190882598297557800:=
 rky
def qR4:Page:=⟨75000,24618,349348,14,14,38913616,1336,48359,2841,47,8,1896,777,15001⟩
private theorem rlw:qR4.d06 0 15001 82416941341297186291894800:=
 Page.d06.fit20 0 8 Kq
theorem qJP:qR4.d06 0 qR4.stop 82416941341297186291894800:=
 rlw
def qR5:Page:=⟨75000,24618,323786,15,16,38907816,1336,48359,2841,49,10,1553,637,15001⟩
private theorem rlx:qR5.d06 0 15001 74949259781922418546661140:=
 Page.d06.fit20 0 10 Kq
theorem qJQ:qR5.d06 0 qR5.stop 74949259781922418546661140:=
 rlx
def qR6:Page:=⟨75000,24618,306745,17,18,38902016,1336,48359,2841,53,10,1641,808,15001⟩
private theorem rn5:qR6.d06 0 15001 71060148566118842820049920:=
 Page.d06.fit20 0 10 Kq
theorem qJR:qR6.d06 0 qR6.stop 71060148566118842820049920:=
 rn5
def qR7:Page:=⟨75000,24618,289704,19,20,38896216,1336,48359,2841,56,9,1817,1043,15001⟩
private theorem rhR:qR7.d06 0 15001 70865177238185979476892546:=
 Page.d06.fit20 0 9 Kq
theorem qJS:qR7.d06 0 qR7.stop 70865177238185979476892546:=
 rhR
def qR8:Page:=⟨75000,24618,272662,21,24,38884616,1336,48359,2841,59,10,1382,1048,12984⟩
private theorem rfo:qR8.d06 0 12984 72630389951863629276649920:=
 Page.d06.fit20 0 10 Kq
theorem qJT:qR8.d06 0 qR8.stop 72630389951863629276649920:=
 rfo
def qR9:Page:=⟨75000,24618,272662,25,28,38873016,1336,48359,2841,65,16,1225,1244,10907⟩
private theorem rkz:qR9.d06 0 10907 83367013746757978832144640:=
 Page.d06.fit20 0 9 Kq
theorem qJU:qR9.d06 0 qR9.stop 83367013746757978832144640:=
 rkz
def qSa:Page:=⟨75000,24618,272662,29,32,38861416,1336,48359,2841,70,16,1261,1651,9403⟩
private theorem rf7:qSa.d06 0 9403 95650185976297895161995776:=
 Page.d06.fit20 0 8 Kq
theorem qJV:qSa.d06 0 qSa.stop 95650185976297895161995776:=
 rf7
def qSb:Page:=⟨75000,24618,274792,33,40,38838216,1336,48359,2841,72,16,847,1251,8328⟩
private theorem riQ:qSb.d06 0 8328 113524155173561664914453888:=
 Page.d06.fit20 0 10 Kq
theorem qJW:qSb.d06 0 qSb.stop 113524155173561664914453888:=
 riQ
def qSc:Page:=⟨75000,24618,280473,41,48,38815016,1336,48359,2841,80,16,793,1424,6841⟩
private theorem rmf:qSc.d06 0 6841 129644026550384031671938304:=
 Page.d06.fit20 0 9 Kq
theorem qJX:qSc.d06 0 qSc.stop 129644026550384031671938304:=
 rmf
def qSd:Page:=⟨75000,24618,322189,49,56,38791816,1336,48359,2841,92,16,791,1482,6576⟩
private theorem rjC:qSd.d06 0 6576 141540173630592262935434688:=
 Page.d06.fit20 0 9 Kq
theorem qJY:qSd.d06 0 qSd.stop 141540173630592262935434688:=
 rjC
def qSe:Page:=⟨75000,24618,334011,57,60,38780216,1336,48359,2841,97,16,883,1852,5860⟩
private theorem rf8:qSe.d06 0 5860 158311073742991565521667776:=
 Page.d06.fit20 0 7 Kq
theorem qJZ:qSe.d06 0 qSe.stop 158311073742991565521667776:=
 rf8
def qSf:Page:=⟨75000,24618,339763,61,64,38768616,1336,48359,2841,99,16,807,1780,5570⟩
private theorem rn6:qSf.d06 0 5570 167473496627450694640133760:=
 Page.d06.fit20 0 7 Kq
theorem qJ0:qSf.d06 0 qSf.stop 167473496627450694640133760:=
 rn6
def qSg:Page:=⟨75000,24618,352544,65,68,38757016,1336,48359,2841,102,24,609,1383,5424⟩
private theorem rn7:qSg.d06 0 5424 174743056506143152664352288:=
 Page.d06.fit20 0 9 Kq
theorem qJ1:qSg.d06 0 qSg.stop 174743056506143152664352288:=
 rn7
def qSh:Page:=⟨75000,24618,365325,69,72,38745416,1336,48359,2841,107,16,687,1597,5295⟩
private theorem rmg:qSh.d06 0 5295 173217127561920726350016960:=
 Page.d06.fit20 0 8 Kq
theorem qJ2:qSh.d06 0 qSh.stop 173217127561920726350016960:=
 rmg
def qSi:Page:=⟨75000,24618,377204,73,74,38739616,1336,48359,2841,110,24,580,1383,5168⟩
private theorem rjD:qSi.d06 0 5168 178204211644412519142543360:=
 Page.d06.fit20 0 9 Kq
theorem qJ3:qSi.d06 0 qSi.stop 178204211644412519142543360:=
 rjD
def qSj:Page:=⟨75000,24618,381793,75,76,38733816,1336,48359,2841,112,16,661,1597,5091⟩
private theorem rmh:qSj.d06 0 5091 176077074371998613532350672:=
 Page.d06.fit20 0 8 Kq
theorem qJ4:qSj.d06 0 qSj.stop 176077074371998613532350672:=
 rmh
def qSk:Page:=⟨75000,24618,386381,77,78,38728016,1336,48359,2841,114,16,627,1540,5018⟩
private theorem riR:qSk.d06 0 5018 175835231917802372749408960:=
 Page.d06.fit20 0 9 Kq
theorem qJ5:qSk.d06 0 qSk.stop 175835231917802372749408960:=
 riR
def qSl:Page:=⟨75000,24618,390969,79,79,38725116,1336,48359,2841,117,16,643,1597,4949⟩
private theorem rjE:qSl.d06 0 4949 172457493905109044172346288:=
 Page.d06.fit20 0 8 Kq
theorem qJ6:qSl.d06 0 qSl.stop 172457493905109044172346288:=
 rjE
def qSm:Page:=⟨75000,24618,393262,80,80,38722216,1336,48359,2841,118,16,615,1540,4916⟩
private theorem rga:qSm.d06 0 4916 170939032950242053700846720:=
 Page.d06.fit20 0 8 Kq
theorem qJ7:qSm.d06 0 qSm.stop 170939032950242053700846720:=
 rga
def qSn:Page:=⟨75000,24618,395557,81,90,49018430,1336,48359,2841,118,24,731,1843,4884⟩
private theorem rfp:qSn.d06 0 4884 175169957626005698388515760:=
 Page.d06.fit20 0 7 Kq
theorem na1:qSn.d06 0 qSn.stop 175169957626005698388515760:=
 rfp
def qSo:Page:=⟨75000,24618,420070,91,100,48989430,1336,48359,2841,126,16,722,1925,4617⟩
private theorem rgb:qSo.d06 0 4617 175994647370990002333856000:=
 Page.d06.fit20 0 7 Kq
theorem qJ8:qSo.d06 0 qSo.stop 175994647370990002333856000:=
 rgb
def q2P:Page:=⟨52000,17068,342646,1,1,40828628,1336,48359,2841,19,6,739,606,10401⟩
private theorem rhS:q2P.d06 0 10401 21545946171700241807397036:=
 Page.d06.fit20 0 15 Kq
theorem qVf:q2P.d06 0 q2P.stop 21545946171700241807397036:=
 rhS
def q2Q:Page:=⟨52000,17068,327876,2,2,40825728,1336,48359,2841,21,6,762,625,10401⟩
private theorem rkA:q2Q.d06 0 10401 18843971495512139203129164:=
 Page.d06.fit20 0 14 Kq
theorem qVg:q2Q.d06 0 q2Q.stop 18843971495512139203129164:=
 rkA
def q2R:Page:=⟨52000,17068,313107,3,3,40822828,1336,48359,2841,22,6,785,644,10401⟩
private theorem rhT:q2R.d06 0 10401 17276794324457195452934730:=
 Page.d06.fit20 0 14 Kq
theorem qVh:q2R.d06 0 q2R.stop 17276794324457195452934730:=
 rhT
def q2S:Page:=⟨52000,17068,310153,4,4,40819928,1336,48359,2841,23,6,785,644,10401⟩
private theorem rgc:q2S.d06 0 10401 16895705060253511191187140:=
 Page.d06.fit20 0 14 Kq
theorem qVi:q2S.d06 0 q2S.stop 16895705060253511191187140:=
 rgc
def q2T:Page:=⟨52000,17068,307199,5,5,40817028,1336,48359,2841,25,6,808,663,10401⟩
private theorem rjF:q2T.d06 0 10401 15785401782735403259072712:=
 Page.d06.fit20 0 13 Kq
theorem qVj:q2T.d06 0 q2T.stop 15785401782735403259072712:=
 rjF
def q2U:Page:=⟨52000,17068,304246,6,6,40814128,1336,48359,2841,26,6,831,681,10401⟩
private theorem rna:q2U.d06 0 10401 15562881131513275857157164:=
 Page.d06.fit20 0 13 Kq
theorem qVk:q2U.d06 0 q2U.stop 15562881131513275857157164:=
 rna
def q2V:Page:=⟨52000,17068,301292,7,7,40811228,1336,48359,2841,28,6,854,700,10401⟩
private theorem riS:q2V.d06 0 10401 14554893480235389280841856:=
 Page.d06.fit20 0 13 Kq
theorem qVl:q2V.d06 0 q2V.stop 14554893480235389280841856:=
 riS
def q2W:Page:=⟨52000,17068,299815,8,8,40808328,1336,48359,2841,28,6,854,700,10401⟩
private theorem rn8:q2W.d06 0 10401 15203591008694800601205456:=
 Page.d06.fit20 0 13 Kq
theorem qVm:q2W.d06 0 q2W.stop 15203591008694800601205456:=
 rn8
def q2X:Page:=⟨52000,17068,298338,9,9,40805428,1336,48359,2841,28,6,968,793,10401⟩
private theorem rkC:q2X.d06 0 10401 16467691777439989243689456:=
 Page.d06.fit20 0 11 Kq
theorem qVn:q2X.d06 0 q2X.stop 16467691777439989243689456:=
 rkC
def q2Y:Page:=⟨52000,17068,296861,10,10,40802528,1336,48359,2841,28,8,1139,467,10401⟩
private theorem rfq:q2Y.d06 0 10401 17488059822579193412655896:=
 Page.d06.fit20 0 10 Kq
theorem qVo:q2Y.d06 0 q2Y.stop 17488059822579193412655896:=
 rfq
def q2Z:Page:=⟨52000,17068,295384,11,11,40799628,1336,48359,2841,28,9,1047,515,10401⟩
private theorem rjG:q2Z.d06 0 10401 18509195797947727058565585:=
 Page.d06.fit20 0 10 Kq
theorem qVp:q2Z.d06 0 q2Z.stop 18509195797947727058565585:=
 rjG
def q20:Page:=⟨52000,17068,277661,12,12,40796728,1336,48359,2841,29,8,1139,560,10401⟩
private theorem roZ:q20.d06 0 10401 16794700337044698109823504:=
 Page.d06.fit20 0 10 Kq
theorem qVq:q20.d06 0 q20.stop 16794700337044698109823504:=
 roZ
def q21:Page:=⟨52000,17068,259938,13,14,40790928,1336,48359,2841,31,6,1192,587,10401⟩
private theorem rkD:q21.d06 0 10401 14731958522752650011757792:=
 Page.d06.fit20 0 9 Kq
theorem qVr:q21.d06 0 q21.stop 14731958522752650011757792:=
 rkD
def q22:Page:=⟨52000,17068,224492,15,16,40785128,1336,48359,2841,35,8,1108,454,10401⟩
private theorem rnb:q22.d06 0 10401 10881098392572960370316800:=
 Page.d06.fit20 0 10 Kq
theorem qVs:q22.d06 0 q22.stop 10881098392572960370316800:=
 rnb
def q23:Page:=⟨52000,17068,212677,17,18,40779328,1336,48359,2841,38,8,1169,575,10401⟩
private theorem riT:q23.d06 0 10401 10167718326324004397157584:=
 Page.d06.fit20 0 9 Kq
theorem qVt:q23.d06 0 q23.stop 10167718326324004397157584:=
 riT
def q24:Page:=⟨52000,17068,200861,19,20,40773528,1336,48359,2841,40,8,1261,723,10401⟩
private theorem rkF:q24.d06 0 10401 10251181555352417735989648:=
 Page.d06.fit20 0 9 Kq
theorem qVu:q24.d06 0 q24.stop 10251181555352417735989648:=
 rkF
def q25:Page:=⟨52000,17068,189046,21,24,40761928,1336,48359,2841,42,8,1011,671,9003⟩
private theorem rn9:q25.d06 0 9003 10348301462160237065669664:=
 Page.d06.fit20 0 9 Kq
theorem qVv:q25.d06 0 q25.stop 10348301462160237065669664:=
 rn9
def q26:Page:=⟨52000,17068,189046,25,28,40750328,1336,48359,2841,47,10,960,1084,7562⟩
private theorem rg8:q26.d06 0 7562 11897043629965310737588480:=
 Page.d06.fit20 0 8 Kq
theorem qVw:q26.d06 0 q26.stop 11897043629965310737588480:=
 rg8
def q27:Page:=⟨52000,17068,189046,29,32,40738728,1336,48359,2841,46,10,977,1279,6519⟩
private theorem rjH:q27.d06 0 6519 16346329077767002779282100:=
 Page.d06.fit20 0 7 Kq
theorem qVx:q27.d06 0 q27.stop 16346329077767002779282100:=
 rjH
def q28:Page:=⟨52000,17068,190523,33,40,40715528,1336,48359,2841,50,9,722,1067,5774⟩
private theorem rnc:q28.d06 0 5774 17549629517751912458796024:=
 Page.d06.fit20 0 8 Kq
theorem qVy:q28.d06 0 q28.stop 17549629517751912458796024:=
 rnc
def q29:Page:=⟨52000,17068,194461,41,48,40692328,1336,48359,2841,56,9,686,1234,4743⟩
private theorem rjI:q29.d06 0 4743 20046399921215631877898016:=
 Page.d06.fit20 0 7 Kq
theorem qVz:q29.d06 0 q29.stop 20046399921215631877898016:=
 rjI
def q3a:Page:=⟨52000,17068,223384,49,56,40669128,1336,48359,2841,64,9,659,1234,4559⟩
private theorem rhU:q3a.d06 0 4559 21745987519060993174095888:=
 Page.d06.fit20 0 7 Kq
theorem qVA:q3a.d06 0 q3a.stop 21745987519060993174095888:=
 rhU
def q3b:Page:=⟨52000,17068,231581,57,64,40645928,1336,48359,2841,67,10,548,1147,4063⟩
private theorem rgd:q3b.d06 0 4063 24778286391798130650757330:=
 Page.d06.fit20 0 8 Kq
theorem qVB:q3b.d06 0 q3b.stop 24778286391798130650757330:=
 rgd
def q3c:Page:=⟨52000,17068,244430,65,68,40634328,1336,48359,2841,71,16,479,1084,3761⟩
private theorem rjJ:q3c.d06 0 3761 26589512079181906431855232:=
 Page.d06.fit20 0 8 Kq
theorem qVC:q3c.d06 0 q3c.stop 26589512079181906431855232:=
 rjJ
def q3d:Page:=⟨52000,17068,253292,69,72,40622728,1336,48359,2841,74,10,546,1267,3671⟩
private theorem riU:q3d.d06 0 3671 26822083497985136953895520:=
 Page.d06.fit20 0 7 Kq
theorem qVD:q3d.d06 0 q3d.stop 26822083497985136953895520:=
 riU
def q3e:Page:=⟨52000,17068,261528,73,76,40611128,1336,48359,2841,76,9,517,1227,3583⟩
private theorem rhV:q3e.d06 0 3583 27593277723574030057877028:=
 Page.d06.fit20 0 7 Kq
theorem qVE:q3e.d06 0 q3e.stop 27593277723574030057877028:=
 rhV
def q3f:Page:=⟨52000,17068,267891,77,78,40605328,1336,48359,2841,79,10,516,1267,3480⟩
private theorem rfs:q3f.d06 0 3480 27462141663472368896442840:=
 Page.d06.fit20 0 7 Kq
theorem qVF:q3f.d06 0 q3f.stop 27462141663472368896442840:=
 rfs
def q3g:Page:=⟨52000,17068,271072,79,80,40599528,1336,48359,2841,81,10,494,1227,3432⟩
private theorem rmi:q3g.d06 0 3432 26881102786234650385361280:=
 Page.d06.fit20 0 7 Kq
theorem qVG:q3g.d06 0 q3g.stop 26881102786234650385361280:=
 rmi
def q3h:Page:=⟨52000,17068,274253,81,90,49018430,1336,48359,2841,82,16,490,1234,3386⟩
private theorem rmj:q3h.d06 0 3386 26845427842146178270692224:=
 Page.d06.fit20 0 7 Kq
theorem qVH:q3h.d06 0 q3h.stop 26845427842146178270692224:=
 rmj
def q3i:Page:=⟨52000,17068,291249,91,100,48989430,1336,48359,2841,87,16,408,1084,3201⟩
private theorem rft:q3i.d06 0 3201 27531207866776293174296064:=
 Page.d06.fit20 0 8 Kq
theorem qVI:q3i.d06 0 q3i.stop 27531207866776293174296064:=
 rft
def raI:Page:=⟨37000,12145,243805,1,2,45049679,1336,48359,2841,15,3,614,504,7401⟩
private theorem rfu:raI.d06 0 7401 3236465655849004712390688:=
 Page.d06.fit20 0 13 Kq
theorem q5H:raI.d06 0 raI.stop 3236465655849004712390688:=
 rfu
def raJ:Page:=⟨37000,12145,222788,3,4,45043879,1336,48359,2841,17,3,723,594,7401⟩
private theorem roa:raJ.d06 0 7401 2665616241411676317239343:=
 Page.d06.fit20 0 11 Kq
theorem q5I:raJ.d06 0 raJ.stop 2665616241411676317239343:=
 roa
def raK:Page:=⟨37000,12145,218584,5,6,45038079,1336,48359,2841,19,3,679,558,7401⟩
private theorem rhW:raK.d06 0 7401 2385381058326885750469872:=
 Page.d06.fit20 0 11 Kq
theorem q5J:raK.d06 0 raK.stop 2385381058326885750469872:=
 rhW
def raL:Page:=⟨37000,12145,214381,7,8,45032279,1336,48359,2841,21,3,701,576,7401⟩
private theorem riV:raL.d06 0 7401 2201424844895231400549705:=
 Page.d06.fit20 0 11 Kq
theorem q5K:raL.d06 0 raL.stop 2201424844895231400549705:=
 riV
def raM:Page:=⟨37000,12145,212279,9,10,45026479,1336,48359,2841,21,5,935,384,7401⟩
private theorem rmk:raM.d06 0 7401 2629372569168570518889450:=
 Page.d06.fit20 0 8 Kq
theorem q5L:raM.d06 0 raM.stop 2629372569168570518889450:=
 rmk
def raN:Page:=⟨37000,12145,210177,11,12,45020679,1336,48359,2841,21,5,935,537,7401⟩
private theorem ro0:raN.d06 0 7401 2995492594705022550008610:=
 Page.d06.fit20 0 8 Kq
theorem q5M:raN.d06 0 raN.stop 2995492594705022550008610:=
 ro0
def raO:Page:=⟨37000,12145,184956,13,16,45009079,1336,48359,2841,23,5,766,314,7401⟩
private theorem rly:raO.d06 0 7401 2340722671732592968788520:=
 Page.d06.fit20 0 10 Kq
theorem q5N:raO.d06 0 raO.stop 2340722671732592968788520:=
 rly
def raP:Page:=⟨37000,12145,151328,17,20,44997479,1336,48359,2841,28,6,790,324,7401⟩
private theorem riW:raP.d06 0 7401 1593483987094785583941120:=
 Page.d06.fit20 0 10 Kq
theorem q5O:raP.d06 0 raP.stop 1593483987094785583941120:=
 riW
def raQ:Page:=⟨37000,12145,134513,21,24,44985879,1336,48359,2841,31,6,859,652,6406⟩
private theorem rml:raQ.d06 0 6406 1645893901431518656196136:=
 Page.d06.fit20 0 8 Kq
theorem q5P:raQ.d06 0 raQ.stop 1645893901431518656196136:=
 rml
def raR:Page:=⟨37000,12145,134513,25,32,44962679,1336,48359,2841,34,6,621,630,5381⟩
private theorem rfw:raR.d06 0 5381 1948051624185350712118440:=
 Page.d06.fit20 0 9 Kq
theorem q5Q:raR.d06 0 raR.stop 1948051624185350712118440:=
 rfw
def raS:Page:=⟨37000,12145,135564,33,40,44939479,1336,48359,2841,35,8,594,878,4108⟩
private theorem ro1:raS.d06 0 4108 3172433774814522739750400:=
 Page.d06.fit20 0 7 Kq
theorem q5R:raS.d06 0 raS.stop 3172433774814522739750400:=
 ro1
def raT:Page:=⟨37000,12145,138367,41,48,44916279,1336,48359,2841,40,8,567,1021,3375⟩
private theorem rkG:raT.d06 0 3375 3484702951079310388410912:=
 Page.d06.fit20 0 6 Kq
theorem q5S:raT.d06 0 raT.stop 3484702951079310388410912:=
 rkG
def raU:Page:=⟨37000,12145,158946,49,56,44893079,1336,48359,2841,45,8,545,1021,3244⟩
private theorem rob:raU.d06 0 3244 3885209368729303442798176:=
 Page.d06.fit20 0 6 Kq
theorem q5T:raU.d06 0 raU.stop 3885209368729303442798176:=
 rob
def raV:Page:=⟨37000,12145,164779,57,64,44869879,1336,48359,2841,48,8,486,1021,2891⟩
private theorem rmm:raV.d06 0 2891 4306779802277281855453416:=
 Page.d06.fit20 0 6 Kq
theorem q5U:raV.d06 0 raV.stop 4306779802277281855453416:=
 rmm
def raW:Page:=⟨37000,12145,173922,65,72,44846679,1336,48359,2841,50,9,397,902,2676⟩
private theorem rjK:raW.d06 0 2676 4787662544991026251012836:=
 Page.d06.fit20 0 7 Kq
theorem q5V:raW.d06 0 raW.stop 4787662544991026251012836:=
 rjK
def raX:Page:=⟨37000,12145,186087,73,80,44823479,1336,48359,2841,54,8,370,878,2550⟩
private theorem rnf:raX.d06 0 2550 4895163590311948729573760:=
 Page.d06.fit20 0 7 Kq
theorem q5W:raX.d06 0 raX.stop 4895163590311948729573760:=
 rnf
def raY:Page:=⟨37000,12145,195141,81,90,49018430,1336,48359,2841,58,12,323,815,2410⟩
private theorem rjL:raY.d06 0 2410 4788448121865439042349520:=
 Page.d06.fit20 0 8 Kq
theorem q5X:raY.d06 0 raY.stop 4788448121865439042349520:=
 rjL
def raZ:Page:=⟨37000,12145,207235,91,100,48989430,1336,48359,2841,62,12,263,700,2278⟩
private theorem rnh:raZ.d06 0 2278 4787404445350551230253600:=
 Page.d06.fit20 0 9 Kq
theorem q5Y:raZ.d06 0 raZ.stop 4787404445350551230253600:=
 rnh
end ahk.Geo.ahm.ahl.aAv.Low
end
section
namespace ahk.Geo.ahm.ahl.dQA.Low
open baw.avW.Mixed.dQE
def qyc:a9d:=⟨aAv.Low.qFH,qI2,4817,2091702233,1,900,1075,0,128,785,613454255594694595940557515229416,443663901883923216,350356770763895032719674730⟩
theorem qBa:qyc.aEg:=⟨qIZ,aAv.Low.quP.dLS,qDo,qIX,by decide+kernel⟩
def qyd:a9d:=⟨aAv.Low.qFI,qI2,4817,2091702233,1,900,1075,0,128,785,582257112163039076031075315938832,443663901883923216,303406265364452421743156000⟩
theorem qBb:qyd.aEg:=⟨qIZ,aAv.Low.quQ.dLS,nmN,qIX,by decide+kernel⟩
def qye:a9d:=⟨aAv.Low.qFJ,qI2,4817,2091702233,1,900,1075,0,128,785,551059968731383556121593116648248,443663901883923216,274929537211617654304258872⟩
theorem qBc:qye.aEg:=⟨qIZ,aAv.Low.quR.dLS,qDx,qIX,by decide+kernel⟩
def qyf:a9d:=⟨aAv.Low.qFK,qI2,4817,2091702233,1,900,1075,0,128,785,541173615350185891281533717837664,443663901883923216,277218321150149210153288512⟩
theorem qBd:qyf.aEg:=⟨qIZ,aAv.Low.quS.dLS,qDH,qIX,by decide+kernel⟩
def qyg:a9d:=⟨aAv.Low.qFM,qI2,4817,2091702233,1,900,1075,0,128,785,531287261968988226441474319027080,443663901883923216,261829204724793744741931248⟩
theorem qBe:qyg.aEg:=⟨qIZ,aAv.Low.quU.dLS,qDS,qIX,by decide+kernel⟩
def qyh:a9d:=⟨aAv.Low.qFN,qI2,4817,2091702233,1,900,1075,0,128,785,521400908587790561601414920216496,443663901883923216,249557243449587706008866476⟩
theorem qBf:qyh.aEg:=⟨qIZ,aAv.Low.quV.dLS,nmR,qIX,by decide+kernel⟩
def qyi:a9d:=⟨aAv.Low.qFO,qI2,4817,2091702233,1,900,1075,0,128,785,511514555206592896761355521405912,443663901883923216,242852053698980081782991640⟩
theorem qBg:qyi.aEg:=⟨qIZ,aAv.Low.quW.dLS,qDZ,qIX,by decide+kernel⟩
def qyj:a9d:=⟨aAv.Low.qFP,qI2,4817,2091702233,1,900,1075,0,128,785,504292050581702463804973972655328,443663901883923216,252980230497212561780451072⟩
theorem qBh:qyj.aEg:=⟨qIZ,aAv.Low.quX.dLS,kUv,qIX,by decide+kernel⟩
def qyk:a9d:=⟨aAv.Low.qFQ,qI2,4817,2091702233,1,900,1075,0,128,785,497069545956812030848592423904744,443663901883923216,263346396602395461164266944⟩
theorem qBi:qyk.aEg:=⟨qIZ,aAv.Low.quY.dLS,kWt,qIX,by decide+kernel⟩
def qyl:a9d:=⟨aAv.Low.qFR,qI2,4817,2091702233,1,900,1075,0,128,785,489847041331921597892210875154160,443663901883923216,287016720982334805564687168⟩
theorem qBj:qyl.aEg:=⟨qIZ,aAv.Low.quZ.dLS,nmS,qIX,by decide+kernel⟩
def qym:a9d:=⟨aAv.Low.qFS,qI2,4817,2091702233,1,900,1075,0,128,785,482624536707031164935829326403576,443663901883923216,297538723103296874410908770⟩
theorem qBk:qym.aEg:=⟨qIZ,aAv.Low.qu0.dLS,qDp,qIX,by decide+kernel⟩
def qyn:a9d:=⟨aAv.Low.qFT,qI2,4817,2091702233,1,900,1075,0,128,785,446099695762761181258991426992992,443663901883923216,263806400598183464940347472⟩
theorem qBl:qyn.aEg:=⟨qIZ,aAv.Low.qu1.dLS,qDq,qIX,by decide+kernel⟩
def qyo:a9d:=⟨aAv.Low.qFU,qI2,4817,2091702233,1,900,1075,0,128,785,409574854818491197582153527582408,443663901883923216,232385855679398260634268960⟩
theorem qBm:qyo.aEg:=⟨qIZ,aAv.Low.qu2.dLS,qDr,qIX,by decide+kernel⟩
def qyp:a9d:=⟨aAv.Low.qFV,qI2,4817,2091702233,1,900,1075,0,128,785,373050013874221213905315628171824,443663901883923216,198691913345371804709480820⟩
theorem qBn:qyp.aEg:=⟨qIZ,aAv.Low.qu3.dLS,nmO,qIX,by decide+kernel⟩
def qyq:a9d:=⟨aAv.Low.qFX,qI2,4817,2091702233,1,900,1075,0,128,785,336525172929951230228477728761240,443663901883923216,174454720756508095928044520⟩
theorem qBo:qyq.aEg:=⟨qIZ,aAv.Low.qu5.dLS,qDs,qIX,by decide+kernel⟩
def qyr:a9d:=⟨aAv.Low.qFY,qI2,4817,2091702233,1,900,1075,0,128,785,321311122036139101621062629830656,443663901883923216,172457753407278766146754560⟩
theorem qBp:qyr.aEg:=⟨qIZ,aAv.Low.qu6.dLS,qDt,qIX,by decide+kernel⟩
def qys:a9d:=⟨aAv.Low.qFZ,qI2,4817,2091702233,1,900,1075,0,128,785,306097071142326973013647530900072,443663901883923216,168413428295345480866034976⟩
theorem qBq:qys.aEg:=⟨qIZ,aAv.Low.qu7.dLS,qDu,qIX,by decide+kernel⟩
def qyt:a9d:=⟨aAv.Low.qF0,qI2,4817,2091702233,1,900,1075,0,128,785,290883020248514844406232431969488,443663901883923216,168313478180748670597438080⟩
theorem qBr:qyt.aEg:=⟨qIZ,aAv.Low.qu8.dLS,nmP,qIX,by decide+kernel⟩
def qyu:a9d:=⟨aAv.Low.qF1,qI2,4817,2091702233,1,900,1075,0,128,785,275668969354702715798817333038904,443663901883923216,166329647704932435231387264⟩
theorem qBs:qyu.aEg:=⟨qIZ,aAv.Low.qu9.dLS,qDv,qIX,by decide+kernel⟩
def qyv:a9d:=⟨aAv.Low.qF2,qI2,4817,2091702233,1,900,1075,0,128,785,245260563246982428538888492067676,443663901883923216,165556153668631348541949888⟩
theorem qBt:qyv.aEg:=⟨qIZ,aAv.Low.qva.dLS,qDw,qIX,by decide+kernel⟩
def qyw:a9d:=⟨aAv.Low.qF3,qI2,4817,2091702233,1,900,1075,0,128,785,236292071077972877020261190045508,443663901883923216,184901064305613158048172992⟩
theorem qBu:qyw.aEg:=⟨qIZ,aAv.Low.qvb.dLS,qDy,qIX,by decide+kernel⟩
def qyx:a9d:=⟨aAv.Low.qF4,qI2,4817,2091702233,1,900,1075,0,128,785,227579377225818485423576167392000,443663901883923216,194236789164147022304358400⟩
theorem qBv:qyx.aEg:=⟨qIZ,aAv.Low.qvc.dLS,nmQ,qIX,by decide+kernel⟩
def qyy:a9d:=⟨aAv.Low.qF5,qI2,4817,2091702233,1,900,1075,0,128,785,211210325742339516753291749928732,443663901883923216,221824007199927564371240448⟩
theorem qBw:qyy.aEg:=⟨qIZ,aAv.Low.qvd.dLS,qDz,qIX,by decide+kernel⟩
def qyz:a9d:=⟨aAv.Low.qF6,qI2,4817,2091702233,1,900,1075,0,128,785,198866109484215930841585287992856,443663901883923216,266094031059164039689214976⟩
theorem qBx:qyz.aEg:=⟨qIZ,aAv.Low.qve.dLS,qDA,qIX,by decide+kernel⟩
def qyA:a9d:=⟨aAv.Low.qF8,qI2,4817,2091702233,1,900,1075,0,128,785,188675604396528169552798386749172,443663901883923216,285972563538886345711011200⟩
theorem qBy:qyA.aEg:=⟨qIZ,aAv.Low.qvg.dLS,qDB,qIX,by decide+kernel⟩
def qyB:a9d:=⟨aAv.Low.qF9,qI2,4817,2091702233,1,900,1075,0,128,785,179666460460512015943536054029952,443663901883923216,302575232654398526646198648⟩
theorem qBz:qyB.aEg:=⟨qIZ,aAv.Low.qvh.dLS,qDC,qIX,by decide+kernel⟩
def qyC:a9d:=⟨aAv.Low.qGa,qI2,4817,2091702233,1,900,1075,0,128,785,187635310810500196895103798397560,443663901883923216,315648731028786954218151888⟩
theorem qBA:qyC.aEg:=⟨qIZ,aAv.Low.qvi.dLS,qDD,qIX,by decide+kernel⟩
def qyD:a9d:=⟨aAv.Low.qGb,qI2,4817,2091702233,1,900,1075,0,128,785,201054957427739479960791220565412,443663901883923216,327668933324331577179817704⟩
theorem qBB:qyD.aEg:=⟨qIZ,aAv.Low.qvj.dLS,qDE,qIX,by decide+kernel⟩
def qyE:a9d:=⟨aAv.Low.qGc,qI2,4817,2091702233,1,900,1075,0,128,785,199085320901662295971008269645676,443663901883923216,344443367170596248015244672⟩
theorem qBC:qyE.aEg:=⟨qIZ,aAv.Low.qvk.dLS,qDF,qIX,by decide+kernel⟩
def qyF:a9d:=⟨aAv.Low.qGd,qI2,4817,2091702233,1,900,1075,0,128,785,192603186579847629940082463381072,443663901883923216,367407294631083173957944320⟩
theorem qBD:qyF.aEg:=⟨qIZ,aAv.Low.qvl.dLS,qDG,qIX,by decide+kernel⟩
def qyG:a9d:=⟨aAv.Low.qGe,qI2,4817,2091702233,1,900,1075,0,128,785,188984478298641131411644653018660,443663901883923216,387919829762074424574849024⟩
theorem qBE:qyG.aEg:=⟨qIZ,aAv.Low.qvm.dLS,qDI,qIX,by decide+kernel⟩
def qyH:a9d:=⟨aAv.Low.qGf,qI2,4817,2091702233,1,900,1075,0,128,785,192370959706772876545436677013040,443663901883923216,398726672116462408797060096⟩
theorem qBF:qyH.aEg:=⟨qIZ,aAv.Low.qvn.dLS,qDJ,qIX,by decide+kernel⟩
def qyI:a9d:=⟨aAv.Low.qGg,qI2,4817,2091702233,1,900,1075,0,128,785,194110630145056664632102360565064,443663901883923216,400014883132112234338650144⟩
theorem qBG:qyI.aEg:=⟨qIZ,aAv.Low.qvo.dLS,qDK,qIX,by decide+kernel⟩
def qyJ:a9d:=⟨aAv.Low.qGh,qI2,4817,2091702233,1,900,1075,0,128,785,195878226084760853214579878005644,443663901883923216,403597553669885496538754784⟩
theorem qBH:qyJ.aEg:=⟨qIZ,aAv.Low.qvp.dLS,qDL,qIX,by decide+kernel⟩
def qyK:a9d:=⟨aAv.Low.qGj,qI2,4817,2091702233,1,900,1075,0,128,785,197671743202923577745088224308224,443663901883923216,406597047325654182893071704⟩
theorem qBI:qyK.aEg:=⟨qIZ,aAv.Low.qvr.dLS,qDM,qIX,by decide+kernel⟩
def qyL:a9d:=⟨aAv.Low.qGk,qI2,4817,2091702233,1,900,1075,0,128,785,198577646227662332575351001846400,443663901883923216,408471910563047030134151040⟩
theorem qBJ:qyL.aEg:=⟨qIZ,aAv.Low.qvs.dLS,qDN,qIX,by decide+kernel⟩
def qyM:a9d:=⟨aAv.Low.qGl,qI2,4817,2091702233,1,900,1075,0,128,785,198663909076314649012291734523752,443663901883923216,413237844448476441983309952⟩
theorem qBK:qyM.aEg:=⟨qIZ,aAv.Low.qvt.dLS,qDO,qIX,by decide+kernel⟩
def qyN:a9d:=⟨aAv.Low.qGm,qI2,4817,2091702233,1,900,1075,0,128,785,198762740743977786809559594847560,443663901883923216,407942100683170803260550000⟩
theorem qBL:qyN.aEg:=⟨qIZ,aAv.Low.qvu.dLS,qDP,qIX,by decide+kernel⟩
def qyO:a9d:=⟨aAv.Low.qGn,qI2,4817,2091702233,1,900,1075,0,128,785,198872209699447848961658905861812,443663901883923216,405242526164594989677000000⟩
theorem qBM:qyO.aEg:=⟨qIZ,aAv.Low.qvv.dLS,qDQ,qIX,by decide+kernel⟩
def qyP:a9d:=⟨aAv.Low.qGo,qI2,4817,2091702233,1,900,1075,0,128,785,198992734391309937876838092587844,443663901883923216,403419768826728495617933248⟩
theorem qBN:qyP.aEg:=⟨qIZ,aAv.Low.qvw.dLS,qDR,qIX,by decide+kernel⟩
def qyQ:a9d:=⟨aAv.Low.qGp,qI2,4817,2091702233,1,900,1075,0,128,785,199124735224572517723788505388016,443663901883923216,406616685311144247240281400⟩
theorem qBO:qyQ.aEg:=⟨qIZ,aAv.Low.qvx.dLS,qDT,qIX,by decide+kernel⟩
def qyR:a9d:=⟨aAv.Low.qGq,qI2,4817,2091702233,1,900,1075,0,128,785,199266344235763938495704337848088,443663901883923216,405231210659083161750797568⟩
theorem qBP:qyR.aEg:=⟨qIZ,aAv.Low.qvy.dLS,qDU,qIX,by decide+kernel⟩
def qyS:a9d:=⟨aAv.Low.qGr,qI2,4817,2091702233,1,900,1075,0,128,785,199418011626488048360287602916536,443663901883923216,402301771704703494007170624⟩
theorem qBQ:qyS.aEg:=⟨qIZ,aAv.Low.qvz.dLS,qDV,qIX,by decide+kernel⟩
def qyT:a9d:=⟨aAv.Low.qGs,qI2,4817,2091702233,1,900,1075,0,128,785,199579430689749892497899527910448,443663901883923216,399452071322588519792396160⟩
theorem qBR:qyT.aEg:=⟨qIZ,aAv.Low.qvA.dLS,qDW,qIX,by decide+kernel⟩
def qyU:a9d:=⟨aAv.Low.qGu,qI2,4817,2091702233,1,900,1075,0,128,1050,199751060423745073443792438490680,443663901883923216,399285895574611003722487920⟩
theorem qBS:qyU.aEg:=⟨qIZ,aAv.Low.qvD.dLS,qDX,qIX,by decide+kernel⟩
def qyV:a9d:=⟨aAv.Low.qGv,qI2,4817,2091702233,1,900,1075,0,128,1050,203266581256614409825431929722620,443663901883923216,403130301701968536073435008⟩
theorem qBT:qyV.aEg:=⟨qIZ,aAv.Low.qvE.dLS,qDY,qIX,by decide+kernel⟩
theorem kDF:dQB 1075 1336 0 128 785 1050 1 900:=
 ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single qBa) (Row.single qBb)) (Row.extend 3 (Row.single qBc) (Row.extend 4 (Row.single qBd) (Row.single qBe)))) (Row.extend 8 (Row.extend 6 (Row.single qBf) (Row.extend 7 (Row.single qBg) (Row.single qBh))) (Row.extend 9 (Row.single qBi) (Row.extend 10 (Row.single qBj) (Row.single qBk))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single qBl) (Row.single qBm)) (Row.extend 14 (Row.single qBn) (Row.extend 15 (Row.single qBo) (Row.single qBp)))) (Row.extend 20 (Row.extend 17 (Row.single qBq) (Row.extend 18 (Row.single qBr) (Row.single qBs))) (Row.extend 22 (Row.single qBt) (Row.extend 24 (Row.single qBu) (Row.single qBv)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single qBw) (Row.single qBx)) (Row.extend 40 (Row.single qBy) (Row.extend 44 (Row.single qBz) (Row.single qBA)))) (Row.extend 60 (Row.extend 52 (Row.single qBB) (Row.extend 56 (Row.single qBC) (Row.single qBD))) (Row.extend 64 (Row.single qBE) (Row.extend 66 (Row.single qBF) (Row.single qBG))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single qBH) (Row.single qBI)) (Row.extend 72 (Row.single qBJ) (Row.extend 73 (Row.single qBK) (Row.single qBL)))) (Row.extend 77 (Row.extend 75 (Row.single qBM) (Row.extend 76 (Row.single qBN) (Row.single qBO))) (Row.extend 78 (Row.single qBP) (Row.extend 79 (Row.single qBQ) (Row.single qBR))))))),
  (Row.extend 90 (Row.single qBS) (Row.single qBT))⟩
def qMl:a9d:=⟨aAv.Low.qRR,qUy,4105,2019925433,901,3000,1075,0,128,830,265642368307605701249768818785984,233863991549338920,150818358697518717220933848⟩
theorem qOy:qMl.aEg:=⟨qUv,aAv.Low.qJC.dLS,qQc,qUu,by decide+kernel⟩
def qMm:a9d:=⟨aAv.Low.qRS,qUy,4105,2019925433,901,3000,1075,0,128,830,252135600577974685264338202521318,233863991549338920,132331868560465317162460800⟩
theorem qOz:qMm.aEg:=⟨qUv,aAv.Low.qJD.dLS,qQd,qUu,by decide+kernel⟩
def qMn:a9d:=⟨aAv.Low.qRT,qUy,4105,2019925433,901,3000,1075,0,128,830,238628291337976012888876848781002,233863991549338920,118793465038379622710890800⟩
theorem qOA:qMn.aEg:=⟨qUv,aAv.Low.qJE.dLS,qQe,qUu,by decide+kernel⟩
def qMo:a9d:=⟨aAv.Low.qRU,qUy,4105,2019925433,901,3000,1075,0,128,830,234348860273209883027212817592336,233863991549338920,117989032177149403252932768⟩
theorem qOB:qMo.aEg:=⟨qUv,aAv.Low.qJF.dLS,qQf,qUu,by decide+kernel⟩
def qMp:a9d:=⟨aAv.Low.qRV,qUy,4105,2019925433,901,3000,1075,0,128,830,230069970718811409555579523879320,233863991549338920,111246813923108661795121152⟩
theorem qOC:qMp.aEg:=⟨qUv,aAv.Low.qJG.dLS,qQg,qUu,by decide+kernel⟩
def qMq:a9d:=⟨aAv.Low.qRW,qUy,4105,2019925433,901,3000,1075,0,128,830,225791081164412936083946230166304,233863991549338920,105573292072903000481788800⟩
theorem qOD:qMq.aEg:=⟨qUv,aAv.Low.qJH.dLS,qQh,qUu,by decide+kernel⟩
def qMr:a9d:=⟨aAv.Low.qRX,qUy,4105,2019925433,901,3000,1075,0,128,830,221511650099646806222282198977638,233863991549338920,102336709966965703939606290⟩
theorem qOE:qMr.aEg:=⟨qUv,aAv.Low.qJI.dLS,qQi,qUu,by decide+kernel⟩
def qMs:a9d:=⟨aAv.Low.qRY,qUy,4105,2019925433,901,3000,1075,0,128,830,218386177628356443516119728399122,233863991549338920,106707077774005328013528084⟩
theorem qOF:qMs.aEg:=⟨qUv,aAv.Low.qJJ.dLS,qQj,qUu,by decide+kernel⟩
def qMt:a9d:=⟨aAv.Low.qRZ,qUy,4105,2019925433,901,3000,1075,0,128,830,215260705157066080809957257820606,233863991549338920,111433171096850244465961368⟩
theorem qOG:qMt.aEg:=⟨qUv,aAv.Low.qJK.dLS,qQk,qUu,by decide+kernel⟩
def qMu:a9d:=⟨aAv.Low.qR0,qUy,4105,2019925433,901,3000,1075,0,128,830,212135232685775718103794787242090,233863991549338920,122513497453148756851466250⟩
theorem qOH:qMu.aEg:=⟨qUv,aAv.Low.qJL.dLS,qQl,qUu,by decide+kernel⟩
def qMv:a9d:=⟨aAv.Low.qR1,qUy,4105,2019925433,901,3000,1075,0,128,830,209009760214485355397632316663574,233863991549338920,128397233335225163704370766⟩
theorem qOI:qMv.aEg:=⟨qUv,aAv.Low.qJM.dLS,qQm,qUu,by decide+kernel⟩
def qMw:a9d:=⟨aAv.Low.qR2,qUy,4105,2019925433,901,3000,1075,0,128,830,193195616808270461491229316654258,233863991549338920,110606153607343057912336500⟩
theorem qOJ:qMw.aEg:=⟨qUv,aAv.Low.qJN.dLS,qQn,qUu,by decide+kernel⟩
def qMx:a9d:=⟨aAv.Low.qR3,qUy,4105,2019925433,901,3000,1075,0,128,830,177381473402055567584826316644942,233863991549338920,101111060190882598297557800⟩
theorem qOK:qMx.aEg:=⟨qUv,aAv.Low.qJO.dLS,qQo,qUu,by decide+kernel⟩
def qMy:a9d:=⟨aAv.Low.qR4,qUy,4105,2019925433,901,3000,1075,0,128,830,161566788485473017288392579159976,233863991549338920,82416941341297186291894800⟩
theorem qOL:qMy.aEg:=⟨qUv,aAv.Low.qJP.dLS,qQp,qUu,by decide+kernel⟩
def qMz:a9d:=⟨aAv.Low.qR5,qUy,4105,2019925433,901,3000,1075,0,128,830,145752645079258123381989579150660,233863991549338920,74949259781922418546661140⟩
theorem qOM:qMz.aEg:=⟨qUv,aAv.Low.qJQ.dLS,qQq,qUu,by decide+kernel⟩
def qMA:a9d:=⟨aAv.Low.qR6,qUy,4105,2019925433,901,3000,1075,0,128,830,132580656127661076986808961710978,233863991549338920,71060148566118842820049920⟩
theorem qON:qMA.aEg:=⟨qUv,aAv.Low.qJR.dLS,qQr,qUu,by decide+kernel⟩
def qMB:a9d:=⟨aAv.Low.qR7,qUy,4105,2019925433,901,3000,1075,0,128,830,119408667176064030591628344271296,233863991549338920,70865177238185979476892546⟩
theorem qOO:qMB.aEg:=⟨qUv,aAv.Low.qJS.dLS,qQs,qUu,by decide+kernel⟩
def qMC:a9d:=⟨aAv.Low.qR8,qUy,4105,2019925433,901,3000,1075,0,128,830,106244628561792699364224830524596,233863991549338920,72630389951863629276649920⟩
theorem qOP:qMC.aEg:=⟨qUv,aAv.Low.qJT.dLS,qQt,qUu,by decide+kernel⟩
def qMD:a9d:=⟨aAv.Low.qR9,qUy,4105,2019925433,901,3000,1075,0,128,830,98595140444998643058061373635956,233863991549338920,83367013746757978832144640⟩
theorem qOQ:qMD.aEg:=⟨qUv,aAv.Low.qJU.dLS,qQu,qUu,by decide+kernel⟩
def qME:a9d:=⟨aAv.Low.qSa,qUy,4105,2019925433,901,3000,1075,0,128,830,91512037526551268237188379465892,233863991549338920,95650185976297895161995776⟩
theorem qOR:qME.aEg:=⟨qUv,aAv.Low.qJV.dLS,qQv,qUu,by decide+kernel⟩
def qMF:a9d:=⟨aAv.Low.qSb,qUy,4105,2019925433,901,3000,1075,0,128,830,86170221647538851816630591793828,233863991549338920,113524155173561664914453888⟩
theorem qOS:qMF.aEg:=⟨qUv,aAv.Low.qJW.dLS,qQw,qUu,by decide+kernel⟩
def qMG:a9d:=⟨aAv.Low.qSc,qUy,4105,2019925433,901,3000,1075,0,128,830,77860549081838250703148041242432,233863991549338920,129644026550384031671938304⟩
theorem qOT:qMG.aEg:=⟨qUv,aAv.Low.qJX.dLS,qQx,qUu,by decide+kernel⟩
def qMH:a9d:=⟨aAv.Low.qSd,qUy,4105,2019925433,901,3000,1075,0,128,830,87131758711792584836079593091504,233863991549338920,141540173630592262935434688⟩
theorem qOU:qMH.aEg:=⟨qUv,aAv.Low.qJY.dLS,qQy,qUu,by decide+kernel⟩
def qMI:a9d:=⟨aAv.Low.qSe,qUy,4105,2019925433,901,3000,1075,0,128,830,83474365479157694960442072415566,233863991549338920,158311073742991565521667776⟩
theorem qOV:qMI.aEg:=⟨qUv,aAv.Low.qJZ.dLS,qQz,qUu,by decide+kernel⟩
def qMJ:a9d:=⟨aAv.Low.qSf,qUy,4105,2019925433,901,3000,1075,0,128,830,81908538805836013171607007183696,233863991549338920,167473496627450694640133760⟩
theorem qOW:qMJ.aEg:=⟨qUv,aAv.Low.qJ0.dLS,qQA,qUu,by decide+kernel⟩
def qMK:a9d:=⟨aAv.Low.qSg,qUy,4105,2019925433,901,3000,1075,0,128,830,83377466632168443228755278914984,233863991549338920,174743056506143152664352288⟩
theorem qOX:qMK.aEg:=⟨qUv,aAv.Low.qJ1.dLS,qQB,qUu,by decide+kernel⟩
def qML:a9d:=⟨aAv.Low.qSh,qUy,4105,2019925433,901,3000,1075,0,128,830,84898657398070543421801539096488,233863991549338920,173217127561920726350016960⟩
theorem qOY:qML.aEg:=⟨qUv,aAv.Low.qJ2.dLS,qQC,qUu,by decide+kernel⟩
def qMM:a9d:=⟨aAv.Low.qSi,qUy,4105,2019925433,901,3000,1075,0,128,830,86106922293526234266683443438728,233863991549338920,178204211644412519142543360⟩
theorem qOZ:qMM.aEg:=⟨qUv,aAv.Low.qJ3.dLS,qQD,qUu,by decide+kernel⟩
def qMN:a9d:=⟨aAv.Low.qSj,qUy,4105,2019925433,901,3000,1075,0,128,830,86198112269271094493790342764298,233863991549338920,176077074371998613532350672⟩
theorem qO0:qMN.aEg:=⟨qUv,aAv.Low.qJ4.dLS,qQE,qUu,by decide+kernel⟩
def qMO:a9d:=⟨aAv.Low.qSk,qUy,4105,2019925433,901,3000,1075,0,128,830,86308046637391207662903638500512,233863991549338920,175835231917802372749408960⟩
theorem qO1:qMO.aEg:=⟨qUv,aAv.Low.qJ5.dLS,qQF,qUu,by decide+kernel⟩
def qMP:a9d:=⟨aAv.Low.qSl,qUy,4105,2019925433,901,3000,1075,0,128,830,86435948041979622617690376914970,233863991549338920,172457493905109044172346288⟩
theorem qO2:qMP.aEg:=⟨qUv,aAv.Low.qJ6.dLS,qQG,qUu,by decide+kernel⟩
def qMQ:a9d:=⟨aAv.Low.qSm,qUy,4105,2019925433,901,3000,1075,0,128,830,86505909966411915490119441435924,233863991549338920,170939032950242053700846720⟩
theorem qO3:qMQ.aEg:=⟨qUv,aAv.Low.qJ7.dLS,qQH,qUu,by decide+kernel⟩
def qMR:a9d:=⟨aAv.Low.qSn,qUy,4105,2019925433,901,3000,1075,0,128,1050,86580733570193553990817427825082,233863991549338920,175169957626005698388515760⟩
theorem qO4:qMR.aEg:=⟨qUv,aAv.Low.na1.dLS,qQI,qUu,by decide+kernel⟩
def qMS:a9d:=⟨aAv.Low.qSo,qUy,4105,2019925433,901,3000,1075,0,128,1050,88106875394966505975417714018804,233863991549338920,175994647370990002333856000⟩
theorem qO5:qMS.aEg:=⟨qUv,aAv.Low.qJ8.dLS,qQJ,qUu,by decide+kernel⟩
theorem kDK:dQB 1075 1336 0 128 830 1050 901 3000:=
 ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single qOy) (Row.single qOz)) (Row.extend 3 (Row.single qOA) (Row.single qOB))) (Row.extend 6 (Row.extend 5 (Row.single qOC) (Row.single qOD)) (Row.extend 7 (Row.single qOE) (Row.single qOF)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single qOG) (Row.single qOH)) (Row.extend 11 (Row.single qOI) (Row.single qOJ))) (Row.extend 14 (Row.extend 13 (Row.single qOK) (Row.single qOL)) (Row.extend 16 (Row.single qOM) (Row.single qON))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single qOO) (Row.single qOP)) (Row.extend 28 (Row.single qOQ) (Row.single qOR))) (Row.extend 48 (Row.extend 40 (Row.single qOS) (Row.single qOT)) (Row.extend 56 (Row.single qOU) (Row.single qOV)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single qOW) (Row.single qOX)) (Row.extend 72 (Row.single qOY) (Row.single qOZ))) (Row.extend 78 (Row.extend 76 (Row.single qO0) (Row.single qO1)) (Row.extend 79 (Row.single qO2) (Row.single qO3)))))),
  (Row.extend 90 (Row.single qO4) (Row.single qO5))⟩
def qXF:a9d:=⟨aAv.Low.q2P,q44,2845,1977094433,3001,6000,1075,0,128,870,41566048281004412302041467705448,54041066286024870,21545946171700241807397036⟩
theorem qZL:qXF.aEg:=⟨q41,aAv.Low.qVf.dLS,q1n,q40,by decide+kernel⟩
def qXG:a9d:=⟨aAv.Low.q2Q,q44,2845,1977094433,3001,6000,1075,0,128,870,39452867901138823064527943490384,54041066286024870,18843971495512139203129164⟩
theorem qZM:qXG.aEg:=⟨q41,aAv.Low.qVg.dLS,q1o,q40,by decide+kernel⟩
def qXH:a9d:=⟨aAv.Low.q2R,q44,2845,1977094433,3001,6000,1075,0,128,870,37339809729648518845036946400552,54041066286024870,17276794324457195452934730⟩
theorem qZN:qXH.aEg:=⟨q41,aAv.Low.qVh.dLS,q1p,q40,by decide+kernel⟩
def qXI:a9d:=⟨aAv.Low.q2S,q44,2845,1977094433,3001,6000,1075,0,128,870,36670643512150702561703933926800,54041066286024870,16895705060253511191187140⟩
theorem qZO:qXI.aEg:=⟨q41,aAv.Low.qVi.dLS,q1q,q40,by decide+kernel⟩
def qXJ:a9d:=⟨aAv.Low.q2T,q44,2845,1977094433,3001,6000,1075,0,128,870,36001477294652886278370921453048,54041066286024870,15785401782735403259072712⟩
theorem qZP:qXJ.aEg:=⟨q41,aAv.Low.qVj.dLS,q1r,q40,by decide+kernel⟩
def qXK:a9d:=⟨aAv.Low.q2U,q44,2845,1977094433,3001,6000,1075,0,128,870,35332433285530355013060436104528,54041066286024870,15562881131513275857157164⟩
theorem qZQ:qXK.aEg:=⟨q41,aAv.Low.qVk.dLS,q1s,q40,by decide+kernel⟩
def qXL:a9d:=⟨aAv.Low.q2V,q44,2845,1977094433,3001,6000,1075,0,128,870,34663267068032538729727423630776,54041066286024870,14554893480235389280841856⟩
theorem qZR:qXL.aEg:=⟨q41,aAv.Low.qVl.dLS,q1t,q40,by decide+kernel⟩
def qXM:a9d:=⟨aAv.Low.q2W,q44,2845,1977094433,3001,6000,1075,0,128,870,34174602620830694065666975124688,54041066286024870,15203591008694800601205456⟩
theorem qZS:qXM.aEg:=⟨q41,aAv.Low.qVm.dLS,q1u,q40,by decide+kernel⟩
def qXN:a9d:=⟨aAv.Low.q2X,q44,2845,1977094433,3001,6000,1075,0,128,870,33685938173628849401606526618600,54041066286024870,16467691777439989243689456⟩
theorem qZT:qXN.aEg:=⟨q41,aAv.Low.qVn.dLS,q1v,q40,by decide+kernel⟩
def qXO:a9d:=⟨aAv.Low.q2Y,q44,2845,1977094433,3001,6000,1075,0,128,870,33197273726427004737546078112512,54041066286024870,17488059822579193412655896⟩
theorem qZU:qXO.aEg:=⟨q41,aAv.Low.qVo.dLS,q1w,q40,by decide+kernel⟩
def qXP:a9d:=⟨aAv.Low.q2Z,q44,2845,1977094433,3001,6000,1075,0,128,870,32708609279225160073485629606424,54041066286024870,18509195797947727058565585⟩
theorem qZV:qXP.aEg:=⟨q41,aAv.Low.qVp.dLS,q1x,q40,by decide+kernel⟩
def qXQ:a9d:=⟨aAv.Low.q20,q44,2845,1977094433,3001,6000,1075,0,128,870,30234547567142912615449504581264,54041066286024870,16794700337044698109823504⟩
theorem qZW:qXQ.aEg:=⟨q41,aAv.Low.qVq.dLS,q1y,q40,by decide+kernel⟩
def qXR:a9d:=⟨aAv.Low.q21,q44,2845,1977094433,3001,6000,1075,0,128,870,27760485855060665157413379556104,54041066286024870,14731958522752650011757792⟩
theorem qZX:qXR.aEg:=⟨q41,aAv.Low.qVr.dLS,q1z,q40,by decide+kernel⟩
def qXS:a9d:=⟨aAv.Low.q22,q44,2845,1977094433,3001,6000,1075,0,128,870,22812362430896170241341129505784,54041066286024870,10881098392572960370316800⟩
theorem qZY:qXS.aEg:=⟨q41,aAv.Low.qVs.dLS,q1A,q40,by decide+kernel⟩
def qXT:a9d:=⟨aAv.Low.q23,q44,2845,1977094433,3001,6000,1075,0,128,870,20752145123091936215607375812856,54041066286024870,10167718326324004397157584⟩
theorem qZZ:qXT.aEg:=⟨q41,aAv.Low.qVt.dLS,q1B,q40,by decide+kernel⟩
def qXU:a9d:=⟨aAv.Low.q24,q44,2845,1977094433,3001,6000,1075,0,128,870,18691805606912417171851094994696,54041066286024870,10251181555352417735989648⟩
theorem qZ0:qXU.aEg:=⟨q41,aAv.Low.qVu.dLS,q1C,q40,by decide+kernel⟩
def qXV:a9d:=⟨aAv.Low.q25,q44,2845,1977094433,3001,6000,1075,0,128,870,16632909371665820486338680751380,54041066286024870,10348301462160237065669664⟩
theorem qZ1:qXV.aEg:=⟨q41,aAv.Low.qVv.dLS,q1D,q40,by decide+kernel⟩
def qXW:a9d:=⟨aAv.Low.q26,q44,2845,1977094433,3001,6000,1075,0,128,870,15437419982968571683609063454604,54041066286024870,11897043629965310737588480⟩
theorem qZ2:qXW.aEg:=⟨q41,aAv.Low.qVw.dLS,q1E,q40,by decide+kernel⟩
def qXX:a9d:=⟨aAv.Low.q27,q44,2845,1977094433,3001,6000,1075,0,128,870,14330172050479877482972951755696,54041066286024870,16346329077767002779282100⟩
theorem qZ3:qXX.aEg:=⟨q41,aAv.Low.qVx.dLS,q1F,q40,by decide+kernel⟩
def qXY:a9d:=⟨aAv.Low.q28,q44,2845,1977094433,3001,6000,1075,0,128,870,13495095572733750752189682032106,54041066286024870,17549629517751912458796024⟩
theorem qZ4:qXY.aEg:=⟨q41,aAv.Low.qVy.dLS,q1G,q40,by decide+kernel⟩
def qXZ:a9d:=⟨aAv.Low.q29,q44,2845,1977094433,3001,6000,1075,0,128,870,12195609584901056331178015968822,54041066286024870,20046399921215631877898016⟩
theorem qZ5:qXZ.aEg:=⟨q41,aAv.Low.qVz.dLS,q1d,q40,by decide+kernel⟩
def qX0:a9d:=⟨aAv.Low.q3a,q44,2845,1977094433,3001,6000,1075,0,128,870,13648215476535075578092249401480,54041066286024870,21745987519060993174095888⟩
theorem qZ6:qX0.aEg:=⟨q41,aAv.Low.qVA.dLS,q1e,q40,by decide+kernel⟩
def qX1:a9d:=⟨aAv.Low.q3b,q44,2845,1977094433,3001,6000,1075,0,128,870,13076501193376228795380734970342,54041066286024870,24778286391798130650757330⟩
theorem qZ7:qX1.aEg:=⟨q41,aAv.Low.qVB.dLS,q1f,q40,by decide+kernel⟩
def qX2:a9d:=⟨aAv.Low.q3c,q44,2845,1977094433,3001,6000,1075,0,128,870,13061987155614586435117008692760,54041066286024870,26589512079181906431855232⟩
theorem qZ8:qX2.aEg:=⟨q41,aAv.Low.qVC.dLS,q1g,q40,by decide+kernel⟩
def qX3:a9d:=⟨aAv.Low.q3d,q44,2845,1977094433,3001,6000,1075,0,128,870,13300564763359785256146936581724,54041066286024870,26822083497985136953895520⟩
theorem qZ9:qX3.aEg:=⟨q41,aAv.Low.qVD.dLS,q1h,q40,by decide+kernel⟩
def qX4:a9d:=⟨aAv.Low.q3e,q44,2845,1977094433,3001,6000,1075,0,128,870,13490067339690966264519787072896,54041066286024870,27593277723574030057877028⟩
theorem q0a:qX4.aEg:=⟨q41,aAv.Low.qVE.dLS,q1i,q40,by decide+kernel⟩
def qX5:a9d:=⟨aAv.Low.q3f,q44,2845,1977094433,3001,6000,1075,0,128,870,13521861823759345828301921929458,54041066286024870,27462141663472368896442840⟩
theorem q0b:qX5.aEg:=⟨q41,aAv.Low.qVF.dLS,q1j,q40,by decide+kernel⟩
def qX6:a9d:=⟨aAv.Low.q3g,q44,2845,1977094433,3001,6000,1075,0,128,870,13542019803047598978014765512236,54041066286024870,26881102786234650385361280⟩
theorem q0c:qX6.aEg:=⟨q41,aAv.Low.qVG.dLS,q1k,q40,by decide+kernel⟩
def qX7:a9d:=⟨aAv.Low.q3h,q44,2845,1977094433,3001,6000,1075,0,128,1050,13564817530827727711233761922456,54041066286024870,26845427842146178270692224⟩
theorem q0d:qX7.aEg:=⟨q41,aAv.Low.qVH.dLS,q1l,q40,by decide+kernel⟩
def qX8:a9d:=⟨aAv.Low.q3i,q44,2845,1977094433,3001,6000,1075,0,128,1050,13804429256287730454606296192640,54041066286024870,27531207866776293174296064⟩
theorem q0e:qX8.aEg:=⟨q41,aAv.Low.qVI.dLS,q1m,q40,by decide+kernel⟩
theorem kDP:dQB 1075 1336 0 128 870 1050 3001 6000:=
 ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single qZL) (Row.extend 2 (Row.single qZM) (Row.single qZN))) (Row.extend 5 (Row.extend 4 (Row.single qZO) (Row.single qZP)) (Row.extend 6 (Row.single qZQ) (Row.single qZR)))) (Row.extend 10 (Row.extend 8 (Row.single qZS) (Row.extend 9 (Row.single qZT) (Row.single qZU))) (Row.extend 12 (Row.extend 11 (Row.single qZV) (Row.single qZW)) (Row.extend 14 (Row.single qZX) (Row.single qZY))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single qZZ) (Row.extend 20 (Row.single qZ0) (Row.single qZ1))) (Row.extend 32 (Row.extend 28 (Row.single qZ2) (Row.single qZ3)) (Row.extend 40 (Row.single qZ4) (Row.single qZ5)))) (Row.extend 68 (Row.extend 56 (Row.single qZ6) (Row.extend 64 (Row.single qZ7) (Row.single qZ8))) (Row.extend 76 (Row.extend 72 (Row.single qZ9) (Row.single q0a)) (Row.extend 78 (Row.single q0b) (Row.single q0c)))))),
  (Row.extend 90 (Row.single q0d) (Row.single q0e))⟩
def q69:a9d:=⟨aAv.Low.raI,rbU,2025,1930319433,6001,11000,1075,0,128,960,7389787124146433594344138677492,13854749722921008,3236465655849004712390688⟩
theorem q8B:q69.aEg:=⟨rbS,aAv.Low.q5H.dLS,q9t,rbR,by decide+kernel⟩
def q7a:a9d:=⟨aAv.Low.raJ,rbU,2025,1930319433,6001,11000,1075,0,128,960,6638577374914308468231266411532,13854749722921008,2665616241411676317239343⟩
theorem q8C:q7a.aEg:=⟨rbS,aAv.Low.q5I.dLS,q9u,rbR,by decide+kernel⟩
def q7b:a9d:=⟨aAv.Low.raK,rbU,2025,1930319433,6001,11000,1075,0,128,960,6400747905042869455495685812308,13854749722921008,2385381058326885750469872⟩
theorem q8D:q7b.aEg:=⟨rbS,aAv.Low.q5J.dLS,q9v,rbR,by decide+kernel⟩
def q7c:a9d:=⟨aAv.Low.raL,rbU,2025,1930319433,6001,11000,1075,0,128,960,6162948969893333772690122300556,13854749722921008,2201424844895231400549705⟩
theorem q8E:q7c.aEg:=⟨rbS,aAv.Low.q5K.dLS,q9w,rbR,by decide+kernel⟩
def q7d:a9d:=⟨aAv.Low.raM,rbU,2025,1930319433,6001,11000,1075,0,128,960,5989303485462694272850459567476,13854749722921008,2629372569168570518889450⟩
theorem q8F:q7d.aEg:=⟨rbS,aAv.Low.q5L.dLS,q9x,rbR,by decide+kernel⟩
def q7e:a9d:=⟨aAv.Low.raN,rbU,2025,1930319433,6001,11000,1075,0,128,960,5815658001032054773010796834396,13854749722921008,2995492594705022550008610⟩
theorem q8G:q7e.aEg:=⟨rbS,aAv.Low.q5M.dLS,q9y,rbR,by decide+kernel⟩
def q7f:a9d:=⟨aAv.Low.raO,rbU,2025,1930319433,6001,11000,1075,0,128,960,4936080280918330621106088836148,13854749722921008,2340722671732592968788520⟩
theorem q8H:q7f.aEg:=⟨rbS,aAv.Low.q5N.dLS,q9z,rbR,by decide+kernel⟩
def q7g:a9d:=⟨aAv.Low.raP,rbU,2025,1930319433,6001,11000,1075,0,128,960,3690335654773471760603981593860,13854749722921008,1593483987094785583941120⟩
theorem q8I:q7g.aEg:=⟨rbS,aAv.Low.q5O.dLS,q9A,rbR,by decide+kernel⟩
def q7h:a9d:=⟨aAv.Low.raQ,rbU,2025,1930319433,6001,11000,1075,0,128,960,2958205148971927576367551669968,13854749722921008,1645893901431518656196136⟩
theorem q8J:q7h.aEg:=⟨rbS,aAv.Low.q5P.dLS,q9B,rbR,by decide+kernel⟩
def q7i:a9d:=⟨aAv.Low.raR,rbU,2025,1930319433,6001,11000,1075,0,128,960,2745862321665395778283706729616,13854749722921008,1948051624185350712118440⟩
theorem q8K:q7i.aEg:=⟨rbS,aAv.Low.q5Q.dLS,q9C,rbR,by decide+kernel⟩
def q7j:a9d:=⟨aAv.Low.raS,rbU,2025,1930319433,6001,11000,1075,0,128,960,2400793767958990924476781166628,13854749722921008,3172433774814522739750400⟩
theorem q8L:q7j.aEg:=⟨rbS,aAv.Low.q5R.dLS,q9D,rbR,by decide+kernel⟩
def q7k:a9d:=⟨aAv.Low.raT,rbU,2025,1930319433,6001,11000,1075,0,128,960,2169900965458036339214218009470,13854749722921008,3484702951079310388410912⟩
theorem q8M:q7k.aEg:=⟨rbS,aAv.Low.q5S.dLS,q9E,rbR,by decide+kernel⟩
def q7l:a9d:=⟨aAv.Low.raU,rbU,2025,1930319433,6001,11000,1075,0,128,960,2428388620326723493292158202796,13854749722921008,3885209368729303442798176⟩
theorem q8N:q7l.aEg:=⟨rbS,aAv.Low.q5T.dLS,q9F,rbR,by decide+kernel⟩
def q7m:a9d:=⟨aAv.Low.raV,rbU,2025,1930319433,6001,11000,1075,0,128,960,2326826176518722259877950474864,13854749722921008,4306779802277281855453416⟩
theorem q8O:q7m.aEg:=⟨rbS,aAv.Low.q5U.dLS,q9G,rbR,by decide+kernel⟩
def q7n:a9d:=⟨aAv.Low.raW,rbU,2025,1930319433,6001,11000,1075,0,128,960,2324346086704611361961478759768,13854749722921008,4787662544991026251012836⟩
theorem q8P:q7n.aEg:=⟨rbS,aAv.Low.q5V.dLS,q9H,rbR,by decide+kernel⟩
def q7o:a9d:=⟨aAv.Low.raX,rbU,2025,1930319433,6001,11000,1075,0,128,960,2400557773253023379848157142408,13854749722921008,4895163590311948729573760⟩
theorem q8Q:q7o.aEg:=⟨rbS,aAv.Low.q5W.dLS,q9I,rbR,by decide+kernel⟩
def q7p:a9d:=⟨aAv.Low.raY,rbU,2025,1930319433,6001,11000,1075,0,128,1050,2413915855509759785029820548548,13854749722921008,4788448121865439042349520⟩
theorem q8R:q7p.aEg:=⟨rbS,aAv.Low.q5X.dLS,q9J,rbR,by decide+kernel⟩
def q7q:a9d:=⟨aAv.Low.raZ,rbU,2025,1930319433,6001,11000,1075,0,128,1050,2456631235615566632036168659968,13854749722921008,4787404445350551230253600⟩
theorem q8S:q7q.aEg:=⟨rbS,aAv.Low.q5Y.dLS,q9K,rbR,by decide+kernel⟩
theorem kDU:dQB 1075 1336 0 128 960 1050 6001 11000:=
 ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single q8B) (Row.single q8C)) (Row.extend 6 (Row.single q8D) (Row.single q8E))) (Row.extend 12 (Row.extend 10 (Row.single q8F) (Row.single q8G)) (Row.extend 16 (Row.single q8H) (Row.single q8I)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single q8J) (Row.single q8K)) (Row.extend 40 (Row.single q8L) (Row.single q8M))) (Row.extend 64 (Row.extend 56 (Row.single q8N) (Row.single q8O)) (Row.extend 72 (Row.single q8P) (Row.single q8Q))))),
  (Row.extend 90 (Row.single q8R) (Row.single q8S))⟩
theorem uIJ:dQD 1075 1336 0 128 false:=⟨kDF,kDK,kDP,kDU⟩
noncomputable section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{g:a5j}{s:K}{U₀:Finset K}{h m:ℕ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem rRL(hl:1145≤h)(hu:h≤1336)(hm:m<793)(shift:m+384≤h)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a) ∧
   h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→dQC g s U₀ h τ C):
  kDA g s U₀ h m:=by
 intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph asH
 rw[show n9Z h m=false by unfold n9Z;exact decide_eq_false (by omega)]
 have top:h≤5588:=by omega
 exact uIJ.agx hl (by omega) hu (Nat.zero_le m) (by omega) (by omega)
  hx hy ha ha' hb hb' on₀ (dRj ch agree he (by omega) top hs)
  (dRl h) (dRk top) hs ch agree he lif law graph asH (dRm h).le
end
end ahk.Geo.ahm.ahl.dQA.Low
end
end
