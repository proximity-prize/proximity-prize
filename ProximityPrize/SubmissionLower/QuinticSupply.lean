import ProximityPrize.SubmissionLower.Iris7112
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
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
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace Koala7014.ShiftedBasis.Compression
open Polynomial Finset
open scoped Polynomial Classical
variable{L α:Type*} [Field L]
local notation "F" => BaseField L
local notation "U" => Poly4 L
local notation "ι" => algebraMap L[X] (BaseField L)
local notation "Y" => (MvPolynomial.X (0:Fin 4) : Poly4 L)

abbrev n0ag:=Finset (Fin 262144)

def n4Rr(A:α→n0ag)(x y:α):=(A x ∩ A y).card
def load72(A:α→n0ag)(s:Finset α)(x:α):= ∑y∈s,n4Rr A x y
def n2hs(A:α→n0ag)(s:Finset α):= ∑x∈s,load72 A s x

variable{A:α→n0ag}{s Γ:Finset α}{x:α}{m:ℕ}

theorem n4Rs(A:α→n0ag)(x y:α):n4Rr A x y=n4Rr A y x:=by
 rw[n4Rr,n4Rr,inter_comm]

theorem n2ht(hx:x∉s)(h:(A x).card=178305):
  n2hs A (insert x s)=178305+2*load72 A s x+n2hs A s:=by
 unfold n2hs load72
 rw[sum_insert hx,sum_insert hx]
 have hs:n4Rr A x x=178305:=by simp[n4Rr,h]
 simp_rw [sum_insert hx]
 rw[sum_add_distrib,hs]
 have hsym: ∑y∈s,n4Rr A y x= ∑y∈s,n4Rr A x y:=
  sum_congr rfl fun y _=>n4Rs A y x
 rw[hsym]
 ring

theorem n2hu(h:∀i∈s,(A i).card=178305):
  s.card*(s.card*121279)≤n2hs A s:=by
 let f (i:α) (j:Fin 262144):=if j∈A i then (1:ℕ) else 0
 let g (j:Fin 262144):= ∑i∈s,f i j
 have ha: ∑j,g j=s.card*178305:=by
  unfold g
  rw[sum_comm]
  have he (i) (hi:i∈s): ∑j,f i j=178305:=by simp[f,h i hi]
  rw[sum_congr rfl he,sum_const,smul_eq_mul]
 have hb: ∑j,g j^2=n2hs A s:=by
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

/-- At minimum n2hs no exchange reduces the overlap. -/
theorem n0jZ(A:α→n0ag)(h:∀i∈Γ,(A i).card=178305)
  (hs:m+1≤Γ.card):
  ∃s⊆Γ,s.card=m+1∧ ∀z∈Γ,z∉s →
   s.card*121279≤178305+load72 A s z:=by
 obtain⟨s,hs,hmin⟩:=exists_min_image _ (n2hs A) (powersetCard_nonempty.mpr hs)
 obtain⟨hsub,hc⟩:=mem_powersetCard.mp hs
 refine⟨s,hsub,hc,fun z hz hzs=> ?_⟩
 have hle (i) (hi:i∈s):load72 A s i≤178305+load72 A s z:=by
  have hn:z∉s.erase i:=fun e=>hzs (mem_of_mem_erase e)
  have h₀:=hmin (insert z (s.erase i)) (mem_powersetCard.mpr
   ⟨insert_subset hz ((erase_subset i s).trans hsub),by
    rw[card_insert_of_notMem hn,card_erase_of_mem hi,hc];omega⟩)
  have h₁:=n2ht (s:=s.erase i) (notMem_erase i s) (h i (hsub hi))
  rw[insert_erase hi] at h₁
  rw[h₁,n2ht hn (h z hz)] at h₀
  have e (x):load72 A (s.erase i) x+n4Rr A x i=load72 A s x:=
   sum_erase_add _ _ hi
  have e':n4Rr A i i=178305:=by simp[n4Rr,h i (hsub hi)]
  have:=e i
  have:=e z
  omega
 have ht:=(n2hu (A:=A) fun i hi=>h i (hsub hi)).trans
  (sum_le_card_nsmul s _ _ hle)
 rw[smul_eq_mul] at ht
 exact le_of_mul_le_mul_left ht (by omega)

def n0oS(v:α→F)(s:Finset α)(i:α):U:=
 ∏j∈s.erase i,(Y-MvPolynomial.C (v j))

theorem n0oT(v:α→F)(s:Finset α):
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

theorem n0uA{v:α→F}(hv:Set.InjOn v s)(hc:s.card=m+1):
  Submodule.span F (s.image (n0oS v s):Set U)=Submodule.span F (powers L m):=by
 refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
 · intro p hp
   obtain⟨i,hi,rfl⟩:=mem_image.mp hp
   simpa[n0oS,card_erase_of_mem hi,hc] using n0oT v (s.erase i)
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
 exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem (n0oS v s) hj))

variable{k:ℕ}

theorem n0J6{D W:L[X]}(hd:D≠0)(hw:W≠0)(h:D.natDegree=178305)
  (hh:(m+1)*121279≤178305+W.natDegree):
  ∃g:L[X], ∀p:L[X],W∣D*p→p.natDegree≤ m*k →
   ∃q,p=g*q∧q.natDegree≤(k-121279)*m+235362:=by
 let c:=GCDMonoid.gcd W D
 obtain⟨g,hg⟩:c∣W:=gcd_dvd_left W D
 have hn:c≠0:=left_ne_zero_of_mul (hg ▸ hw)
 have hn':g≠0:=right_ne_zero_of_mul (hg ▸ hw)
 have hcg:W.natDegree=c.natDegree+g.natDegree:=by rw[hg,natDegree_mul hn hn']
 have hc:c.natDegree≤178305:=(natDegree_le_of_dvd (gcd_dvd_right W D) hd).trans h.le
 refine⟨g,fun p hp he=> ?_⟩
 have hq:W∣c*p:=dvd_gcd_mul_iff_dvd_mul.mpr hp
 rw[hg] at hq
 obtain⟨q,hq⟩:=(mul_dvd_mul_iff_left hn).mp hq
 refine⟨q,hq,?_⟩
 by_cases hq':q=0
 · simp[hq']
 rw[hq,natDegree_mul hn' hq'] at he
 have hr:m*k≤(k-121279)*m+121279*m:=by
  rw[←add_mul,mul_comm m]
  exact Nat.mul_le_mul_right m (by omega)
 omega

theorem n2zA(v:α→ L[X])(i:α)(s:Finset α)(f:L[X])(z:F):
  jet f z (n0oS (fun i=>ι (v i)) s i)=ι (∏j∈s.erase i,(f-v j)):=by
 simp[jet,n0oS]

theorem n3S2(v:α→ L[X]){i:α}(hi:i∈s)(z:F):
  ∃g:L[X], ∀j∈s, ∃q:L[X],
   jet (v i) z (n0oS (fun i=>ι (v i)) s j)=ι (g*q)∧q.natDegree≤0:=by
 refine⟨∏l∈s.erase i,(v i-v l),fun j hj=> ?_⟩
 rw[n2zA]
 by_cases h:i=j
 · subst j
   exact⟨1,by simp⟩
 refine⟨0,?_,by simp⟩
 rw[prod_eq_zero (mem_erase.mpr ⟨h,hi⟩) (sub_self _),mul_zero]

variable{v:α→ L[X]}{node word:Fin 262144→ L}

theorem n4Rt(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178305)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hk:∀i∈Γ,(v i).natDegree≤k)
  (hs:s⊆Γ)(hc:s.card=m+1){i:α}(hi:i∈Γ)
  (hu:s.card*121279≤178305+load72 A s i)(z:F):
  ∃g:L[X], ∀j∈s, ∃q:L[X],
   jet (v i) z (n0oS (fun i=>ι (v i)) s j)=ι (g*q) ∧
    q.natDegree≤(k-121279)*m+235362:=by
 let D:=subVanishPoly node (A i)
 let f (j:α):=subVanishPoly node (A i ∩ A j)
 let W:= ∏j∈s,f j
 have hf (j:α) (_:j∈s):f j≠0:=subVanishPoly_ne_zero _ _
 have dw:W.natDegree=load72 A s i:=by
  unfold W
  rw[natDegree_prod s f hf]
  simp only[f,subVanishPoly_natDegree,load72,n4Rr]
 have dd:D.natDegree=178305:=by simp only[D,subVanishPoly_natDegree,hA i hi]
 obtain⟨g,hg⟩:=n0J6 (k:=k) (m:=m) (show D≠0 from subVanishPoly_ne_zero _ _)
  (show W≠0 from prod_ne_zero_iff.mpr hf) dd (by rwa[dw,←hc])
 have hd (j) (hj:j∈s):f j∣v i-v j:=by
  refine subVanishPoly_dvd_of_eval_eq_zero hn fun l hl=> ?_
  rw[Polynomial.eval_sub,he i hi l (mem_inter.mp hl).1,he j (hs hj) l (mem_inter.mp hl).2,sub_self]
 refine⟨g,fun j hj=> ?_⟩
 have hvg:f j∣D:=by
  unfold f D subVanishPoly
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
 exact⟨q,by rw[n2zA,hq],hq'⟩

/-- Each basis element omits one of the selected polynomials. On an outside
label all products share the overlap factors, up to one copy of its locator.
At a selected label only one of the products can be nonzero. -/
theorem n0j0(m:ℕ)(hn:Function.Injective node)(hA:∀i∈Γ,(A i).card=178305)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U)=Submodule.span F (powers L m)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121279)*m+235362:=by
 have ht:=IsFractionRing.injective L[X] F
 by_cases h:m+1≤Γ.card
 · obtain⟨s,hs,hc,hgood⟩:=n0jZ A hA h
   have hin:Set.InjOn (fun i=>ι (v i)) s:=
    fun i hi j hj hij=>hv (hs hi) (hs hj) (ht hij)
   refine⟨_,n0uA hin hc,fun i hi z=> ?_⟩
   by_cases hi':i∈s
   · obtain⟨g,hg⟩:=n3S2 v hi' z
     refine⟨g,fun p hp=> ?_⟩
     obtain⟨j,hj,rfl⟩:=mem_image.mp hp
     obtain⟨q,hq,hl⟩:=hg j hj
     exact⟨q,hq,le_trans hl (Nat.zero_le _)⟩
   obtain⟨g,hg⟩:=n4Rt hn hA he hk hs hc hi (hgood i hi hi') z
   refine⟨g,fun p hp=> ?_⟩
   obtain⟨j,hj,rfl⟩:=mem_image.mp hp
   exact hg j hj
 obtain⟨s,hs,hc⟩:=Infinite.exists_superset_card_eq (Γ.image v) (m+1)
  (card_image_le.trans (by omega))
 have hin:Set.InjOn (fun x:L[X]=>ι x) s:=ht.injOn
 refine⟨_,n0uA hin hc,fun i hi z=> ?_⟩
 obtain⟨g,hg⟩:=n3S2 (fun x:L[X]=>x) (hs (mem_image_of_mem v hi)) z
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨j,hj,rfl⟩:=mem_image.mp hp
 obtain⟨q,hq,hl⟩:=hg j hj
 exact⟨q,hq,le_trans hl (Nat.zero_le _)⟩

theorem n0jY{d t u w:ℕ}(htd:t≤d)
  (hn:Function.Injective node)(hA:∀i∈Γ,178305≤(A i).card)
  (he:∀i∈Γ, ∀j∈A i,(v i).eval (node j)=word j)
  (hv:Set.InjOn v Γ)(hk:∀i∈Γ,(v i).natDegree≤k):
  ∃B:Finset U,(Submodule.span F (B:Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' Support4Cap d t u w 0)) ∧
   ∀i∈Γ, ∀z:F, ∃g:L[X], ∀p∈B, ∃q:L[X],jet (v i) z p=ι (g*q) ∧
    q.natDegree≤(k-121279)*(d-t)+235362+k*t:=by
 choose! A' hs hc using fun i hi=>exists_subset_card_eq (hA i hi)
 obtain⟨B,hB,huse⟩:=n0j0 (d-t) hn hc
  (fun i hi j hj=>he i hi j (hs i hi hj)) hv hk
 refine⟨_,product_span (u:=u) (w:=w) htd hB,fun i hi z=> ?_⟩
 obtain⟨g,hg⟩:=huse i hi z
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_image₂.mp hp
 obtain⟨q,hq,h₀⟩:=hg a ha
 obtain⟨r,hr,h₁⟩:=tail_jet _ hb _ (hk i hi) z
 refine⟨q*r,?_,natDegree_mul_le.trans (Nat.add_le_add h₀ h₁)⟩
 rw[map_mul,hq,hr,←map_mul,mul_assoc]

end Koala7014.ShiftedBasis.Compression

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace Koala7014.IsolatedJet22J
open Polynomial MvPolynomial
open K1 (K)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap)
def n2Fy(_T k:ℕ)(L0:Cap4):ℕ:=
 (k-121279)*(L0.1-L0.2.1)+235362+k*L0.2.1
def n0az(T k:ℕ)(L0:Cap4):ℕ:=
 let lam:ℕ:=n2Fy T k L0
 let D:ℕ:=129*p7000
 let num:ℕ:=D-1000*lam
 max 89000 ((40000*D*(D+num)+num*num-1)/(num*num))
lemma n4PJ(T k:ℕ)(L0:Cap4)
  (heps:1000*n2Fy T k L0<129*p7000):
  let ε:ℚ:=1-(1000*(n2Fy T k L0:ℚ))/(129*(p7000:ℚ))
  (10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)≤(n0az T k L0:ℚ):=by
 intro ε
 unfold n0az
 dsimp only
 set lam:=n2Fy T k L0
 set D:ℕ:=129*p7000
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
  rw[show(129*(p7000:ℚ))=(D:ℚ) by push_cast [D];ring]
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
end Koala7014.IsolatedJet22J
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
namespace Curve
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala6971.Order2 (hasse2)
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.ShiftedBasis (shiftedGen)
structure Agrees72 where
 support:Finset I
 agreement:178305≤ support.card
structure Mark72(M:Model) (S:Polynomial K) where
 bad:Agrees72
 scalar_degree:S=0∨(S.natDegree:ℤ)≤(131072:ℤ)-1+M.overhead
 scalar_hits:∀i∈bad.support,S.eval (P1.node i)=M.word i
structure Family72(M:Model) (Γ:Finset K) where
 scalar:Decoders
 mark:∀z∈Γ,Mark72 M (scalar z)
 distinct:Set.InjOn scalar Γ
def n4Ro(keep:Keep)(M:Model){Γ:Finset K}
  (F:Family72 M Γ)(γ:K):Fin 4→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (F.scalar γ)
 ![ι sL,if keep.first then ι sL.derivative else 0,if keep.second then ι (hasse2 sL) else 0,
  ι (Polynomial.C (algebraMap K L (M.label γ)))]
def n2y5(M:Model){Γ:Finset K}(F:Family72 M Γ)(γ:K):=
 let ι:=algebraMap (Polynomial L) BaseField
 let sL:=liftPoly (F.scalar γ)
 ![ι sL,ι sL.derivative,ι (hasse2 sL),ι (Polynomial.C (algebraMap K L (M.label γ)))]
theorem n2hw(keep:Keep)(M:Model)
  {Γ:Finset K}(F:Family72 M Γ)(γ:K)(a b:L[X]×L[X])(d t:ℕ)
  (idx:ℕ×ℕ×ℕ×ℕ)(hc:(keep.first=true∨idx.2.2.1=0) ∧
   (keep.second=true∨idx.2.2.2=0)):
  MvPolynomial.aeval (n4Ro keep M F γ) (shiftedGen a b d t idx) =
   MvPolynomial.aeval (n2y5 M F γ) (shiftedGen a b d t idx):=by
 rcases hc with ⟨h₁|h₁,h₂|h₂⟩ <;>
  simp[n4Ro,n2y5,shiftedGen,Koala7014.ShiftedBasis.linFormY,h₁,h₂]
end Curve
end Quartz71
end
end
section
/- Adapted from ZeroVertDiff7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Quartz71.Curve
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000
open ZeroVertDiff7000 (zero_vert_diff_node_dichotomy)
open Bezoutian4Cap7014
open Koala7000.IsolatedJet22J (Poly4 BaseField)
open Koala7014.Bezout4Cap (Cap4 Support4Cap Support4Cap_finite)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)
lemma n14P{ι: Type*}(Γ_C: Finset ι)(s_of: ι→ L[X])
    (hs_inj: Set.InjOn s_of Γ_C)
    (hs_deg:∀γ∈ Γ_C, (s_of γ).natDegree≤ 136597)
    (nodeL: P1.I→ L)(hnode_inj: Function.Injective nodeL)
    (wordL: P1.I→ L)
    (hagree:∀γ∈ Γ_C,
      178305≤ (Finset.univ.filter fun i: P1.I=>(s_of γ).eval (nodeL i)= wordL i).card)
    (a: ℕ)(ha_pos: 1≤ a)
    (hdich:∀i: P1.I,
      (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)= wordL i).card≤ a ∨
      (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠ wordL i).card≤ a):
    Γ_C.card < 7 * a:= by
  by_contra hge;push Not at hge
  let N: ℕ:= Γ_C.card
  let A: ι→ Finset P1.I:= fun γ=>
    Finset.univ.filter fun i: P1.I=>(s_of γ).eval (nodeL i)= wordL i
  let S: P1.I→ Finset ι:= fun i=>
    Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)= wordL i
  have hdiff_ge:∀γ₁∈ Γ_C, ∀γ₂∈ Γ_C, γ₁≠ γ₂→ 41708≤ (A γ₁ \ A γ₂).card:= by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    let dPoly: L[X]:= s_of γ₁ - s_of γ₂
    have hd_ne: dPoly≠ 0:= sub_ne_zero.mpr fun h=>hne (hs_inj hγ₁ hγ₂ h)
    have hd_deg: dPoly.natDegree≤ 136597:=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hs_deg γ₁ hγ₁) (hs_deg γ₂ hγ₂))
    have hinter_le: (A γ₁ ∩ A γ₂).card≤ 136597:= by
      have hroots_sub: (A γ₁ ∩ A γ₂).image nodeL ⊆ dPoly.roots.toFinset:= by
        intro x hx
        obtain⟨i, hi, rfl⟩:= Finset.mem_image.mp hx
        obtain⟨hi₁, hi₂⟩:= Finset.mem_inter.mp hi
        have h1: (s_of γ₁).eval (nodeL i)= wordL i:= (Finset.mem_filter.mp hi₁).2
        have h2: (s_of γ₂).eval (nodeL i)= wordL i:= (Finset.mem_filter.mp hi₂).2
        rw[Multiset.mem_toFinset, Polynomial.mem_roots hd_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, h1, h2, sub_self]
      calc (A γ₁ ∩ A γ₂).card
          = ((A γ₁ ∩ A γ₂).image nodeL).card:= (Finset.card_image_of_injective _ hnode_inj).symm
        _≤ dPoly.roots.toFinset.card:= Finset.card_le_card hroots_sub
        _≤ dPoly.roots.card:= Multiset.toFinset_card_le _
        _≤ dPoly.natDegree:= Polynomial.card_roots' dPoly
        _≤ 136597:= hd_deg
    have hsplit: (A γ₁ \ A γ₂).card + (A γ₁ ∩ A γ₂).card= (A γ₁).card:=
      Finset.card_sdiff_add_card_inter (A γ₁) (A γ₂)
    have hA1: 178305≤ (A γ₁).card:= hagree γ₁ hγ₁
    omega
  have hdouble: ∑γ₁∈ Γ_C, ∑γ₂∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card =
      ∑i: P1.I, (S i).card * (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠ wordL i).card:= by
    have hLHS:∀γ₁∈ Γ_C, ∀γ₂∈ Γ_C.erase γ₁,
        (A γ₁ \ A γ₂).card= ∑i: P1.I,
          if (s_of γ₁).eval (nodeL i)= wordL i∧ (s_of γ₂).eval (nodeL i)≠ wordL i then 1 else 0:= by
      intro γ₁ _ γ₂ _
      rw[←Finset.card_filter]
      exact congr_arg Finset.card (by
        ext i;simp only[A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and])
    calc ∑γ₁∈ Γ_C, ∑γ₂∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card
        = ∑γ₁∈ Γ_C, ∑γ₂∈ Γ_C.erase γ₁, ∑i: P1.I,
            if (s_of γ₁).eval (nodeL i)= wordL i∧ (s_of γ₂).eval (nodeL i)≠ wordL i then 1 else 0:=
          Finset.sum_congr rfl fun γ₁ hγ₁=>Finset.sum_congr rfl fun γ₂ hγ₂=>hLHS γ₁ hγ₁ γ₂ hγ₂
      _= ∑γ₁∈ Γ_C, ∑i: P1.I, ∑γ₂∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i)= wordL i∧ (s_of γ₂).eval (nodeL i)≠ wordL i then 1 else 0:=
          Finset.sum_congr rfl fun _ _=>Finset.sum_comm
      _= ∑i: P1.I, ∑γ₁∈ Γ_C, ∑γ₂∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i)= wordL i∧ (s_of γ₂).eval (nodeL i)≠ wordL i then 1 else 0:=
          Finset.sum_comm
      _= ∑i: P1.I, (S i).card *
            (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠ wordL i).card:= by
          refine Finset.sum_congr rfl fun i _=> ?_
          have hinner:∀γ₁∈ Γ_C,
              (∑γ₂∈ Γ_C.erase γ₁,
                if (s_of γ₁).eval (nodeL i)= wordL i∧ (s_of γ₂).eval (nodeL i)≠ wordL i
                then 1 else 0) =
              if (s_of γ₁).eval (nodeL i)= wordL i then
                (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠ wordL i).card else 0:= by
            intro γ₁ _
            split_ifs with h1
            · simp only[h1, true_and, ←Finset.card_filter]
              congr 1;ext γ₂
              simp only[Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hmem⟩, hne⟩;exact⟨hmem, hne⟩
              · rintro ⟨hmem, hne⟩
                refine⟨⟨fun hEq=>hne (hEq ▸ h1), hmem⟩, hne⟩
            · simp only[h1, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw[Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
  have hlo: 41708 * (N * (N - 1)) ≤
      ∑γ₁∈ Γ_C, ∑γ₂∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card:= by
    calc 41708 * (N * (N - 1))
        = ∑γ₁∈ Γ_C, ∑_γ₂∈ Γ_C.erase γ₁, 41708:= by
          have h1:∀γ₁∈ Γ_C, ∑_γ₂∈ Γ_C.erase γ₁, 41708= (N - 1) * 41708:= fun γ₁ hγ₁=>by
            rw[Finset.sum_const, Finset.card_erase_of_mem hγ₁, smul_eq_mul]
          rw[Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul];ring
      _≤ ∑γ₁∈ Γ_C, ∑γ₂∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card:=
          Finset.sum_le_sum fun γ₁ hγ₁=>Finset.sum_le_sum fun γ₂ hγ₂=>
            hdiff_ge γ₁ hγ₁ γ₂ (Finset.mem_erase.mp hγ₂).2 (Finset.mem_erase.mp hγ₂).1.symm
  have hhi: ∑i: P1.I, (S i).card *
        (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠ wordL i).card ≤
      262144 * (a * (N - a)):= by
    have hcard_I: Fintype.card P1.I= 262144:= by
      rw[show Fintype.card P1.I= Fintype.card (Fin (2 ^ 18)) from rfl, Fintype.card_fin]
      norm_num
    have hterm:∀i: P1.I,
        (S i).card * (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠ wordL i).card≤ a * (N - a):= by
      intro i
      let c:= (S i).card
      let c':= (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠ wordL i).card
      have hsum: c + c'= N:= Finset.card_filter_add_card_filter_not _
      have hquad:∀x y: ℕ, x + y= N→ x≤ a→ x * y≤ a * (N - a):= fun x y hxy hxa=>by
        have hy: y= N - x:= by omega
        rw[hy]
        zify [show x≤ N by omega, show a≤ N by omega]
        nlinarith
      rcases hdich i with h1 | h2
      · exact hquad c c' hsum h1
      · rw[mul_comm];exact hquad c' c (by omega) h2
    calc ∑i: P1.I, (S i).card * (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠ wordL i).card
        ≤ ∑_i: P1.I, a * (N - a):= Finset.sum_le_sum fun i _=>hterm i
      _= Fintype.card P1.I * (a * (N - a)):= by simp
      _= 262144 * (a * (N - a)):= by rw[hcard_I]
  have hcmp: 7 * a * (N - a)≤ N * (N - 1):=
    Nat.mul_le_mul hge (by omega)
  have hpos_prod: 1≤ a * (N - a):= by
    have: 1≤ N - a:= by omega
    nlinarith
  have hfinal: 41708 * (7 * a * (N - a))≤ 262144 * (a * (N - a)):=
    (Nat.mul_le_mul_left 41708 hcmp).trans (hlo.trans (hdouble.le.trans hhi))
  have hrew: 41708 * (7 * a * (N - a))= 291956 * (a * (N - a)):= by ring
  rw[hrew] at hfinal
  nlinarith
theorem n0qk
  (M:Model){Γ:Finset K}
  (F:Family72 M Γ)
  (hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5526)
  {L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 178305 0 L0 C)
  (hG0:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC)))=0)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (v_of:K→ Place (RatFunc L) (FiberX L (CurveK4 C hC)))
  (hv_z:∀γ∈Γ_C,
   Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
    (evalFX hC (MvPolynomial.X (3:Fin 4)) -
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (RatFunc.C (algebraMap K L (M.label γ))))<1)
  (hv_Y:∀γ∈Γ_C,
   Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
    (evalFX hC (MvPolynomial.X (0:Fin 4)) -
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (algebraMap (Polynomial L) (RatFunc L) (liftPoly (F.scalar γ))))<1):
  (Γ_C.card:ℚ) ≤
   (89/10:ℚ)*(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
 let Yk:FiberX L (CurveK4 C hC):=evalFX hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
   rw[←ker_evalFX hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have:=hC.cap_pos;simp[Support4Cap];omega
 have hpoleY_le:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk≤poleDiv4Cap hC:=fun v=>by
  rw[poleDivElem_apply hYk_ne v,poleDiv4Cap,poleDivOfSet_apply]
  have hm:=(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:BaseField) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
  one_le_deg_poleDiv4Cap hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 have hdegY_le_a:Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
   (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk)≤(a:ℤ):=by
  rw[ha_cast];exact Divisor.deg_mono _ _ hpoleY_le
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_C:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let s_of:K→ L[X]:=fun γ=>liftPoly (F.scalar γ)
 have hs_inj:Set.InjOn s_of Γ_C:=fun γ₁ hγ₁ γ₂ hγ₂ h=>
  F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
   (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
 have hs_deg:∀γ∈Γ_C,(s_of γ).natDegree≤136597:=fun γ hγ=>by
  dsimp only[s_of,liftPoly]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.overhead at hle
    omega
 let nodeL:P1.I→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective nodeL:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:P1.I→ L:=fun i=>algebraMap K L (M.word i)
 have hagree:∀γ∈Γ_C,
   178305≤(Finset.univ.filter fun i:P1.I=>(s_of γ).eval (nodeL i)=wordL i).card:=by
  intro γ hγ
  let B:=(F.mark γ (hΓ_sub hγ)).bad
  have hsub:B.support ⊆
    Finset.univ.filter fun i:P1.I=>(s_of γ).eval (nodeL i)=wordL i:=by
   intro i hi
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
   dsimp only[s_of,liftPoly,nodeL,wordL]
   rw[Polynomial.eval_map_apply,(F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
  exact le_trans B.agreement (Finset.card_le_card hsub)
 have hdich:∀i:P1.I,
   (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)=wordL i).card≤a ∨
   (Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠wordL i).card≤a:=by
  intro i
  have hv_z':∀γ∈Γ_C,
    Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
     (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)))<1:=
   fun γ hγ=>by rw[←evalFX_X3 hC];exact hv_z γ hγ
  rcases zero_vert_diff_node_dichotomy (CurveK4.tame_K0 C hC) hG0 Yk hYk_ne
    Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (nodeL i) (wordL i) with h1 | h2
  · left
    have:((Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)=wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h1 hdegY_le_a
    omega
  · right
    have:((Γ_C.filter fun γ=>(s_of γ).eval (nodeL i)≠wordL i).card:ℤ)≤(a:ℤ):=
     le_trans h2 hdegY_le_a
    omega
 have hlt:Γ_C.card<7*a:=
  n14P Γ_C s_of hs_inj hs_deg nodeL hnode_inj wordL hagree a ha_pos
   hdich
 rw[←ha_cast]
 have hq:(Γ_C.card:ℚ)≤7*(a:ℚ):=by
  have hnat:Γ_C.card≤7*a:=le_of_lt hlt
  exact_mod_cast hnat
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 push_cast
 linarith
end
end Quartz71.Curve
end
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzLifts -/
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Quartz71.Curve
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap Support4Cap3 deg4Cap Support4Cap_finite
 zero_mem_Support4Cap)
open Koala7014.ShiftedBasis (PopovBasis rowWt shiftedIndex mem_shiftedIndex shiftedGen
 shiftedGen_aeval_jet shiftedGen_span_eq_support4Cap_span one_mem_shiftedGen_span
 shiftedGen_sup_val_eq_support4Cap shifted_basis_dichotomy subVanishPoly)
open CurveRR7000 CurveRRConst7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000
 SurfaceInter7000 CurveFiberDeg7000 TameJung7000 Castelnuovo7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (ringChar_L baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap embed3)
open BranchContactCore7000 MobileSystem7000 CoreMode0Hodge7000 CoreMode1Hodge7014
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 n2Fy n0az n4PJ)
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
lemma n2Kq(keep:Keep)
  (M:Model){Γ:Finset K}(F:Family72 M Γ)
  {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}(hC:IsolatedCurve22J_7014 T k L0 C)
  (Γ_C:Finset K)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (n4Ro keep M F γ) p)))<1):
  let Γ_miss:=Γ_C.filter fun γ=>
   Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
  2*(Γ_miss.card:ℤ) +
   Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (diffDiv (RatFunc L) (FiberX L (CurveK4 C hC))) ≤
   2*Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=by
 dsimp only
 let S_fin:=mobile4CapFinset hC
 have hS_rr_FX:((S_fin.image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
   Set (FiberX L (CurveK4 C hC))) ⊆
   (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):
    Set (FiberX L (CurveK4 C hC))):=by
  rintro _ hy
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain⟨e,he,rfl⟩:=exists_exp_of_mem_mobile4CapFinset hC hx
  exact monomial_mem_rrSpace_poleDivOfSet hC he
 have htame_FX:ringChar (RatFunc L)=0 ∨
   Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))<ringChar (RatFunc L):=by
  rw[FiberX.ringChar_ratFunc L,FiberX.finrank_eq]
  exact CurveK4.tame_K0 C hC
 let Γ_miss:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
 obtain⟨b,hb_sub,hb_span,hb_li⟩:=
  exists_linearIndependent (RatFunc (RatFunc L))
   ((S_fin.image (toFX L (CurveK4 C hC)):Finset (FiberX L (CurveK4 C hC))):
    Set (FiberX L (CurveK4 C hC)))
 let b_basis:Module.Basis b (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  Module.Basis.mk hb_li
   (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,hb_span,mobile4Cap_spans_FX hC])
 have:Finite b:=Module.Finite.finite_basis b_basis
 let:Fintype b:=Fintype.ofFinite b
 have hcard:Fintype.card b=Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  (Module.finrank_eq_card_basis b_basis).symm
 let e_b:Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) ≃ b:=
  (Fintype.equivFinOfCardEq hcard).symm
 let s:Fin (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) →
   FiberX L (CurveK4 C hC):=
  fun i=>(e_b i:FiberX L (CurveK4 C hC))
 have hs_exp:∀i, ∃e∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0,
   s i=evalFX hC (MvPolynomial.monomial e (1:BaseField)):=fun i=>by
  have hmem:s i∈S_fin.image (toFX L (CurveK4 C hC)):=Finset.mem_coe.mp (hb_sub (e_b i).2)
  obtain⟨x,hx,hEq⟩:=Finset.mem_image.mp hmem
  obtain⟨e,he,rfl⟩:=exists_exp_of_mem_mobile4CapFinset hC hx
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
 have hbound:=ConstFiber.missing_rational_lifts_bound_tame (RatFunc L) (FiberX L (CurveK4 C hC))
  htame_FX hs_indep (fun i=>hS_rr_FX (hb_sub (e_b i).2)) T_miss (by
   intro t₀ ht₀
   obtain⟨γ,hγm,rfl⟩:=Finset.mem_image.mp ht₀
   have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγm).1
   have hdeg_ne1:Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1:=
    (Finset.mem_filter.mp hγm).2
   refine⟨v_of γ,hv_under γ hγC, ?_⟩
   have hΔ_nn:0≤poleDiv4Cap hC (Sum.inl (v_of γ)):=poleDivOfSet_nonneg hC _ _
   by_cases hΔ0:poleDiv4Cap hC (Sum.inl (v_of γ))=0
   · right
     refine⟨hΔ0, ?_,fun i=> ?_⟩
     · have:=Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ));omega
     · obtain⟨e,_,hs_eq⟩:=hs_exp i
       refine⟨baseFieldEquivRatFunc
        (MvPolynomial.aeval (n4Ro keep M F γ) (MvPolynomial.monomial e (1:BaseField))), ?_⟩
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
lemma ShortFrame.n4Rn{L0:Cap4}{Q:Finset Poly4}(h:ShortFrame L0 Q)
  (htd:L0.2.1≤L0.1){keep:Keep}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:Family72 M Γ)(γ:K)
  (P:Poly4)(hP:P∈Q):
  MvPolynomial.aeval (n4Ro keep M F γ) P=MvPolynomial.aeval (n2y5 M F γ) P:=by
 have hm:P∈Submodule.span BaseField (Q:Set Poly4):=Submodule.subset_span hP
 rw[h,←shiftedGen_span_eq_support4Cap_span (a:=((1,0):L[X]×L[X]))
  (b:=(0,1)) (by simp) htd] at hm
 refine Submodule.span_induction (p:=fun p _=>MvPolynomial.aeval (n4Ro keep M F γ) p =
  MvPolynomial.aeval (n2y5 M F γ) p) ?_ (by simp)
  (fun _ _ _ _ hx hy=>by rw[map_add,map_add,hx,hy])
  (fun c p _ hp=>by rw[map_smul,map_smul,hp]) hm
 intro p hp
 obtain⟨idx,hidx,rfl⟩:=Finset.mem_image.mp hp
 obtain⟨_,hjl,_,hl⟩:=mem_shiftedIndex.mp hidx
 exact n2hw keep M F γ _ _ _ _ _
  ⟨hk.1.imp_right (fun h=>by omega),hk.2.imp_right (fun h=>by omega)⟩

theorem n4Tg{h:ℕ}
  {nodeL wordL:Fin (2^18)→ L}(hnode:Function.Injective nodeL)
  {L0:Cap4}(htd:L0.2.1≤L0.1){keep:Keep}(hk:Admissible keep L0)
  (M:Model){Γ:Finset K}(F:Family72 M Γ){Γ_C:Finset K}(hs:Γ_C⊆Γ)
  (hd:∀γ∈Γ_C,(liftPoly (F.scalar γ)).natDegree≤131071+h)
  (he:∀(γ:K)(hγ:γ∈Γ_C),
   let S:Finset (Fin (2^18)):=(F.mark γ (hs hγ)).bad.support
   178305≤S.card∧ ∀i∈S,(liftPoly (F.scalar γ)).eval (nodeL i)=wordL i):
  ∃Q:Finset Poly4,ShortFrame L0 Q ∧
   ∀γ∈Γ_C, ∃g:L[X], ∀p∈Q, ∃q:L[X],
    q.natDegree≤n2Fy 178305 (131071+h) L0 ∧
    MvPolynomial.aeval (n4Ro keep M F γ) p=algebraMap L[X] BaseField (g*q):=by
 let A (γ:K):Finset (Fin 262144):=
  if hγ:γ∈Γ_C then (F.mark γ (hs hγ)).bad.support else ∅
 have ha (γ:K) (hγ:γ∈Γ_C):178305≤(A γ).card:=by
  rw[show A γ=_ from dif_pos hγ]
  exact(he γ hγ).1
 have hv:Set.InjOn (fun γ=>liftPoly (F.scalar γ)) Γ_C:=by
  intro x hx y hy e
  exact F.distinct (hs hx) (hs hy) (Polynomial.map_injective (algebraMap K L)
   (algebraMap K L).injective e)
 have he' (γ:K) (hγ:γ∈Γ_C):
   ∀i∈A γ,(liftPoly (F.scalar γ)).eval (nodeL i)=wordL i:=by
  rw[show A γ=_ from dif_pos hγ]
  exact(he γ hγ).2
 obtain⟨Q,hQ,huse⟩:=Koala7014.ShiftedBasis.Compression.n0jY
  (u:=L0.2.2.1) (w:=L0.2.2.2) htd hnode ha he' hv hd
 refine⟨Q,hQ,fun γ hγ=> ?_⟩
 obtain⟨g,hg⟩:=huse γ hγ
  (algebraMap L[X] BaseField (Polynomial.C (algebraMap K L (M.label γ))))
 refine⟨g,fun p hp=> ?_⟩
 obtain⟨q,hq,hq'⟩:=hg p hp
 refine⟨q,hq',?_⟩
 rw[ShortFrame.n4Rn (L0:=L0) hQ htd hk M F γ p hp]
 exact hq
end
/- Adapted from IsolatedJet22J7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
section
lemma n3S5(keep:Keep)
  (M:Model){Γ:Finset K}(F:Family72 M Γ)
  (hoh_lo:0≤M.overhead)(hoh_hi:M.overhead≤5526)
  {L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 178305 0 L0 C)
  (hepsilon:1000*n2Fy 178305 (131071+M.overhead.toNat) L0<129*p7000)
  (hkeep:Admissible keep L0)
  (hG_pos:0<Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))))
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (n4Ro keep M F γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (n4Ro keep M F γ) p)))<1):
  let k_deg:ℕ:=131071+M.overhead.toNat
  let ε:ℚ:=1-(1000*(n2Fy 178305 k_deg L0:ℚ))/(129*(p7000:ℚ))
  (Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
 dsimp only
 let k_deg:ℕ:=131071+M.overhead.toNat
 let ε:ℚ:=1-(1000*(n2Fy 178305 k_deg L0:ℚ))/(129*(p7000:ℚ))
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
  one_le_deg_poleDiv4Cap hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 let nodeL:Fin (2^18)→ L:=fun i=>algebraMap K L (P1.node i)
 have hnode_inj:Function.Injective nodeL:=
  (algebraMap K L).injective.comp P1.node.injective
 let wordL:Fin (2^18)→ L:=fun i=>algebraMap K L (M.word i)
 have hsL_deg:∀γ∈Γ_C,(liftPoly (F.scalar γ)).natDegree≤k_deg:=fun γ hγ=>by
  dsimp only[liftPoly,k_deg]
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
  · rw[h0,Polynomial.natDegree_zero];omega
  · change ((F.scalar γ).natDegree:ℤ)≤(131072:ℤ)-1+M.overhead at hle
    omega
 have hsL_match:∀(γ:K) (hγ:γ∈Γ_C),
   let S_γ:Finset (Fin (2^18)):=(F.mark γ (hΓ_sub hγ)).bad.support
   178305≤S_γ.card∧ ∀i∈S_γ,(liftPoly (F.scalar γ)).eval (nodeL i)=wordL i:=by
  intro γ hγ
  refine⟨(F.mark γ (hΓ_sub hγ)).bad.agreement,fun i hi=> ?_⟩
  dsimp only[liftPoly,nodeL,wordL]
  rw[Polynomial.eval_map_apply,(F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
 · obtain⟨Q,hdet,hB_factor⟩:=n4Tg (h:=M.overhead.toNat)
    hnode_inj hC.chamber.2.1 hkeep M F hΓ_sub hsL_deg hsL_match
   let S_fin:=shiftedMobileFinset hC Q
   have hne_S:S_fin.Nonempty:=shiftedMobileFinset_nonempty hC hdet
   have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>shiftedMobileFinset_ne_zero hC Q hm
   have hmiss_bound:=n2Kq keep M F hC Γ_C v_of hv_under hv_le hv_lt
   obtain⟨hb0_nn,hG_le⟩:=shiftedMobile_Z_bound hC hdet
   let S_fin_sw:Finset (SwapK L (CurveK4 C hC)):=S_fin
   let hneZ:(S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))).Nonempty:=hne_S.image _
   let Δ_Z:=mobileDivCurve (RatFunc L) (FiberZ L (CurveK4 C hC))
    (S_fin_sw.image (toFX L (SwapK L (CurveK4 C hC)))) hneZ
   let b_0:ℕ:=(Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z).toNat
   have hb0_cast:(b_0:ℤ)=Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC)) Δ_Z:=
    Int.toNat_of_nonneg hb0_nn
   let Γ_rat:Finset K:=Γ_C.filter fun γ=>
    Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))=1
   let Γ_miss:Finset K:=Γ_C.filter fun γ=>
    Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))≠1
   have hcard_split:Γ_rat.card+Γ_miss.card=Γ_C.card:=
    Finset.card_filter_add_card_filter_not _
   obtain⟨S,_,hnef,hAA,hBB,hAB_eq,_,_,hRA_eq,hRB_eq,hnoX,hnoZ⟩:=
    exists_minimal_tame_jung_resolution (C:=L) (K:=CurveK4 C hC) (CurveK4.tame_K0 C hC)
   have hAB_pos:0< inter S (SurfaceCanonical7000.poleDivX S) (SurfaceCanonical7000.poleDivZ S):=by
    rw[hAB_eq,CurveK4.finrank_K0_eq C hC];have:=hC.deg_pos;omega
   have hG_S_pos:0< inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S):=by
    rw[hRB_eq];exact hG_pos
   have hDA_le:inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivX S)≤(a:ℤ):=by
    rw[mobileDiv_inter_poleDivX S hnoX S_fin hne_S,
     mobileDivCurve_shifted_eq_poleDiv4Cap hC hdet,ha_cast]
   have hDB_eq:inter S (mobileDiv S S_fin hne_S) (SurfaceCanonical7000.poleDivZ S)=(b_0:ℤ):=by
    rw[mobileDiv_inter_poleDivZ S hnoZ S_fin hne_S];exact hb0_cast.symm
   have hG_S_le:inter S (differentDiv S) (SurfaceCanonical7000.poleDivZ S)≤2*(b_0:ℤ):=by
    rw[hRB_eq,hb0_cast];exact hG_le
   have hmiss_S:2*(Γ_miss.card:ℤ) +
     inter S (differentDiv S) (SurfaceCanonical7000.poleDivX S)≤2*(a:ℤ):=by
    rw[hRA_eq,ha_cast];exact hmiss_bound
   let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
   have hz_inj:Set.InjOn z_of Γ_rat:=fun γ₁ _ γ₂ _ h=>by
    have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
    unfold Model.label at hlbl
    exact sub_left_inj.mp hlbl
   let C_pair:K→{ D:S.toProjModel.PrimeDiv // IsHorizX S D }:=fun γ=>
    (horizPrimeDivEquivPlace S hnoX).symm (Sum.inl (v_of γ))
   let C_i:K→ S.toProjModel.PrimeDiv:=fun γ=>(C_pair γ).1
   have hG_lift:∀γ∈Γ_rat,IsRatLiftGraph S (z_of γ) (C_i γ):=fun γ hγ=>by
    have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
    have hdeg1:Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))=1:=
     (Finset.mem_filter.mp hγ).2
    constructor
    · rw[horizPrimeDivEquivPlace_ord S hnoX (C_pair γ),Equiv.apply_symm_apply]
      have hfx_eq:
        toFX L (CurveK4 C hC) (zk L (CurveK4 C hC)-algebraMap L (CurveK4 C hC) (z_of γ)) =
        evalFX hC (MvPolynomial.X (3:Fin 4)) -
         algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)):=by
       rw[map_sub,evalFX_X3 hC];rfl
      rw[hfx_eq]
      have hlt:=hv_lt γ hγC (MvPolynomial.X (3:Fin 4))
      have h3:baseFieldEquivRatFunc
        (MvPolynomial.aeval (n4Ro keep M F γ) (MvPolynomial.X (R:=BaseField) (3:Fin 4))) =
        RatFunc.C (z_of γ):=by
       rw[MvPolynomial.aeval_X]
       change baseFieldEquivRatFunc
        (algebraMap (Polynomial L) BaseField (Polynomial.C (z_of γ)))=RatFunc.C (z_of γ)
       rw[baseFieldEquivRatFunc_algebraMap];rfl
      rw[h3] at hlt
      have hne:evalFX hC (MvPolynomial.X (3:Fin 4)) -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ))≠0:=by
       rw[evalFX_X3 hC]
       have hrew:
         algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
          (RatFunc.X:RatFunc (RatFunc L)) -
         algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ)) =
         algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
          (RatFunc.X-RatFunc.C (RatFunc.C (z_of γ))):=by
        rw[map_sub];congr 1
       rw[hrew]
       refine(map_ne_zero_iff _
        (fieldHom_injective (algebraMap (RatFunc (RatFunc L))
         (FiberX L (CurveK4 C hC))))).mpr ?_
       rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
       exact(map_ne_zero_iff _
        (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
        (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
      change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) _<1 at hlt
      rw[Place.val_eq_exp_neg_ord (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ)) hne,
       ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt
      omega
    · rw[inter_poleDivX_single_horiz_eq_place_deg S hnoX (C_i γ) (C_pair γ).2,
       Equiv.apply_symm_apply,hdeg1];rfl
   have hpoly_lift:∀γ∈Γ_rat, ∃g:L[X],
     (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i γ).1,IsLocalRing.residue (C_i γ).1 ⟨m₀,hm₀⟩≠0) ∧
     (∀m∈S_fin, ∃(q:L[X])(hmC:m∈(C_i γ).1)(hXC:Xk L (CurveK4 C hC)∈(C_i γ).1),
      q.natDegree≤n2Fy 178305 k_deg L0 ∧
      IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
       Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (CurveK4 C hC),hXC⟩)
        (g*q)):=by
    intro γ hγ
    have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
    obtain⟨g,factors⟩:=hB_factor γ hγC
    refine⟨g, ?_, ?_⟩
    · obtain⟨P_idx,hidx,hp'⟩:=ShortFrame.exists_nonzero hdet (n4Ro keep M F γ)
      obtain⟨q,_,hev_eq⟩:=factors P_idx hidx
      let p:=g*q
      have hp_ne:p≠0:=by
       intro h0
       apply hp'
       exact hev_eq.trans ((congrArg (algebraMap L[X] BaseField) h0).trans (map_zero _))
      let m₀:CurveK4 C hC:=CurveK4.fromPoly4 C hC P_idx
      have hm₀_ne:m₀≠0:=by
       intro h0
       have hmemC:P_idx∈C:=by
        rw[←CurveK4.ker_fromPoly4 C hC,RingHom.mem_ker];exact h0
       have hev0:MvPolynomial.aeval (n4Ro keep M F γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
       rw[hev_eq] at hev0
       exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] BaseField)).mp hev0)
      have hm₀_S:m₀∈S_fin:=
       Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx,hm₀_ne⟩
      have hx_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
        (horizPrimeDivEquivPlace S hnoX (C_pair γ)) (toFX L (CurveK4 C hC) m₀)≤1:=by
       rw[Equiv.apply_symm_apply];exact hv_le γ hγC P_idx
      have hx_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
        (horizPrimeDivEquivPlace S hnoX (C_pair γ))
        (toFX L (CurveK4 C hC) m₀ -
         algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (algebraMap L[X] (RatFunc L) p))<1:=by
       rw[Equiv.apply_symm_apply]
       have h:=hv_lt γ hγC P_idx
       rw[hev_eq,baseFieldEquivRatFunc_algebraMap] at h
       exact h
      obtain⟨hm₀C,hXC,hres⟩:=residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) m₀ p hx_le hx_lt
      refine⟨m₀,hm₀_S,hm₀C, ?_⟩
      rw[hres]
      exact residue_aeval_ne_zero_of_ne_zero S (C_pair γ) p hp_ne hXC
    ·
     intro m hm
     obtain⟨P_idx,hP_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hm).1
     obtain⟨q,hq_deg,hev_eq⟩:=factors P_idx hP_poly
     have hx_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
       (horizPrimeDivEquivPlace S hnoX (C_pair γ))
       (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx))≤1:=by
      rw[Equiv.apply_symm_apply]
      exact hv_le γ hγC P_idx
     have hx_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC))
       (horizPrimeDivEquivPlace S hnoX (C_pair γ))
       (toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC P_idx) -
        algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
         (algebraMap L[X] (RatFunc L) (g*q)))<1:=by
      rw[Equiv.apply_symm_apply]
      have h:=hv_lt γ hγC P_idx
      rw[hev_eq,baseFieldEquivRatFunc_algebraMap] at h
      exact h
     obtain⟨hmC,hXC,hres⟩:=
      residue_eq_aeval_of_place_val_lt S hnoX (C_pair γ) _ (g*q) hx_le hx_lt
     exact⟨q,hmC,hXC,hq_deg,hres⟩
   have hp_pos:0<ringChar L:=by rw[ringChar_L];decide
   have heps_char:1000*n2Fy 178305 k_deg L0<129*ringChar L:=by
    rw[ringChar_L];exact hepsilon
   have hcore:=core_mode1_surface_bound hnoX hnoZ (CurveK4.tame_K0 C hC) hnef hAA hBB hAB_pos
    hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (n2Fy 178305 k_deg L0)
    heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift Γ_miss.card hmiss_S
   rw[hcard_split,ringChar_L] at hcore
   rw[←ha_cast]
   dsimp only[k_deg,ε] at hcore ⊢
   simpa using hcore
theorem n4Rp(keep:Keep):
 ∀(M:Model) {Γ:Finset K}
  (F:Family72 M Γ),
  0≤M.overhead→M.overhead≤5526 →
  ∀(L0:Cap4) (C:Ideal Poly4),
   (Admissible keep L0) →
   IsolatedCurve22J_7014 178305 0 L0 C →
   1000*n2Fy 178305 (131071+M.overhead.toNat) L0<129*p7000 →
   ∀(Γ_C:Finset K),
    Γ_C⊆Γ →
    (∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (n4Ro keep M F γ) f=0) →
    ((10000*Γ_C.card:ℕ):ℚ) ≤
     (n0az 178305 (131071+M.overhead.toNat) L0:ℚ)*deg4Cap C L0:=by
 intro M Γ F hoh_lo hoh_hi L0 C hkeep hC hepsilon Γ_C hΓ_sub hΓ_vanish
 by_cases hΓ_empty:Γ_C= ∅
 · rw[hΓ_empty,Finset.card_empty,mul_zero,Nat.cast_zero]
   have hdeg_nn:(0:ℚ)≤deg4Cap C L0:=by
    rw[deg4Cap_eq_poleDiv4Cap_deg hC]
    have:=one_le_deg_poleDiv4Cap hC
    exact_mod_cast (show(0:ℤ)≤_ by omega)
   exact mul_nonneg (Nat.cast_nonneg _) hdeg_nn
 obtain⟨γ_def,hγ_def⟩:=Finset.nonempty_iff_ne_empty.mpr hΓ_empty
 have hex_place:∀γ∈Γ_C,
   ∃v:IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))),
    v.asIdeal.under (RatFunc L)[X] =
     Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
      Set (RatFunc L)[X]) ∧
    (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1) ∧
    (∀p:Poly4,v.valuation (FiberX L (CurveK4 C hC))
     (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (baseFieldEquivRatFunc (MvPolynomial.aeval (n4Ro keep M F γ) p)))<1):=
  fun γ hγ=>exists_finPlace_of_jetPoint hC (n4Ro keep M F γ) (hΓ_vanish γ hγ)
   (algebraMap K L (M.label γ)) rfl
 let v_of:K→IsDedekindDomain.HeightOneSpectrum (O_fin (RatFunc L) (FiberX L (CurveK4 C hC))):=
  fun γ=>if hγ:γ∈Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
 have hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]):=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.1
 have hv_le:∀γ∈Γ_C, ∀p:Poly4,
   (v_of γ).valuation (FiberX L (CurveK4 C hC)) (evalFX hC p)≤1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.1
 have hv_lt:∀γ∈Γ_C, ∀p:Poly4,(v_of γ).valuation (FiberX L (CurveK4 C hC))
   (evalFX hC p-algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
    (baseFieldEquivRatFunc (MvPolynomial.aeval (n4Ro keep M F γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 let k_deg:ℕ:=131071+M.overhead.toNat
 let ε:ℚ:=1-(1000*(n2Fy 178305 k_deg L0:ℚ))/(129*(p7000:ℚ))
 have hdeg_nn:(0:ℚ) ≤
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
  have:=one_le_deg_poleDiv4Cap hC
  exact_mod_cast (show(0:ℤ)≤_ by omega)
 have hG_nn:0≤Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
   (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))):=by
  unfold Divisor.deg;rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (diffDiv_nonneg (RatFunc L) (FiberZ L (CurveK4 C hC)) P) (Nat.cast_nonneg _)
 have hmain_bound:(Γ_C.card:ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2) *
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
  by_cases hG0:Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
    (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC)))=0
  · have hv_z:∀γ∈Γ_C,Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
      (evalFX hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (RatFunc.C (algebraMap K L (M.label γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (3:Fin 4))
     have h3:baseFieldEquivRatFunc
       (MvPolynomial.aeval (n4Ro keep M F γ) (MvPolynomial.X (R:=BaseField) (3:Fin 4))) =
       RatFunc.C (algebraMap K L (M.label γ)):=by
      rw[MvPolynomial.aeval_X]
      change baseFieldEquivRatFunc
       (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L (M.label γ)))) =
       RatFunc.C (algebraMap K L (M.label γ))
      rw[baseFieldEquivRatFunc_algebraMap];rfl
     rw[h3] at h;exact h
    have hv_Y:∀γ∈Γ_C,Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (Sum.inl (v_of γ))
      (evalFX hC (MvPolynomial.X (0:Fin 4)) -
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
        (algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ))))<1:=fun γ hγ=>by
     have h:=hv_lt γ hγ (MvPolynomial.X (0:Fin 4))
     have h0:baseFieldEquivRatFunc
       (MvPolynomial.aeval (n4Ro keep M F γ) (MvPolynomial.X (R:=BaseField) (0:Fin 4))) =
       algebraMap L[X] (RatFunc L) (liftPoly (F.scalar γ)):=by
      rw[MvPolynomial.aeval_X]
      change baseFieldEquivRatFunc
       (algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))=_
      exact baseFieldEquivRatFunc_algebraMap _
     rw[h0] at h;exact h
    have h89:=n0qk M F hoh_lo hoh_hi hC hG0
     Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
    exact le_trans h89 (mul_le_mul_of_nonneg_right (le_max_left _ _) hdeg_nn)
  · exact n3S5 keep M F hoh_lo hoh_hi hC hepsilon hkeep
     (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hΓ_sub hΓ_vanish v_of hv_under hv_le hv_lt
 rw[deg4Cap_eq_poleDiv4Cap_deg hC]
 have hK:=n4PJ 178305 k_deg L0 hepsilon
 calc ((10000*Γ_C.card:ℕ):ℚ)
   = (10000:ℚ)*(Γ_C.card:ℚ):=by push_cast;ring
  _≤(10000:ℚ)*(max (89/10:ℚ) (4*(1+ε)/ε^2) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ)):=
    mul_le_mul_of_nonneg_left hmain_bound (by norm_num)
  _=((10000:ℚ)*max (89/10:ℚ) (4*(1+ε)/ε^2)) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=
    (mul_assoc _ _ _).symm
  _≤(n0az 178305 k_deg L0:ℚ) *
     (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=
    mul_le_mul_of_nonneg_right hK hdeg_nn
end
end
end Quartz71.Curve
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Curve
noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators
open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open Koala7014.IsolatedJet22J (n0az n2Fy)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)
theorem n4Rm(keep:Keep)(M:Model){Γ:Finset K}(F:Family72 M Γ):
  Function.Injective fun γ=>n4Ro keep M F γ 3:=by
 intro a b he
 have hm:M.label a=M.label b:=by
  apply(algebraMap K L).injective
  apply Polynomial.C_injective
  exact IsFractionRing.injective (Polynomial L) BaseField he
 exact sub_left_inj.mp hm
lemma n4Rl(keep:Keep)(M:Model){Γ:Finset K}(F:Family72 M Γ):
  Set.InjOn (fun γ=>n4Ro keep M F γ 0) (Γ:Set K):=by
 intro a ha b hb he
 apply F.distinct ha hb
 have hL:liftPoly (F.scalar a)=liftPoly (F.scalar b):=
  IsFractionRing.injective (Polynomial L) BaseField he
 exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
theorem n1xx(keep:Keep)(hk₂:keep.second=false)(M:Model){Γ:Finset K}
  (F:Family72 M Γ)(hlo:0≤M.overhead)(hhi:M.overhead≤5526)
  {f g:Poly4}(hf:Irreducible f)(hp:onPlane f=f)(hg:onPlane g=g)(hnd:¬f∣g)
  {x y:Class4}(hx:Chamber4 x.1)(hy:Chamber4 y.1)
  (hfx:HasCap4 f x)(hgy:HasCap4 g y)
  {l:Cap4}(hkeep:Admissible keep l)(hch:Chamber4 l)(hpos:1≤l.1)
  {R:ℕ}(heps:1000*n2Fy 178305 (131071+M.overhead.toNat) l<129*p7000)
  (hk:n0az 178305 (131071+M.overhead.toNat) l≤R)
  (h1:x.1.1+y.1.1≤l.1+2)
  (h2:x.1.2.1+y.1.2.1≤l.2.1+1)
  (h3:x.1.2.2.1+y.1.2.2.1=0)
  (h4:x.1.2.2.2+y.1.2.2.2≤l.2.2.2+1)
  (hU:I4 x y J0Class4 UClass4<(p7000:ℤ))
  {Δ:Finset K}(hs:Δ⊆Γ)
  (hvf:∀γ∈Δ,eval (n4Ro keep M F γ) f=0)
  (hvg:∀γ∈Δ,eval (n4Ro keep M F γ) g=0):
  10000*(Δ.card:ℤ)≤charge x y l R:=by
 have hP:=surface_prime hf hp
 have hir:Irreducible (MvPolynomial.X 2:Poly4):=prime_X.irreducible
 have hgP:g∉surface f:=by rw[surface_mem hp,hg];exact hnd
 obtain⟨hdim,hndim⟩:=minimalPrime_pair_dim2 hir (surface_proper hf.ne_zero hp) (surface_min hf hp)
 let J:=surface f⊔Ideal.span {g}
 let Q (γ:K):=n4Ro keep M F γ
 let pts (C:Ideal Poly4):=Δ.filter fun γ=>C≤pointKer4 (Q γ)
 let T:=J.minimalPrimesFinset.filter fun C=>(pts C).Nonempty
 have hmin:∀C∈T,J.IsMinimalPrime C:=fun C hC=>
  Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
 have hall:Δ⊆T.biUnion pts:=by
  intro γ hγ
  have he:J≤pointKer4 (Q γ):=by
   refine sup_le ?_ (by rw[Ideal.span_singleton_le_iff_mem];exact RingHom.mem_ker.mpr (hvg γ hγ))
   rw[surface,Ideal.span_le]
   rintro P (rfl|rfl)
   · apply RingHom.mem_ker.mpr
     rw[MvPolynomial.eval_X]
     simp[Q,n4Ro,hk₂]
   · exact RingHom.mem_ker.mpr (hvf γ hγ)
  have:(pointKer4 (Q γ)).IsPrime:=RingHom.ker_isPrime _
  obtain⟨C,hm,hle⟩:=Ideal.exists_minimalPrimes_le he
  have hγC:γ∈pts C:=Finset.mem_filter.mpr ⟨hγ,hle⟩
  exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hm,γ,hγC⟩,hγC⟩
 have hdv:=surface_cut_degrees hf hp hgP hx hy hfx hgy T hmin
 let k:=131071+M.overhead.toNat
 have hone:∀C∈T,
   10000*((pts C).card:ℚ)≤10000*curveDeg4 C J0Class4+10000*curveDeg4 C UClass4 +
    (R:ℚ)*curveDeg4 C (l,0):=by
  intro C hC
  have hc:=hmin C hC
  obtain⟨hc1,hc0⟩:=minimalPrime_surfCut_dim1 hP hdim hndim hgP hc
  have hnonneg (v:Class4):0≤curveDeg4 C v:=
   mixedDeg4_nonneg _ C {0} (by simpa using hc1)
  have hJ:=hnonneg J0Class4
  have hV:=hnonneg UClass4
  have hL:=hnonneg (l,0)
  have hRL:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) R) hL
  by_cases hsingle:(pts C).card≤1
  · have hb:((pts C).card:ℚ)≤1:=by exact_mod_cast hsingle
    obtain⟨γ,hγ⟩:=(Finset.mem_filter.mp hC).2
    have ha:C≤pointKer4 (Q γ):=(Finset.mem_filter.mp hγ).2
    by_cases hx3:MvPolynomial.X 3-MvPolynomial.C (Q γ 3)∈C
    · linarith [one_le_curveDeg4_J0_of_vertical hc.isPrime hc1 hc0 ha hx3]
    · linarith [one_le_curveDeg4_U_of_domZ hc.isPrime hc1 ha hx3]
  obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (lt_of_not_ge hsingle)
  have hxa:C≤pointKer4 (Q a):=(Finset.mem_filter.mp ha).2
  have hxb:C≤pointKer4 (Q b):=(Finset.mem_filter.mp hb).2
  have hsub:pts C⊆Γ:=(Finset.filter_subset _ _).trans hs
  have hz:=coordinate_free hc.isPrime hxa hxb
   (show Q a 3≠Q b 3 from fun h=>hab (n4Rm keep M F h))
  have hy0:=coordinate_free hc.isPrime hxa hxb
   (show Q a 0≠Q b 0 from fun h=>hab (n4Rl keep M F (hsub ha) (hsub hb) h))
  have hdeg:curveDeg4 C UClass4<(p7000:ℚ):=by
   have h:=surface_cut_degrees hf hp hgP hx hy hfx hgy {C}
    (fun t ht=>(Finset.mem_singleton.mp ht).symm ▸ hc) UClass4 chamber4_U
   rw[Finset.sum_singleton] at h
   exact h.trans_lt (by exact_mod_cast hU)
  have he:J=Ideal.span {MvPolynomial.X 2,f,g}:=by
   unfold J surface;rw[Ideal.span_insert,Ideal.span_insert,Ideal.span_insert]
   ac_rfl
  rw[he] at hc
  have hi:=isolatedCurve22J_of_minimalPrime (k:=0) (L0:=l)
   hch hpos (by
    change 1000*(0*(l.1-l.2.1)+235368+0*l.2.1)<274861129857
    simp) hc.isPrime hc1 hz hy0 hdeg
   chamber4_J0 hx hy
   (by change 1+_+_≤l.1+3;omega)
   (by change 1+_+_≤l.2.1+2;omega)
   (by change 1+_+_≤l.2.2.1+1;omega)
   (by change 2+_+_≤l.2.2.2+3;omega)
   hasCap4_X_2 hfx hgy hc
  have hi':=n4Rp keep M F hlo hhi l C hkeep (retune (T':=178305) (k':=0) hi (by change 1000*(0*(l.1-l.2.1)+235368+0*l.2.1)<274861129857;simp)) heps
   (pts C) hsub (fun γ hγ f hf=>by
    have h0:C≤pointKer4 (Q γ):=(Finset.mem_filter.mp hγ).2
    exact RingHom.mem_ker.mp (h0 hf))
  rw[deg4Cap_eq_curveDeg4 hc1 hch] at hi'
  push_cast at hi'
  have hkk:(n0az 178305 k l:ℚ)≤(R:ℚ):=by exact_mod_cast hk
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
  linarith [hdv J0Class4 chamber4_J0,hdv UClass4 chamber4_U,mul_le_mul_of_nonneg_left (hdv (l,0) hch) (Nat.cast_nonneg (α:=ℚ) R)]
 exact_mod_cast hc
end
end Quartz71.Curve
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 n2Fy n0az)
open Koala7014.Bezout4Cap
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
namespace Curve
variable{d e l R:ℕ}{P:Poly4}
theorem n5sM(M:Model)(G:Family72 M t)(hlo:0≤M.overhead)
  (hhi:M.overhead≤5526)(hΓ:Γ⊆t)(hp:P≠0)
  (h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)(hd:P.degreeOf 0≤d)
  (he:P.degreeOf 3≤e)(hp0:1≤l)(hl:d≤l+1)(hdp:d<p7000)
  (heps:1000*n2Fy 178305 (131071+M.overhead.toNat) (l,0,0,0)<129*p7000)
  (hk:n0az 178305 (131071+M.overhead.toNat) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (n4Ro value M G z) P=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have hir:Irreducible (MvPolynomial.X 1:Poly4):=prime_X.irreducible
 have hy:Chamber4 (((d,0,0,0),e):Class4).1:=by simp[Chamber4]
 have hfix:onPlane (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[onPlane]
 have hkeep:Admissible value (l,0,0,0):=⟨Or.inr rfl,Or.inr rfl⟩
 have hu:I4 (ray2,0) ((d,0,0,0),e) J0Class4 UClass4<(p7000:ℤ):=by
  simpa[I4,M4,M4Z,cap4Z,ray2,J0Class4,UClass4] using hdp
 have hx:Chamber4 ((ray2,0):Class4).1:=chamber4_ray2
 have hv':∀z∈Γ,eval (n4Ro value M G z) (MvPolynomial.X 1)=0:=by
  intro z _
  rw[eval_X]
  rfl
 have h:=n1xx value rfl M G hlo hhi hir hfix (onPlane_fixed h₂)
  (value_proper hp h₁) hx hy hasCap4_X_1 (value_class h₁ h₂ hd he) hkeep
  (by simp[Chamber4]) hp0 heps hk (by change 1+d≤l+2;omega)
  (by change 1+0≤0+1;decide) (by change 0+0=0;decide) (by change 1+0≤0+1;decide) hu hΓ hv' hv
 rw[value_charge] at h
 exact_mod_cast h
end Curve
end Quartz71
end
end
section
namespace Quartz71.Curve
open Koala7000.IsolatedJet22J (p7000)
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.IsolatedJet22J (n0az n2Fy)
theorem n07J{T k:ℕ}{L0:Cap4}(hlam:n2Fy T k L0≤18720360):
  1000*n2Fy T k L0<129*p7000∧n0az T k L0≤89000:=by
 constructor
 · change _<274861129857
   omega
 unfold n0az
 dsimp only
 apply max_le le_rfl
 set a:=129*p7000-1000*n2Fy T k L0
 have ha:256140769857≤a:=by
  change 256140769857≤274861129857-_
  omega
 have ha0:0<a:=by omega
 rw[Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha0 ha0)]
 change 40000*274861129857*(274861129857+a)+a*a-1≤_
 have h2:40000*274861129857*(274861129857+a)≤89000*(a*a):=by
  nlinarith only[ha,sq_nonneg (a-256140769857),Nat.sub_add_cancel ha]
 omega
end Quartz71.Curve
end

set_option autoImplicit false
namespace Koala7014.IsolatedJet22J

open Koala7014.Bezout4Cap (Cap4)

/-- Absorb rounding at large degrees. At small degrees the fixed charge suffices. -/
theorem n2FB{s:Cap4}(hs:s.2.1≤ s.1){h:ℕ}(hl:968≤h)(hh:h≤5526):
  n2Fy 178305 (131071+h) s≤ max 18720360 ((9988+n4bZ h)*s.1+123200*s.2.1):=by
 have hx:(131071+h-121279)*(s.1-s.2.1)+235362+(131071+h)*s.2.1 =
   (9792+h)*s.1+121279*s.2.1+235362:=by
  rw[show 131071+h-121279=9792+h by omega]
  nlinarith only[congrArg (fun x=>(9792+h)*x) (Nat.sub_add_cancel hs)]
 unfold n2Fy
 rw[hx]
 rcases le_or_gt ((9792+h)*s.1+121279*s.2.1+235362) 18720360 with he|he
 · exact le_max_of_le_left he
 exact le_max_of_le_right (n4b2 hh he)
end Koala7014.IsolatedJet22J
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable{f q:MvPolynomial (Fin 2) Ω}
variable{m i j k n h d e:ℕ}{Δ Γ:Finset K}
variable{X₀:K→Fin 2→Ω}{z:K}{x:Fin 2→Ω}
variable{g:Decoders}{w:K}
variable{a b u v r c:ℚ}
variable{μ:ℚ}
section
open Koala7014.IsolatedJet22J (n0az n2Fy n7014)
def n5As(h:ℕ):ℚ:=(9988+n4bZ h)/((129/1000)*p7000:ℚ)
theorem weight_nn72(h:ℕ):0≤n5As h:=by unfold n5As;positivity
theorem n2Fz(lo:968≤h)(hi:h≤5526)(d:ℕ):
  n2Fy 178305 (131071+h) (d,0,0,0)≤ max 18720360 ((9988+n4bZ h)*d):=by
 simpa using Koala7014.IsolatedJet22J.n2FB (s:=(d,0,0,0)) (Nat.zero_le d) lo hi
theorem n5At(hl:n5As h*d<1):
  1000*((9988+n4bZ h)*d)<129*p7000:=by
 rw[n5As,div_mul_eq_mul_div] at hl
 have hp:(0:ℚ)<p7000:=by norm_num[p7000]
 have hr:(1000:ℚ)*((9988+n4bZ h)*d)<129*p7000:=by
  have hv:=(div_lt_iff₀ (by positivity)).mp hl
  norm_num[p7000] at hv ⊢
  linarith
 exact_mod_cast hr
theorem eps72(lo:968≤h)(hi:h≤5526)(hl:n5As h*d<1):
  1000*n2Fy 178305 (131071+h) (d,0,0,0)<129*p7000:=by
 have ha:=n2Fz lo hi d
 have hb:=n5At hl
 unfold p7000 at *
 omega
theorem n0oB(hl:n5As h*d<1):d<p7000:=by
 have hx:=n5At hl
 nlinarith
theorem n5oJ(lo:968≤h)(hi:h≤5526)(hl:n5As h*d<1):
  (n0az 178305 (131071+h) (d,0,0,0):ℚ)≤10000*cost (n5As h*d):=by
 have hx:=eps72 lo hi hl
 have hm:=cost_lower (mul_nonneg (weight_nn72 h) (Nat.cast_nonneg d)) hl
 have hr:=n2Fz lo hi d
 rcases le_max_iff.mp hr with hd|hd
 · have hc:=(Quartz71.Curve.n07J hd).2
   exact(Nat.cast_le.mpr hc).trans (by push_cast;linarith only[hm])
 unfold n0az
 dsimp only
 rw[Nat.cast_max]
 refine max_le ?_ (ceil_price_of hx hl ?_)
 · push_cast
   linarith only[hm]
 · have hd':=Nat.cast_le (α:=ℚ) |>.mpr hd
   rw[n5As]
   push_cast at hd' ⊢
   norm_num[p7000]
   linarith only[hd']
end
section
open Quartz71.Curve (Model Family72 n4Ro value)
open Koala7014.IsolatedJet22J (n0az n2Fy)
theorem n21Y(lo:968≤h)(hi:h≤5526)(hl:n5As h*d<1)
  (h₀:10000*Δ.card≤10000*d+10000*e+n0az 178305 (131071+h) (d,0,0,0)*d*e):
  (Δ.card:ℚ)≤cost (n5As h*d)*(e*(d:ℚ))+(e+(d:ℚ)):=by
 have hn:10000*(Δ.card:ℚ)≤10000*d+10000*e +
   (n0az 178305 (131071+h) (d,0,0,0):ℚ)*d*e:=by exact_mod_cast h₀
 have hd:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (n5oJ lo hi hl)
  (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
 linarith only[hd,hn]
theorem n4Tq{r:I→K}{B V:Polynomial K}{G₀:Decoders}{a:ℕ}
  (q:Chord r g Γ B V G₀ a w)(hits:∀z∈Γ,178305≤(marks r (g z)).card)
  (heq:(a+968≤B.natDegree∧968≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)(lo:968≤h)(hi:h≤5526)
  (hs:Δ⊆Γ)(hf:f≠0)(hl:n5As h*depth f<1)
  (hv:∀z∈Δ,aeval (pair g w z) f=0):
  (Δ.card:ℚ)≤cost (n5As h*depth f)*area f+(length f+depth f):=by
 rcases Nat.eq_zero_or_pos (degreeOf 1 f) with he|he
 · simpa[area,depth,he] using horizontal hf he hv
 let M:Model:=⟨r,h,w⟩
 let G:Family72 M Γ:=⟨g,fun z hz=>
  { bad:=⟨marks r (g z),hits z hz⟩
    scalar_degree:=by
     right
     have h₀:=q.degree z hz
     have h₁:=heq
     simp only[M]
     omega
    scalar_hits:=fun i hi=>(Finset.mem_filter.mp hi).2 },q.inj⟩
 obtain⟨F,hn,h₁,h₂,hd,ha,hf⟩:=descend hf
 have hy (z:K):((algebraMap BaseField Ω) ∘ n4Ro value M G z ∘ vmap)=pair g w z:=by
  funext i
  fin_cases i<;>rfl
 refine n21Y (d:=degreeOf 1 f) (e:=degreeOf 0 f) lo hi hl ?_
 have hp:1000*n2Fy 178305 (131071+M.overhead.toNat) (degreeOf 1 f,0,0,0)<129*p7000:=by
  simpa only[M,Int.toNat_natCast] using eps72 (d:=degreeOf 1 f) lo hi hl
 have ht:=Quartz71.Curve.n5sM M G (by simp[M]) (by simp[M];omega) hs hn h₁ h₂ hd ha
  he (Nat.le_succ _) (n0oB hl) hp le_rfl (fun z hz=>hf _ (by rw[hy];exact hv z hz))
 simpa only[M,Int.toNat_natCast] using ht
theorem samples72{r:I→K}{B V:Polynomial K}{G₀:Decoders}{a:ℕ}
  (q:Chord r g Γ B V G₀ a w)(hits:∀z∈Γ,178305≤(marks r (g z)).card)
  (heq:(a+968≤B.natDegree∧968≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)(lo:968≤h)(hi:h≤5526)
  (hs:Δ⊆Γ):PointPrice (pair g w) Δ (n5As h):=by
 intro f hf hl
 rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one]
 exact n4Tq q hits heq lo hi ((filter_subset _ _).trans hs) hf.ne_zero hl
  (fun z hz=>(ord_pos hf.ne_zero).mp (mem_filter.mp hz).2)
end
end Iris71.Geo.Radial
end
end
end
end
noncomputable section
namespace Atlas71.Lift.Mixed7112
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset K1_14 K1_14_1
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (hasse2 hasse2_mul)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
/-- A single copy of a factor clears the first two logarithmic derivatives
    of every positive power, with one copy per order. -/
private theorem clear_pow(P:Polynomial L)(hp:P≠0)(n:ℕ):Clears (P^n) P:=by
 induction n with
 | zero=>rw[pow_zero];exact⟨one_ne_zero,one_dvd _,one_dvd _⟩
 | succ n ih=>
  obtain⟨a,ha⟩:=ih.first
  obtain⟨b,hb⟩:=ih.second
  rw[pow_succ]
  refine⟨mul_ne_zero ih.regular hp,⟨a+P.derivative,?_⟩,⟨b+a*P.derivative+P*hasse2 P,?_⟩⟩
  · rw[derivative_mul]
    linear_combination P*ha
  · rw[hasse2_mul]
    linear_combination P*hb+P*P.derivative*ha

private theorem clear_join{P Q R T:Polynomial L}(p:Clears P R)(q:Clears Q T):
  Clears (P*Q) (R*T):=by
 obtain⟨a,ha⟩:=p.first
 obtain⟨b,hb⟩:=p.second
 obtain⟨c,hc⟩:=q.first
 obtain⟨d,hd⟩:=q.second
 refine⟨mul_ne_zero p.regular q.regular,⟨T*a+R*c,?_⟩,⟨T^2*b+R*T*a*c+R^2*d,?_⟩⟩
 · rw[derivative_mul]
   linear_combination T*Q*ha+R*P*hc
 · rw[hasse2_mul]
   linear_combination T^2*Q*hb+R^2*P*hd+R*T^2*Q.derivative*ha+R*T*P*a*hc

private theorem clear_prod(S:Finset L)(f:L→ L)(e:L→ℕ):
  Clears (∏x∈S,(Polynomial.X-Polynomial.C (f x))^e x) (∏x∈S,(Polynomial.X-Polynomial.C (f x))):=by
 induction S using Finset.induction_on with
 | empty=>simp only[prod_empty];exact⟨one_ne_zero,one_dvd _,one_dvd _⟩
 | @insert a s ha ih=>
  rw[prod_insert ha,prod_insert ha]
  exact clear_join (clear_pow _ (X_sub_C_ne_zero _) _) ih

private theorem split_from_roots(s:Finset L)(e:L→ℕ)(f:L→ L)
  (hf:Function.Injective f){b C₀:ℕ}{H:Polynomial L}
  (hprod:H= ∏x∈s,(Polynomial.X-Polynomial.C (f x))^e x)
  (hc:H.natDegree+2*s.card≤C₀)
  (hb:H.natDegree≤b+(s.filter fun x=>e x=1).card):SplitAt H C₀ b:=by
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
 have hclr:Clears H (∏x∈s,(Polynomial.X-Polynomial.C (f x))):=hprod.symm ▸ clear_prod s f e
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

private theorem both_splits(H:Polynomial L)(hm:H.Monic):
  ∃m≤H.natDegree, ∀φ:L →+* L,SplitAt (H.map φ)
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
 refine⟨t.card,ht,fun φ=>split_from_roots s e φ φ.injective (hP φ) ?_ ?_⟩
 · rw[natDegree_map_eq_of_injective φ.injective];omega
 rw[natDegree_map_eq_of_injective φ.injective]
 change H.natDegree≤H.natDegree-t.card+t.card
 omega

private theorem coast_splits(H:Polynomial L)(hm:H.Monic):
  ∃m≤H.natDegree,m=(H.roots.toFinset.filter fun x=>H.roots.count x=1).card ∧
   2*H.roots.toFinset.card≤H.natDegree+m ∧
   ∀φ:L →+* L,SplitAt (H.map φ)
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
 refine⟨t.card,ht,rfl,hlow,fun φ=>split_from_roots s e φ φ.injective (hP φ) ?_ ?_⟩
 · rw[natDegree_map_eq_of_injective φ.injective];omega
 rw[natDegree_map_eq_of_injective φ.injective]
 change H.natDegree≤H.natDegree-t.card+t.card
 omega

open Paired7101
open Koala73.Slices.Soft.Twist (σ)

variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a h:ℕ}{w:K}

set_option maxHeartbeats 210000
def splitMap(i:Fin 2):L →+* L:=if i=0 then RingHom.id L else frobenius L K1.p
theorem twist_map_eq:(frobenius L K1.p).comp (algebraMap K L) =
  (algebraMap K L).comp σ:=by
 apply RingHom.ext
 intro z
 change (algebraMap K L z)^K1.p=algebraMap K L (z^K1.p)
 exact(_root_.map_pow _ _ _).symm

theorem extAt_lift(i:Fin 2):(extAt 0 B).map (splitMap i)=extAt i B:=by
 fin_cases i
 · exact Polynomial.map_id
 · change (B.map (algebraMap K L)).map (frobenius L K1.p) =
    (B.map σ).map (algebraMap K L)
   rw[Polynomial.map_map,Polynomial.map_map,twist_map_eq]

/-- Both trims use the same roots transported by the action on coefficients. -/
theorem lift_charts(c:Chord r g t B V F a w)(hc:h≤B.natDegree):
  ∃D:PoleData h,Nonempty (CRTLift D)∧(∀j i,(D.block j).eval (nodeL i)≠0) ∧
   (∀z∈t,MarkResidues D (z-w) (g z)) ∧
   (∃m≤h, ∀i,SplitAt (D.block i) (2*h+m) (h-m)):=by
 let D:=poles c
 obtain⟨H,hm,hd,hv⟩:=K1_14.trim (extAt 0 B) h (hc.trans_eq (extdeg 0 B).symm)
 let φ:=splitMap
 let T:Fin 2→ Polynomial L:=fun i=>H.map (φ i)
 have hv' (i):T i∣D.block i:=by
  change H.map (φ i)∣normalize (extAt i B)
  rw[dvd_normalize_iff,←extAt_lift i]
  exact Polynomial.map_dvd (φ i) hv
 let Q:PoleData h:={
  block:=T,offset:=D.offset,constant:=D.constant,slope:=D.slope
  monic:=fun i=>hm.map (φ i)
  degree:=fun i=>(natDegree_map_eq_of_injective (φ i).injective H).trans hd
  coprime:=(D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
  determinant:=fun i=>(D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
 refine⟨Q,P0_10_1.crt_lift Q,?_,?_,?_⟩
 · exact fun j i ht=>nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht)
 · intro z hz j
   obtain⟨ha,hb⟩:=pair c hz j
   exact⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
 · have hs:=both_splits H hm
   rw[hd] at hs
   obtain⟨m,hl,ht⟩:=hs
   exact⟨m,hl,fun i=>ht (φ i)⟩

set_option maxHeartbeats 2200000 in
theorem simultaneous(c:Chord r g t B V F a w)
  (lo:951≤h)(hi:h≤B.natDegree+a∧B.natDegree≤a+h∧a≤B.natDegree)(cap:h≤5526):
  ∃m≤h, ∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m →
   HasMixedLift g w t h τ C:=by
 let nh:=min h B.natDegree
 have hd:nh≤h:=min_le_left _ _
 have hh:h≤2*nh:=by unfold nh;omega
 obtain⟨D,hc,hn,hr,m,hm,b⟩:=lift_charts c (show nh≤B.natDegree from min_le_right _ _)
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
 exact Atlas71.Lift.PoleDirections.count_le_of_product (D.monic i) h₄ h₃

set_option maxHeartbeats 2200000 in
theorem simultaneous_tight(c:Chord r g t B V F a w)
  (lo:951≤h)(hi:h≤B.natDegree+a∧B.natDegree≤a+h∧a≤B.natDegree)(cap:h≤5526):
  ∃m≤h, ∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m →
   HasMixedLift g w t h τ C:=by
 let nh:=min h B.natDegree
 have hd:nh≤h:=min_le_left _ _
 have hh:h≤2*nh:=by unfold nh;omega
 obtain⟨D,hc,hn,hr,m,hm,b⟩:=lift_charts c (show nh≤B.natDegree from min_le_right _ _)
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
 exact Atlas71.Lift.PoleDirections.count_le_of_product (D.monic i) h₄ h₃

/-- The trimmed pole blocks and their exact common simple-root count. -/
def CoastData(g:Decoders)(w:K)(t:Finset K)(B:Polynomial K)(h m:ℕ):Prop:=
 ∃(H:Polynomial L) (D:PoleData h),H.Monic∧H.natDegree=h∧H∣extAt 0 B ∧
  m=(H.roots.toFinset.filter fun x=>H.roots.count x=1).card ∧
  (∀j,D.block j=H.map (splitMap j)) ∧
  Nonempty (CRTLift D)∧(∀j i,(D.block j).eval (nodeL i)≠0) ∧
  (∀z∈t,MarkResidues D (z-w) (g z)) ∧
  (∀i,SplitAt (D.block i) (2*h+m) (h-m))

set_option maxHeartbeats 2200000
/-- The truncation can retain as many distinct roots as its degree permits. -/
theorem trim_distinct(P:Polynomial L)(n:ℕ)(hn:n≤P.natDegree):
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

def distinctRoots(B:Polynomial K):ℕ:=(extAt 0 B).roots.toFinset.card

def simpleCount(H:Polynomial L):ℕ:=
 (H.roots.toFinset.filter fun x=>H.roots.count x=1).card

/-- Every possible trim that supports the height max h 1060 has fewer
than one thousand simple roots. -/
def SparseTrims(B:Polynomial K)(h:ℕ):Prop:=
 ∀H:Polynomial L,H.Monic→H∣extAt 0 B →
  H.natDegree≤ max h 1060→h+max h 1060≤2*H.natDegree →
  simpleCount H<1000

theorem SparseTrims.bound{B:Polynomial K}{a h:ℕ}
  (floor:a+h=B.natDegree)(lo:981≤h)(top:1060≤B.natDegree+a)
  (small:SparseTrims B h):4*distinctRoots B<h+max h 1060+2000:=by
 let n:=(h+max h 1060+1)/2
 have hn:n≤(extAt 0 B).natDegree:=by rw[extdeg];unfold n;omega
 obtain⟨H,hm,hd,hv,hr⟩:=trim_distinct (extAt 0 B) n hn
 have hc:=small H hm hv (by unfold n at *;omega) (by unfold n at *;omega)
 obtain⟨j,_,hj,low,_⟩:=coast_splits H hm
 change j=simpleCount H at hj
 unfold distinctRoots
 unfold n at *
 omega

set_option maxHeartbeats 2200000 in
theorem lift_with_trim(c:Chord r g t B V F a w)
  {n:ℕ}(H:Polynomial L)(hm:H.Monic)(hd:H.natDegree=n)(hv:H∣extAt 0 B)
  (lo:951≤h)(hc:n≤h)(hn:h≤2*n)(hi:B.natDegree+h≤a+2*n)(cap:h≤5526):
  ∃m≤n,CoastData g w t B n m∧m=simpleCount H ∧
   2*H.roots.toFinset.card≤n+m ∧
   ∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m→HasMixedLift g w t h τ C:=by
 let D:=poles c
 let φ:=splitMap
 let T:Fin 2→ Polynomial L:=fun i=>H.map (φ i)
 have hv' (i):T i∣D.block i:=by
  change H.map (φ i)∣normalize (extAt i B)
  rw[dvd_normalize_iff,←extAt_lift i]
  exact Polynomial.map_dvd (φ i) hv
 let Q:PoleData n:={
  block:=T,offset:=D.offset,constant:=D.constant,slope:=D.slope
  monic:=fun i=>hm.map (φ i)
  degree:=fun i=>(natDegree_map_eq_of_injective (φ i).injective H).trans hd
  coprime:=(D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
  determinant:=fun i=>(D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
 have hs:=coast_splits H hm
 rw[hd] at hs
 obtain⟨m,hl,ht,low,hr⟩:=hs
 have cf:=P0_10_1.crt_lift Q
 have nodes' (j i):(Q.block j).eval (nodeL i)≠0:=
  fun ht'=>nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht')
 have labs (z) (hz:z∈t):MarkResidues Q (z-w) (g z):=by
  intro j
  obtain⟨ha,hb⟩:=pair c hz j
  exact⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
 have block (i):SplitAt (Q.block i) (2*n+m) (n-m):=hr (φ i)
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
 exact Atlas71.Lift.PoleDirections.count_le_of_product (Q.monic i) h₄ h₃


private theorem distinct_splits(H:Polynomial L)(hm:H.Monic):
  let p:=H.roots.toFinset.card
  let m:=(H.roots.toFinset.filter fun x=>H.roots.count x=1).card
  m≤p∧2*p≤H.natDegree+m∧p≤H.natDegree ∧
  ∀φ:L →+* L,p≤(H.map φ).roots.toFinset.card ∧
   SplitAt (H.map φ) (H.natDegree+2*p) H.natDegree:=by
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
 have hclr:Clears (H.map φ) (∏x∈s,(Polynomial.X-Polynomial.C (φ x))):=
  (hP φ).symm ▸ clear_prod s φ e
 refine⟨_,H.map φ,∅,hclr,(monic_prod_X_sub_C φ s).ne_zero,?_,?_,by simp,by simp⟩
 · rw[natDegree_map_eq_of_injective φ.injective,
    natDegree_prod_of_monic _ _ (fun x _=>monic_X_sub_C (φ x))]
   simp only[natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
   exact le_rfl
 exact(natDegree_map_eq_of_injective φ.injective H).le

set_option maxHeartbeats 2200000 in
theorem lift_with_distinct_trim(c:Chord r g t B V F a w)
  {n:ℕ}(H:Polynomial L)(hm:H.Monic)(hd:H.natDegree=n)(hv:H∣extAt 0 B)
  (lo:951≤h)(hc:n≤h)(hn:h≤2*n)(hi:B.natDegree+h≤a+2*n)(cap:h≤5526):
  ∃m≤n,CoastData g w t B n m∧m=simpleCount H ∧
   m≤H.roots.toFinset.card∧2*H.roots.toFinset.card≤n+m∧H.roots.toFinset.card≤n ∧
   ∀C τ:ℕ,6≤C→n+2*H.roots.toFinset.card≤C→ C≤τ →
    47236+h≤τ+2*H.roots.toFinset.card→HasMixedLift g w t h τ C:=by
 let D:=poles c
 let φ:=splitMap
 let T:Fin 2→ Polynomial L:=fun i=>H.map (φ i)
 have hv' (i):T i∣D.block i:=by
  change H.map (φ i)∣normalize (extAt i B)
  rw[dvd_normalize_iff,←extAt_lift i]
  exact Polynomial.map_dvd (φ i) hv
 let Q:PoleData n:={
  block:=T,offset:=D.offset,constant:=D.constant,slope:=D.slope
  monic:=fun i=>hm.map (φ i)
  degree:=fun i=>(natDegree_map_eq_of_injective (φ i).injective H).trans hd
  coprime:=(D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
  determinant:=fun i=>(D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
 have hs:=coast_splits H hm
 rw[hd] at hs
 obtain⟨m,hl,ht,low,hr⟩:=hs
 have cf:=P0_10_1.crt_lift Q
 have nodes' (j i):(Q.block j).eval (nodeL i)≠0:=
  fun ht'=>nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht')
 have labs (z) (hz:z∈t):MarkResidues Q (z-w) (g z):=by
  intro j
  obtain⟨ha,hb⟩:=pair c hz j
  exact⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
 have block (i):SplitAt (Q.block i) (2*n+m) (n-m):=hr (φ i)
 have hdeg:∀z∈t,(g z).natDegree≤131071+(2*n-h):=by
  intro z hz
  have hg:=c.degree z hz
  omega
 let p:=H.roots.toFinset.card
 have hds:=distinct_splits H hm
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
theorem simultaneous_distinct(c:Chord r g t B V F a w)
  (lo:951≤h)(hc:h≤B.natDegree)(hi:B.natDegree≤a+h)(cap:h≤5526):
  ∃m p:ℕ,m≤p∧2*p≤h+m∧p≤h∧CoastData g w t B h m ∧
   ∀C τ:ℕ,6≤C→h+2*p≤C→ C≤τ→47236+h≤τ+2*p →
    HasMixedLift g w t h τ C:=by
 obtain⟨H,hm,hd,hv,_⟩:=trim_distinct (extAt 0 B) h (by rw[extdeg];exact hc)
 obtain⟨m,_,ch,_,mp,low,hp,lift⟩:=lift_with_distinct_trim c H hm hd hv
  lo le_rfl (by omega) (by omega) cap
 exact⟨m,_,mp,low,hp,ch,lift⟩


end Atlas71.Lift.Mixed7112
end
namespace Atlas71.Physical.Mixed.Numeric
section
set_option backward.isDefEq.respectTransparency false
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
private theorem extendCols(f:ℕ→ℤ)(m n:ℕ)(p:ℕ→ℤ)
  (a b:ℤ)(ha:tally f m=a)
  (hd:∀k:ℕ,k<n→60*f (m+k)=p (k+1)-p k)
  (hb:60*b=60*a+(p n-p 0)):tally f (m+n)=b:=by
 suffices he:60*tally f (m+n)=60*tally f m+(p n-p 0) by
  rw[ha, ←hb] at he
  omega
 clear hb
 induction n with
 | zero=>simp
 | succ n ih=>
  have h₀:=ih (fun k hk=>hd k (Nat.lt_succ_of_lt hk))
  rw[Nat.add_succ,tally,mul_add,h₀,hd n (Nat.lt_succ_self _)]
  ring

/-- Pair consecutive columns in the middle range where the two clipped
lengths agree. This removes a division by two from the summand. -/
private theorem extendPairs(f:ℕ→ℤ)(m n:ℕ)(p:ℕ→ℤ)
  (a b:ℤ)(ha:tally f m=a)
  (hd:∀k:ℕ,k<n →
   60*(f (m+2*k)+f (m+2*k+1))=p (k+1)-p k)
  (hb:60*b=60*a+(p n-p 0)):tally f (m+2*n)=b:=by
 suffices he:60*tally f (m+2*n)=60*tally f m+(p n-p 0) by
  rw[ha, ←hb] at he
  omega
 clear hb
 induction n with
 | zero=>simp
 | succ n ih=>
  have h₀:=ih (fun k hk=>hd k (Nat.lt_succ_of_lt hk))
  rw[show m+2*n.succ=m+2*n+1+1 by omega,tally,tally,add_assoc,
   mul_add,h₀,hd n (Nat.lt_succ_self _)]
  ring

private theorem tableParts{a b c d x y z v:ℤ}
  (ha:a=x)(hb:b=y)(hc:c=z)(hd:d=v):
  Table.mk a b c d=Table.mk x y z v:=by rw[ha,hb,hc,hd]

private theorem n40O:tally (fun a=>(atoms 37000 12145 a:ℤ)) 6073=607775279053:=by
 refine extendCols (fun a=>(atoms 37000 12145 a:ℤ)) 0 6073
  (fun i=>let x:=(i:ℤ); -20*x^3+1110030*x^2+1110050*x)
  0 607775279053 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤37000+1:=by omega
 have hr:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n40P:tally (fun a=>(atoms 37000 12145 a:ℤ)) 12146=1140872012757:=by
 refine extendCols (fun a=>(atoms 37000 12145 a:ℤ)) 6073 6073
  (fun i=>let x:=(i:ℤ);20*x^3-1110060*x^2+11270654680*x)
  607775279053 1140872012757 n40O ?_ Dp
 intro k hk
 have ht:(6073+k)≤37000+1:=by omega
 have hr:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(6073+k)≤12145:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n40Q:tally (fun a=>(atoms 37000 12145 a:ℤ)*(37000+a)) 6073=24910162978108244:=by
 refine extendCols (fun a=>(atoms 37000 12145 a:ℤ)*(37000+a)) 0 6073
  (fun i=>let x:=(i:ℤ); -15*x^4+30*x^3+41071110015*x^2+41071109970*x)
  0 24910162978108244 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤37000+1:=by omega
 have hr:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n40R:tally (fun a=>(atoms 37000 12145 a:ℤ)*(37000+a)) 12146=48913429701498232:=by
 refine extendCols (fun a=>(atoms 37000 12145 a:ℤ)*(37000+a)) 6073 6073
  (fun i=>let x:=(i:ℤ);15*x^4+121410*x^3-42177732015*x^2+485455273889310*x)
  24910162978108244 48913429701498232 n40Q ?_ Dp
 intro k hk
 have ht:(6073+k)≤37000+1:=by omega
 have hr:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(6073+k)≤12145:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n40S:tally (fun a=>(atoms 37000 12145 a:ℤ)*(2*a+radius 12145 a)) 6073=7267432959441732:=by
 refine extendCols (fun a=>(atoms 37000 12145 a:ℤ)*(2*a+radius 12145 a)) 0 6073
  (fun i=>let x:=(i:ℤ); -45*x^4+2220090*x^3+45*x^2-2220090*x)
  0 7267432959441732 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤37000+1:=by omega
 have hr:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n40T:tally (fun a=>(atoms 37000 12145 a:ℤ)*(2*a+radius 12145 a)) 12146=18020580366618800:=by
 refine extendCols (fun a=>(atoms 37000 12145 a:ℤ)*(2*a+radius 12145 a)) 6073 6073
  (fun i=>let x:=(i:ℤ);15*x^4-375690*x^3-14587190715*x^2+205323151817910*x)
  7267432959441732 18020580366618800 n40S ?_ Dp
 intro k hk
 have ht:(6073+k)≤37000+1:=by omega
 have hr:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(6073+k)≤12145:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n40U:tally (spread 37000 12145) 6073=2796128577978523570896:=by
 refine extendCols (spread 37000 12145) 0 6073
  (fun i=>let x:=(i:ℤ); -960*x^5+59772540*x^4-903243831480*x^3+8043457766704260*x^2+8044361070309240*x)
  0 2796128577978523570896 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤37000+1:=by omega
 have hr:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[spread,atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n40V:tally (spread 37000 12145) 12146=4857088495859617909152:=by
 refine extendCols (spread 37000 12145) 6073 6073
  (fun i=>let x:=(i:ℤ);384*x^5-20014740*x^4+310889567400*x^3-5257917859640940*x^2+44787756357941372376*x)
  2796128577978523570896 4857088495859617909152 n40U ?_ Dp
 intro k hk
 have ht:(6073+k)≤37000+1:=by omega
 have hr:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[spread,atoms,hr]
 have hw:(6073+k)≤12145:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

theorem n41x:table 37000 12145=⟨1140872012757,48913429701498232,18020580366618800,4857088495859617909152⟩:=
 tableParts n40P n40R n40T n40V

private theorem n4PL:tally (columnRank 27107 37000 12145) 751=2192181461721504:=by
 refine extendCols (columnRank 27107 37000 12145) 0 751
  (fun i=>let x:=(i:ℤ);240*x^4-22808880*x^3+249871739880*x^2+249894549000*x)
  0 2192181461721504 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (0+k)+1)
   (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((0+k):ℕ)+radius 12145 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4PM:tally (columnRank 27107 37000 12145) 2251=16912048674419004:=by
 refine extendPairs (columnRank 27107 37000 12145) 751 750
  (fun i=>let x:=(i:ℤ);10320*x^4-176699040*x^3+797181978360*x^2+674742353245800*x)
  2192181461721504 16912048674419004 n4PL ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (751+2*k)+1)
   (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((751+2*k):ℕ)+radius 12145 (751+2*k)-1)+1).toNat/2)=750-k:=by
  unfold radius;omega
 have hr0:radius 12145 (751+2*k)=(751+2*k):=by unfold radius;omega
 have hc1:min (radius 12145 (751+2*k+1)+1)
   (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((751+2*k+1):ℕ)+radius 12145 (751+2*k+1)-1)+1).toNat/2)=750-k:=by
  unfold radius;omega
 have hr1:radius 12145 (751+2*k+1)=(751+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤750 by omega)]
 ring

private theorem n4PN:tally (columnRank 27107 37000 12145) 6073=79277101885237908:=by
 refine extendCols (columnRank 27107 37000 12145) 2251 3822
  (fun i=>let x:=(i:ℤ);630*x^4-18217260*x^3+108609784290*x^2+794875345393140*x)
  16912048674419004 79277101885237908 n4PM ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (2251+k)+1)
   (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((2251+k):ℕ)+radius 12145 (2251+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 12145 (2251+k)=(2251+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4PO:tally (columnRank 27107 37000 12145) 12146=106089467917499400:=by
 refine extendCols (columnRank 27107 37000 12145) 6073 6073
  (fun i=>let x:=(i:ℤ); -810*x^4+21704580*x^3-217621378350*x^2+967445628640740*x)
  79277101885237908 106089467917499400 n4PN ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (6073+k)+1)
   (((((27107:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((6073+k):ℕ)+radius 12145 (6073+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(6073+k)≤12145 by omega)]
 ring

theorem n4PK:nodeFee 37000 12145 27107=106089467917499400:=n4PO

private theorem n4PQ:tally (columnRank 27115 37000 12145) 753=2204435160970068:=by
 refine extendCols (columnRank 27115 37000 12145) 0 753
  (fun i=>let x:=(i:ℤ);240*x^4-22810800*x^3+249978302760*x^2+250001113800*x)
  0 2204435160970068 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (0+k)+1)
   (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((0+k):ℕ)+radius 12145 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 12145 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4PR:tally (columnRank 27115 37000 12145) 2259=17026599768234588:=by
 refine extendPairs (columnRank 27115 37000 12145) 753 753
  (fun i=>let x:=(i:ℤ);10320*x^4-176707680*x^3+797060793720*x^2+676650835689720*x)
  2204435160970068 17026599768234588 n4PQ ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (753+2*k)+1)
   (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((753+2*k):ℕ)+radius 12145 (753+2*k)-1)+1).toNat/2)=753-k:=by
  unfold radius;omega
 have hr0:radius 12145 (753+2*k)=(753+2*k):=by unfold radius;omega
 have hc1:min (radius 12145 (753+2*k+1)+1)
   (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((753+2*k+1):ℕ)+radius 12145 (753+2*k+1)-1)+1).toNat/2)=753-k:=by
  unfold radius;omega
 have hr1:radius 12145 (753+2*k+1)=(753+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤753 by omega)]
 ring

private theorem n4PS:tally (columnRank 27115 37000 12145) 6073=79325045790519948:=by
 refine extendCols (columnRank 27115 37000 12145) 2259 3814
  (fun i=>let x:=(i:ℤ);630*x^4-18202860*x^3+108246835170*x^2+797032336639860*x)
  17026599768234588 79325045790519948 n4PR ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (2259+k)+1)
   (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((2259+k):ℕ)+radius 12145 (2259+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 12145 (2259+k)=(2259+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4PT:tally (columnRank 27115 37000 12145) 12146=106163909666683728:=by
 refine extendCols (columnRank 27115 37000 12145) 6073 6073
  (fun i=>let x:=(i:ℤ); -810*x^4+21710340*x^3-217734445710*x^2+968181643550340*x)
  79325045790519948 106163909666683728 n4PS ?_ Dp
 intro k hk
 have hc0:min (radius 12145 (6073+k)+1)
   (((((27115:ℕ):ℤ)+(12145:ℕ)-(37000:ℕ)-2*((6073+k):ℕ)+radius 12145 (6073+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 12145 (6073+k)=(12145-(6073+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(6073+k)≤12145 by omega)]
 ring

theorem n4PP:nodeFee 37000 12145 27115=106163909666683728:=n4PT

private theorem n40W:tally (fun a=>(atoms 52000 17068 a:ℤ)) 8535=1687012680100:=by
 refine extendCols (fun a=>(atoms 52000 17068 a:ℤ)) 0 8535
  (fun i=>let x:=(i:ℤ); -20*x^3+1560030*x^2+1560050*x)
  0 1687012680100 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤52000+1:=by omega
 have hr:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n40X:tally (fun a=>(atoms 52000 17068 a:ℤ)) 17069=3166406862075:=by
 refine extendCols (fun a=>(atoms 52000 17068 a:ℤ)) 8535 8534
  (fun i=>let x:=(i:ℤ);20*x^3-1560030*x^2+22257890650*x)
  1687012680100 3166406862075 n40W ?_ Dp
 intro k hk
 have ht:(8535+k)≤52000+1:=by omega
 have hr:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(8535+k)≤17068:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n40Y:tally (fun a=>(atoms 52000 17068 a:ℤ)*(52000+a)) 8535=97175197509044820:=by
 refine extendCols (fun a=>(atoms 52000 17068 a:ℤ)*(52000+a)) 0 8535
  (fun i=>let x:=(i:ℤ); -15*x^4+30*x^3+81121560015*x^2+81121559970*x)
  0 97175197509044820 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤52000+1:=by omega
 have hr:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n40Z:tally (fun a=>(atoms 52000 17068 a:ℤ)*(52000+a)) 17069=190790844251530650:=by
 refine extendCols (fun a=>(atoms 52000 17068 a:ℤ)*(52000+a)) 8535 8534
  (fun i=>let x:=(i:ℤ);15*x^4+170670*x^3-83306690715*x^2+1347370281812430*x)
  97175197509044820 190790844251530650 n40Y ?_ Dp
 intro k hk
 have ht:(8535+k)≤52000+1:=by omega
 have hr:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(8535+k)≤17068:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n41a:tally (fun a=>(atoms 52000 17068 a:ℤ)*(2*a+radius 17068 a)) 8535=28351614431534460:=by
 refine extendCols (fun a=>(atoms 52000 17068 a:ℤ)*(2*a+radius 17068 a)) 0 8535
  (fun i=>let x:=(i:ℤ); -45*x^4+3120090*x^3+45*x^2-3120090*x)
  0 28351614431534460 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤52000+1:=by omega
 have hr:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n41b:tally (fun a=>(atoms 52000 17068 a:ℤ)*(2*a+radius 17068 a)) 17069=70289063609269590:=by
 refine extendCols (fun a=>(atoms 52000 17068 a:ℤ)*(2*a+radius 17068 a)) 8535 8534
  (fun i=>let x:=(i:ℤ);15*x^4-527970*x^3-28811722755*x^2+569857645626630*x)
  28351614431534460 70289063609269590 n41a ?_ Dp
 intro k hk
 have ht:(8535+k)≤52000+1:=by omega
 have hr:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(8535+k)≤17068:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n41c:tally (spread 52000 17068) 8535=15329190292904050479840:=by
 refine extendCols (spread 52000 17068) 0 8535
  (fun i=>let x:=(i:ℤ); -960*x^5+84003240*x^4-1783983255120*x^3+22327165924636920*x^2+22328949991896240*x)
  0 15329190292904050479840 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤52000+1:=by omega
 have hr:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[spread,atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n41d:tally (spread 52000 17068) 17069=26625647151426873586656:=by
 refine extendCols (spread 52000 17068) 8535 8534
  (fun i=>let x:=(i:ℤ);384*x^5-28127640*x^4+613987476240*x^3-14594172964235880*x^2+174697724629847433456*x)
  15329190292904050479840 26625647151426873586656 n41c ?_ Dp
 intro k hk
 have ht:(8535+k)≤52000+1:=by omega
 have hr:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[spread,atoms,hr]
 have hw:(8535+k)≤17068:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

theorem n41y:table 52000 17068=⟨3166406862075,190790844251530650,70289063609269590,26625647151426873586656⟩:=
 tableParts n40X n40Z n41b n41d

private theorem n4PV:tally (columnRank 38096 52000 17068) 1055=8541296922132480:=by
 refine extendCols (columnRank 38096 52000 17068) 0 1055
  (fun i=>let x:=(i:ℤ);240*x^4-32055480*x^3+493520514240*x^2+493552569960*x)
  0 8541296922132480 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (0+k)+1)
   (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4PW:tally (columnRank 38096 52000 17068) 3163=65944453984826388:=by
 refine extendPairs (columnRank 38096 52000 17068) 1055 1054
  (fun i=>let x:=(i:ℤ);10320*x^4-248337120*x^3+1574670703800*x^2+1871826914910360*x)
  8541296922132480 65944453984826388 n4PV ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (1055+2*k)+1)
   (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k):ℕ)+radius 17068 (1055+2*k)-1)+1).toNat/2)=1054-k:=by
  unfold radius;omega
 have hr0:radius 17068 (1055+2*k)=(1055+2*k):=by unfold radius;omega
 have hc1:min (radius 17068 (1055+2*k+1)+1)
   (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k+1):ℕ)+radius 17068 (1055+2*k+1)-1)+1).toNat/2)=1054-k:=by
  unfold radius;omega
 have hr1:radius 17068 (1055+2*k+1)=(1055+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤1054 by omega)]
 ring

private theorem n4PX:tally (columnRank 38096 52000 17068) 8535=309237077919199320:=by
 refine extendCols (columnRank 38096 52000 17068) 3163 5372
  (fun i=>let x:=(i:ℤ);630*x^4-25603380*x^3+214554161970*x^2+2205961348034700*x)
  65944453984826388 309237077919199320 n4PW ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (3163+k)+1)
   (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3163+k):ℕ)+radius 17068 (3163+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (3163+k)=(3163+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4PY:tally (columnRank 38096 52000 17068) 17069=413802693640575540:=by
 refine extendCols (columnRank 38096 52000 17068) 8535 8534
  (fun i=>let x:=(i:ℤ); -810*x^4+30501180*x^3-429764912190*x^2+2684842568661420*x)
  309237077919199320 413802693640575540 n4PX ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (8535+k)+1)
   (((((38096:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(8535+k)≤17068 by omega)]
 ring

theorem n4PU:nodeFee 52000 17068 38096=413802693640575540:=n4PY

private theorem n4P0:tally (columnRank 38097 52000 17068) 1055=8541639824815680:=by
 refine extendCols (columnRank 38097 52000 17068) 0 1055
  (fun i=>let x:=(i:ℤ);240*x^4-32055720*x^3+493539234600*x^2+493571290560*x)
  0 8541639824815680 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (0+k)+1)
   (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4P1:tally (columnRank 38097 52000 17068) 3165=66020915368297440:=by
 refine extendPairs (columnRank 38097 52000 17068) 1055 1055
  (fun i=>let x:=(i:ℤ);10320*x^4-248343360*x^3+1574742545760*x^2+1871904349515120*x)
  8541639824815680 66020915368297440 n4P0 ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (1055+2*k)+1)
   (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k):ℕ)+radius 17068 (1055+2*k)-1)+1).toNat/2)=1055-k:=by
  unfold radius;omega
 have hr0:radius 17068 (1055+2*k)=(1055+2*k):=by unfold radius;omega
 have hc1:min (radius 17068 (1055+2*k+1)+1)
   (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1055+2*k+1):ℕ)+radius 17068 (1055+2*k+1)-1)+1).toNat/2)=1054-k:=by
  unfold radius;omega
 have hr1:radius 17068 (1055+2*k+1)=(1055+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤1055 by omega),Nat.cast_sub (show k≤1054 by omega)]
 ring

private theorem n4P2:tally (columnRank 38097 52000 17068) 8535=309253710049570440:=by
 refine extendCols (columnRank 38097 52000 17068) 3165 5370
  (fun i=>let x:=(i:ℤ);630*x^4-25599060*x^3+214413579810*x^2+2206923350118300*x)
  66020915368297440 309253710049570440 n4P1 ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (3165+k)+1)
   (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3165+k):ℕ)+radius 17068 (3165+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (3165+k)=(3165+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4P3:tally (columnRank 38097 52000 17068) 17069=413828515119592440:=by
 refine extendCols (columnRank 38097 52000 17068) 8535 8534
  (fun i=>let x:=(i:ℤ); -810*x^4+30501900*x^3-429784771590*x^2+2685024219348900*x)
  309253710049570440 413828515119592440 n4P2 ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (8535+k)+1)
   (((((38097:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(8535+k)≤17068 by omega)]
 ring

theorem n4PZ:nodeFee 52000 17068 38097=413828515119592440:=n4P3

private theorem n4P5:tally (columnRank 38107 52000 17068) 1058=8591944884853248:=by
 refine extendCols (columnRank 38107 52000 17068) 0 1058
  (fun i=>let x:=(i:ℤ);240*x^4-32058120*x^3+493726438200*x^2+493758496560*x)
  0 8591944884853248 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (0+k)+1)
   (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((0+k):ℕ)+radius 17068 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 17068 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4P6:tally (columnRank 38107 52000 17068) 3174=66381551936816868:=by
 refine extendPairs (columnRank 38107 52000 17068) 1058 1058
  (fun i=>let x:=(i:ℤ);10320*x^4-248343840*x^3+1574343397560*x^2+1877403402096840*x)
  8591944884853248 66381551936816868 n4P5 ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (1058+2*k)+1)
   (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1058+2*k):ℕ)+radius 17068 (1058+2*k)-1)+1).toNat/2)=1058-k:=by
  unfold radius;omega
 have hr0:radius 17068 (1058+2*k)=(1058+2*k):=by unfold radius;omega
 have hc1:min (radius 17068 (1058+2*k+1)+1)
   (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((1058+2*k+1):ℕ)+radius 17068 (1058+2*k+1)-1)+1).toNat/2)=1058-k:=by
  unfold radius;omega
 have hr1:radius 17068 (1058+2*k+1)=(1058+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤1058 by omega)]
 ring

private theorem n4P7:tally (columnRank 38107 52000 17068) 8535=309420054290321568:=by
 refine extendCols (columnRank 38107 52000 17068) 3174 5361
  (fun i=>let x:=(i:ℤ);630*x^4-25583580*x^3+213852766770*x^2+2211819970482180*x)
  66381551936816868 309420054290321568 n4P6 ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (3174+k)+1)
   (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((3174+k):ℕ)+radius 17068 (3174+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (3174+k)=(3174+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4P8:tally (columnRank 38107 52000 17068) 17069=414086776883239068:=by
 refine extendCols (columnRank 38107 52000 17068) 8535 8534
  (fun i=>let x:=(i:ℤ); -810*x^4+30509100*x^3-429983385390*x^2+2686841064189900*x)
  309420054290321568 414086776883239068 n4P7 ?_ Dp
 intro k hk
 have hc0:min (radius 17068 (8535+k)+1)
   (((((38107:ℕ):ℤ)+(17068:ℕ)-(52000:ℕ)-2*((8535+k):ℕ)+radius 17068 (8535+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 17068 (8535+k)=(17068-(8535+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(8535+k)≤17068 by omega)]
 ring

theorem n4P4:nodeFee 52000 17068 38107=414086776883239068:=n4P8

private theorem n41e:tally (fun a=>(atoms 75000 24618 a:ℤ)) 12310=5061338022975:=by
 refine extendCols (fun a=>(atoms 75000 24618 a:ℤ)) 0 12310
  (fun i=>let x:=(i:ℤ); -20*x^3+2250030*x^2+2250050*x)
  0 5061338022975 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤75000+1:=by omega
 have hr:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n41f:tally (fun a=>(atoms 75000 24618 a:ℤ)) 24619=9500101181200:=by
 refine extendCols (fun a=>(atoms 75000 24618 a:ℤ)) 12310 12309
  (fun i=>let x:=(i:ℤ);20*x^3-2250030*x^2+46302061150*x)
  5061338022975 9500101181200 n41e ?_ Dp
 intro k hk
 have ht:(12310+k)≤75000+1:=by omega
 have hr:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(12310+k)≤24618:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n41g:tally (fun a=>(atoms 75000 24618 a:ℤ)*(75000+a)) 12310=420495721532145870:=by
 refine extendCols (fun a=>(atoms 75000 24618 a:ℤ)*(75000+a)) 0 12310
  (fun i=>let x:=(i:ℤ); -15*x^4+30*x^3+168752250015*x^2+168752249970*x)
  0 420495721532145870 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤75000+1:=by omega
 have hr:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n41h:tally (fun a=>(atoms 75000 24618 a:ℤ)*(75000+a)) 24619=825617135787445150:=by
 refine extendCols (fun a=>(atoms 75000 24618 a:ℤ)*(75000+a)) 12310 12309
  (fun i=>let x:=(i:ℤ);15*x^4+246170*x^3-173297963715*x^2+4042609808350930*x)
  420495721532145870 825617135787445150 n41g ?_ Dp
 intro k hk
 have ht:(12310+k)≤75000+1:=by omega
 have hr:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(12310+k)≤24618:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n41i:tally (fun a=>(atoms 75000 24618 a:ℤ)*(2*a+radius 24618 a)) 12310=122686109427062610:=by
 refine extendCols (fun a=>(atoms 75000 24618 a:ℤ)*(2*a+radius 24618 a)) 0 12310
  (fun i=>let x:=(i:ℤ); -45*x^4+4500090*x^3+45*x^2-4500090*x)
  0 122686109427062610 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤75000+1:=by omega
 have hr:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n41j:tally (fun a=>(atoms 75000 24618 a:ℤ)*(2*a+radius 24618 a)) 24619=304173758244669940:=by
 refine extendCols (fun a=>(atoms 75000 24618 a:ℤ)*(2*a+radius 24618 a)) 12310 12309
  (fun i=>let x:=(i:ℤ);15*x^4-761470*x^3-59936952255*x^2+1709819363491630*x)
  122686109427062610 304173758244669940 n41i ?_ Dp
 intro k hk
 have ht:(12310+k)≤75000+1:=by omega
 have hr:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(12310+k)≤24618:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n41k:tally (spread 75000 24618) 12310=95669520702656828458440:=by
 refine extendCols (spread 75000 24618) 0 12310
  (fun i=>let x:=(i:ℤ); -960*x^5+121158240*x^4-3711163425120*x^3+66989818326511920*x^2+66993529611096240*x)
  0 95669520702656828458440 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤75000+1:=by omega
 have hr:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[spread,atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n41l:tally (spread 75000 24618) 24619=166175507773391827827696:=by
 refine extendCols (spread 75000 24618) 12310 12309
  (fun i=>let x:=(i:ℤ);384*x^5-40568640*x^4+1277253534240*x^3-43787061278096880*x^2+755980214444442897456*x)
  95669520702656828458440 166175507773391827827696 n41k ?_ Dp
 intro k hk
 have ht:(12310+k)≤75000+1:=by omega
 have hr:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[spread,atoms,hr]
 have hw:(12310+k)≤24618:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

theorem n41z:table 75000 24618=⟨9500101181200,825617135787445150,304173758244669940,166175507773391827827696⟩:=
 tableParts n41f n41h n41j n41l

private theorem n4Qa:tally (columnRank 54946 75000 24618) 1521=36920959187639436:=by
 refine extendCols (columnRank 54946 75000 24618) 0 1521
  (fun i=>let x:=(i:ℤ);240*x^4-46233480*x^3+1026650445240*x^2+1026696678960*x)
  0 36920959187639436 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (0+k)+1)
   (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4Qb:tally (columnRank 54946 75000 24618) 4563=285446483637817788:=by
 refine extendPairs (columnRank 54946 75000 24618) 1521 1521
  (fun i=>let x:=(i:ℤ);10320*x^4-358190880*x^3+3276073723800*x^2+5613200120991480*x)
  36920959187639436 285446483637817788 n4Qa ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (1521+2*k)+1)
   (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1521+2*k):ℕ)+radius 24618 (1521+2*k)-1)+1).toNat/2)=1521-k:=by
  unfold radius;omega
 have hr0:radius 24618 (1521+2*k)=(1521+2*k):=by unfold radius;omega
 have hc1:min (radius 24618 (1521+2*k+1)+1)
   (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1521+2*k+1):ℕ)+radius 24618 (1521+2*k+1)-1)+1).toNat/2)=1521-k:=by
  unfold radius;omega
 have hr1:radius 24618 (1521+2*k+1)=(1521+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤1521 by omega)]
 ring

private theorem n4Qc:tally (columnRank 54946 75000 24618) 12310=1338115936240639920:=by
 refine extendCols (columnRank 54946 75000 24618) 4563 7747
  (fun i=>let x:=(i:ℤ);630*x^4-36925380*x^3+446224250970*x^2+6619154864195700*x)
  285446483637817788 1338115936240639920 n4Qb ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (4563+k)+1)
   (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4563+k):ℕ)+radius 24618 (4563+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (4563+k)=(4563+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4Qd:tally (columnRank 54946 75000 24618) 24619=1790622868545499440:=by
 refine extendCols (columnRank 54946 75000 24618) 12310 12309
  (fun i=>let x:=(i:ℤ); -810*x^4+43992180*x^3-894023198190*x^2+8055561541638420*x)
  1338115936240639920 1790622868545499440 n4Qc ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (12310+k)+1)
   (((((54946:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(12310+k)≤24618 by omega)]
 ring

theorem n4P9:nodeFee 75000 24618 54946=1790622868545499440:=n4Qd

private theorem n4Qf:tally (columnRank 54947 75000 24618) 1522=36968778518734860:=by
 refine extendCols (columnRank 54947 75000 24618) 0 1522
  (fun i=>let x:=(i:ℤ);240*x^4-46233720*x^3+1026677445600*x^2+1026723679560*x)
  0 36968778518734860 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (0+k)+1)
   (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4Qg:tally (columnRank 54947 75000 24618) 4564=285565552295317728:=by
 refine extendPairs (columnRank 54947 75000 24618) 1522 1521
  (fun i=>let x:=(i:ℤ);10320*x^4-358176480*x^3+3275640067800*x^2+5616637022532840*x)
  36968778518734860 285565552295317728 n4Qf ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (1522+2*k)+1)
   (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1522+2*k):ℕ)+radius 24618 (1522+2*k)-1)+1).toNat/2)=1521-k:=by
  unfold radius;omega
 have hr0:radius 24618 (1522+2*k)=(1522+2*k):=by unfold radius;omega
 have hc1:min (radius 24618 (1522+2*k+1)+1)
   (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1522+2*k+1):ℕ)+radius 24618 (1522+2*k+1)-1)+1).toNat/2)=1521-k:=by
  unfold radius;omega
 have hr1:radius 24618 (1522+2*k+1)=(1522+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤1521 by omega)]
 ring

private theorem n4Qh:tally (columnRank 54947 75000 24618) 12310=1338165835561159008:=by
 refine extendCols (columnRank 54947 75000 24618) 4564 7746
  (fun i=>let x:=(i:ℤ);630*x^4-36923580*x^3+446132263770*x^2+6620263694515980*x)
  285565552295317728 1338165835561159008 n4Qg ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (4564+k)+1)
   (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4564+k):ℕ)+radius 24618 (4564+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (4564+k)=(4564+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4Qi:tally (columnRank 54947 75000 24618) 24619=1790700339437894508:=by
 refine extendCols (columnRank 54947 75000 24618) 12310 12309
  (fun i=>let x:=(i:ℤ); -810*x^4+43992900*x^3-894051841590*x^2+8055939422115900*x)
  1338165835561159008 1790700339437894508 n4Qh ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (12310+k)+1)
   (((((54947:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(12310+k)≤24618 by omega)]
 ring

theorem n4Qe:nodeFee 75000 24618 54947=1790700339437894508:=n4Qi

private theorem n4Qk:tally (columnRank 54962 75000 24618) 1527=37218682235647440:=by
 refine extendCols (columnRank 54962 75000 24618) 0 1527
  (fun i=>let x:=(i:ℤ);240*x^4-46237320*x^3+1027082451000*x^2+1027128688560*x)
  0 37218682235647440 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (0+k)+1)
   (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((0+k):ℕ)+radius 24618 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 24618 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4Ql:tally (columnRank 54962 75000 24618) 4579=287354241726184188:=by
 refine extendPairs (columnRank 54962 75000 24618) 1527 1526
  (fun i=>let x:=(i:ℤ);10320*x^4-358166880*x^3+3274507911000*x^2+5635432724878440*x)
  37218682235647440 287354241726184188 n4Qk ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (1527+2*k)+1)
   (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1527+2*k):ℕ)+radius 24618 (1527+2*k)-1)+1).toNat/2)=1526-k:=by
  unfold radius;omega
 have hr0:radius 24618 (1527+2*k)=(1527+2*k):=by unfold radius;omega
 have hc1:min (radius 24618 (1527+2*k+1)+1)
   (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((1527+2*k+1):ℕ)+radius 24618 (1527+2*k+1)-1)+1).toNat/2)=1526-k:=by
  unfold radius;omega
 have hr1:radius 24618 (1527+2*k+1)=(1527+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤1526 by omega)]
 ring

private theorem n4Qm:tally (columnRank 54962 75000 24618) 12310=1338914429468862048:=by
 refine extendCols (columnRank 54962 75000 24618) 4579 7731
  (fun i=>let x:=(i:ℤ);630*x^4-36896580*x^3+444752887770*x^2+6636878978097780*x)
  287354241726184188 1338914429468862048 n4Ql ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (4579+k)+1)
   (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((4579+k):ℕ)+radius 24618 (4579+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (4579+k)=(4579+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4Qn:tally (columnRank 54962 75000 24618) 24619=1791862616020866048:=by
 refine extendCols (columnRank 54962 75000 24618) 12310 12309
  (fun i=>let x:=(i:ℤ); -810*x^4+44003700*x^3-894481535790*x^2+8061608692818900*x)
  1338914429468862048 1791862616020866048 n4Qm ?_ Dp
 intro k hk
 have hc0:min (radius 24618 (12310+k)+1)
   (((((54962:ℕ):ℤ)+(24618:ℕ)-(75000:ℕ)-2*((12310+k):ℕ)+radius 24618 (12310+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 24618 (12310+k)=(24618-(12310+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(12310+k)≤24618 by omega)]
 ring

theorem n4Qj:nodeFee 75000 24618 54962=1791862616020866048:=n4Qn

private theorem n41m:tally (fun a=>(atoms 88021 28892 a:ℤ)) 14447=8181321537424:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)) 0 14447
  (fun i=>let x:=(i:ℤ); -20*x^3+2640660*x^2+2640680*x)
  0 8181321537424 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n41n:tally (fun a=>(atoms 88021 28892 a:ℤ)) 28893=15356474362984:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)) 14447 14446
  (fun i=>let x:=(i:ℤ);20*x^3-2640660*x^2+63774507640*x)
  8181321537424 15356474362984 n41m ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n41o:tally (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 14447=797709452572228056:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 0 14447
  (fun i=>let x:=(i:ℤ); -15*x^4+30*x^3+232433533875*x^2+232433533830*x)
  0 797709452572228056 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n41p:tally (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 28893=1566271477098913416:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(88021+a)) 14447 14446
  (fun i=>let x:=(i:ℤ);15*x^4+288910*x^3-238694574735*x^2+6534814362041810*x)
  797709452572228056 1566271477098913416 n41o ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n41q:tally (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 14447=232744048579890456:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 0 14447
  (fun i=>let x:=(i:ℤ); -45*x^4+5281350*x^3+45*x^2-5281350*x)
  0 232744048579890456 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n41r:tally (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 28893=577046461684038576:=by
 refine extendCols (fun a=>(atoms 88021 28892 a:ℤ)*(2*a+radius 28892 a)) 14447 14446
  (fun i=>let x:=(i:ℤ);15*x^4-893670*x^3-82554989595*x^2+2763891499796250*x)
  232744048579890456 577046461684038576 n41q ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[atoms,hr]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

private theorem n41s:tally (spread 88021 28892) 14447=212999931019363424629056:=by
 refine extendCols (spread 88021 28892) 0 14447
  (fun i=>let x:=(i:ℤ); -960*x^5+142192560*x^4-5111618309520*x^3+108288489331276800*x^2+108293601091779840*x)
  0 212999931019363424629056 (by rfl) ?_ Dp
 intro k hk
 have ht:(0+k)≤88021+1:=by omega
 have hr:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[spread,atoms,hr]
 push_cast [Nat.cast_sub ht]
 ring

private theorem n41t:tally (spread 88021 28892) 28893=369979375806035561475168:=by
 refine extendCols (spread 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ);384*x^5-47611920*x^4+1759252833360*x^3-70781476543231200*x^2+1434186357441465245376*x)
  212999931019363424629056 369979375806035561475168 n41s ?_ Dp
 intro k hk
 have ht:(14447+k)≤88021+1:=by omega
 have hr:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[spread,atoms,hr]
 have hw:(14447+k)≤28892:=by omega
 push_cast [Nat.cast_sub ht,Nat.cast_sub hw]
 ring

theorem n41A:table 88021 28892=⟨15356474362984,1566271477098913416,577046461684038576,369979375806035561475168⟩:=
 tableParts n41n n41p n41r n41t

private theorem n4Qz:tally (columnRank 64486 88021 28892) 1786=70108637786523264:=by
 refine extendCols (columnRank 64486 88021 28892) 0 1786
  (fun i=>let x:=(i:ℤ);240*x^4-54260280*x^3+1414093610280*x^2+1414147870800*x)
  0 70108637786523264 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (0+k)+1)
   (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4QA:tally (columnRank 64486 88021 28892) 5356=541662222285458664:=by
 refine extendPairs (columnRank 64486 88021 28892) 1786 1785
  (fun i=>let x:=(i:ℤ);10320*x^4-420361440*x^3+4511841344760*x^2+9077575896223800*x)
  70108637786523264 541662222285458664 n4Qz ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (1786+2*k)+1)
   (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k):ℕ)+radius 28892 (1786+2*k)-1)+1).toNat/2)=1785-k:=by
  unfold radius;omega
 have hr0:radius 28892 (1786+2*k)=(1786+2*k):=by unfold radius;omega
 have hc1:min (radius 28892 (1786+2*k+1)+1)
   (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k+1):ℕ)+radius 28892 (1786+2*k+1)-1)+1).toNat/2)=1785-k:=by
  unfold radius;omega
 have hr1:radius 28892 (1786+2*k+1)=(1786+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤1785 by omega)]
 ring

private theorem n4QB:tally (columnRank 64486 88021 28892) 14447=2538547947162475404:=by
 refine extendCols (columnRank 64486 88021 28892) 5356 9091
  (fun i=>let x:=(i:ℤ);630*x^4-43334460*x^3+614524221090*x^2+10700763730702740*x)
  541662222285458664 2538547947162475404 n4QA ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (5356+k)+1)
   (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5356+k):ℕ)+radius 28892 (5356+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (5356+k)=(5356+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4QC:tally (columnRank 64486 88021 28892) 28893=3397047304200218700:=by
 refine extendCols (columnRank 64486 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ); -810*x^4+51630300*x^3-1231421759910*x^2+13022140782117780*x)
  2538547947162475404 3397047304200218700 n4QB ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (14447+k)+1)
   (((((64486:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(14447+k)≤28892 by omega)]
 ring

theorem n4Qy:nodeFee 88021 28892 64486=3397047304200218700:=n4QC

private theorem n4Qp:tally (columnRank 64450 88021 28892) 1774=69144524450163600:=by
 refine extendCols (columnRank 64450 88021 28892) 0 1774
  (fun i=>let x:=(i:ℤ);240*x^4-54251640*x^3+1412952845160*x^2+1413007097040*x)
  0 69144524450163600 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (0+k)+1)
   (((((64450:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4Qq:tally (columnRank 64450 88021 28892) 5320=534752923072366320:=by
 refine extendPairs (columnRank 64450 88021 28892) 1774 1773
  (fun i=>let x:=(i:ℤ);10320*x^4-420384480*x^3+4515029625720*x^2+9015454390843320*x)
  69144524450163600 534752923072366320 n4Qp ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (1774+2*k)+1)
   (((((64450:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1774+2*k):ℕ)+radius 28892 (1774+2*k)-1)+1).toNat/2)=1773-k:=by
  unfold radius;omega
 have hr0:radius 28892 (1774+2*k)=(1774+2*k):=by unfold radius;omega
 have hc1:min (radius 28892 (1774+2*k+1)+1)
   (((((64450:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1774+2*k+1):ℕ)+radius 28892 (1774+2*k+1)-1)+1).toNat/2)=1773-k:=by
  unfold radius;omega
 have hr1:radius 28892 (1774+2*k+1)=(1774+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤1773 by omega)]
 ring

private theorem n4Qr:tally (columnRank 64450 88021 28892) 14447=2535644993063610120:=by
 refine extendCols (columnRank 64450 88021 28892) 5320 9127
  (fun i=>let x:=(i:ℤ);630*x^4-43399260*x^3+618412972770*x^2+10645675079345460*x)
  534752923072366320 2535644993063610120 n4Qq ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (5320+k)+1)
   (((((64450:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5320+k):ℕ)+radius 28892 (5320+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (5320+k)=(5320+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4Qs:tally (columnRank 64450 88021 28892) 28893=3392540669635220112:=by
 refine extendCols (columnRank 64450 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ); -810*x^4+51604380*x^3-1230211807830*x^2+13003410254605380*x)
  2535644993063610120 3392540669635220112 n4Qr ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (14447+k)+1)
   (((((64450:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(14447+k)≤28892 by omega)]
 ring

theorem n4Qo:nodeFee 88021 28892 64450=3392540669635220112:=n4Qs

private theorem n4Qu:tally (columnRank 64468 88021 28892) 1780=69625705096031760:=by
 refine extendCols (columnRank 64468 88021 28892) 0 1780
  (fun i=>let x:=(i:ℤ);240*x^4-54255960*x^3+1413523227720*x^2+1413577483920*x)
  0 69625705096031760 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (0+k)+1)
   (((((64468:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4Qv:tally (columnRank 64468 88021 28892) 5338=538202619848793372:=by
 refine extendPairs (columnRank 64468 88021 28892) 1780 1779
  (fun i=>let x:=(i:ℤ);10320*x^4-420372960*x^3+4513435588920*x^2+9046513358189880*x)
  69625705096031760 538202619848793372 n4Qu ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (1780+2*k)+1)
   (((((64468:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1780+2*k):ℕ)+radius 28892 (1780+2*k)-1)+1).toNat/2)=1779-k:=by
  unfold radius;omega
 have hr0:radius 28892 (1780+2*k)=(1780+2*k):=by unfold radius;omega
 have hc1:min (radius 28892 (1780+2*k+1)+1)
   (((((64468:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1780+2*k+1):ℕ)+radius 28892 (1780+2*k+1)-1)+1).toNat/2)=1779-k:=by
  unfold radius;omega
 have hr1:radius 28892 (1780+2*k+1)=(1780+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤1779 by omega)]
 ring

private theorem n4Qw:tally (columnRank 64468 88021 28892) 14447=2537096276468035716:=by
 refine extendCols (columnRank 64468 88021 28892) 5338 9109
  (fun i=>let x:=(i:ℤ);630*x^4-43366860*x^3+616468013730*x^2+10673246627283780*x)
  538202619848793372 2537096276468035716 n4Qv ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (5338+k)+1)
   (((((64468:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5338+k):ℕ)+radius 28892 (5338+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (5338+k)=(5338+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4Qx:tally (columnRank 64468 88021 28892) 28893=3394793590414988496:=by
 refine extendCols (columnRank 64468 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ); -810*x^4+51617340*x^3-1230816725550*x^2+13012773833321820*x)
  2537096276468035716 3394793590414988496 n4Qw ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (14447+k)+1)
   (((((64468:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(14447+k)≤28892 by omega)]
 ring

theorem n4Qt:nodeFee 88021 28892 64468=3394793590414988496:=n4Qx

private theorem n4QE:tally (columnRank 64487 88021 28892) 1786=70110300575212608:=by
 refine extendCols (columnRank 64487 88021 28892) 0 1786
  (fun i=>let x:=(i:ℤ);240*x^4-54260520*x^3+1414125298200*x^2+1414179558960*x)
  0 70110300575212608 (by rfl) ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (0+k)+1)
   (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((0+k):ℕ)+radius 28892 (0+k)-1)+1).toNat/2)=(0+k)+1:=by
  unfold radius;omega
 have hr0:radius 28892 (0+k)=(0+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4QF:tally (columnRank 64487 88021 28892) 5358=542033094389117712:=by
 refine extendPairs (columnRank 64487 88021 28892) 1786 1786
  (fun i=>let x:=(i:ℤ);10320*x^4-420367680*x^3+4511962951680*x^2+9077797744794720*x)
  70110300575212608 542033094389117712 n4QE ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (1786+2*k)+1)
   (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k):ℕ)+radius 28892 (1786+2*k)-1)+1).toNat/2)=1786-k:=by
  unfold radius;omega
 have hr0:radius 28892 (1786+2*k)=(1786+2*k):=by unfold radius;omega
 have hc1:min (radius 28892 (1786+2*k+1)+1)
   (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((1786+2*k+1):ℕ)+radius 28892 (1786+2*k+1)-1)+1).toNat/2)=1785-k:=by
  unfold radius;omega
 have hr1:radius 28892 (1786+2*k+1)=(1786+2*k+1):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hc1,hr0,hr1]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show k≤1786 by omega),Nat.cast_sub (show k≤1785 by omega)]
 ring

private theorem n4QG:tally (columnRank 64487 88021 28892) 14447=2538628606887609300:=by
 refine extendCols (columnRank 64487 88021 28892) 5358 9089
  (fun i=>let x:=(i:ℤ);630*x^4-43330140*x^3+614286272610*x^2+10703519565347700*x)
  542033094389117712 2538628606887609300 n4QF ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (5358+k)+1)
   (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((5358+k):ℕ)+radius 28892 (5358+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (5358+k)=(5358+k):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast
 ring

private theorem n4QH:tally (columnRank 64487 88021 28892) 28893=3397172533770818592:=by
 refine extendCols (columnRank 64487 88021 28892) 14447 14446
  (fun i=>let x:=(i:ℤ); -810*x^4+51631020*x^3-1231455376350*x^2+13022661266976060*x)
  2538628606887609300 3397172533770818592 n4QG ?_ Dp
 intro k hk
 have hc0:min (radius 28892 (14447+k)+1)
   (((((64487:ℕ):ℤ)+(28892:ℕ)-(88021:ℕ)-2*((14447+k):ℕ)+radius 28892 (14447+k)-1)+1).toNat/2)=0:=by
  unfold radius;omega
 have hr0:radius 28892 (14447+k)=(28892-(14447+k)):=by unfold radius;omega
 simp only[columnRank]
 rw[hc0,hr0]
 simp only[quadratic]
 push_cast [Nat.cast_sub (show(14447+k)≤28892 by omega)]
 ring

theorem n4QD:nodeFee 88021 28892 64487=3397172533770818592:=n4QH






end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Crop
open K1 (I)
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000
structure Stock where
 D:ℕ
 W:ℕ
 S:ℕ
 C:ℕ
 deg:ℕ
 idx:ℕ
 g:ℕ
 nodes:ℕ
 z:ℕ

structure Stock.Verified(x:Stock):Prop where
 count:(triCount x.D x.W x.W (x.W/2):ℤ)=x.C
 degree:(triDegreeSum x.D x.W x.W (x.W/2):ℤ)=x.deg
 index:(triIndexSum x.D x.W x.W (x.W/2):ℤ)=x.idx
 loss:(pluckerG x.D x.W x.W (x.W/2) (x.D+x.W) 0:ℤ)≤x.g
 rank:(triRank x.S x.D x.W x.W (x.W/2):ℤ)=x.nodes
 thin:(thinLoss x.D x.W:ℤ)=x.z

theorem Stock.verify(x:Stock)(G:ℤ)(j:ℕ)
  (ht:table x.D x.W=⟨x.C,2*(x.deg:ℤ),2*(x.idx:ℤ),G⟩)
  (hs:nodeFee x.D x.W x.S=12*(x.nodes:ℤ))
  (h:x.W≤x.D∧2*j≤x.W∧x.W+j≤x.D∧2*x.W≤x.S ∧
   (x.z:ℤ)=x.idx-2*(x.deg:ℤ)+x.D*(x.C:ℤ) ∧
   30*G≤720*(x.g:ℤ)+360*j*(4*(x.deg:ℤ)+2*x.idx+
    (1-(j:ℤ)-2*x.D-2*x.W)*x.C)+((x.W+j-1:ℕ):ℤ)^5):x.Verified:=by
 obtain⟨hw,hj,hd,hw',hz,hl⟩:=h
 have hc:=table_count x.D x.W
 have hdeg:=table_degree hw
 have hidx:=table_income x.D x.W
 have hg:=Offset.trimmed hw hj hd
 have hr:=table_rank hw hw'
 rw[hs] at hr
 rw[ht] at hc hdeg hidx hg
 dsimp only at hc hdeg hidx hg
 have hd':(triDegreeSum x.D x.W x.W (x.W/2):ℤ)=x.deg:=by omega
 have hi':(triIndexSum x.D x.W x.W (x.W/2):ℤ)=x.idx:=by omega
 refine⟨hc.symm,hd',hi',?_,by omega,?_⟩
 · linarith only[hl,hg]
 rw[thinLoss_eq hw,hd',hi',←hc,hz]

/-- The gain is affine in h. Keep the intercept and derivative explicit. -/
def Stock.bank(x:Stock)(J A B:ℕ)(h:ℤ):ℤ:=
 36*((A:ℤ)*B*(x.S*178305*(x.C:ℤ)-(131071-h)*x.deg+x.idx-262144*x.nodes) -
    ((A:ℤ)+B)*h*x.g-B*h*((A:ℤ)+x.D)*x.z) +
  (A:ℤ)*B*J*(J+1)*(J+2)*
   (4*262144*((x.S:ℤ)+x.W-x.D)+2*262144-12*(x.S*178305+(x.W:ℤ))+
    12*(131071-h)*x.D-6*(131071-h)*J)

theorem Stock.bank_le{x:Stock}(hx:x.Verified)(J A B h:ℕ)(ha:0<A)(hb:0<B)
  (hh:2*h≤131071+h):
  x.bank J A B h≤Mixed.income x.S x.D x.W J (A-1) (B-1) h:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold bank Mixed.income balance rebate locBase ambBase
 rw[units,hx.count,hx.degree,hx.index,hx.rank,hx.thin,hc]
 push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
 have hl:=mul_le_mul_of_nonneg_left hx.loss (show 0≤36*((A:ℤ)+B)*h by positivity)
 linarith only[hl]

end
section
def x37000_27107:Stock:=⟨37000,12145,27107,1140872012757,24456714850749116,9010290183309400,200151710000291701681,8840788993124950,2309124953820168⟩
theorem valid37000_27107:x37000_27107.Verified:=by
 apply Stock.verify x37000_27107 4857088495859617909152 1861
 · exact(n41x).trans Dp
 · exact(n4PK).trans Dp
 · decide
def n5AQ:Stock:=⟨37000,12145,27115,1140872012757,24456714850749116,9010290183309400,200151710000291701681,8846992472223644,2309124953820168⟩
theorem n5rZ:n5AQ.Verified:=by
 apply Stock.verify n5AQ 4857088495859617909152 1861
 · exact(n41x).trans Dp
 · exact(n4PP).trans Dp
 · decide
def x52000_38096:Stock:=⟨52000,17068,38096,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34483557803381295,9006844381004145⟩
theorem valid52000_38096:x52000_38096.Verified:=by
 apply Stock.verify x52000_38096 26625647151426873586656 2616
 · exact(n41y).trans Dp
 · exact(n4PU).trans Dp
 · decide
def n5AR:Stock:=⟨52000,17068,38097,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34485709593299370,9006844381004145⟩
theorem n5r0:n5AR.Verified:=by
 apply Stock.verify n5AR 26625647151426873586656 2616
 · exact(n41y).trans Dp
 · exact(n4PZ).trans Dp
 · decide
def n5AS:Stock:=⟨52000,17068,38107,3166406862075,95395422125765325,35144531804634795,1097194620162471050954,34507231406936589,9006844381004145⟩
theorem n5r1:n5AS.Verified:=by
 apply Stock.verify n5AS 26625647151426873586656 2616
 · exact(n41y).trans Dp
 · exact(n4P4).trans Dp
 · decide
def x75000_54946:Stock:=⟨75000,24618,54946,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149218572378791620,38977331924889820⟩
theorem valid75000_54946:x75000_54946.Verified:=by
 apply Stock.verify x75000_54946 166175507773391827827696 3772
 · exact(n41z).trans Dp
 · exact(n4P9).trans Dp
 · decide
def n5AT:Stock:=⟨75000,24618,54947,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149225028286491209,38977331924889820⟩
theorem n5r2:n5AT.Verified:=by
 apply Stock.verify n5AT 166175507773391827827696 3772
 · exact(n41z).trans Dp
 · exact(n4Qe).trans Dp
 · decide
def n5AU:Stock:=⟨75000,24618,54962,9500101181200,412808567893722575,152086879122334970,6847784609389734619719,149321884668405504,38977331924889820⟩
theorem n5r3:n5AU.Verified:=by
 apply Stock.verify n5AU 166175507773391827827696 3772
 · exact(n41z).trans Dp
 · exact(n4Qj).trans Dp
 · decide
def x88021_64486:Stock:=⟨88021,28892,64486,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283087275350018225,73943983647320536⟩
theorem valid88021_64486:x88021_64486.Verified:=by
 apply Stock.verify x88021_64486 369979375806035561475168 4427
 · exact(n41A).trans Dp
 · exact(n4Qy).trans Dp
 · decide
def n5AV:Stock:=⟨88021,28892,64450,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,282711722469601676,73943983647320536⟩
theorem n5r4:n5AV.Verified:=by
 apply Stock.verify n5AV 369979375806035561475168 4427
 · exact(n41A).trans Dp
 · exact(n4Qo).trans Dp
 · decide
def n5AW:Stock:=⟨88021,28892,64468,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,282899465867915708,73943983647320536⟩
theorem n5r5:n5AW.Verified:=by
 apply Stock.verify n5AW 369979375806035561475168 4427
 · exact(n41A).trans Dp
 · exact(n4Qt).trans Dp
 · decide
def n5AX:Stock:=⟨88021,28892,64487,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283097711147568216,73943983647320536⟩
theorem n5r6:n5AX.Verified:=by
 apply Stock.verify n5AX 369979375806035561475168 4427
 · exact(n41A).trans Dp
 · exact(n4QD).trans Dp
 · decide
def n5AY:Stock:=⟨88021,28892,64504,15356474362984,783135738549456708,288523230842019288,15246162770275635472368,283275150905509799,73943983647320536⟩
end
end Atlas71.Physical.Mixed.Numeric
namespace Iris71.Geo.Radial.Quintic
section
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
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
theorem blocks_eq(f:ℕ→ℕ)(n:ℕ):blocks f n= ∑i∈range n,f i:=by
 have ht (j:ℕ):
   loop (fun j=>loop (fun i=>f (256*j+i)) 256) j= ∑i∈range (256*j),f i:=by
  induction j with
  | zero=>simp[loop]
  | succ j h=>rw[loop,h,loop_eq,Nat.mul_succ,sum_range_add]
 rw[blocks,ht,loop_eq,←sum_range_add,Nat.div_add_mod]
def drift(D W A B x a b n:ℕ):=
 blocks (fun i=>jets6 (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))*(B-b*(i+1))) n
def depthTail(D W:ℕ):=
 blocks (fun j=>jets6 (D+1-(j+1)) (W+1-2*(j+1))) (min D (W/2))

/-- All tables with the same jet parameters share two partial sums.
The last factor in the fee is affine until it vanishes. -/
def driftCore(D W A x a i:ℕ):=
 jets6 (D+1-x*(i+1)) (W+1-(i+1))*(A-a*(i+1))

def DriftSums(D W A x a n u v:ℕ):Prop:=
 blocks (driftCore D W A x a) n=u ∧
 blocks (fun i=>driftCore D W A x a i*(i+1)) n=v

namespace DriftSums
variable{D W A x a n u v:ℕ}

theorem zero(D W A x a:ℕ):DriftSums D W A x a 0 0 0:=by
 simp only[DriftSums,blocks_eq,Finset.range_zero,Finset.sum_empty,and_self]

theorem extend(h:DriftSums D W A x a n u v)(m s t:ℕ)
  (hs:blocks (fun i=>driftCore D W A x a (n+i)) m=s)
  (ht:blocks (fun i=>driftCore D W A x a (n+i)*(n+i+1)) m=t):
  DriftSums D W A x a (n+m) (u+s) (v+t):=by
 simp only[DriftSums,blocks_eq] at h hs ht ⊢
 rw[Finset.sum_range_add,Finset.sum_range_add,h.1,h.2,hs,ht]
 trivial

theorem close(h:DriftSums D W A x a n u v){B b m F:ℕ}
  (hc:n≤ m∧b*n≤B∧(m=n∨B≤b*(n+1))∧F+b*v=B*u):
  drift D W A B x a b m=F:=by
 obtain⟨hn,hb,he,hval⟩:=hc
 simp only[DriftSums,blocks_eq] at h
 rw[drift,blocks_eq]
 let g:=driftCore D W A x a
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

end DriftSums

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
structure Book where
 p:Page
 x:Stock
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 tailCount:ℕ
 V:ℕ

namespace Book
def rail(r:Book)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def panel(r:Book)(a b:ℕ):Tray:=⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47284+h-2*m
def breadth(r:Book)(h:ℕ):=3*(h-r.save)
def full(r:Book):=jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:Book):=r.tailCount*r.A*r.p.B
def margin(r:Book)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*r.x.bank r.J r.A r.p.B h -
  36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)

def Ready(r:Book):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<p7000∧r.A+r.ah*(r.p.W+r.p.W/2)≤p7000 ∧
 (r.p.D<5*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47284+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 p7000*r.p.M+2900*p7000*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5526∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178305+r.p.W ∧
 r.V<Page.reject∧0<r.margin (max r.lo (if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1038):ℕ)∧0<r.margin r.p.top∧(if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1038)<r.p.top
instance (r:Book):Decidable r.Ready:=by unfold Ready;infer_instance

structure Checked(r:Book):Prop where
 stock:r.x.Verified
 audit:r.p.Audit 0 r.p.stop r.V
 drift:Quintic.drift r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop=r.F
 tails:depthTail r.p.D r.p.W=r.tailCount
 ready:r.Ready

variable{r:Book}{a b h m:ℕ}

theorem interpolate(r:Book)(l t h:ℤ):
  (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t:=by
 unfold margin Stock.bank
 ring

theorem profit(ok:r.Checked)(low:r.lo≤h)(cut:(if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1038)≤h)(high:h≤r.p.top):0<r.margin h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo (if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1038):ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo (if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1038):ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo (if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1038):ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo (if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1038):ℕ):ℤ))*r.margin h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le(ok:r.Checked)(ha:r.al≤a)(hb:r.p.lo≤b):
  driftSix (r.panel a b) (r.rail b)≤r.F:=by
 rw[←ok.drift,drift,blocks_eq]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold driftSix
 apply sum_le_sum
 intro i _
 simp only[boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq(ok:r.Checked)(a b:ℕ):
  tailSix (r.panel a b)=r.tail:=by
 rw[tail,←ok.tails,depthTail,blocks_eq]
 simp only[tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end
end Iris71.Geo.Radial.Quintic
namespace Iris71.Geo.Radial.Quintic.Book
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable{r:Book}{a b h m:ℕ}
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
structure Window(r:Book) (a b h m:ℕ):Prop where
 low:r.lo≤h
 cutoff:(if r.lo=1000 then 1212 else if r.lo=1468 then 1687 else 1038)≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi

theorem fits(ok:r.Checked)(w:r.Window a b h m):Mixed.Fits r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height(ok:r.Checked)(w:r.Window a b h m):
  2*h≤r.breadth h∧tangent h m≤r.p.τ+(h-r.lo)∧r.breadth h=r.p.c+3*(h-r.lo) ∧
  tangent h m*r.p.c≤r.p.τ*r.breadth h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.breadth h=r.p.c+3*(h-r.lo):=by unfold breadth;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within(ok:r.Checked)(w:r.Window a b h m):
  r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
  (by omega),hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold rail at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[panel]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold rail
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*p7000) hb') (p7000*r.p.M)) hfee

end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
theorem cash(ok:r.Checked)(w:r.Window a b h m):
  36*(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) <
   6*1024^2*Mixed.income r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h:=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=profit ok w.low w.cutoff w.high
 have hs:=Stock.bank_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) ≤
   1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.breadth h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
  have h₃:=drift_le ok w.tags.1 w.tags.2.2.1
  have h₄:boxSix (r.panel a b) 0 0=r.full:=by simp[panel,boxSix,full]
  rw[Page.totalSix,h₄,tail_eq ok]
  push_cast
  rw[h₂]
  gcongr
 unfold margin at hx
 dsimp only at hx
 linarith only[hh,hx,hs]

theorem produce(ok:r.Checked)(w:r.Window a b h m):
  ∃f,Receipt (r.panel a b) (tangent h m) (2*h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact ok.audit.receipt hv (within ok w) (cash ok w)

end
end Iris71.Geo.Radial.Quintic.Book
namespace Iris71.Geo.Radial.Quintic.Catalog
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi

theorem Row.single{r:Book}(ok:r.Checked):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable{l t s k f A B x y:ℕ}

theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'

def Column(l t s k f g A B:ℕ):Prop:=
 Row l t s k f A B 1 80∧Row l t s k g A B 81 100

def charge(peak:Bool)(a b:ℕ):ℕ:=
 if 80<b then (if peak then 980 else 1050) else
 if a≤900 then (if peak then 730 else 785) else
 if a≤3000 then (if peak then 770 else 830) else
 if a≤6000 then (if peak then 830 else 870) else
 (if peak then 919 else 960)

def Lane(l t s k:ℕ)(peak:Bool):Prop:=
 Column l t s k (if peak then 730 else 785) (if peak then 980 else 1050) 1 900 ∧
 Column l t s k (if peak then 770 else 830) (if peak then 980 else 1050) 901 3000 ∧
 Column l t s k (if peak then 830 else 870) (if peak then 980 else 1050) 3001 6000 ∧
 Column l t s k (if peak then 919 else 960) (if peak then 980 else 1050) 6001 11000

theorem Column.find{g:ℕ}(c:Column l t s k f g A B){a b:ℕ}(ha:A≤a)(ha':a≤B)
  (hb:0<b)(hb':b≤100):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=(if 80<b then g else f)∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 split
 · exact c.2 a b ha ha' (by omega) hb'
 · exact c.1 a b ha ha' hb (by omega)

theorem Lane.find{peak:Bool}(u:Lane l t s k peak){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:0<b)(hb':b≤100):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=charge peak a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold charge
 by_cases h:a≤900
 · simp only[if_pos h]
   exact Column.find u.1 ha h hb hb'
 simp only[if_neg h]
 by_cases j:a≤3000
 · simp only[if_pos j]
   exact Column.find u.2.1 (by omega) j hb hb'
 simp only[if_neg j]
 by_cases k':a≤6000
 · simp only[if_pos k']
   exact Column.find u.2.2.1 (by omega) k' hb hb'
 simp only[if_neg k']
 exact Column.find u.2.2.2 (by omega) ha' hb hb'

end Iris71.Geo.Radial.Quintic.Catalog
noncomputable section
namespace Iris71.Geo.Radial.Quintic
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
section

/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<5*I₀∨w₀<I₀∨A≤planeA F*I₀∨B≤planeB F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
  (hsurplus:36*bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b <
   (income S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+2900*p7000*planeB F:=by
 obtain⟨nh,U,u⟩:=obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
  (bundle g s U₀ A B d₀ w₀ τ (2*h) c) (fun _=>bundle_box F hA hB)
  (fun _ _ hv _ hz=>bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply bin_empty
   simpa only[tray,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end
section

variable{τ₀ c₀ lo hi top fee:ℕ}
theorem subset_of_receipt(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate p7000 top)
  (rc:Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.motion
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine count_subset l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.endBox (fun i j m=>quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
 intro i hi'
 exact(of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
  hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char (2*h)
end
section

variable{book:Book}{m:ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound(ok:book.Checked)(win:book.Window (planeA F) (planeB F) h m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
  (l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hprice':μ≤rate p7000 book.p.top):
  Γ.card<book.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=Book.produce ok win
 have hf:tray F book.A book.p.B book.p.D book.p.W=book.panel (planeA F) (planeB F):=by
  simp only[tray,hx,hy,Book.panel]
 rw[←hf] at hb'
 exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end
end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
section
variable{d h m l t j k:ℕ}{μ:ℚ}{peak:Bool}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem Lane.price(u:Lane l t j k peak)(cutoff:(if l=1000 then 1212 else if l=1468 then 1687 else 1038)≤h)
  (hl:l≤h)(hu:h≤t)(hm:j≤ m)(hm':m≤h)(hk:3*k+m≤h)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤100)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<charge peak (planeA F) (planeB F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,by rw[h₀];exact cutoff,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=n4b1 hi
 unfold rate
 gcongr

/-- Both bands use the same lift for all exceptional components. -/
structure Schedule:Prop where
 up:Lane 1000 1686 0 0 false
 top:Lane 1468 5526 0 0 false

def tightBand(h m:ℕ):Bool:=decide (h≤1211∧801≤ m)

theorem Schedule.price(u:Schedule)
  (hl:1212≤h)(hu:h≤5526)(hm:m≤h)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤100)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<charge (tightBand h m) (planeA F) (planeB F)*100000000000000:=by
 have aux {l t j k:ℕ} {p:Bool} (v:Lane l t j k p) (e:tightBand h m=p)
   (hlcut:(if l=1000 then 1212 else if l=1468 then 1687 else 1038)≤h)(hl':l≤h)(hu':h≤t)(hm':j≤ m)(hk:3*k+m≤h):
   Γ.card<charge (tightBand h m) (planeA F) (planeB F)*100000000000000:=by
  rw[e]
  exact v.price hlcut hl' hu' hm' hm hk hx hy ha ha' hb hb' on₀ hp hμ hr hs ch agree he lif law graph light hw
 unfold tightBand at aux ⊢
 by_cases h₃:h≤1686
 · apply aux u.up<;>(try simp only[decide_eq_false_iff_not])<;>(try norm_num)<;>omega
 apply aux u.top<;>(try simp only[decide_eq_false_iff_not])<;>(try norm_num)<;>omega
end
section
variable{d h m:ℕ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
theorem weight_rate(h:ℕ):n5As h=rate p7000 h:=by
 unfold n5As rate
 norm_num[p7000]
<;>ring

theorem weight_ceiling(hu:h≤5526):n5As h*35≤1/100:=by
 have hx:(n4bZ h:ℚ)≤5526:=by exact_mod_cast (n4b0 h).trans hu
 unfold n5As
 norm_num[p7000]
 linarith

def Tight5(g:Decoders)(s:K)(U₀:Finset K)(h m:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {Γ:Finset K} {d:ℕ},
  Γ⊆U₀→planeX F=5→planeY F=1→0<planeA F→planeA F≤11000 →
  0<planeB F→planeB F≤100→On g s P Γ →
  PlaneLaw P F d→InGraph P F H→TwoLight P →
  Γ.card<charge (tightBand h m) (planeA F) (planeB F)*100000000000000

theorem Schedule.components(u:Schedule)
  (hl:1212≤h)(hu:h≤5526)(hm:m≤h)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C):
  Tight5 g s U₀ h m:=by
 intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
 exact u.price hl hu hm hx hy ha ha' hb hb' on₀ (samples72 ch agree he (by omega) hu hs)
  (weight_nn72 h) (weight_ceiling hu) hs ch agree he lif law graph light (weight_rate h).le

/-- A common motion index governs the prices of all components of the chord. -/
theorem Schedule.refined(u:Schedule)
  (hl:1212≤h)(hu:h≤5526)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h):
  ∃m≤h,Tight5 g s U₀ h m ∧
   ∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C:=by
 obtain⟨m,hm,lif⟩:=Mixed7112.simultaneous ch (show 951≤h by omega) (by omega) hu
 exact⟨m,hm,u.components hl hu hm ch agree he lif,lif⟩

def mainBand(h m:ℕ):Bool:=decide (h≤1211∧908≤ m)

def Price5(g:Decoders)(s:K)(U₀:Finset K)(h m:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {Γ:Finset K} {d:ℕ},
  Γ⊆U₀→planeX F=5→planeY F=1→0<planeA F→planeA F≤11000 →
  0<planeB F→planeB F≤100→On g s P Γ →
  PlaneLaw P F d→InGraph P F H→TwoLight P →
  Γ.card<charge (mainBand h m) (planeA F) (planeB F)*100000000000000

theorem Tight5.relax(u:Tight5 g s U₀ h m):Price5 g s U₀ h m:=by
 intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
 refine lt_of_lt_of_le (u hs hx hy ha ha' hb hb' on₀ law graph light) (Nat.mul_le_mul_right _ ?_)
 unfold mainBand tightBand charge
 by_cases peak:h≤1211∧801≤ m
 · rw[decide_eq_true peak]
   cases decide (h≤1211∧908≤ m)<;>simp only[Bool.false_eq_true,if_false,if_true]<;>split_ifs<;>omega
 have off:¬(h≤1211∧908≤ m):=by omega
 rw[decide_eq_false peak,decide_eq_false off]

theorem Schedule.chord(u:Schedule)
  (hl:1212≤h)(hu:h≤5526)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h):
  ∃m≤h,Price5 g s U₀ h m ∧
   ∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C:=by
 obtain⟨m,hm,prices,lift⟩:=u.refined hl hu ch agree he
 exact⟨m,hm,prices.relax,lift⟩
end
end Iris71.Geo.Radial.Quintic.Catalog
end

-- Uniform estimates for the first price band
noncomputable section
namespace Atlas71.Physical.Mixed
set_option backward.isDefEq.respectTransparency false
open Atlas71.Physical
open Atlas71.Lift
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}
variable{a h τ C:ℕ}{w:K}{U:Submodule L Source2}
variable{A₀ B₀:ℕ}
open Atlas71.Crop Atlas71.Crop.Diag Koala7000.Plucker
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
def principal(S D w P A B h:ℕ):ℤ:=
 36*balance h S 178305 (131071+h) D w w (w/2) 0 0 A B +
  ((A:ℤ)+1)*(B+1)*rebate S D w P (131071+h-2*h) (S*178305) 0
theorem obtain_uniform(A₀ B₀:ℕ)(c:Chord r g t B V F a w)
  (agree:∀z∈t,178305≤(marks r (g z)).card)
  (he:(a+968≤B.natDegree∧968≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)(hlift:HasMixedLift g w t h τ C)
  {S D W P:ℕ}(fit:Fits S D W P h)(hsplitC:2*h≤C):
  ∃nh U,Donor D W (altitude S D W nh) A₀ B₀ g w t (2*nh-h) τ C C (principal S D W P A₀ B₀ h) U:=by
 obtain⟨_,hcap,nh,hd,hh,hlower,hdegAll,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hqsmall,hsplit,hroots⟩:=hlift
 have hshift:131071+(2*nh-h)-2*nh=131071+h-2*h:=by omega
 obtain⟨m₀⟩:=(hsplit 0).motion
 obtain⟨m₁⟩:=(hsplit 1).motion
 let word:I→ L:=fun i=>algebraMap K L (r i)
 have low:=fit.low
 have hi:=(altitude_le S D W hd).trans fit.high
 refine⟨nh,impose Crt word S D W 0 0,low.trans hsplitC,le_rfl,hcap,hi,?_,?_⟩
 · have hk:=fit.stop
   have hp:nh<K1.p:=by change nh<2130706433;omega
   have hr:=Diag.physical_rank_up (by omega:0<nh) hp Dpole Crt word S 178305 (131071+(2*nh-h))
    D W 0 0 A₀ B₀ P fit.width fit.diameter fit.size
     (by rw[hshift];exact fit.start) (by omega)
   rw[hshift] at hr
   refine le_trans ?_ hr
   unfold principal
   exact add_le_add (mul_le_mul_of_nonneg_left (balance_trim hd hh S 178305 D W A₀ B₀)
    (by decide:(0:ℤ)≤36)) le_rfl
 intro i ih P hP z hz u v m hm
 have hdeg:(liftPoly (g z)).natDegree≤131071+(2*nh-h):=by
  rw[liftPoly,Polynomial.natDegree_map]
  exact hdegAll z hz
 have hit:∀j∈marks r (g z),(liftPoly (g z)).eval (nodeL j)=word j:=by
  intro j hj
  have hj':=(Finset.mem_filter.mp hj).2
  dsimp only[liftPoly,nodeL,word]
  rw[Polynomial.eval_map_apply,hj']
 obtain⟨ha,⟨hp,h₀⟩,h₁⟩:=hP
 have hhfit:=fit.stop
 exact order_motion_distinct m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
  hit (hres z hz) hnode h₀ h₁ hsize (by change nh<2130706433;omega)
  (by change 178305+2*q+2<2130706433;omega) hroots (low.trans hsplitC) hcap (ih.trans_le hi)
  (Nat.sub_add_cancel ih.le).le (by rw[mul_add,←add_assoc];exact hm)


end Atlas71.Physical.Mixed
end
namespace Atlas71.Physical.Mixed.Numeric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Crop
open K1 (I)
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000
def gross(x:Stock)(J A B:ℕ)(h:ℤ):=
 x.bank J A B h+36*B*h*((A:ℤ)+x.D)*x.z

theorem gross_le{x:Stock}(hx:x.Verified)(J A B h:ℕ)(ha:0<A)(hb:0<B)
  (hh:2*h≤131071+h):
  gross x J A B h≤Mixed.principal x.S x.D x.W J (A-1) (B-1) h:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold gross Stock.bank Mixed.principal balance rebate locBase ambBase
 rw[units,hx.count,hx.degree,hx.index,hx.rank,hc]
 push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
 have hl:=mul_le_mul_of_nonneg_left hx.loss (show 0≤36*((A:ℤ)+B)*h by positivity)
 linarith only[hl]

end Atlas71.Physical.Mixed.Numeric
namespace Iris71.Geo.Radial.Quintic.Uniform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
open ProximityPrize.Benchmark Atlas71.Physical Atlas71.Physical.Mixed
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
structure Receipt(q:Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.capW<p7000
 budget:q.A+q.a*(q.capW+q.capW/2)≤p7000
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 endBox:q.capD<5*I₀∨q.capW<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 motion:0<c
 ceiling:τ*c₀≤τ₀*c
 cost:p7000*M+2900*p7000*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p7000 M top i j m
  (if m<R₀ then b i j m else 0)
 surplus:36*(spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
  6*1024^2*principal S q.capD q.capW J (q.A-1) (q.B-1) h

variable{a:Page}{q:Tray}{h J S τ c fee I₀ v:ℕ}
theorem fromAudit(ok:a.Audit 0 a.stop v)(hv:v<Page.reject)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.totalSix q τ c c I₀ v:ℤ) <
   6*1024^2*Atlas71.Physical.Mixed.principal S q.capD q.capW J (q.A-1) (q.B-1) h):
  ∃b,Receipt q τ c c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.afford hv fit.matchesTray fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
  fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
 have hh:spending q τ c c a.cut p7000 I₀ a.length b≤a.totalSix q τ c c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) Dp) hs
end
section
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
structure Book where
 p:Page
 x:Stock
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 tailCount:ℕ
 V:ℕ

namespace Book
def rail(r:Book)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def panel(r:Book)(a b:ℕ):Tray:=⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47236+h-2*m
def breadth(r:Book)(h:ℕ):=3*(h-r.save)
def full(r:Book):=jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:Book):=r.tailCount*r.A*r.p.B
def margin(r:Book)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*gross r.x r.J r.A r.p.B h -
  36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)

def Ready(r:Book):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<p7000∧r.A+r.ah*(r.p.W+r.p.W/2)≤p7000 ∧
 (r.p.D<5*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47236+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 p7000*r.p.M+2900*p7000*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5526∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178305+r.p.W ∧
 r.V<Page.reject∧0<r.margin (max r.lo 981:ℕ)∧0<r.margin r.p.top∧981<r.p.top
instance (r:Book):Decidable r.Ready:=by unfold Ready;infer_instance

structure Checked(r:Book):Prop where
 stock:r.x.Verified
 audit:r.p.Audit 0 r.p.stop r.V
 drift:Quintic.drift r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop=r.F
 tails:depthTail r.p.D r.p.W=r.tailCount
 ready:r.Ready

variable{r:Book}{a b h m:ℕ}

theorem interpolate(r:Book)(l t h:ℤ):
  (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t:=by
 unfold margin gross Stock.bank
 ring

theorem profit(ok:r.Checked)(low:r.lo≤h)(cut:981≤h)(high:h≤r.p.top):0<r.margin h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo 981:ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo 981:ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo 981:ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo 981:ℕ):ℤ))*r.margin h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le(ok:r.Checked)(ha:r.al≤a)(hb:r.p.lo≤b):
  driftSix (r.panel a b) (r.rail b)≤r.F:=by
 rw[←ok.drift,drift,blocks_eq]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold driftSix
 apply sum_le_sum
 intro i _
 simp only[boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq(ok:r.Checked)(a b:ℕ):
  tailSix (r.panel a b)=r.tail:=by
 rw[tail,←ok.tails,depthTail,blocks_eq]
 simp only[tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end
end Iris71.Geo.Radial.Quintic.Uniform
namespace Iris71.Geo.Radial.Quintic.Uniform.Book
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable{r:Book}{a b h m:ℕ}
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
structure Window(r:Book) (a b h m:ℕ):Prop where
 low:r.lo≤h
 cutoff:981≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi

theorem fits(ok:r.Checked)(w:r.Window a b h m):Mixed.Fits r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height(ok:r.Checked)(w:r.Window a b h m):
  2*h≤r.breadth h∧tangent h m≤r.p.τ+(h-r.lo)∧r.breadth h=r.p.c+3*(h-r.lo) ∧
  tangent h m*r.p.c≤r.p.τ*r.breadth h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.breadth h=r.p.c+3*(h-r.lo):=by unfold breadth;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within(ok:r.Checked)(w:r.Window a b h m):
  r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
  (by omega),hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold rail at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[panel]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold rail
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*p7000) hb') (p7000*r.p.M)) hfee

end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
theorem cash(ok:r.Checked)(w:r.Window a b h m):
  36*(r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V:ℤ) <
   6*1024^2*Mixed.principal r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h:=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=profit ok w.low w.cutoff w.high
 have hs:=gross_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V:ℤ) ≤
   1024^2*((r.p.c+3*((h:ℤ)-r.lo))*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.breadth h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
  have h₃:=drift_le ok w.tags.1 w.tags.2.2.1
  have h₄:boxSix (r.panel a b) 0 0=r.full:=by simp[panel,boxSix,full]
  rw[Page.totalSix,h₄,tail_eq ok]
  push_cast
  have h₅:0≤(r.p.c:ℤ)+3*((h:ℤ)-r.lo):=by omega
  rw[h₂]
  gcongr
 unfold margin at hx
 dsimp only at hx
 linarith only[hh,hx,hs]

theorem produce(ok:r.Checked)(w:r.Window a b h m):
  ∃f,Receipt (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact fromAudit ok.audit hv (within ok w) (cash ok w)

end
end Iris71.Geo.Radial.Quintic.Uniform.Book
namespace Iris71.Geo.Radial.Quintic.Uniform.Catalog
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi

theorem Row.single{r:Book}(ok:r.Checked):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable{l t s k f A B x y:ℕ}

theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'

def Column(l t s k f g A B:ℕ):Prop:=
 Row l t s k f A B 17 80∧Row l t s k g A B 81 100

def Lane(l t s k:ℕ):Prop:=
 Column l t s k 730 980 1 900 ∧
 Column l t s k 770 980 901 3000 ∧
 Column l t s k 830 980 3001 6000 ∧
 Column l t s k 919 980 6001 11000

theorem Column.find{g:ℕ}(c:Column l t s k f g A B){a b:ℕ}(ha:A≤a)(ha':a≤B)
  (hb:17≤b)(hb':b≤100):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=(if 80<b then g else f)∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 split
 · exact c.2 a b ha ha' (by omega) hb'
 · exact c.1 a b ha ha' hb (by omega)

theorem Lane.find(u:Lane l t s k){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:17≤b)(hb':b≤100):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=Quintic.Catalog.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Quintic.Catalog.charge
 by_cases h:a≤900
 · simp only[if_pos h]
   exact Column.find u.1 ha h hb hb'
 simp only[if_neg h]
 by_cases j:a≤3000
 · simp only[if_pos j]
   exact Column.find u.2.1 (by omega) j hb hb'
 simp only[if_neg j]
 by_cases k':a≤6000
 · simp only[if_pos k']
   exact Column.find u.2.2.1 (by omega) k' hb hb'
 simp only[if_neg k']
 exact Column.find u.2.2.2 (by omega) ha' hb hb'

end Iris71.Geo.Radial.Quintic.Uniform.Catalog
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Uniform
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
section

/-- A single uniform lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<5*I₀∨w₀<I₀∨A≤planeA F*I₀∨B≤planeB F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ c c cut p7000 M R₀ μ (b i))
  (hsurplus:36*bill (tray F A B d₀ w₀) τ c c cut I₀ R₀ b <
   (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+2900*p7000*planeB F:=by
 obtain⟨nh,U,u⟩:=obtain_uniform (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) le_rfl u.cap
  (bundle g s U₀ A B d₀ w₀ τ c c) (fun _=>bundle_box F hA hB)
  (fun _ _ hv _ hz=>bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply bin_empty
   simpa only[tray,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end
section

variable{τ₀ c₀ lo hi top fee:ℕ}
theorem subset_of_receipt(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate p7000 top)
  (rc:Receipt (tray F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.motion
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine count_subset l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.endBox (fun i j m=>quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
 intro i hi'
 exact(of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
  hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char c
end
section

variable{book:Book}{m:ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound(ok:book.Checked)(win:book.Window (planeA F) (planeB F) h m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
  (l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hprice':μ≤rate p7000 book.p.top):
  Γ.card<book.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=Book.produce ok win
 have hf:tray F book.A book.p.B book.p.D book.p.W=book.panel (planeA F) (planeB F):=by
  simp only[tray,hx,hy,Book.panel]
 rw[←hf] at hb'
 exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end
end Iris71.Geo.Radial.Quintic.Uniform
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Uniform.Catalog
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem Lane.price(u:Lane 981 1211 0 0)
  (hl:981≤h)(hu:h≤1211)(hm':m≤h)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:17≤planeB F)(hb':planeB F≤100)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge true (planeA F) (planeB F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,hl,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hc win hx hy ha ha' (by omega) on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=n4b1 hi
 unfold rate
 gcongr
end Iris71.Geo.Radial.Quintic.Uniform.Catalog
end
