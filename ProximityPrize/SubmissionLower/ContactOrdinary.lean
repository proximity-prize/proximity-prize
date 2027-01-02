import ProximityPrize.SubmissionLower.ContactPolar
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
noncomputable section
namespace a6D.adI
open Finset MvPolynomial
open scoped Classical
variable{K E:Type} [Field K][Field E]
theorem dXQ{A D:Type} [CommRing A][IsDomain A][UniqueFactorizationMonoid A]
  [CommRing D][IsDomain D](ψ:A →+* D){F:D}(hF:Prime F)
  {f:A}(hn:ψ f≠0)(hd:F∣ψ f):∃G:A,Prime G∧G∣f∧F∣ψ G:=by
 induction f using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact(hn (_root_.map_zero ψ)).elim
 | h₂ x hx=>exact(hF.not_unit (isUnit_of_dvd_unit hd (hx.map ψ))).elim
 | h₃ _ p _ hp ih=>
  rw[_root_.map_mul] at hd hn
  rcases hF.dvd_or_dvd hd with h|h
  · exact⟨p,hp,dvd_mul_right ..,h⟩
  obtain⟨G,hG,h₁,h₂⟩:=ih (right_ne_zero_of_mul hn) h
  exact⟨G,hG,dvd_mul_of_dvd_right h₁ _,h₂⟩
def transfer(φ:Polynomial K →+* E):dTU K →+* dTU E:=
 eval₂Hom (C.comp (φ.comp Polynomial.C)) ![C (φ Polynomial.X),X 0,X 1,X 3,X 4]
theorem dV8(φ:Polynomial K →+* E)(g:Polynomial K)(s t:K)
  (v:E)(F:dTU K):
  eval ![φ g,φ g.derivative,v,φ (Polynomial.C s),φ (Polynomial.C t)] (transfer φ F) =
  φ (sample g s t F):=by
 let x:Fin 5→E:= ![φ g,φ g.derivative,v,φ (Polynomial.C s),φ (Polynomial.C t)]
 have h:(eval x).comp (transfer φ)=φ.comp (sample g s t):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[transfer,sample]
  intro i
  fin_cases i<;>simp[transfer,sample,x]
 exact DFunLike.congr_fun h F
theorem dX6(φ:Polynomial K →+* E)(F:dTU K)(j:Fin 5):
  degreeOf j (transfer φ F) ≤
   degreeOf 1 F*dVs j 0+degreeOf 2 F*dVs j 1 +
   degreeOf 3 F*dVs j 3+degreeOf 4 F*dVs j 4:=by
 let x:Fin 5→dTU E:= ![C (φ Polynomial.X),X 0,X 1,X 3,X 4]
 change degreeOf j (eval₂ (C.comp (φ.comp Polynomial.C)) x F)≤_
 rw[eval₂_eq']
 refine(degreeOf_sum_le ..).trans (Finset.sup_le ?_)
 intro i hi
 rw[show(∏k,x k^i k)=C (φ Polynomial.X)^i 0 *
   (X 0^i 1*(X 1^i 2*(X 3^i 3*(X 4^i 4*1)))) by
  simp only[Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
 have mul {f g:dTU E} {a b:ℕ} (hf:degreeOf j f≤a) (hg:degreeOf j g≤b):
   degreeOf j (f*g)≤a+b:=(degreeOf_mul_le ..).trans (Nat.add_le_add hf hg)
 have hv (l r:Fin 5):degreeOf j ((X r:dTU E)^i l)≤degreeOf l F*dVs j r:=by
  exact(degreeOf_pow_le ..).trans
   (Nat.mul_le_mul (monomial_le_degreeOf l hi) (by simp[degreeOf_X,dVs]))
 have hc:degreeOf j (C (φ Polynomial.X)^i 0:dTU E)≤0:=by
  rw[←_root_.map_pow,degreeOf_C]
 rw[RingHom.comp_apply]
 refine(mul (degreeOf_C _ _).le (mul hc
  (mul (hv 1 0) (mul (hv 2 1) (mul (hv 3 3) (mul (hv 4 4) (degreeOf_one _).le)))))).trans ?_
 omega
theorem dX7(φ:Polynomial K →+* E)(F:dTU K){m:Exp}
  (hm:m∈(transfer φ F).support):
  ∃i∈F.support,m 0≤ i 1∧m 1≤ i 2∧m 3≤ i 3∧m 4≤ i 4:=by
 let x:Fin 5→dTU E:= ![C (φ Polynomial.X),X 0,X 1,X 3,X 4]
 change m∈(eval₂ (C.comp (φ.comp Polynomial.C)) x F).support at hm
 rw[eval₂_eq'] at hm
 obtain⟨i,hi,hmi⟩:=Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
 rw[show(∏k,x k^i k)=C (φ Polynomial.X)^i 0 *
   (X 0^i 1*(X 1^i 2*(X 3^i 3*(X 4^i 4*1)))) by
  simp only[Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl] at hmi
 rw[RingHom.comp_apply] at hmi
 have hb (j:Fin 5):
   m j≤ i 1*dVs j 0+i 2*dVs j 1+i 3*dVs j 3+i 4*dVs j 4:=by
  have mul {f g:dTU E} {a b:ℕ} (hf:degreeOf j f≤a) (hg:degreeOf j g≤b):
    degreeOf j (f*g)≤a+b:=(degreeOf_mul_le ..).trans (Nat.add_le_add hf hg)
  have hv (l r:Fin 5):degreeOf j ((X r:dTU E)^i l)≤ i l*dVs j r:=
   (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (by simp[degreeOf_X,dVs]))
  have hc:degreeOf j (C (φ Polynomial.X)^i 0:dTU E)≤0:=by
   rw[←_root_.map_pow,degreeOf_C]
  refine(monomial_le_degreeOf j hmi).trans ((mul (degreeOf_C _ _).le (mul hc
   (mul (hv 1 0) (mul (hv 2 1) (mul (hv 3 3) (mul (hv 4 4) (degreeOf_one _).le)))))).trans ?_)
  omega
 exact⟨i,hi,by simpa[dVs] using hb 0,by simpa[dVs] using hb 1,
  by simpa[dVs] using hb 3,by simpa[dVs] using hb 4⟩
def dX1:Polynomial K →+* dTU K:=Polynomial.eval₂RingHom C (X 0)
theorem dX3(φ:Polynomial K →+* E)(f:Polynomial K):
  transfer φ (dX1 f)=C (φ f):=by
 have h:(transfer φ).comp dX1=C.comp φ:=by
  apply Polynomial.ringHom_ext
  · intro c
    simp[dX1,transfer]
  simp[dX1,transfer]
 exact DFunLike.congr_fun h f
theorem dX2(f:Polynomial K){j:Fin 5}(hj:j≠0):
  degreeOf j (dX1 f)=0:=by
 induction f using Polynomial.induction_on' with
 | add _ _ ha hb=>
  rw[_root_.map_add]
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw[ha,hb];exact le_rfl))
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,_root_.map_mul,_root_.map_pow]
  apply Nat.eq_zero_of_le_zero
  refine(degreeOf_mul_le ..).trans ?_
  have hp:=degreeOf_pow_le j (dX1 Polynomial.X:dTU K) n
  simp[dX1,degreeOf_X,hj] at hp ⊢
  exact hp
def dXR(d:Exp→ Polynomial K)(s:Finset Exp):=
 ∑i∈s,dX1 (d i)*X 1^i 0*X 2^i 1*X 3^i 3*X 4^i 4
theorem dXS{d:Exp→ Polynomial K}{s:Finset Exp}{j:Exp}
  (hj:j∈(dXR d s).support):
  ∃i∈s,j 1≤ i 0∧j 2≤ i 1∧j 3≤ i 3∧j 4≤ i 4:=by
 unfold dXR at hj
 obtain⟨i,hi,hji⟩:=Finset.mem_biUnion.mp (MvPolynomial.support_sum hj)
 refine⟨i,hi,?_⟩
 have hb (l:Fin 5) (hl:l≠0):
   j l≤ i 0*dVs l 1+i 1*dVs l 2+i 3*dVs l 3+i 4*dVs l 4:=by
  have mul {f g:dTU K} {a b:ℕ} (hf:degreeOf l f≤a) (hg:degreeOf l g≤b):
    degreeOf l (f*g)≤a+b:=(degreeOf_mul_le ..).trans (Nat.add_le_add hf hg)
  have hv (n:ℕ) (r:Fin 5):degreeOf l ((X r:dTU K)^n)≤n*dVs l r:=
   (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (by simp[degreeOf_X,dVs]))
  refine(monomial_le_degreeOf l hji).trans ((mul (mul (mul (mul
   (dX2 (d i) hl).le (hv _ _)) (hv _ _)) (hv _ _)) (hv _ _)).trans ?_)
  omega
 exact⟨by simpa[dVs] using hb 1 (by decide),by simpa[dVs] using hb 2 (by decide),
  by simpa[dVs] using hb 3 (by decide),by simpa[dVs] using hb 4 (by decide)⟩
theorem dXT(φ:Polynomial K →+* E)(d:Exp→ Polynomial K)
  {F:dTU E}(c:E)(hd:∀i∈F.support,φ (d i)=c*F.coeff i)
  (hw:degreeOf 2 F=0):
  transfer φ (dXR d F.support)=C c*F:=by
 unfold dXR
 conv_rhs=>rhs;rw[F.as_sum]
 rw[_root_.map_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl ?_
 intro i hi
 have h₀:=Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 hi).trans hw.le)
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 rw[show(∏k,(X k:dTU E)^i k)=X 0^i 0 *
   (X 1^i 1*(X 2^i 2*(X 3^i 3*(X 4^i 4*1)))) by
  simp only[Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
 simp only[_root_.map_mul,_root_.map_pow,dX3,h₀,hd i hi]
 simp[transfer]
<;>ring
def jet(i:Exp):=i 1+i 2
theorem dXV(i j:Exp):jet (i+j)=jet i+jet j:=by
 simp only[jet,Finsupp.add_apply]
 omega
theorem dXW{f g:dTU K}(hd:f∣g)(hg:g≠0):
  f.support.sup jet≤g.support.sup jet:=by
 obtain⟨u,rfl⟩:=hd
 rw[bcA jet dXV (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
 omega
theorem dXP{j:Fin 5}{f g:dTU K}(hd:f∣g)(hg:g≠0):
  degreeOf j f≤degreeOf j g:=by
 obtain⟨u,rfl⟩:=hd
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
 omega
theorem dXU(φ:Polynomial K →+* E){F:dTU E}{f:dTU K}
  (hd:F∣transfer φ f)(hne:transfer φ f≠0):
  F.support.sup (fun i=>i 0+i 1)≤f.support.sup jet:=by
 let u (i:Exp):=i 0+i 1
 have ha:∀i j,u (i+j)=u i+u j:=by
  intro i j
  simp only[u,Finsupp.add_apply]
  omega
 have hb:F.support.sup u≤(transfer φ f).support.sup u:=by
  obtain⟨g,hg⟩:=hd
  rw[hg] at hne ⊢
  rw[bcA u ha (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]
  omega
 refine hb.trans (Finset.sup_le ?_)
 intro m hm
 obtain⟨i,hi,h₀,h₁,_,_⟩:=dX7 φ f hm
 exact(Nat.add_le_add h₀ h₁).trans (Finset.le_sup (f:=jet) hi)
theorem dS9{F G:dTU E}{c:E}(hc:c≠0)(hF:F≠0)
  (hf:F∣G)(hg:G∣C c*F):∃u:E,u≠0∧G=C u*F:=by
 have hu:IsUnit (C c:dTU E):=hc.isUnit.map _
 have hh:=(IsUnit.dvd_mul_left hu).mp hg
 have hn:=ne_zero_of_dvd_ne_zero hF hh
 have hd:G.totalDegree≤F.totalDegree:=by
  obtain⟨g,hg⟩:=hh
  rw[hg] at hF ⊢
  rw[totalDegree_mul_of_isDomain hn (right_ne_zero_of_mul hF)]
  omega
 obtain⟨g,rfl⟩:=hf
 rw[totalDegree_mul_of_isDomain hF (right_ne_zero_of_mul hn)] at hd
 have he:=totalDegree_eq_zero_iff_eq_C.mp (show g.totalDegree=0 by omega)
 refine⟨g.coeff 0,?_,by rw[mul_comm];exact congrArg (· * F) he⟩
 intro hz
 exact right_ne_zero_of_mul hn (he.trans (by rw[hz,map_zero]))
theorem dX4(φ:Polynomial K →+* E)(d:Exp→ Polynomial K)
  {F:dTU E}(c:E)(hc:c≠0)
  (hd:∀i∈F.support,φ (d i)=c*F.coeff i)
  (hF:Prime F)(hw:degreeOf 2 F=0):
  ∃f:dTU K,Prime f∧F∣transfer φ f∧(∃u:E,u≠0∧transfer φ f=C u*F) ∧
   degreeOf 2 f=degreeOf 1 F∧degreeOf 3 f=degreeOf 3 F∧degreeOf 4 f=degreeOf 4 F ∧
   f.support.sup jet=F.support.sup (fun i=>i 0+i 1):=by
 have ht:=dXT φ d c hd hw
 have hn:transfer φ (dXR d F.support)≠0:=by
  rw[ht]
  exact mul_ne_zero (by simpa using hc) hF.ne_zero
 obtain⟨f,hf,h₁,h₂⟩:=dXQ (transfer φ) hF hn
  (by rw[ht];exact dvd_mul_left ..)
 have hf₀:transfer φ f≠0:=ne_zero_of_dvd_ne_zero hn (map_dvd _ h₁)
 have hg:dXR d F.support≠0:=fun h=>hn (h ▸ _root_.map_zero _)
 have hlo (j:Fin 5):=(dXP (j:=j) h₂ hf₀).trans (dX6 φ f j)
 have hprop:=dS9 hc hF.ne_zero h₂ (by rw[←ht];exact map_dvd _ h₁)
 refine⟨f,hf,h₂,hprop,le_antisymm ?_ (by simpa[dVs] using hlo 1),
  le_antisymm ?_ (by simpa[dVs] using hlo 3),
  le_antisymm ?_ (by simpa[dVs] using hlo 4),le_antisymm ?_ (dXU φ h₂ hf₀)⟩
 · refine(dXP h₁ hg).trans (degreeOf_le_iff.mpr ?_)
   intro j hj
   obtain⟨i,hi,_,hi₂,_,_⟩:=dXS hj
   exact hi₂.trans (monomial_le_degreeOf 1 hi)
 · refine(dXP h₁ hg).trans (degreeOf_le_iff.mpr ?_)
   intro j hj
   obtain⟨i,hi,_,_,hi₃,_⟩:=dXS hj
   exact hi₃.trans (monomial_le_degreeOf 3 hi)
 · refine(dXP h₁ hg).trans (degreeOf_le_iff.mpr ?_)
   intro j hj
   obtain⟨i,hi,_,_,_,hi₄⟩:=dXS hj
   exact hi₄.trans (monomial_le_degreeOf 4 hi)
 refine(dXW h₁ hg).trans (Finset.sup_le ?_)
 intro j hj
 obtain⟨i,hi,hi₁,hi₂,_,_⟩:=dXS hj
 exact(Nat.add_le_add hi₁ hi₂).trans (Finset.le_sup (f:=fun i:Exp=>i 0+i 1) hi)
theorem dXO{D:Type} [Field D][Algebra (Polynomial K) D]
  [IsFractionRing (Polynomial K) D]
  (ρ:D →+* E){F:dTU E}{H:dTU D}{u:E}
  (hu:u≠0)(he:MvPolynomial.map ρ H=C u*F):
  ∃(d:Exp→ Polynomial K) (c:E),c≠0 ∧
   ∀i∈F.support,(ρ.comp (algebraMap (Polynomial K) D)) (d i)=c*F.coeff i:=by
 obtain⟨v,hv⟩:=IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial K))
  F.support (fun i=>H.coeff i)
 choose! d hd using hv
 let ι:=algebraMap (Polynomial K) D
 have hι:ι v.val≠0:=by
  intro h₀
  exact nonZeroDivisors.ne_zero v.property
   ((IsFractionRing.injective (Polynomial K) D) (h₀.trans (_root_.map_zero _).symm))
 refine⟨d,ρ (ι v.val)*u,mul_ne_zero ((map_ne_zero ρ).mpr hι) hu,?_⟩
 intro i hi
 have he':=congrArg (fun g:dTU E=>g.coeff i) he
 rw[coeff_map,coeff_C_mul] at he'
 have hd':ι (d i)=ι v.val*H.coeff i:=by
  simpa only[ι,Algebra.smul_def] using hd i hi
 rw[RingHom.comp_apply]
 change ρ (ι (d i))=_
 rw[hd',_root_.map_mul,he',mul_assoc]
theorem primitive{D:Type} [Field D][Algebra (Polynomial K) D]
  [IsFractionRing (Polynomial K) D]
  (ρ:D →+* E){F:dTU E}{H:dTU D}{u:E}
  (hu:u≠0)(he:MvPolynomial.map ρ H=C u*F)
  (hF:Prime F)(hw:degreeOf 2 F=0):
  ∃f:dTU K,Prime f∧F∣transfer (ρ.comp (algebraMap (Polynomial K) D)) f ∧
   (∃c:E,c≠0∧transfer (ρ.comp (algebraMap (Polynomial K) D)) f=C c*F) ∧
   degreeOf 2 f=degreeOf 1 F∧degreeOf 3 f=degreeOf 3 F∧degreeOf 4 f=degreeOf 4 F ∧
   f.support.sup jet=F.support.sup (fun i=>i 0+i 1):=by
 obtain⟨d,c,hc,hd⟩:=dXO (K:=K) ρ hu he
 exact dX4 _ d c hc hd hF hw
end a6D.adI
end
noncomputable section
namespace a6D.adI
open Finset MvPolynomial
open scoped Classical
variable{K:Type} [Field K]{F:dTU K}{a b q:ℕ}
def axa(r:ℕ)(F:dTU K):dTU K:=
 ∑i∈F.support.filter (fun i=>i 2=r),monomial (i-Finsupp.single 2 r) (F.coeff i)
theorem dXZ{r:ℕ}{i:Exp}(hi:i∈(axa r F).support):
  ∃j∈F.support,j 2=r∧i=j-Finsupp.single 2 r:=by
 unfold axa at hi
 obtain⟨j,hj,hij⟩:=Finset.mem_biUnion.mp (MvPolynomial.support_sum hi)
 exact⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2,
  Finset.mem_singleton.mp (support_monomial_subset hij)⟩
theorem dXY(r:ℕ)(F:dTU K):
  X 2^r*axa r F= ∑i∈F.support.filter (fun i=>i 2=r),monomial i (F.coeff i):=by
 rw[axa,Finset.mul_sum]
 refine sum_congr rfl ?_
 intro i hi
 have h:Finsupp.single 2 r≤ i:=by
  intro l
  by_cases hl:l=2
  · subst l
    simpa using (Finset.mem_filter.mp hi).2.ge
  simp[Finsupp.single_apply,hl,Ne.symm hl]
 rw[←monomial_single_add,add_tsub_cancel_of_le h]
theorem dXX(hz:degreeOf 2 F=1):F=X 2*axa 1 F-(-axa 0 F):=by
 have h₀:=dXY 0 F
 have h₁:=dXY 1 F
 rw[pow_zero,one_mul] at h₀
 rw[pow_one] at h₁
 rw[h₀,h₁,sub_neg_eq_add]
 have h:F.support.filter (fun i=>i 2=0)=F.support.filter (fun i=> ¬ i 2=1):=by
  ext i
  simp only[mem_filter]
  by_cases hi:i∈F.support
  · have h:i 2≤1:=(monomial_le_degreeOf 2 hi).trans hz.le
    simp only[hi,true_and]
    omega
  simp[hi]
 rw[h,Finset.sum_filter_add_sum_filter_not]
 exact F.as_sum
theorem dX0(h:F.support.sup jet≤q)(ha:degreeOf 3 F≤a)
  (hb:degreeOf 4 F≤b)(r:ℕ):
  Within (q-r) 0 a b (axa r F):=by
 intro i hi
 obtain⟨j,hj,he,rfl⟩:=dXZ hi
 have h₁:=(Finset.le_sup (f:=jet) hj).trans h
 unfold jet at h₁
 have h₃:=(monomial_le_degreeOf 3 hj).trans ha
 have h₄:=(monomial_le_degreeOf 4 hj).trans hb
 simp[Finsupp.tsub_apply,Finsupp.single_apply,he]
<;>omega
theorem dX5(hz:degreeOf 2 F=1)(h:F.support.sup jet≤q+1)
  (ha:degreeOf 3 F≤a)(hb:degreeOf 4 F≤b):
  Within (q+2) 1 a b F∧F=X 2*axa 1 F-(-axa 0 F) ∧
  Within (q+1) 0 a b (-axa 0 F)∧Within q 0 a b (axa 1 F)∧axa 1 F≠0:=by
 have h₁:=dX0 h ha hb 1
 have h₀:=dX0 h ha hb 0
 refine⟨?_,dXX hz,?_,h₁,?_⟩
 · intro i hi
   have hj:=(Finset.le_sup (f:=jet) hi).trans h
   unfold jet at hj
   have hz':=(monomial_le_degreeOf 2 hi).trans hz.le
   exact⟨by omega,hz',(monomial_le_degreeOf 3 hi).trans ha,(monomial_le_degreeOf 4 hi).trans hb⟩
 · intro i hi
   exact h₀ i (by simpa[mem_support_iff] using hi)
 intro he
 have he':=dXX hz
 rw[he,mul_zero,sub_neg_eq_add,zero_add] at he'
 have h₀':degreeOf 2 (axa 0 F)≤0:=
  degreeOf_le_iff.mpr (fun i hi=>(h₀ i hi).2.1)
 rw[←he',hz] at h₀'
 omega
theorem horizontal(hF:Prime F)(hz:degreeOf 2 F=1)(β:K):
  ¬ X 0-C β∣F:=by
 rintro ⟨v,hv⟩
 have hne:X 0-C β≠(0:dTU K):=
  left_ne_zero_of_mul (show(X 0-C β)*v≠0 by rw[←hv];exact hF.ne_zero)
 rcases hF.irreducible.isUnit_or_isUnit hv with hx|h
 · have h':=hx.map (eval (fun _=>β))
   simp at h'
 have hh:F∣X 0-C β:=by
  obtain⟨w,hw⟩:=isUnit_iff_exists_inv.mp h
  exact⟨w,by rw[hv,mul_assoc,hw,mul_one]⟩
 have h₁:=(dXP (j:=2) hh hne).trans (degreeOf_sub_le ..)
 simp[hz,degreeOf_X] at h₁
theorem dXN(hz:degreeOf 2 F=1)(hq:F.support.sup jet=q)
  (k:ℕ)(hk:0<k):q*k-1≤altitude k F:=by
 have hn:=ne_zero_of_degreeOf_ne_zero (i:=2) (p:=F) (by omega)
 obtain⟨i,hi,he⟩:=Finset.exists_mem_eq_sup' (support_nonempty.mpr hn) jet
 rw[Finset.sup'_eq_sup,hq] at he
 have h₂:=(monomial_le_degreeOf 2 hi).trans hz.le
 have hc:k*i 2=(k-1)*i 2+i 2:=by
  conv_lhs=>rw[show k=k-1+1 by omega]
  rw[add_mul,one_mul]
 rw[he,mul_comm]
 unfold jet
 rw[mul_add,hc]
 have hl:=Finset.le_sup (f:=load k) hi
 change load k i≤altitude k F at hl
 unfold load at hl
 omega
end a6D.adI
end
end
section
noncomputable section
namespace a6D.adI.Rational
open Polynomial
open scoped Polynomial Classical
section
variable{A D:Type} [CommRing A][IsDomain A][CommRing D][IsDomain D]
 {F:A}{ψ:A →+* D}{a b:D}
def dYj(ψ:A →+* D)(F:A)(a:D):Prop:=
 ∃u v:A, ¬F∣v∧IsUnit (ψ v)∧ψ u=ψ v*a
theorem dYj.self(hF:Prime F)(ψ:A →+* D)(u:A):dYj ψ F (ψ u):=
 ⟨u,1,hF.not_dvd_one,by simp,by simp⟩
theorem dYj.add(hF:Prime F)(ha:dYj ψ F a)(hb:dYj ψ F b):
  dYj ψ F (a+b):=by
 obtain⟨u,v,hv,hu,he⟩:=ha
 obtain⟨u',v',hv',hu',he'⟩:=hb
 refine⟨u*v'+u'*v,v*v',fun h=>(hF.dvd_or_dvd h).elim hv hv',?_,?_⟩
 · rw[map_mul];exact hu.mul hu'
 rw[map_add,map_mul,map_mul,map_mul,he,he']
 ring
theorem dYj.mul(hF:Prime F)(ha:dYj ψ F a)(hb:dYj ψ F b):
  dYj ψ F (a*b):=by
 obtain⟨u,v,hv,hu,he⟩:=ha
 obtain⟨u',v',hv',hu',he'⟩:=hb
 refine⟨u*u',v*v',fun h=>(hF.dvd_or_dvd h).elim hv hv',?_,?_⟩
 · rw[map_mul];exact hu.mul hu'
 rw[map_mul,map_mul,he,he']
 ring
theorem dYj.poly{R:Type} [CommRing R]
  (hF:Prime F)(ρ:R[X] →+* D)
  (hc:∀r,dYj ψ F (ρ (C r)))(hx:dYj ψ F (ρ X))(p:R[X]):
  dYj ψ F (ρ p):=by
 induction p using Polynomial.induction_on with
 | C c=>exact hc c
 | add p q hp hq=>rw[map_add];exact dYj.add hF hp hq
 | monomial n c ih=>rw[pow_succ,←mul_assoc,map_mul];exact dYj.mul hF ih hx
theorem dYj.of_dvd{u v:A}(h:F∣u)(hv:IsUnit (ψ v))(he:ψ u=ψ v*a):
  ψ F∣a:=by
 have h':ψ F∣ψ v*a:=he ▸ _root_.map_dvd ψ h
 exact(IsUnit.dvd_mul_left hv).mp h'
theorem map_mem(hF:Prime F)(hψ:Function.Injective ψ)(hall:∀d,dYj ψ F d)
  {u:A}(h:ψ F∣ψ u):F∣u:=by
 obtain⟨d,hd⟩:=h
 obtain⟨c,v,hv,_,hc⟩:=hall d
 have he:v*u=F*c:=by
  apply hψ
  rw[map_mul,map_mul,hd,hc]
  ring
 exact(hF.dvd_or_dvd (show F∣v*u from ⟨_,he⟩)).resolve_left hv
theorem map_prime(hF:Prime F)(hψ:Function.Injective ψ)(hall:∀d,dYj ψ F d):
  Prime (ψ F):=by
 refine⟨fun h=>hF.ne_zero (hψ (h.trans (map_zero ψ).symm)),?_,?_⟩
 · intro h
   exact hF.not_dvd_one (map_mem hF hψ hall (by rw[map_one];exact h.dvd))
 intro a b hab
 obtain⟨u,v,_,hv,ha⟩:=hall a
 obtain⟨u',v',_,hv',hb⟩:=hall b
 have h:ψ F∣ψ (u*u'):=by
  rw[map_mul,ha,hb,mul_mul_mul_comm]
  exact dvd_mul_of_dvd_right hab _
 exact(hF.dvd_or_dvd (map_mem hF hψ hall h)).imp
  (fun hu=>dYj.of_dvd hu hv ha) (fun hu=>dYj.of_dvd hu hv' hb)
end
abbrev Seeds(K:Type) [Field K]:=MvPolynomial (Fin 2) K
abbrev Param(K:Type) [Field K]:=FractionRing (Seeds K)
abbrev dX9(D:Type) [CommRing D]:=D[X][X][X]
abbrev Bis(D:Type) [CommRing D]:=D[X][X]
variable{K:Type} [Field K]{D:Type} [CommRing D]
def put(D:Type)[CommRing D]:D →+* dX9 D:=
 C.comp (C.comp C)
def place(ι:Seeds K →+* D):dTU K →+* dX9 D:=
 MvPolynomial.eval₂Hom ((put D).comp (ι.comp MvPolynomial.C))
  ![C (C X),C X,X,put D (ι (MvPolynomial.X 0)),put D (ι (MvPolynomial.X 1))]
def dYC(K:Type)[Field K]:Seeds K →+* dTU K:=
 MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 3,MvPolynomial.X 4]
def back(K:Type)[Field K]:dX9 (Seeds K) →+* dTU K:=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (dYC K) (MvPolynomial.X 0))
   (MvPolynomial.X 1)) (MvPolynomial.X 2)
theorem dYw(ι:Seeds K →+* D)(f:Seeds K):
  place ι (dYC K f)=put D (ι f):=by
 have hh:(place ι).comp (dYC K)=(put D).comp ι:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[dYC,place]
  intro i
  fin_cases i<;>simp[dYC,place]
 exact DFunLike.congr_fun hh f
theorem dYd(K:Type)[Field K]:
  Function.LeftInverse (back K) (place (RingHom.id (Seeds K))):=by
 have hh:(back K).comp (place (RingHom.id (Seeds K)))=RingHom.id (dTU K):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[place,put,back,dYC]
  intro i
  fin_cases i<;>simp[place,put,back,dYC]
 exact fun f=>DFunLike.congr_fun hh f
def extend(ι:Seeds K →+* D):dX9 (Seeds K) →+* dX9 D:=
 mapRingHom (mapRingHom (mapRingHom ι))
theorem dYo(ι:Seeds K →+* D):
  place ι=(extend ι).comp (place (RingHom.id (Seeds K))):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[place,put,extend]
 intro i
 fin_cases i<;>simp[place,put,extend]
theorem dYv(ι:Seeds K →+* D)(hι:Function.Injective ι):
  Function.Injective (place ι):=by
 rw[dYo]
 have h₁:Function.Injective (mapRingHom ι):=Polynomial.map_injective _ hι
 have h₂:Function.Injective (mapRingHom (mapRingHom ι)):=Polynomial.map_injective _ h₁
 have h₃:Function.Injective (extend ι):=Polynomial.map_injective _ h₂
 exact h₃.comp (dYd K).injective
abbrev ι(K:Type) [Field K]:=algebraMap (Seeds K) (Param K)
abbrev dVG(K:Type) [Field K]:=place (ι K)
theorem dYl(K:Type)[Field K]:Function.Injective (dVG K):=
 dYv _ (IsFractionRing.injective ..)
theorem dYa{F:dTU K}(hF:Prime F)
  (hz:(dVG K F).natDegree=1)(r:Param K):
  dYj (dVG K) F (put (Param K) r):=by
 obtain⟨x,y,hy,he⟩:=IsFractionRing.div_surjective (Seeds K) r
 have hn:ι K y≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
 have hu:IsUnit (dVG K (dYC K y)):=by
  rw[dVG,dYw]
  exact hn.isUnit.map _
 refine⟨dYC K x,dYC K y,?_,hu,?_⟩
 · intro hd
   have h:=natDegree_le_of_dvd (_root_.map_dvd (dVG K) hd) hu.ne_zero
   rw[hz] at h
   simp[dVG,dYw,put] at h
 have hx:ι K x=ι K y*r:=by
  rw[←he,mul_div_cancel₀ _ hn]
 rw[dVG,dYw,dYw,←map_mul,hx]
theorem dYc{A D:Type} [CommRing A][IsDomain A][CommRing D][IsDomain D]
  {ψ:A →+* dX9 D}{F:A}(hF:Prime F)
  (h₀:∀r:D,dYj (D:=dX9 D) ψ F (put D r))
  (hx:dYj (D:=dX9 D) ψ F (C (C (X:D[X]))))(hy:dYj (D:=dX9 D) ψ F (C (X:Bis D)))(hz:dYj (D:=dX9 D) ψ F (X:dX9 D))
  (p:dX9 D):dYj (D:=dX9 D) ψ F p:=by
 have h₁ (f:D[X]):dYj (D:=dX9 D) ψ F (C (C f)):=by
  refine dYj.poly (D:=dX9 D) (R:=D) (ψ:=ψ) hF (C.comp C) ?_ hx f
  intro r
  exact h₀ r
 have h₂ (g:Bis D):dYj (D:=dX9 D) ψ F (C g):=by
  exact dYj.poly (D:=dX9 D) (R:=D[X]) (ψ:=ψ) hF C h₁ hy g
 exact dYj.poly (D:=dX9 D) (R:=Bis D) (ψ:=ψ) hF (RingHom.id _) h₂ hz p
theorem dYb{F:dTU K}(hF:Prime F)
  (hz:(dVG K F).natDegree=1)(p:dX9 (Param K)):
  dYj (dVG K) F p:=by
 refine dYc (D:=Param K) (ψ:=dVG K) hF (dYa hF hz) ?_ ?_ ?_ p
 · simpa[dVG,place] using dYj.self (D:=dX9 (Param K)) hF (dVG K) (MvPolynomial.X 0)
 · simpa[dVG,place] using dYj.self (D:=dX9 (Param K)) hF (dVG K) (MvPolynomial.X 1)
 · simpa[dVG,place] using dYj.self (D:=dX9 (Param K)) hF (dVG K) (MvPolynomial.X 2)
theorem dYB{F:dTU K}(hF:Prime F)
  (hz:(dVG K F).natDegree=1):
  Prime (dVG K F):=
 map_prime hF (dYl K) (dYb hF hz)
end a6D.adI.Rational
end
noncomputable section
namespace a6D.adI.Rational
open Polynomial
open scoped Polynomial Classical
variable{K:Type} [Field K]{F:dTU K}
def dYi(K:Type)[Field K]:K →+* Bis (Param K):=
 (C.comp C).comp ((ι K).comp MvPolynomial.C)
def T (K : Type) [Field K] : Fin 5 → Bis (Param K) :=
  ![C X,X,0,C (C (ι K (MvPolynomial.X 0))),C (C (ι K (MvPolynomial.X 1)))]
def bi(K:Type)[Field K]:dTU K →+* Bis (Param K):=
 MvPolynomial.eval₂Hom (dYi K) (T K)
def erase(K:Type)[Field K]:dTU K →+* dTU K:=
 MvPolynomial.eval₂Hom MvPolynomial.C
  (fun j=>if j=2 then MvPolynomial.C 0 else MvPolynomial.X j)
theorem dYn(F:dTU K):
  dVG K (erase K F)=C (bi K F):=by
 have he:(dVG K).comp (erase K)=C.comp (bi K):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[dVG,place,put,erase,dYi,bi]
  intro i
  fin_cases i<;>simp[dVG,place,put,erase,T,bi]
 exact DFunLike.congr_fun he F
theorem dYm(hz:MvPolynomial.degreeOf 2 F=0):
  erase K F=F:=by
 refine MvPolynomial.hom_congr_vars (f₁:=erase K) (f₂:=RingHom.id (dTU K)) ?_ ?_ (rfl:F=F)
 · ext a
   simp[erase]
 intro i hi _
 have h:i≠2:=fun he=>MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi (he.symm ▸ hz)
 simp[erase,h]
theorem dYk(hz:MvPolynomial.degreeOf 2 F=0):
  dVG K F=C (bi K F):=by
 rw[←dYn,dYm hz]
theorem dYg(hz:MvPolynomial.degreeOf 2 F=0)(hn:F≠0):bi K F≠0:=by
 intro he
 apply hn
 apply dYl K
 rw[dYk hz,he,map_zero,map_zero]
theorem dYs(F:dTU K)(r:ℕ):
  MvPolynomial.degreeOf 2 (axa r F)=0:=by
 apply Nat.eq_zero_of_le_zero
 apply MvPolynomial.degreeOf_le_iff.mpr
 intro i hi
 obtain⟨j,hj,h₂,rfl⟩:=dXZ hi
 simp[Finsupp.tsub_apply,h₂]
theorem dVB(hz:MvPolynomial.degreeOf 2 F=1):
  dVG K F=C (bi K (axa 1 F))*X+C (bi K (axa 0 F)):=by
 have he:=dXX hz
 rw[sub_neg_eq_add] at he
 have he':=congrArg (dVG K) he
 rw[map_add,map_mul,dYk (dYs ..),dYk (dYs ..)] at he'
 have hx:dVG K (MvPolynomial.X 2)=X:=by simp[dVG,place]
 rw[he',hx]
 exact congrArg (fun t:dX9 (Param K)=>t+C (bi K (axa 0 F)))
  (mul_comm (X:dX9 (Param K)) (C (bi K (axa 1 F))))
theorem dYt{D:Type} [CommRing D][IsDomain D](P Q:D)(hQ:Q≠0)
  (hF:Prime (C Q*X+C P)):IsRelPrime P Q:=by
 intro r hp hq
 have hd:C r∣C Q*X+C P:=
  dvd_add (dvd_mul_of_dvd_left (map_dvd C hq) _) (map_dvd C hp)
 obtain⟨t,ht⟩:=hd
 rcases hF.irreducible.isUnit_or_isUnit ht with hu|hu
 · simpa using hu.map (Polynomial.evalRingHom 0)
 have hdiv:C Q*X+C P∣C r:=by
  obtain⟨u,hu⟩:=isUnit_iff_exists_inv.mp hu
  exact⟨u,by rw[ht,mul_assoc,hu,mul_one]⟩
 have hr:r≠0:=ne_zero_of_dvd_ne_zero hQ hq
 have h:=natDegree_le_of_dvd hdiv (C_ne_zero.mpr hr)
 rw[natDegree_linear hQ,natDegree_C] at h
 omega
theorem relation(hF:Prime F)(hz:MvPolynomial.degreeOf 2 F=1):
  bi K (axa 1 F)≠0∧IsRelPrime (bi K (axa 0 F)) (bi K (axa 1 F)):=by
 have hQ:axa 1 F≠0:=by
  intro h
  have he:=dXX hz
  rw[h,mul_zero,sub_neg_eq_add,zero_add] at he
  have h₀:=dYs F 0
  rw[←he,hz] at h₀
  omega
 have h₁:=dYg (dYs ..) hQ
 refine⟨h₁,dYt _ _ h₁ ?_⟩
 rw[←dVB hz]
 exact dYB hF (by rw[dVB hz,natDegree_linear h₁])
end a6D.adI.Rational
end
noncomputable section
namespace a6D.adI.Rational
open Polynomial Finset
open scoped Polynomial Classical
variable{K:Type} [Field K]{F:dTU K}{k q H r:ℕ}
def atw{D:Type} [Field D](P:Bis D)(k H:ℕ):=
 ∀j:ℕ,P.coeff j≠0→(P.coeff j).natDegree+j*k≤H
theorem dYE{D I:Type} [Field D](s:Finset I)(g:I→Bis D)
  (hg:∀i∈s,atw (g i) k H):atw (∑i∈s,g i) k H:=by
 intro j hj
 rw[finsetSum_coeff] at hj ⊢
 obtain⟨i,hi,hni⟩:=exists_ne_zero_of_sum_ne_zero hj
 have ha:j*k≤H:=(Nat.le_add_left ..).trans (hg i hi j hni)
 rw[←Nat.le_sub_iff_add_le ha]
 apply natDegree_sum_le_of_forall_le
 intro l hl
 by_cases hn:(g l).coeff j=0
 · rw[hn,natDegree_zero];exact Nat.zero_le _
 exact(Nat.le_sub_iff_add_le ha).mpr (hg l hl j hn)
def tag(u:K)(i:Exp):Param K:=
 ι K (MvPolynomial.C u)*ι K (MvPolynomial.X 0)^i 3*ι K (MvPolynomial.X 1)^i 4
theorem dYf(u:K)(i:Exp)(hi:i 2=0):
  bi K (MvPolynomial.monomial i u)=C (C (tag u i)*X^(i 0))*X^(i 1):=by
 rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 rw[show(∏k,(MvPolynomial.X k:dTU K)^i k) =
   MvPolynomial.X 0^(i 0)*(MvPolynomial.X 1^(i 1)*(MvPolynomial.X 2^(i 2)*
    (MvPolynomial.X 3^(i 3)*(MvPolynomial.X 4^(i 4)*1)))) by
  simp only[Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
 simp only[bi,dYi,T,tag,hi,pow_zero,_root_.map_mul,_root_.map_pow,
  MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.comp_apply]
 simp
<;>ring
theorem dYh(h2:MvPolynomial.degreeOf 2 F=0)
  (h:∀i∈F.support,i 0+i 1*k≤H):atw (bi K F) k H:=by
 conv=>arg 1;rw[congrArg (bi K) F.as_sum,_root_.map_sum]
 apply dYE
 intro i hi
 rw[dYf _ _ (Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans h2.le))]
 intro j hj
 rw[coeff_C_mul_X_pow] at hj ⊢
 split_ifs at hj ⊢ with he
 · subst j
   exact(Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
    ((Nat.add_le_add_right (natDegree_X_pow _).le _).trans (h i hi))
 exact(hj rfl).elim
theorem dYe(h2:MvPolynomial.degreeOf 2 F=0)
  (h:∀i∈F.support,i 1≤q):(bi K F).natDegree≤q:=by
 rw[congrArg (bi K) F.as_sum,_root_.map_sum]
 apply natDegree_sum_le_of_forall_le
 intro i hi
 rw[dYf _ _ (Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans h2.le))]
 exact(natDegree_C_mul_le ..).trans ((natDegree_X_pow _).le.trans (h i hi))
theorem dYr(F:dTU K)(r k:ℕ):
  (bi K (axa r F)).natDegree≤F.support.sup jet-r ∧
  atw (bi K (axa r F)) k (altitude k F-(k-1)*r):=by
 constructor
 · apply dYe (dYs ..)
   intro i hi
   obtain⟨j,hj,he,rfl⟩:=dXZ hi
   have hv:=Finset.le_sup (f:=jet) hj
   change j 1+j 2≤F.support.sup jet at hv
   simp[Finsupp.tsub_apply,Finsupp.single_apply]
  <;>omega
 apply dYh (dYs ..)
 intro i hi
 obtain⟨j,hj,he,rfl⟩:=dXZ hi
 have hv:=Finset.le_sup (f:=load k) hj
 change load k j≤altitude k F at hv
 unfold load at hv
 rw[he,mul_comm k (j 1)] at hv
 simp[Finsupp.tsub_apply,Finsupp.single_apply]
<;>omega
theorem dW5{x:ℕ}(hk:0<k)(hq:F.support.sup jet=5)
  (hx:altitude k F=5*k-1+x):
  (bi K (axa 0 F)).natDegree≤5∧atw (bi K (axa 0 F)) k (5*k+x) ∧
  (bi K (axa 1 F)).natDegree≤4∧atw (bi K (axa 1 F)) k (4*k+x):=by
 obtain⟨h₀,w₀⟩:=dYr F 0 k
 obtain⟨h₁,w₁⟩:=dYr F 1 k
 rw[hq] at h₀ h₁
 refine⟨h₀,?_,h₁,?_⟩
 · intro j hj
   exact(w₀ j hj).trans (by omega)
 intro j hj
 exact(w₁ j hj).trans (by omega)
theorem dYD{x:ℕ}(hk:0<k)(hq:F.support.sup jet=6)
  (hx:altitude k F=6*k-1+x):
  (bi K (axa 0 F)).natDegree≤6∧atw (bi K (axa 0 F)) k (6*k+x) ∧
  (bi K (axa 1 F)).natDegree≤5∧atw (bi K (axa 1 F)) k (5*k+x):=by
 obtain⟨h₀,w₀⟩:=dYr F 0 k
 obtain⟨h₁,w₁⟩:=dYr F 1 k
 rw[hq] at h₀ h₁
 refine⟨h₀,?_,h₁,?_⟩
 · intro j hj
   exact(w₀ j hj).trans (by omega)
 intro j hj
 exact(w₁ j hj).trans (by omega)
end a6D.adI.Rational
end
noncomputable section
namespace a6D.adI.Rational
open Polynomial Finset
open scoped Polynomial Classical
variable{K:Type} [Field K]{F:dTU K}{k q H r s:ℕ}
def dWN(K:Type)[Field K]:=(ι K).comp MvPolynomial.C
def project(v:Bis (Param K)):Space K →+* Bis (Param K):=
 Polynomial.eval₂RingHom
  (MvPolynomial.eval₂Hom (dYi K) ![X,v,T K 3,T K 4]) (C X)
@[simp] theorem dYy (v:Bis (Param K)):project v Polynomial.X=C X:=by
 simp[project]
@[simp] theorem aE8 (v:Bis (Param K)) (a:K):
  project v (C (MvPolynomial.C a))=dYi K a:=by simp[project]
@[simp] theorem dYA (v:Bis (Param K)) (i:Fin 4):
  project v (C (var K i))=(![X,v,T K 3,T K 4]:Fin 4→Bis (Param K)) i:=by
 simp[project,var]
theorem aBL(v:Bis (Param K))(a:K)(G:Space K):
  project v (a•G)=dYi K a*project v G:=by
 rw[Algebra.smul_def,_root_.map_mul]
 have ha:algebraMap K (Space K) a=C (MvPolynomial.C a):=rfl
 rw[ha,aE8]
def dXn(α b:K):Center K:=
 ⟨X+C (MvPolynomial.C α),C (MvPolynomial.C b),1,0⟩
def dYp(α b:K)(v:Bis (Param K)):Fin 5→Bis (Param K):=
 ![C X+dYi K α,dYi K b+C X*X,X+C X*v,T K 3,T K 4]
def fiber(α b:K)(v:Bis (Param K)):dTU K →+* Bis (Param K):=
 MvPolynomial.eval₂Hom (dYi K) (dYp α b v)
theorem dYz(α b:K)(v:Bis (Param K))(H:ℕ)(F:dTU K):
  project v ((dXn α b).pull 1 H F)=fiber α b v F:=by
 change _=MvPolynomial.eval₂ (dYi K) (dYp α b v) F
 rw[Center.dUZ,_root_.map_sum,MvPolynomial.eval₂_eq']
 apply Finset.sum_congr rfl
 intro i hi
 rw[aBL,Center.column]
 simp only[Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty]
 simp[Center.first,Center.second,dXn,seed,y,z,dYp]
<;>ring_nf<;>simp
def shift(α b:K):Bis (Param K) →+* Bis (Param K):=
 (taylorAlgHom (C (dWN K b))).toRingHom.comp
  (Polynomial.mapRingHom (taylorAlgHom (dWN K α)).toRingHom)
def dXk(α b:K):Bis (Param K) →+* Bis (Param K):=
 (compRingHom (C X*X)).comp (shift α b)
theorem dXl(α b:K)(P:Bis (Param K)):
  dXk α b P=(shift α b P).comp (C X*X):=rfl
theorem dYq(α b:K)(v:Bis (Param K))(hz:MvPolynomial.degreeOf 2 F=0):
  fiber α b v F=dXk α b (bi K F):=by
 refine MvPolynomial.hom_congr_vars (f₁:=fiber α b v)
  (f₂:=(dXk α b).comp (bi K)) ?_ ?_ (rfl:F=F)
 · apply RingHom.ext
   intro c
   simp[fiber,bi,dYi,dXl,shift]
 intro i hi _
 have h:i≠2:=fun he=>MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi (he.symm ▸ hz)
 fin_cases i<;>simp[fiber,bi,h,dYp,T,dXl,shift,dYi,dWN,add_comm] at *
theorem dXm{α b:K}(hz:MvPolynomial.degreeOf 2 F=1)
  (hd:X^s∣(dXn α b).pull 1 H F)(v:Bis (Param K)):
  (C X)^s∣dXk α b (bi K (axa 0 F))+(X+C X*v)*dXk α b (bi K (axa 1 F)):=by
 have hh:=_root_.map_dvd (project v) hd
 rw[_root_.map_pow,dYy,dYz] at hh
 have he:=dXX hz
 rw[sub_neg_eq_add] at he
 have he':=congrArg (fiber α b v) he
 rw[_root_.map_add,_root_.map_mul,dYq α b v (dYs ..),dYq α b v (dYs ..)] at he'
 have hx:fiber α b v (MvPolynomial.X 2)=X+C X*v:=by simp[fiber,dYp]
 rw[hx,add_comm] at he'
 rw[he'] at hh
 exact hh
end a6D.adI.Rational
end
end
section
noncomputable section
namespace a6D.adI.Rational
open Polynomial Finset
open scoped Classical Polynomial
variable{K E:Type} [Field K][Field E]
def dVD(φ:K[X] →+* E):Seeds K →+* Param E:=
 (ι E).comp (MvPolynomial.map (φ.comp Polynomial.C))
theorem dVE(φ:K[X] →+* E):Function.Injective (dVD φ):=
 (IsFractionRing.injective (Seeds E) (Param E)).comp
  (MvPolynomial.map_injective _ (φ.comp Polynomial.C).injective)
def dVH(φ:K[X] →+* E):Param K →+* Param E:=
 IsFractionRing.lift (dVE φ)
theorem dVI(φ:K[X] →+* E)(s:Seeds K):
  dVH φ (ι K s)=dVD φ s:=IsFractionRing.lift_algebraMap _ _
def dVx(φ:K[X] →+* E):(Param K)[X] →+* Param E:=
 Polynomial.eval₂RingHom (dVH φ) (ι E (MvPolynomial.C (φ X)))
def exchange(K:Type)[Field K]:
  (Seeds K)[X] →+* MvPolynomial (Fin 2) K[X]:=
 Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)
def dVJ(K:Type)[Field K]:
  MvPolynomial (Fin 2) K[X] →+* (Seeds K)[X]:=
 MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
  (fun i=>Polynomial.C (MvPolynomial.X i))
theorem dVC(K:Type)[Field K]:Function.Injective (exchange K):=by
 have h:(dVJ K).comp (exchange K)=RingHom.id ((Seeds K)[X]):=by
  apply Polynomial.ringHom_ext
  · have hc:(dVJ K).comp (MvPolynomial.map Polynomial.C) =
      Polynomial.C (R:=Seeds K):=by
     apply MvPolynomial.ringHom_ext
     · intro a
       simp[dVJ]
     intro i
     simp[dVJ]
    intro a
    rw[RingHom.comp_apply,RingHom.id_apply]
    rw[exchange,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
    exact DFunLike.congr_fun hc a
  simp[dVJ,exchange]
 have hi:Function.LeftInverse (dVJ K) (exchange K):=fun p=>DFunLike.congr_fun h p
 exact hi.injective
theorem dVy(φ:K[X] →+* E):
  (dVx φ).comp (Polynomial.mapRingHom (ι K)) =
   ((ι E).comp (MvPolynomial.map φ)).comp (exchange K):=by
 apply Polynomial.ringHom_ext
 · intro s
   simp[dVx,exchange,dVI,dVD,MvPolynomial.map_map]
 simp[dVx,exchange]
theorem dVF(f:(Param K)[X]):
  ∃(g:(Seeds K)[X]) (v:Seeds K),ι K v≠0 ∧
   g.map (ι K)=C (ι K v)*f:=by
 obtain⟨v,hv⟩:=IsLocalization.exist_integer_multiples
  (nonZeroDivisors (Seeds K)) f.support f.coeff
 choose! d hd using hv
 let g:= ∑i∈f.support,Polynomial.monomial i (d i)
 have hn:ι K v.val≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors v.property
 refine⟨g,v.val,hn,?_⟩
 have he (i:ℕ) (hi:i∈f.support):ι K (d i)=ι K v.val*f.coeff i:=by
  simpa only[ι,Algebra.smul_def] using hd i hi
 ext n
 unfold g
 rw[coeff_map,coeff_C_mul,finsetSum_coeff]
 by_cases h:n∈f.support
 · rw[Finset.sum_eq_single_of_mem n h,coeff_monomial,Finsupp.single_eq_same,he n h]
   intro i _ hn'
   simp[coeff_monomial,hn',Ne.symm hn']
 rw[notMem_support_iff.mp h,mul_zero,Finset.sum_eq_zero,map_zero]
 intro i hi
 have hne:i≠n:=fun h'=>h (h' ▸ hi)
 simp[coeff_monomial,hne,Ne.symm hne]
theorem dVz(φ:K[X] →+* E)(hφ:Function.Injective φ):
  Function.Injective (dVx φ):=by
 have hi:Function.Injective ((dVx φ).comp (Polynomial.mapRingHom (ι K))):=by
  rw[dVy]
  exact((IsFractionRing.injective (Seeds E) (Param E)).comp
   (MvPolynomial.map_injective _ hφ)).comp (dVC K)
 apply(injective_iff_map_eq_zero _).mpr
 intro f hf
 obtain⟨g,v,hv,hg⟩:=dVF f
 have h₀:g=0:=by
  apply hi
  rw[RingHom.comp_apply,Polynomial.coe_mapRingHom,hg,_root_.map_mul,hf,mul_zero,map_zero]
 rw[h₀,Polynomial.map_zero] at hg
 exact(mul_eq_zero.mp hg.symm).resolve_left (C_ne_zero.mpr hv)
@[simp] theorem dVv (i:Fin 5):bi E (MvPolynomial.X i)=T E i:=
 MvPolynomial.eval₂Hom_X' ..
@[simp] theorem dVu (a:E):bi E (MvPolynomial.C a)=C (C (ι E (MvPolynomial.C a))):=
 MvPolynomial.eval₂Hom_C ..
theorem dVA(φ:K[X] →+* E):
  (bi E).comp (transfer φ) =
   (mapRingHom (mapRingHom (dVx φ))).comp (dVG K):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[transfer,place,dVG,put,dVx,dVI,dVD]
 intro i
 fin_cases i<;>simp[transfer,place,dVG,put,T,dVx,dVI,dVD]
theorem dVw(φ:K[X] →+* E){f:dTU K}(hz:MvPolynomial.degreeOf 2 f=1):
  bi E (transfer φ f)=C ((bi K (axa 1 f)).map (dVx φ))*X +
   C ((bi K (axa 0 f)).map (dVx φ)):=by
 have h:=DFunLike.congr_fun (dVA φ) f
 rw[RingHom.comp_apply,RingHom.comp_apply,dVB hz] at h
 simpa only[coe_mapRingHom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
  Polynomial.map_X] using h
end a6D.adI.Rational
end
end
section
namespace a6D.adI
open Finset
namespace Rows
def line(e M m l:ℕ):=
 ∑v∈range (min m l+1),(M-order e m l v)
def tail(u b:ℕ):= ∑v∈range (u+1),(u-2*v-b)
private theorem positive(u b:ℕ):
  (∑v∈range (u+1),(b+u-2*v))=(u+1)*b+tail u b:=by
 have refl: ∑v∈range (u+1),(2*v-(b+u))=tail u b:=by
  unfold tail
  rw[←sum_range_reflect (fun v=>2*v-(b+u))]
  exact sum_congr rfl fun v hv=>by have:=mem_range.mp hv;omega
 have lin: ∑v∈range (u+1),2*v=(u+1)*u:=by
  clear refl
  induction u with
  | zero=>simp
  | succ u ih=>rw[sum_range_succ,ih];ring
 have eqn:(∑v∈range (u+1),(b+u-2*v)) + ∑v∈range (u+1),2*v =
   (∑_v∈range (u+1),(b+u)) + ∑v∈range (u+1),(2*v-(b+u)):=by
  rw[←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun v _=>by omega
 rw[refl,lin,sum_const,card_range,Nat.nsmul_eq_mul,Nat.mul_add] at eqn
 omega
theorem aij{e:ℕ}(he:0<e)(j m l:ℕ):
  line e (e*j) m l=(min m l+1)*(e*(j-l))+tail (min m l) (e*((j-l)+(l-j))):=by
 have lm:min m l≤e*l:=(min_le_right m l).trans (Nat.le_mul_of_pos_left _ he)
 unfold line order
 rw[Nat.mul_add e,Nat.mul_sub e j l,Nat.mul_sub e l j]
 by_cases hj:l≤j
 · have hb:e*l≤e*j:=Nat.mul_le_mul_left _ hj
   rw[Nat.sub_eq_zero_of_le hb,add_zero,←positive]
   exact sum_congr rfl fun v _=>by omega
 · have hb:e*j≤e*l:=Nat.mul_le_mul_left _ (by omega)
   rw[Nat.sub_eq_zero_of_le hb,mul_zero,zero_add,zero_add]
   unfold tail
   exact sum_congr rfl fun v _=>by omega
/-- Rank lost by scaling distance to the centre row by e. -/
def am5(e u d:ℕ):=e*tail u d-tail u (e*d)
theorem dTz{e:ℕ}(he:0<e)(u d:ℕ):
  tail u (e*d)+am5 e u d=e*tail u d:=by
 have h:tail u (e*d)≤e*tail u d:=by
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ he)
  have:=Nat.le_mul_of_pos_left d he
  exact sum_le_sum fun v _=>by omega
 exact Nat.add_sub_of_le h
theorem dTA{e:ℕ}(he:0<e){u w:ℕ}(h:u≤w)(d:ℕ):
  am5 e u d≤am5 e w d:=by
 suffices e*tail u d+tail w (e*d)≤e*tail w d+tail u (e*d) by
  have h1:=dTz he u d
  have h2:=dTz he w d
  omega
 have fill (b:ℕ):tail u b= ∑v∈range (w+1),(u-2*v-b):=by
  refine sum_subset (range_mono (by omega)) fun v _ hv=> ?_
  simp only[mem_range] at hv
  omega
 rw[fill,fill]
 unfold tail
 rw[mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_le_sum fun v _=> ?_
 have ed:d≤e*d:=Nat.le_mul_of_pos_left d he
 have hm:(u-2*v-d)≤(w-2*v-d):=by omega
 have hmf:=Nat.mul_le_mul_left e hm
 have hc:=Nat.le_mul_of_pos_left ((w-2*v-d)-(u-2*v-d)) he
 rw[Nat.mul_sub] at hc
 omega
theorem bjt{e:ℕ}(he:0<e){u d:ℕ}(h:u≤d):
  am5 e u d=0:=by
 have h0:tail u d=0:=sum_eq_zero fun v _=>by omega
 simp[am5,h0]
def ajE(e j m:ℕ):=
 ∑l∈range (j+m),am5 e (min m l) ((j-l)+(l-j))
theorem dTJ{e:ℕ}(he:0<e)(j m:ℕ):
  rank e (e*j) m= ∑l∈range (j+m),line e (e*j) m l:=by
 have h:=Nat.le_mul_of_pos_left j he
 symm
 refine sum_subset (range_mono (show j+m≤e*j+m by omega)) fun l _ hl=> ?_
 simp only[mem_range] at hl
 have hl':e*j+e*m≤e*l:=by rw[←Nat.mul_add];exact Nat.mul_le_mul_left _ (by omega)
 have hm:=Nat.le_mul_of_pos_left m he
 unfold line order
 exact sum_eq_zero fun v _=>by omega
theorem scale{e:ℕ}(he:0<e)(j m:ℕ):
  rank e (e*j) m+ajE e j m=e*rank 1 j m:=by
 rw[dTJ he]
 change _=e * ∑l∈range (j+m),line 1 j m l
 unfold ajE
 rw[mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun l _=> ?_
 have h:=aij (e:=1) (by decide) j m l
 simp only[one_mul] at h
 rw[aij he,h,add_assoc,dTz he,mul_add,mul_left_comm]
theorem dTB{e:ℕ}(he:0<e){j k m b:ℕ}(hj:j≤k)(hm:m≤b):
  ajE e j m≤ajE e k b:=by
 let f:=fun l=>am5 e (min b l) ((k-l)+(l-k))
 calc
  _≤ ∑l∈range (j+m),f (k-j+l):=by
   apply sum_le_sum
   intro l hl
   have h:(j-l)+(l-j)=(k-(k-j+l))+(k-j+l-k):=by omega
   rw[h]
   exact dTA he (by omega) _
  _≤ ∑l∈range (k-j+(j+m)),f l:=by
   rw[sum_range_add f (k-j) (j+m)]
   omega
  _≤_:=sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _=>Nat.zero_le _)
theorem dTC{e:ℕ}(he:0<e){j m:ℕ}(hj:2*m≤j):
  ajE e (j+1) m=ajE e j m:=by
 unfold ajE
 rw[show j+1+m=j+m+1 by omega,sum_range_succ']
 have h0:am5 e (min m 0) (j+1-0+(0-(j+1)))=0:=bjt he (by omega)
 rw[h0,add_zero]
 exact sum_congr rfl fun l _=>by
  rw[show j+1-(l+1)+(l+1-(j+1))=j-l+(l-j) by omega]
  by_cases h:m≤l
  · rw[min_eq_left h,min_eq_left (show m≤l+1 by omega)]
  rw[bjt he (show min m (l+1)≤j-l+(l-j) by omega),
    bjt he (show min m l≤j-l+(l-j) by omega)]
theorem dTE{e:ℕ}(he:0<e){M P:ℕ}(m:ℕ)(h:M≤P):
  rank e M m= ∑l∈range (P+m),line e M m l:=by
 refine sum_subset (range_mono (show M+m≤P+m by omega)) fun l _ hl=> ?_
 simp only[mem_range] at hl
 have hh:=Nat.le_mul_of_pos_left l he
 unfold order
 exact sum_eq_zero fun v _=>by omega
theorem rank_mono{e:ℕ}(he:0<e){M P:ℕ}(m:ℕ)(h:M≤P):
  rank e M m≤rank e P m:=by
 rw[dTE he m h]
 exact sum_le_sum fun _ _=>sum_le_sum fun _ _=>Nat.sub_le_sub_right h _
theorem convex{e:ℕ}(he:0<e)(M m:ℕ):
  rank e M m+e*rank e M m≤rank e (M+e) m+e*rank e (M-1) m:=by
 rw[dTE he m (show M≤M+e by omega),dTE he m (show M-1≤M+e by omega)]
 change _≤(∑l∈range (M+e+m),line e (M+e) m l)+_
 rw[mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_le_sum fun l _=> ?_
 unfold line
 rw[mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_le_sum fun v _=> ?_
 by_cases h:M≤order e m l v
 · simp[Nat.sub_eq_zero_of_le h]
 rw[show M+e-order e m l v=M-order e m l v+e by omega,
   show M-order e m l v=M-1-order e m l v+1 by omega]
 exact le_of_eq (by ring)
theorem blc{e:ℕ}(he:0<e){j m:ℕ}(hj:2*m≤j):
  rank e (e*j) m+rank 1 j m≤rank e (e*j-1) m+rank 1 (j+1) m:=by
 have hop:=scale he (j+1) m
 rw[dTC he hj,Nat.mul_add,Nat.mul_one] at hop
 have lhs:=scale he j m
 have h:=convex he (e*j) m
 apply Nat.le_of_mul_le_mul_left _ he
 rw[Nat.mul_add,Nat.mul_add]
 omega
end Rows
open Rows
/-- Discount the local graph multiples inside a block of multiplicity e.
    One additional order may be lost only when the entire Z coefficient vanishes. -/
theorem dTI{e j k m b A B s c:ℕ}
  (he:0<e)(hk:k≤j)(hm:b≤ m)(hwide:2*b≤k)
  (hab:B≤A)(hc:c≤1)(hs:e*k≤ s+c):
  rank e (e*j) m*A+e*rank 1 k b*B+c*rank 1 k b*B ≤
   e*rank 1 j m*A+rank e s b*B+c*rank 1 (k+1) b*B:=by
 have hmain:rank e (e*k) b+c*rank 1 k b≤rank e s b+c*rank 1 (k+1) b:=by
  rcases Nat.eq_zero_or_pos c with h|h
  · subst c
    simp only[zero_mul,add_zero]
    exact rank_mono he b (by omega)
  have hc':c=1:=by omega
  subst c
  simp only[one_mul]
  exact(blc he hwide).trans (Nat.add_le_add_right (rank_mono he b (by omega)) _)
 have hprice:=Nat.mul_le_mul_right B hmain
 rw[Nat.add_mul,Nat.add_mul] at hprice
 have hbar:=Nat.mul_le_mul (dTB he hk hm) hab
 have h1:=congrArg (· * A) (scale he j m)
 have h2:=congrArg (· * B) (scale he k b)
 simp only[Nat.add_mul] at h1 h2
 omega
end a6D.adI
namespace a6D.adI
open Finset
def tri(u:ℕ):=u*(u+1)/2
private theorem dTR{u j:ℕ}(hu:u≤j):
  ∑l∈range j,(u-l)=tri u:=by
 have ht: ∑l∈range u,(u-l)=tri u:=by
  clear hu
  induction u with
  | zero=>simp[tri]
  | succ u ih=>
   rw[sum_range_succ']
   simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
   unfold tri
   rw[show(u+1)*(u+1+1)=u*(u+1)+2*(u+1) by ring]
   omega
 refine Eq.trans ?_ ht
 exact(sum_subset (range_mono hu) fun l _ hl=>by
  simp only[mem_range] at hl;omega).symm
private def entry(j m v l:ℕ):=
 if v≤l then j-order 1 m l v else 0
private theorem dTP(j m l:ℕ):
  (∑v∈range (min m l+1),(j-order 1 m l v)) =
   ∑v∈range (m+1),entry j m v l:=by
 refine Eq.trans (b:=∑v∈range (min m l+1),entry j m v l) ?_ ?_
 · exact sum_congr rfl fun v hv=>by
    have:=mem_range.mp hv
    rw[entry,if_pos (show v≤l by omega)]
 refine sum_subset (range_mono (by omega)) fun v hv hlo=> ?_
 simp only[mem_range] at hv hlo
 rw[entry,if_neg (by omega)]
private theorem dTx{v m:ℕ}(j:ℕ)(hv:v≤ m):
  (∑l∈range (j+m),entry j m v l)=(m-v)*(j-2*v)+tri (j-2*v):=by
 rw[add_comm j m,sum_range_add]
 have ht: ∑l∈range m,entry j m v l=(m-v)*(j-2*v):=by
  have eq0: ∑l∈range v,entry j m v l=0:=
   sum_eq_zero fun l hl=>by rw[entry,if_neg (not_le.mpr (mem_range.mp hl))]
  have eq1:(∑l∈range (m-v),entry j m v (v+l)) =
    ∑_l∈range (m-v),(j-2*v):=by
   exact sum_congr rfl fun l hl=>by
    have:=mem_range.mp hl
    rw[entry,if_pos (by omega),order,one_mul,min_eq_right (by omega)]
    omega
  have eqn:=sum_range_add (entry j m v) v (m-v)
  rw[Nat.add_sub_of_le hv,eq0,eq1,zero_add,sum_const,card_range,Nat.nsmul_eq_mul] at eqn
  exact eqn
 rw[ht]
 apply congrArg (fun x:ℕ=>(m-v)*(j-2*v)+x)
 refine Eq.trans ?_ (dTR (show j-2*v≤j by omega))
 exact sum_congr rfl fun l _=>by
  rw[entry,if_pos (by omega),order,one_mul,min_eq_left (by omega)]
  omega
theorem rank_one(j m:ℕ):
  rank 1 j m= ∑v∈range (m+1),((m-v)*(j-2*v)+tri (j-2*v)):=by
 unfold rank
 simp_rw [dTP]
 rw[sum_comm]
 exact sum_congr rfl fun v hv=>dTx j (Nat.le_of_lt_succ (mem_range.mp hv))
theorem test:rank 1 91 33=103802:=by
 rw[rank_one]
 decide+kernel
end a6D.adI
namespace a6D.adI
open Finset
def size(m d:ℕ):= ∑i∈range (d+1),(min m i+1)
def mass(m d:ℕ):= ∑i∈range (d+1),((min m i+1)*i)
def volume(k U m:ℕ):= ∑i∈range (U/k+1),((min m i+1)*(U+1-k*i))
theorem dTS(k U m:ℕ):
  volume k U m+mass m (U/k)*k=size m (U/k)*(U+1):=by
 unfold volume size mass
 rw[sum_mul,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 have hm:k*i≤U:=le_trans (Nat.mul_le_mul_left k
  (Nat.le_of_lt_succ (mem_range.mp hi))) (by rw[mul_comm];exact Nat.div_mul_le_self _ _)
 rw[Nat.mul_assoc (min m i+1) i k,mul_comm i k,←Nat.mul_add,
   Nat.sub_add_cancel (show k*i≤U+1 by omega)]
theorem dTQ:(size 33 124,mass 33 124)=(3689,257516):=by decide+kernel
end a6D.adI
namespace a6D.adI
open Finset
/-- Compare actual seed degrees with their respective upper bounds,
    after accounting for the common graph multiples on both sides. -/
theorem enlarge{A B a b r s z L J D G W C:ℕ}
  (hw:J≤W)(ha:a≤r)(hb:b≤ s)
  (hc:L+J*((A-r)*(B-s))+D*(A*(B+z)) <
   G+W*((A-r)*(B-s))+C*((A-r)+(B-s))):
  L+J*((A-a)*(B-b))+D*((A-a)*(B-b+z)) <
   G+W*((A-a)*(B-b))+C*((A-a)+(B-b)):=by
 have hm:=Nat.mul_le_mul_left (W-J)
  (Nat.mul_le_mul (show A-r≤A-a by omega) (show B-s≤B-b by omega))
 rw[Nat.sub_mul W J,Nat.sub_mul W J] at hm
 have hm1:=Nat.mul_le_mul_right ((A-r)*(B-s)) hw
 have hm2:=Nat.mul_le_mul_right ((A-a)*(B-b)) hw
 have hp:=Nat.mul_le_mul_left D
  (Nat.mul_le_mul (show A-a≤A by omega) (show B-b+z≤B+z by omega))
 have hq:=Nat.mul_le_mul_left C (show A-r+(B-s)≤A-a+(B-b) by omega)
 omega
def aK5(h E G J S A B a b g d r w t p v c:ℕ):=
  262144*r*A*B+h*p*((A+g)*B+(B+g)*A) +
   (J+t*S)*((A-a)*(B-b))+E*c*((A-a)*(B-b+d)) <
  G*A*B+(262144*w+2*h*v)*((A-a)*(B-b))+h*v*d*((A-a)+(B-b))
namespace Q5
theorem awu(s:ℕ)(hs:s≤6):
  101332≤rank 1 (91-s) 32+2376*s:=by
 have hx:s=0 ∨
  s=1 ∨
  s=2 ∨
  s=3 ∨
  s=4 ∨
  s=5 ∨
  s=6:=by omega
 rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>rw[rank_one]<;>decide+kernel
theorem a9o:
  rank 1 91 33=103802∧rank 1 122 33=199189 ∧
  rank 1 117 32=177463∧rank 1 118 32=180829:=by
 simp only[rank_one]
 decide+kernel
theorem a6o{h x:ℕ}(hl:968≤h)(hu:h≤1336)(hx:x≤470000):
  let k:=(131071+h)
  let U:=(16223115+244*h)
  let V:=U+34-5*k
  volume k U 33+257516*k=3689*(U+1) ∧
  volume k (V-x) 32+3375*x+230164*k≤3432*(V+1):=by
 intro k U V
 have hk:0<k:=by unfold k;omega
 constructor
 · have h1:124≤U/k:=(Nat.le_div_iff_mul_le hk).mpr (by unfold U k;omega)
   have h2:U/k<125:=(Nat.div_lt_iff_lt_mul hk).mpr (by unfold U k;omega)
   have h:=dTS k U 33
   rw[show U/k=124 by omega,
     show mass 33 124=257516 by decide+kernel,
     show size 33 124=3689 by decide+kernel] at h
   exact h
 have h1:116≤(V-x)/k:=(Nat.le_div_iff_mul_le hk).mpr (by unfold V U k;omega)
 have h2:(V-x)/k<120:=(Nat.div_lt_iff_lt_mul hk).mpr (by unfold V U k;omega)
 have h:=dTS k (V-x) 32
 have hh:(V-x)/k=116∨(V-x)/k=117∨(V-x)/k=118∨(V-x)/k=119:=by omega
 rcases hh with he|he|he|he
 · rw[he,show mass 32 116=218482 by decide+kernel,
     show size 32 116=3333 by decide+kernel] at h
   unfold V U k at *
   omega
 · rw[he,show mass 32 117=222343 by decide+kernel,
     show size 32 117=3366 by decide+kernel] at h
   unfold V U k at *
   omega
 · rw[he,show mass 32 118=226237 by decide+kernel,
     show size 32 118=3399 by decide+kernel] at h
   unfold V U k at *
   omega
 · rw[he,show mass 32 119=230164 by decide+kernel,
     show size 32 119=3432 by decide+kernel] at h
   unfold V U k at *
   omega
theorem dTO{h x E S a b:ℕ}
  (hl:968≤h)(hu:h≤1336)(he:E≤2*h)
  (ha:a≤11000)(hb:b≤16)(hs:50*S+71*E≤50*(2*262144+3*(131071+h)+800)+71*x)
  (ht:S≤6*262144):
  let k:=(131071+h)
  let U:=(16223115+244*h)
  let V:=U+34-5*k
  aK5 h E (volume k U 33) (volume k (V-min x 470000) 32) S
   1065353216 12123 a b 157 151 103802 101332 2376 199189 177463 3366:=by
 intro k U V
 have hG:=a6o hl hu (min_le_right x 470000)
 dsimp only at hG
 unfold aK5
 unfold V U k
 apply enlarge (r:=11000) (s:=16) _ ha hb
 all_goals omega
theorem dTw{a b:ℕ}(ha:a≤11000)(hb:b≤80):
  1065353215+33*a<2130706433 ∧
  2305*(1065353215+33*a+2130706433*(12122+33*b))+256+2130706433*2900*b <
   730*100000000000000:=by omega
theorem dTM{h x E S a b:ℕ}
  (hl:968≤h)(hu:h≤1336)(he:E≤2*h)
  (ha:a≤11000)(hb:b≤100)(hs:50*S+71*E≤50*(2*262144+3*(131071+h)+800)+71*x)
  (ht:S≤6*262144):
  let k:=(131071+h)
  let U:=(16223115+244*h)
  let V:=U+34-5*k
  aK5 h E (volume k U 33) (volume k (V-min x 470000) 32) S
   1065353216 16528 a b 157 151 103802 101332 2376 199189 177463 3366:=by
 intro k U V
 have hG:=a6o hl hu (min_le_right x 470000)
 dsimp only at hG
 unfold aK5
 unfold V U k
 apply enlarge (r:=11000) (s:=100) _ ha hb
 all_goals omega
theorem dTu{a b:ℕ}(ha:a≤11000)(hb:b≤100):
  1065353215+33*a<2130706433 ∧
  2305*(1065353215+33*a+2130706433*(16527+33*b))+256+2130706433*2900*b <
   980*100000000000000:=by omega
end Q5
namespace Q6
theorem awu(s:ℕ)(hs:s≤7):
  228748≤rank 1 (112-s) 52+4346*s:=by
 have hx:s=0 ∨
  s=1 ∨
  s=2 ∨
  s=3 ∨
  s=4 ∨
  s=5 ∨
  s=6 ∨
  s=7:=by omega
 rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>rw[rank_one]<;>decide+kernel
theorem a9o:
  rank 1 112 53=232479∧rank 1 150 53=447939 ∧
  rank 1 144 52=403118∧rank 1 145 52=409425:=by
 simp only[rank_one]
 decide+kernel
theorem a6o{h x:ℕ}(hl:968≤h)(hu:h≤1336)(hx:x≤530000):
  let k:=(131071+h)
  let U:=(19966911+300*h)
  let V:=U+54-6*k
  volume k U 53+611370*k=6885*(U+1) ∧
  volume k (V-x) 52+6310*x+553108*k≤6466*(V+1):=by
 intro k U V
 have hk:0<k:=by unfold k;omega
 constructor
 · have h1:153≤U/k:=(Nat.le_div_iff_mul_le hk).mpr (by unfold U k;omega)
   have h2:U/k<154:=(Nat.div_lt_iff_lt_mul hk).mpr (by unfold U k;omega)
   have h:=dTS k U 53
   rw[show U/k=153 by omega,
     show mass 53 153=611370 by decide+kernel,
     show size 53 153=6885 by decide+kernel] at h
   exact h
 have h1:143≤(V-x)/k:=(Nat.le_div_iff_mul_le hk).mpr (by unfold V U k;omega)
 have h2:(V-x)/k<148:=(Nat.div_lt_iff_lt_mul hk).mpr (by unfold V U k;omega)
 have h:=dTS k (V-x) 52
 have hh:(V-x)/k=143∨(V-x)/k=144∨(V-x)/k=145∨(V-x)/k=146∨(V-x)/k=147:=by omega
 rcases hh with he|he|he|he|he
 · rw[he,show mass 52 143=522262 by decide+kernel,
     show size 52 143=6254 by decide+kernel] at h
   unfold V U k at *
   omega
 · rw[he,show mass 52 144=529894 by decide+kernel,
     show size 52 144=6307 by decide+kernel] at h
   unfold V U k at *
   omega
 · rw[he,show mass 52 145=537579 by decide+kernel,
     show size 52 145=6360 by decide+kernel] at h
   unfold V U k at *
   omega
 · rw[he,show mass 52 146=545317 by decide+kernel,
     show size 52 146=6413 by decide+kernel] at h
   unfold V U k at *
   omega
 · rw[he,show mass 52 147=553108 by decide+kernel,
     show size 52 147=6466 by decide+kernel] at h
   unfold V U k at *
   omega
theorem dTN{h x E S a b:ℕ}
  (hl:1017≤h)(hu:h≤1336)(he:E≤2*h)
  (ha:a≤11000)(hb:b≤24)(hs:20*S+29*E≤20*(3*262144+327700)+29*x)
  (ht:S≤7*262144):
  let k:=(131071+h)
  let U:=(19966911+300*h)
  let V:=U+54-6*k
  aK5 h E (volume k U 53) (volume k (V-min x 530000) 52) S
   1065353216 8175 a b 206 199 232479 228748 4346 447939 403118 6307:=by
 intro k U V
 have hG:=a6o (by omega) hu (min_le_right x 530000)
 dsimp only at hG
 unfold aK5
 unfold V U k
 apply enlarge (r:=11000) (s:=24) _ ha hb
 all_goals omega
theorem dTv{a b:ℕ}(ha:a≤11000)(hb:b≤24):
  1065353215+53*a<2130706433 ∧
  3763*(1065353215+53*a+2130706433*(8174+53*b))+418+2130706433*5000*b <
   760*100000000000000:=by omega
end Q6
end a6D.adI
namespace a6D.adI
open Finset
variable{ι:Type*}{m n j k q e u c a b h r w t p v g d E L M X S A B G J:ℕ}
theorem dTF(z:Finset ι)(s agx:ι→ℕ)
  (hN:z.card=262144)(hS: ∑i∈z,s i=S)
  (ht:∀i∈z,w≤rank 1 (M-s i) m+t*s i)
  (hw:∀i∈z,agx i+rank 1 (M-s i) m*B=r*A):
  (∑i∈z,agx i)+262144*w*B≤262144*r*A+t*S*B:=by
 have aux (i:ι) (hi:i∈z):agx i+w*B≤r*A+t*s i*B:=by
  have hp:=Nat.mul_le_mul_right B (ht i hi)
  rw[Nat.add_mul] at hp
  have hc:=hw i hi
  omega
 have htot:=sum_le_sum aux
 rw[sum_add_distrib,sum_add_distrib,sum_const,sum_const,←sum_mul,
   ←mul_sum,hS,hN,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
   ←Nat.mul_assoc,←Nat.mul_assoc] at htot
 exact htot
theorem dTG{s agx:ℕ}
  (he:0<e)(hj:j=k+q)(hw:2*m≤k)
  (hn:m≤n)(hab:B≤A)(hu:u≤1)
  (hs:s≤e*q+u)
  (hp:rank 1 j n=p)(hv:rank 1 k m=v)(hc:rank 1 (k+1) m=v+c)
  (hr:agx+rank e (e*j-s) m*B=rank e (e*j) n*A):
  agx+e*v*B≤e*p*A+u*c*B:=by
 have hsum:e*j=e*k+e*q:=by rw[hj,Nat.mul_add]
 have hx:=dTI (j:=j) (s:=e*j-s) he (by omega:k≤j) hn hw hab hu (by omega)
 rw[←hr,hp,hv,hc,Nat.mul_add u,Nat.add_mul] at hx
 omega
theorem dTH(z:Finset ι)(mult flag agx:ι→ℕ)
  (hh: ∑i∈z,mult i=h)(hf: ∑i∈z,flag i=E)
  (hs:∀i∈z,agx i+mult i*v*B≤ mult i*p*A+flag i*c*B):
  (∑i∈z,agx i)+h*v*B≤h*p*A+E*c*B:=by
 have htot:=sum_le_sum hs
 simp only[sum_add_distrib,←sum_mul,hh,hf] at htot
 exact htot
theorem amB{E₁ E₂ X₁ X₂:ℕ}
  (hb:B-b≤A-a)(he:E₁+E₂=E)
  (hC:aK5 h E G J S A B a b g d r w t p v c)
  (hX:X+262144*w*((A-a)*(B-b))≤262144*r*(A*B)+t*S*((A-a)*(B-b)))
  (hY:X₁+h*v*((A-a+d)*(B-b))≤h*p*((A+g)*B)+E₁*c*((A-a+d)*(B-b)))
  (hZ:X₂+h*v*((A-a)*(B-b+d))≤h*p*((B+g)*A)+E₂*c*((A-a)*(B-b+d))):
  X+X₁+X₂+J*((A-a)*(B-b))<G*A*B:=by
 have hm:(A-a+d)*(B-b)≤(A-a)*(B-b+d):=by
  rw[add_mul,mul_add,mul_comm d]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
 have heq:E*c*((A-a)*(B-b+d)) =
   E₁*c*((A-a)*(B-b+d))+E₂*c*((A-a)*(B-b+d)):=by rw[←he];ring
 have he1:=Nat.mul_le_mul_left (E₁*c) hm
 have hwhole:(262144*w+2*h*v)*((A-a)*(B-b))+h*v*d*((A-a)+(B-b)) =
   262144*w*((A-a)*(B-b))+h*v*((A-a+d)*(B-b))+h*v*((A-a)*(B-b+d)):=by ring
 have hstart:262144*r*A*B+h*p*((A+g)*B+(B+g)*A) =
   262144*r*(A*B)+h*p*((A+g)*B)+h*p*((B+g)*A):=by ring
 unfold aK5 at hC
 rw[hstart,heq,add_assoc (G*A*B),hwhole,add_mul J] at hC
 omega
end a6D.adI
namespace a6D.adI
open Finset
variable{h x E S:ℕ}
theorem dTT(k m:ℕ){u v:ℕ}(h:u≤v):
  volume k u m≤volume k v m:=by
 unfold volume
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
  (range_mono (Nat.add_le_add_right (Nat.div_le_div_right h) 1)) (fun _ _ _=>Nat.zero_le _))
 exact sum_le_sum fun i _=>Nat.mul_le_mul_left _ (by omega)
theorem Q5.pure(hl:968≤h)(hu:h≤1336)(he:E≤2*h)
  (ht:S≤6*262144)
  (hx:4*S≤4*262144+15*(131071+h)+7*x):
  50*S+71*E≤50*(2*262144+3*(131071+h)+800)+71*x:=by omega
theorem Q6.pure(hl:968≤h)(hu:h≤1336)(he:E≤2*h)
  (ht:S≤7*262144)
  (hx:5*S≤5*262144+24*(131071+h)+9*x):
  20*S+29*E≤20*(3*262144+327700)+29*x:=by omega
end a6D.adI
namespace a6D.adI.Q5
open Finset
theorem dTy{h x:ℕ}(hl:1004≤h)(hu:h≤1126)(hx:x≤470000):
  let k:=(131071+h)
  let U:=(16227483+244*h)
  let V:=U+34-5*k
  volume k U 33+257516*k=3689*(U+1) ∧
  volume k (V-x) 32+3375*x+230164*k≤3432*(V+1):=by
 intro k U V
 have hk:0<k:=by unfold k;omega
 constructor
 · have h1:124≤U/k:=(Nat.le_div_iff_mul_le hk).mpr (by unfold U k;omega)
   have h2:U/k<125:=(Nat.div_lt_iff_lt_mul hk).mpr (by unfold U k;omega)
   have h:=dTS k U 33
   rw[show U/k=124 by omega,
     show mass 33 124=257516 by decide+kernel,
     show size 33 124=3689 by decide+kernel] at h
   exact h
 have h1:116≤(V-x)/k:=(Nat.le_div_iff_mul_le hk).mpr (by unfold V U k;omega)
 have h2:(V-x)/k<120:=(Nat.div_lt_iff_lt_mul hk).mpr (by unfold V U k;omega)
 have h:=dTS k (V-x) 32
 have hh:(V-x)/k=116∨(V-x)/k=117∨(V-x)/k=118∨(V-x)/k=119:=by omega
 rcases hh with he|he|he|he
 · rw[he,show mass 32 116=218482 by decide+kernel,
     show size 32 116=3333 by decide+kernel] at h
   unfold V U k at *
   omega
 · rw[he,show mass 32 117=222343 by decide+kernel,
     show size 32 117=3366 by decide+kernel] at h
   unfold V U k at *
   omega
 · rw[he,show mass 32 118=226237 by decide+kernel,
     show size 32 118=3399 by decide+kernel] at h
   unfold V U k at *
   omega
 · rw[he,show mass 32 119=230164 by decide+kernel,
     show size 32 119=3432 by decide+kernel] at h
   unfold V U k at *
   omega
theorem dTL{h x E S a b:ℕ}
  (hl:1004≤h)(hu:h≤1126)(he:E≤2*h)
  (ha:a≤11000)(hb:b≤80)(hs:50*S+71*E≤50*(2*262144+3*(131071+h)+1018)+71*x)
  (ht:S≤6*262144):
  let k:=(131071+h)
  let U:=(16227483+244*h)
  let V:=U+34-5*k
  aK5 h E (volume k U 33) (volume k (V-min x 470000) 32) S
   1065353216 12123 a b 157 151 103802 101332 2376 199189 177463 3366:=by
 intro k U V
 have hG:=dTy hl hu (min_le_right x 470000)
 dsimp only at hG
 unfold aK5
 unfold V U k
 apply enlarge (r:=11000) (s:=80) _ ha hb
 all_goals omega
theorem dTK{h x E S a b:ℕ}
  (hl:1004≤h)(hu:h≤1126)(he:E≤2*h)
  (ha:a≤11000)(hb:b≤100)(hs:50*S+71*E≤50*(2*262144+3*(131071+h)+1018)+71*x)
  (ht:S≤6*262144):
  let k:=(131071+h)
  let U:=(16227483+244*h)
  let V:=U+34-5*k
  aK5 h E (volume k U 33) (volume k (V-min x 470000) 32) S
   1065353216 16528 a b 157 151 103802 101332 2376 199189 177463 3366:=by
 intro k U V
 have hG:=dTy hl hu (min_le_right x 470000)
 dsimp only at hG
 unfold aK5
 unfold V U k
 apply enlarge (r:=11000) (s:=100) _ ha hb
 all_goals omega
theorem dTD{h x E S:ℕ}(hu:h≤1126)(he:E≤2*h)
  (hs:S+E≤2*262144+3*(131071+h)+x):
  50*S+71*E≤50*(2*262144+3*(131071+h)+1018)+71*x:=by omega
end a6D.adI.Q5
end
section
noncomputable section
namespace a6D.adI
open Polynomial Finset
open scoped Classical Polynomial
variable{e c d H q:ℕ}{K:Type} [Field K]{R:Type} [CommRing R]
structure Chart(K:Type) [Field K] where
 beta:K
 c:ℕ
 d:ℕ
 N₀:K[X]
 N₁:K[X]
 D₀:K[X]
 D₁:K[X]
namespace Chart
variable(p:Chart K)
def lift(x:K)(g:K[X]):Space K:=(taylor x g).map MvPolynomial.C
def bind(P Q:K[X]):=lift p.beta P+seed K p.c p.d*lift p.beta Q
def center:Center K:=
 ⟨lift p.beta X,p.bind p.N₀ p.N₁,p.bind p.D₀ p.D₁,
  p.bind p.N₀.derivative p.N₁.derivative*p.bind p.D₀ p.D₁ -
   p.bind p.N₀ p.N₁*p.bind p.D₀.derivative p.D₁.derivative⟩
def N(s t:K):=p.N₀+C (s^p.c*t^p.d)*p.N₁
def D(s t:K):=p.D₀+C (s^p.c*t^p.d)*p.D₁
theorem dY6(x:K)(g:K[X])(e:ℕ):
  Bounded e 0 0 0 (lift x g):=by
 unfold lift
 generalize taylor x g=v
 induction v using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[Polynomial.map_add];exact hP.add hQ
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]
  have h:=(dT6 a e).mul ((dT3 K e).pow n)
  rw[show algebraMap K (Space K) a=C (MvPolynomial.C a) by rfl] at h
  simpa only[mul_zero,zero_add] using h
theorem dYK(P Q:K[X])(e:ℕ):
  Bounded e 0 p.c p.d (p.bind P Q):=by
 exact((dY6 _ _ _).mono le_rfl (Nat.zero_le _) (Nat.zero_le _)).add
  ((dT7 _ _ _ _).mul (dY6 _ _ _))
theorem fits(e:ℕ):p.center.ajh e p.c p.d:=by
 refine⟨dY6 _ _ _,p.dYK _ _ _,p.dYK _ _ _,?_⟩
 rw[two_mul,two_mul]
 exact Submodule.sub_mem _ ((p.dYK _ _ _).mul (p.dYK _ _ _))
  ((p.dYK _ _ _).mul (p.dYK _ _ _))
theorem dYS(φ:K[X] →+* R)(u v:R)(s t x:K)(g:K[X]):
  dUn φ u v s t (lift x g)=φ (taylor x g):=by
 have h:(dUn φ u v s t).comp (Polynomial.mapRingHom MvPolynomial.C)=φ:=by
  apply Polynomial.ringHom_ext
  · intro w
    simp[dUn]
  simp
 exact RingHom.congr_fun h _
theorem dYR(φ:K[X] →+* R)(u v:R)(s t:K)(P Q:K[X]):
  dUn φ u v s t (p.bind P Q) =
   φ (taylor p.beta (P+C (s^p.c*t^p.d)*Q)):=by
 simp[bind,dYS,taylor_mul]
theorem time (φ : K[X] →+* R) (u v : R) (s t : K) :
    dUn φ u v s t p.center.x = φ (X+C p.beta) := by
  simp only [center,dYS,taylor_X]
theorem first(φ:K[X] →+* R)(u v:R)(s t:K):
  dUn φ u v s t p.center.N=φ (taylor p.beta (p.N s t)):=
 p.dYR _ _ _ _ _ _ _
theorem den(φ:K[X] →+* R)(u v:R)(s t:K):
  dUn φ u v s t p.center.D=φ (taylor p.beta (p.D s t)):=
 p.dYR _ _ _ _ _ _ _
theorem wronskian(φ:K[X] →+* R)(u v:R)(s t:K):
  dUn φ u v s t p.center.W =
   φ (taylor p.beta ((p.N s t).derivative*p.D s t-p.N s t*(p.D s t).derivative)):=by
 simp only[center,map_sub,map_mul,dYR,N,D,derivative_add,derivative_C_mul,derivative_mul,derivative_C,zero_mul,mul_zero,zero_add,add_zero,taylor_mul]
theorem values(s t:K)(M:ℕ):
  dTW p.center p.beta s t (p.N s t) (p.D s t) M:=
 ⟨fun u v=>p.time _ u v _ _,fun u v=>p.first _ u v _ _,
  fun u v=>p.den _ u v _ _,fun u v=>p.wronskian _ u v _ _⟩
def frame(s t:K):Polar.Frame K:=
 ⟨X+C p.beta,taylor p.beta (p.N s t),taylor p.beta (p.D s t),
  taylor p.beta ((p.N s t).derivative*p.D s t-p.N s t*(p.D s t).derivative),s,t⟩
theorem fixed(s t:K):(p.frame s t).Fixed p.center:=
 ⟨fun v=>p.time C X v s t,fun v=>p.first C X v s t,
  fun v=>p.den C X v s t,fun v=>p.wronskian C X v s t⟩
theorem dry{s t:K}(h:(p.D s t).eval p.beta≠0):
  constantCoeff p.center.D≠0:=by
 intro hz
 have hh:=Polar.dXs ![0,0,s,t] p.center.D
 change Polar.atU 0 (Polar.test s t (Polar.cc 0) p.center.D)=_ at hh
 have hD:Polar.test s t (Polar.cc 0) p.center.D=C (taylor p.beta (p.D s t)):=
  p.den C X (Polar.cc 0) s t
 rw[hz,map_zero,hD,Polar.dXp,taylor_eval,zero_add] at hh
 exact h hh
theorem dZk:constantCoeff p.center.x=MvPolynomial.C p.beta:=by
 simp[center,lift,taylor_X]
end Chart
end a6D.adI
end
noncomputable section
namespace a6D.adI.Chart
open Polynomial
open scoped Classical Polynomial
variable{e q H k U m A B a b:ℕ}{K:Type} [Field K]{F:dTU K}
variable{p:Chart K}
structure dYF(p:Chart K) (F:dTU K) (e q H k U m A B a b:ℕ):Prop where
 prim:¬ MvPolynomial.X (0:Fin 5)-MvPolynomial.C p.beta∣F
 regular:(p.D 0 0).eval p.beta≠0
 he:0<e
 hc:(e:K)≠0
 hq:0<q
 floor:H≤U/k+m
 hA:a≤A
 hB:b≤B
 inside:Within H 1 a b F
 jet:∀i∈F.support,i 1+i 2≤q
theorem dY8{G:Space K}(n:ℕ)(h:¬ X^(n+1)∣G):
  ∃i,dUP G i:=by
 induction n with
 | zero=>exact⟨0,by simp,h⟩
 | succ n ih=>
  by_cases hd:X^(n+1)∣G
  · exact⟨n+1,hd,h⟩
  exact ih hd
namespace dYF
variable(h:dYF p F e q H k U m A B a b)
include h
theorem ready:Polar.dcu p.center F p.beta e H q:=
 ⟨p.dry h.regular,p.dZk,fun s t=>⟨p.frame s t,p.fixed s t,rfl,rfl⟩,
  h.hc,h.he,h.hq,fun i hi=>(h.inside i hi).1,h.jet,fun i hi=>(h.inside i hi).2.1⟩
variable[Infinite K]
theorem dYV:∃s,dUP (p.center.pull e H F) s:=by
 apply dY8 (e*q+1)
 intro hd
 have:=h.ready.order h.prim hd
 omega
def dY7:=h.dYV.choose
theorem dY9:h.dY7≤e*q+1:=
 h.ready.order h.prim h.dYV.choose_spec.1
theorem dWW
  (hf:¬ MvPolynomial.X (0:Fin 5)-MvPolynomial.C p.beta∣(F-Polar.an8 2 0 F)):
  h.dY7≤e*q:=
 h.ready.regular hf h.dYV.choose_spec.1
def node(M:ℕ):Node F H k U m A B a b:=
 ⟨e,M,p.c,p.d,h.dY7,p.center,h.he,p.fits _,h.dYV.choose_spec,
  Nat.add_le_add (Nat.mul_le_mul_right p.c h.floor) h.hA,
  Nat.add_le_add (Nat.mul_le_mul_right p.d h.floor) h.hB⟩
theorem akt(M:ℕ){s t:K}{g:K[X]}(hd:(p.D s t).eval p.beta≠0)
  (hy:(X-C p.beta)^e∣p.D s t*g-p.N s t):
  (h.node M).akt p.beta s t g:=
 ⟨h.hc,p.N s t,p.D s t,p.values s t M,hd,hy⟩
end dYF
end a6D.adI.Chart
end
noncomputable section
namespace a6D.adI.Chart
open Polynomial
open scoped Classical Polynomial
variable{e q H k U m A B a b:ℕ}{K:Type} [Field K]{F:dTU K}
variable{β r s t:K}{g h C₀ C₁ O:K[X]}{i:Fin 2}
def agv(β r:K):Chart K:=⟨β,0,0,C r,0,1,0⟩
def side(i:Fin 2)(s t:K):K:=if i=0 then s else t
def pole(β:K)(i:Fin 2)(C₀ C₁ O:K[X]):Chart K:=
 ⟨β,if i=0 then 1 else 0,if i=0 then 0 else 1,0,-O,C₀,C₁⟩
theorem dZc(β r:K):((agv β r).D 0 0).eval (agv β r).beta≠0:=by
 simp[D,agv]
theorem dZa[Infinite K](hd:(agv β r).dYF F 1 q H k U m A B a b)
  (M:ℕ)(hy:g.eval β=r):
  (hd.node M).akt β s t g:=by
 refine hd.akt M ?_ ?_
 · simp[D,agv]
 simp only[D,N,agv,pow_one,mul_zero,add_zero,one_mul]
 exact Polynomial.dvd_iff_isRoot.mpr (by simp[Polynomial.IsRoot,hy])
theorem dZd(β:K)(i:Fin 2)(C₀ C₁ O:K[X])(s t:K):
  (pole β i C₀ C₁ O).D s t=C₀+C (side i s t)*C₁:=by
 unfold D pole side
 split<;>simp
theorem dZf(β:K)(i:Fin 2)(C₀ C₁ O:K[X])(s t:K):
  (pole β i C₀ C₁ O).N s t= -(C (side i s t)*O):=by
 unfold N pole side
 split<;>simp
theorem dZh(hh:IsCoprime (O*C₀) h)(hb:h.eval β=0):
  ((pole β i C₀ C₁ O).D 0 0).eval (pole β i C₀ C₁ O).beta≠0:=by
 rw[dZd]
 have hz:side i (0:K) 0=0:=by simp[side]
 rw[hz,map_zero,zero_mul,add_zero]
 change C₀.eval β≠0
 intro hc
 obtain⟨u,v,hv⟩:=hh
 have ht:=congrArg (Polynomial.eval β) hv
 simp[hc,hb] at ht
theorem dZe[Infinite K](hd:(pole β i C₀ C₁ O).dYF F e q H k U m A B a b)
  (M:ℕ)(hb:h.eval β=0)(hp:(X-C β)^e∣h)
  (hc:IsCoprime (C₀+C (side i s t)*C₁) h)
  (hr:h∣(C₀+C (side i s t)*C₁)*g+C (side i s t)*O):
  (hd.node M).akt β s t g:=by
 refine hd.akt M ?_ ?_
 · rw[dZd]
   change (C₀+C (side i s t)*C₁).eval β≠0
   intro hz
   obtain⟨u,v,hv⟩:=hc
   have ht:=congrArg (Polynomial.eval β) hv
   rw[eval_add,eval_mul,eval_mul,hz,hb,eval_one] at ht
   simp at ht
 rw[dZd,dZf,sub_neg_eq_add]
 exact hp.trans hr
end a6D.adI.Chart
end
noncomputable section
namespace a6D.adI
open Finset Polynomial
open scoped Classical Polynomial
variable{K:Type} [Field K]{F:dTU K}
variable{e q H k U m A B a b M g d r p v c j:ℕ}
/-- Count just those roots where the whole Z part vanishes. -/
def dYT(F:dTU K)(β:K):=
 if MvPolynomial.X (0:Fin 5)-MvPolynomial.C β∣(F-Polar.an8 2 0 F) then 1 else 0
theorem dYU(F:dTU K)(β:K):dYT F β≤1:=by
 unfold dYT;split<;>omega
/-- The exact price identity is supplied by Node.price_eq. -/
def dYG(f:Node F H k U m A B a b→ℕ):Prop:=
 ∀n,f n+rank n.e (n.M-n.s) (m-1) *
  (((U/k+m)*n.c+A-(H*n.c+a))*((U/k+m)*n.d+B-(H*n.d+b))) =
   rank n.e n.M m*(((U/k+m)*n.c+A)*((U/k+m)*n.d+B))
variable[Infinite K]{x:Chart K}(u:x.dYF F e q H k U m A B a b)
variable{f:Node F H k U m A B a b→ℕ}
theorem Chart.dYF.control(u:x.dYF F e q H k U m A B a b):
  u.dY7≤e*q+dYT F x.beta:=by
 unfold dYT
 split
 · exact u.dY9
 · rw[add_zero];exact u.dWW ‹_›
theorem Chart.dYF.dZb(u:x.dYF F 1 q H k U m A B a b)
  (hx:x.c=0)(hy:x.d=0)(hf:dYG f)(hr:rank 1 M m=r):
  f (u.node M)+rank 1 (M-u.dY7) (m-1)*((A-a)*(B-b))=r*(A*B):=by
 have hh:=hf (u.node M)
 simp only[Chart.dYF.node,hx,hy,mul_zero,zero_add,hr] at hh ⊢
 exact hh
theorem Chart.dYF.dZg(u:x.dYF F e q H k U m A B a b)
  (hf:dYG f)(hg:U/k+m=g)(hd:g=H+d)
  (hj:j=(j-q)+q)(hw:2*(m-1)≤j-q)
  (hp:rank 1 j m=p)(hv:rank 1 (j-q) (m-1)=v)
  (hc:rank 1 (j-q+1) (m-1)=v+c):
  f (u.node (e*j))+e*v*((A-a+d*x.c)*(B-b+d*x.d)) ≤
   e*p*((A+g*x.c)*(B+g*x.d)) +
   dYT F x.beta*c*((A-a+d*x.c)*(B-b+d*x.d)):=by
 have ha:=u.hA
 have hb:=u.hB
 have ia:A+g*x.c-(H*x.c+a)=A-a+d*x.c:=by rw[hd,add_mul];omega
 have ib:B+g*x.d-(H*x.d+b)=B-b+d*x.d:=by rw[hd,add_mul];omega
 have hsize:(A-a+d*x.c)*(B-b+d*x.d)≤(A+g*x.c)*(B+g*x.d):=
  Nat.mul_le_mul (by omega) (by omega)
 refine dTG u.he hj hw (Nat.sub_le m 1) hsize (dYU F x.beta)
  u.control hp hv hc ?_
 have hh:=hf (u.node (e*j))
 simp only[Chart.dYF.node,hg,add_comm (g*x.c) A,add_comm (g*x.d) B,ia,ib] at hh
 exact hh
end a6D.adI
end
noncomputable section
namespace a6D.adI
open Polynomial Finset
open scoped Polynomial Classical
structure Side(K J:Type) [Field K] [Fintype J] (h:ℕ) where
 block:K[X]
 offset:K[X]
 constant:K[X]
 slope:K[X]
 det:IsCoprime (offset*constant) block
 β:J→K
 e:J→ℕ
 pos:∀t,0<e t
 cast:∀t,(e t:K)≠0
 factor:∀t,(X-C (β t))^(e t)∣block
 weight: ∑t,e t=h
structure Sites(K I J R:Type) [Field K] [Fintype I] [Fintype J] [Fintype R] (h:ℕ) where
 x:I→K
 r:I→K
 left:Side K J h
 right:Side K R h
 size:Fintype.card I=262144
 separate:Function.Injective (Sum.elim x (Sum.elim left.β right.β))
structure aj0{K:Type} [Field K] (F:dTU K) (q H k U m A B a b:ℕ):Prop where
 prim:∀β, ¬ MvPolynomial.X (0:Fin 5)-MvPolynomial.C β∣F
 hq:0<q
 floor:H≤U/k+m
 hA:a≤A
 hB:b≤B
 inside:Within H 1 a b F
 jet:∀i∈F.support,i 1+i 2≤q
variable{K I J R:Type} [Field K][Fintype I][Fintype J][Fintype R]
variable{F:dTU K}{q H k U m A B a b h:ℕ}
namespace Side
variable(w:Side K J h)
def center(i:Fin 2)(z:J):=
 Chart.pole (w.β z) i w.constant w.slope w.offset
theorem root(z:J):w.block.eval (w.β z)=0:=by
 have hx:X-C (w.β z)∣w.block:=(dvd_pow_self _ (w.pos z).ne').trans (w.factor z)
 exact dvd_iff_isRoot.mp hx
def marks(s:K)(g:K[X]):=
 IsCoprime (w.constant+C s*w.slope) w.block ∧
 w.block∣(w.constant+C s*w.slope)*g+C s*w.offset
theorem data(d:aj0 F q H k U m A B a b)(i:Fin 2)(z:J):
  (w.center i z).dYF F (w.e z) q H k U m A B a b:=
 ⟨d.prim _,Chart.dZh w.det (w.root z),w.pos z,w.cast z,d.hq,d.floor,
  d.hA,d.hB,d.inside,d.jet⟩
theorem hit[Infinite K](d:aj0 F q H k U m A B a b)(i:Fin 2)(z:J)(j:ℕ)
  {s t:K}{g:K[X]}(h:w.marks (Chart.side i s t) g):
  ((w.data d i z).node (w.e z*j)).akt (w.β z) s t g:=
 Chart.dZe (w.data d i z) _ (w.root z) (w.factor z) h.1 h.2
def dWK(F:dTU K):= ∑z,dYT F (w.β z)
theorem dWL(F:dTU K):w.dWK F≤h:=by
 exact(sum_le_sum (s:=univ) (f:=fun z=>dYT F (w.β z))
  (fun z _=>(dYU F _).trans (w.pos z))).trans w.weight.le
end Side
namespace Sites
variable(z:Sites K I J R h)
def dYJ:I ⊕ (J ⊕ R)→K:=Sum.elim z.x (Sum.elim z.left.β z.right.β)
def dWK(F:dTU K):=z.left.dWK F+z.right.dWK F
theorem dWL(F:dTU K):z.dWK F≤2*h:=by
 rw[two_mul];exact Nat.add_le_add (z.left.dWL F) (z.right.dWL F)
theorem data(d:aj0 F q H k U m A B a b)(i:I):
  (Chart.agv (z.x i) (z.r i)).dYF F 1 q H k U m A B a b:=
 ⟨d.prim _,Chart.dZc _ _,by decide,by simp,d.hq,d.floor,
  d.hA,d.hB,d.inside,d.jet⟩
variable[Infinite K](d:aj0 F q H k U m A B a b)
def adO(d:aj0 F q H k U m A B a b):=
 ∑i,(z.data d i).dY7
theorem dYL(d:aj0 F q H k U m A B a b):
  z.adO d≤(q+1)*262144:=by
 have hbound: ∑i,(z.data d i).dY7≤ ∑_:I,(q+1):=
  sum_le_sum fun i _=>by simpa only[one_mul] using (z.data d i).dY9
 simpa only[adO,sum_const,card_univ,z.size,Nat.nsmul_eq_mul,mul_comm 262144] using hbound
def nodes(d:aj0 F q H k U m A B a b)(M j:ℕ):
  I ⊕ (J ⊕ R)→Node F H k U m A B a b:=
 Sum.elim (fun i=>(z.data d i).node M)
  (Sum.elim (fun i=>(z.left.data d 0 i).node (z.left.e i*j))
       (fun i=>(z.right.data d 1 i).node (z.right.e i*j)))
def aAN(T:ℕ)(s t:K)(g:K[X]):=
 (∃u:Finset I,T≤u.card∧ ∀i∈u,g.eval (z.x i)=z.r i) ∧
 z.left.marks s g∧z.right.marks t g
theorem akt(d:aj0 F q H k U m A B a b)(M j:ℕ)
  {T:ℕ}{s t:K}{g:K[X]}(hgood:z.aAN T s t g)
  (hU:U<M*T+2*h*j):
  ∃u:Finset (I ⊕ (J ⊕ R)),Set.InjOn z.dYJ u ∧
   (∀i∈u,(z.nodes d M j i).akt (z.dYJ i) s t g) ∧
   U < ∑i∈u,(z.nodes d M j i).M:=by
 obtain⟨⟨u,hu,hphys⟩,hl,hr⟩:=hgood
 refine⟨u.disjSum (univ.disjSum univ),z.separate.injOn,?_,?_⟩
 · rintro (i|i|i) hi
   · exact Chart.dZa (z.data d i) M (hphys i (by simpa using hi))
   · exact z.left.hit d 0 i j (s:=s) (t:=t) hl
   · exact z.right.hit d 1 i j (s:=s) (t:=t) hr
 rw[sum_disjSum,sum_disjSum]
 simp only[nodes,Sum.elim_inl,Sum.elim_inr,Chart.dYF.node,sum_const,Nat.nsmul_eq_mul,
  ←sum_mul,z.left.weight,z.right.weight]
 have:=Nat.mul_le_mul_left M hu
 rw[mul_comm u.card]
 rw[two_mul,add_mul] at hU
 omega
end Sites
end a6D.adI
end
noncomputable section
namespace a6D.adI
open Polynomial Finset
open scoped Polynomial Classical
variable{K I J R:Type} [Field K][Fintype I][Fintype J][Fintype R]{h:ℕ}
abbrev dYH(P:K[X]):= ↥(P.roots.toFinset)
def Side.dYY(P C₀ C₁ O:K[X])(hP:P.Splits)(hd:P.natDegree=h)
  (ho:IsCoprime (O*C₀) P)
  (hn:∀n:ℕ,0<n→n≤h→(n:K)≠0):
  Side K (dYH P) h:=by
 have hlen:P.roots.card=h:=hP.natDegree_eq_card_roots.symm.trans hd
 have hp (t:dYH P):0<P.roots.count t.val:=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp t.property)
 refine⟨P,O,C₀,C₁,ho,Subtype.val,fun t=>P.roots.count t.val,hp,?_,?_,?_⟩
 · intro t
   exact hn _ (hp t) ((Multiset.count_le_card _ _).trans hlen.le)
 · intro t
   rw[Polynomial.count_roots]
   exact pow_rootMultiplicity_dvd P t.val
 rw[Finset.sum_coe_sort P.roots.toFinset (fun t=>P.roots.count t)]
 exact(Multiset.toFinset_sum_count_eq P.roots).trans hlen
theorem dZj{x:I→K}{y:J→K}(hx:Function.Injective x)
  (hy:Function.Injective y)(hn:∀i j,x i≠y j):
  Function.Injective (Sum.elim x y):=by
 rintro (i|i) (j|j) h
 · exact congrArg Sum.inl (hx h)
 · exact(hn i j h).elim
 · exact(hn j i h.symm).elim
 · exact congrArg Sum.inr (hy h)
theorem Side.distinct(L:Side K J h)(P:Side K R h)(hsep:IsCoprime L.block P.block)
  (i:J)(j:R):L.β i≠P.β j:=by
 intro h
 have hr:=P.root j
 rw[←h] at hr
 obtain⟨u,v,hv⟩:=hsep
 have he:=congrArg (Polynomial.eval (L.β i)) hv
 simp[L.root i,hr] at he
def Sites.dYZ(x r:I→K)(L:Side K J h)(P:Side K R h)
  (hi:Fintype.card I=262144)
  (hx:Function.Injective x)
  (hl:Function.Injective L.β)(hp:Function.Injective P.β)
  (hs:IsCoprime L.block P.block)
  (h₁:∀i,L.block.eval (x i)≠0)(h₂:∀i,P.block.eval (x i)≠0):
  Sites K I J R h:=by
 refine⟨x,r,L,P,hi,dZj hx (dZj hl hp (L.distinct P hs)) ?_⟩
 rintro i (j|j) he
 · apply h₁ i
   rw[he]
   exact L.root j
 · apply h₂ i
   rw[he]
   exact P.root j
end a6D.adI
end
noncomputable section
namespace a6D.adI.Sites
open Finset
open scoped Classical
variable{K I J R:Type} [Field K][Infinite K][Fintype I][Fintype J][Fintype R]
variable{F:dTU K}{q H k U m A B a b h:ℕ}
variable{g d r w t p v c G V j M:ℕ}
theorem aOF(z:Sites K I J R h)
  (u:aj0 F q H k U m A B a b)(f:Node F H k U m A B a b→ℕ)(hf:dYG f)
  (hb:B-b≤A-a)(hg:U/k+m=g)(hd:g=H+d)
  (hj:j=(j-q)+q)(hw:2*(m-1)≤j-q)
  (hr:rank 1 M m=r)(hp:rank 1 j m=p)
  (hv:rank 1 (j-q) (m-1)=v)(hc:rank 1 (j-q+1) (m-1)=v+c)
  (hs:∀s≤q+1,w≤rank 1 (M-s) (m-1)+t*s)
  (hC:aK5 h (z.dWK F) G V (z.adO u) A B a b g d r w t p v c):
  V*(A-a)*(B-b) + ∑i,f (z.nodes u M j i)<G*A*B:=by
 rw[Fintype.sum_sum_type,Fintype.sum_sum_type,add_comm (V*(A-a)*(B-b)),←add_assoc,
   mul_assoc V]
 refine amB hb (E₁:=z.left.dWK F) (E₂:=z.right.dWK F) rfl hC ?_ ?_ ?_
 · refine dTF univ (fun i=>(z.data u i).dY7)
    (fun i=>f ((z.data u i).node M)) ?_ rfl (m:=m-1) (M:=M) ?_ ?_
   · rw[card_univ,z.size]
   · intro i _
     exact hs _ (by simpa only[one_mul] using (z.data u i).dY9)
   exact fun i _=>(z.data u i).dZb rfl rfl hf hr
 · refine dTH univ z.left.e (fun i=>dYT F (z.left.β i))
    (fun i=>f ((z.left.data u 0 i).node (z.left.e i*j))) z.left.weight rfl ?_
   intro i _
   have h0:=(z.left.data u 0 i).dZg hf hg hd hj hw hp hv hc
   have h1:(z.left.center 0 i).c=1:=rfl
   have h2:(z.left.center 0 i).d=0:=rfl
   simp only[h1,h2,mul_one,mul_zero,add_zero] at h0
   exact h0
 · refine dTH univ z.right.e (fun i=>dYT F (z.right.β i))
    (fun i=>f ((z.right.data u 1 i).node (z.right.e i*j))) z.right.weight rfl ?_
   intro i _
   have h0:=(z.right.data u 1 i).dZg hf hg hd hj hw hp hv hc
   have h1:(z.right.center 1 i).c=0:=rfl
   have h2:(z.right.center 1 i).d=1:=rfl
   simp only[h1,h2,mul_one,mul_zero,add_zero] at h0
   rw[mul_comm A] at h0
   exact h0
end a6D.adI.Sites
end
noncomputable section
namespace a6D.adI
open Finset
open scoped Classical
variable{K I J R:Type} [Field K][Infinite K][Fintype I][Fintype J][Fintype R]
variable{F:dTU K}{q H k U m A B a b h x Y:ℕ}
def Sites.dYI(z:Sites K I J R h)
  (u:aj0 F q H k U m A B a b)(M j Y:ℕ):=
 ∀f:Node F H k U m A B a b→ℕ,dYG f →
  volume k (U-Y+m) (m-1)*(A-a)*(B-b) + ∑i,f (z.nodes u M j i)<volume k U m*A*B
namespace Q5
theorem dYX{h:ℕ}(hl:968≤h)(hu:h≤1336):(16223115+244*h)/(131071+h)=124:=by
 have hk:0<(131071+h):=by omega
 have h1:124≤(16223115+244*h)/(131071+h):=(Nat.le_div_iff_mul_le hk).mpr (by omega)
 have h2:(16223115+244*h)/(131071+h)<125:=(Nat.div_lt_iff_lt_mul hk).mpr (by omega)
 omega
theorem dYQ(z:Sites K I J R h)
  (u:aj0 F 5 6 (131071+h) (16223115+244*h) 33 1065353216 12123 a b)
  (hl:968≤h)(hu:h≤1336)(ha:a≤11000)(hb:b≤16)
  (hx:5*(131071+h)-1+x≤Y)
  (hs:50*z.adO u+71*z.dWK F≤50*(2*262144+3*(131071+h)+800)+71*x):
  z.dYI u 91 122 Y:=by
 intro f hf
 obtain⟨hr,hp,hv,hc⟩:=a9o
 have hU:(16223115+244*h)/(131071+h)+33=157:=by rw[dYX hl hu]
 have hC:=dTO hl hu (z.dWL F) ha hb hs (z.dYL u)
 dsimp only at hC
 have hz:=z.aOF u f hf (by omega) hU (by decide:157=6+151)
  (M:=91) (j:=122) (c:=3366) Dp Dp hr hp hv hc awu hC
 refine lt_of_le_of_lt ?_ hz
 apply Nat.add_le_add_right
 apply Nat.mul_le_mul_right
 apply Nat.mul_le_mul_right
 exact dTT _ _ (by omega)
end Q5
namespace Q5
end Q5
namespace Q6
theorem dYX{h:ℕ}(hl:968≤h)(hu:h≤1336):(19966911+300*h)/(131071+h)=153:=by
 have hk:0<(131071+h):=by omega
 have h1:153≤(19966911+300*h)/(131071+h):=(Nat.le_div_iff_mul_le hk).mpr (by omega)
 have h2:(19966911+300*h)/(131071+h)<154:=(Nat.div_lt_iff_lt_mul hk).mpr (by omega)
 omega
theorem dYP(z:Sites K I J R h)
  (u:aj0 F 6 7 (131071+h) (19966911+300*h) 53 1065353216 8175 a b)
  (hl:1017≤h)(hu:h≤1336)(ha:a≤11000)(hb:b≤24)
  (hx:6*(131071+h)-1+x≤Y)
  (hs:20*z.adO u+29*z.dWK F≤20*(3*262144+327700)+29*x):
  z.dYI u 112 150 Y:=by
 intro f hf
 obtain⟨hr,hp,hv,hc⟩:=a9o
 have hU:(19966911+300*h)/(131071+h)+53=206:=by rw[dYX (by omega) hu]
 have hC:=dTN hl hu (z.dWL F) ha hb hs (z.dYL u)
 dsimp only at hC
 have hz:=z.aOF u f hf (by omega) hU (by decide:206=7+199)
  (M:=112) (j:=150) (c:=6307) Dp Dp hr hp hv hc awu hC
 refine lt_of_le_of_lt ?_ hz
 apply Nat.add_le_add_right
 apply Nat.mul_le_mul_right
 apply Nat.mul_le_mul_right
 exact dTT _ _ (by omega)
end Q6
end a6D.adI
end
noncomputable section
namespace a6D.adI
open Finset MvPolynomial
open scoped Classical
variable{K I J R E τ:Type} [Field K][Infinite K][Field E][Fintype I][Fintype J][Fintype R]
variable{F:dTU K}{q H k U m A B a b h M j p T:ℕ}
theorem aj0.of_prime(hF:Prime F)(hz:degreeOf 2 F=1)
  (hq:F.support.sup a6D.adI.jet=q+1)(ha:degreeOf 3 F≤A)(hb:degreeOf 4 F≤B)
  (hv:q+2≤U/k+m):
  aj0 F (q+1) (q+2) k U m A B (degreeOf 3 F) (degreeOf 4 F):=by
 refine⟨horizontal hF hz,Nat.succ_pos _,hv,ha,hb,(dX5 hz hq.le le_rfl le_rfl).1,?_⟩
 exact fun i hi=>(Finset.le_sup (f:=a6D.adI.jet) hi).trans hq.le
theorem Sites.dZi(z:Sites K I J R h)
  (u:aj0 F (q+1) (q+2) k U m A B (degreeOf 3 F) (degreeOf 4 F))
  (hF:Prime F)(hz:degreeOf 2 F=1)(hq:F.support.sup a6D.adI.jet=q+1)
  (hp:z.dYI u M j (altitude k F))
  (hk:0<k)(hm:0<m)(hA:0<A)(hB:0<B)
  (amP:A-1+m*degreeOf 3 F<p)
  (φ:Polynomial K →+* E)(hφ:Function.Injective φ)
  (Δ:Finset τ)(g:τ→ Polynomial K)(s:τ→K)
  (hg:∀t∈Δ,(g t).natDegree≤k)
  (hon:∀t∈Δ,sample (g t) (s t) (s t^p) F=0)
  (akt:∀t∈Δ,z.aAN T (s t) (s t^p) (g t))(hU:U<M*T+2*h*j)
  {w:ℚ}(hquote:Quote Δ (fun t=> ![φ (Polynomial.C (s t)),φ (g t)]) w)(hw:0≤w)
  (hmax:w*(↑(U/k+m*q))≤1/50):
  Δ.card≤(9*(U/k+m*q)+1)*(A-1+m*degreeOf 3 F+p*(B-1+m*degreeOf 4 F))+(U/k+m*q):=by
 obtain⟨hw',he,hP,hQ,hne⟩:=dX5 hz hq.le (le_refl (degreeOf 3 F)) (le_refl (degreeOf 4 F))
 have hprice:=hp (fun n=>n.agx) (fun n=>n.a5c hw' hm)
 apply hquote.agx hw hmax
 exact curve (z.nodes u M j) φ hφ hk hm hA hB hF hz he hP hQ hne hw' hprice
  amP Δ g s z.dYJ hg hon (fun t ht=>z.akt u M j (akt t ht) hU)
def Sites.dWt(z:Sites K I J R h)(F:dTU K)(H:ℕ)(r:I→ℕ):=
 ∀i,dUP ((Chart.agv (z.x i) (z.r i)).center.pull 1 H F) (r i)
theorem Sites.dY5(z:Sites K I J R h)(u:aj0 F q H k U m A B a b):
  z.dWt F H (fun i=>(z.data u i).dY7):=
 fun i=>(z.data u i).dYV.choose_spec
end a6D.adI
end
noncomputable section
namespace a6D.adI
open Finset MvPolynomial
open scoped Classical
variable{K I J R E τ:Type} [Field K][Infinite K][Field E][Fintype I][Fintype J][Fintype R]
variable{F:dTU K}{h x:ℕ}
namespace Q5
theorem dY4(z:Sites K I J R h)
  (hl:968≤h)(hu:h≤1336)(hF:Prime F)
  (hz:degreeOf 2 F=1)(hq:F.support.sup jet=5)
  (ha:degreeOf 3 F≤11000)(hb:degreeOf 4 F≤16)
  (hx:5*(131071+h)-1+x≤altitude (131071+h) F)
  (hs:∀r:I→ℕ,z.dWt F 6 r→50*(∑i,r i)+71*z.dWK F≤50*(2*262144+3*(131071+h)+800)+71*x)
  (φ:Polynomial K →+* E)(hφ:Function.Injective φ)
  (Δ:Finset τ)(g:τ→ Polynomial K)(s:τ→K)
  (hg:∀t∈Δ,(g t).natDegree≤(131071+h))
  (hon:∀t∈Δ,sample (g t) (s t) (s t^2130706433) F=0)
  (akt:∀t∈Δ,z.aAN 178276 (s t) (s t^2130706433) (g t))
  {w:ℚ}(hquote:Quote Δ (fun t=> ![φ (Polynomial.C (s t)),φ (g t)]) w)
  (hw:0≤w)(hmax:w*256≤1/50):
  Δ.card+2130706433*2900*degreeOf 4 F<730*100000000000000:=by
 have hh:=dYX hl hu
 have u:=aj0.of_prime (q:=4) (A:=1065353216) (B:=12123)
  (k:=(131071+h)) (U:=(16223115+244*h)) (m:=33) hF hz hq (by omega) (by omega) (by omega)
 have ad3:=dYQ z u hl hu ha hb hx (hs _ (z.dY5 u))
 obtain⟨hwide,hfee⟩:=dTw ha (hb.trans Dp)
 have hh':(16223115+244*h)/(131071+h)+33*4=256:=by omega
 have hc:=z.dZi (q:=4) u hF hz hq ad3 (by omega) Dp
  Dp Dp hwide φ hφ Δ g s hg hon akt (by omega)
  hquote hw (by rw[hh'];norm_num;exact hmax)
 rw[hh'] at hc
 omega
end Q5
namespace Q5
end Q5
namespace Q6
theorem dY3(z:Sites K I J R h)
  (hl:1017≤h)(hu:h≤1336)(hF:Prime F)
  (hz:degreeOf 2 F=1)(hq:F.support.sup jet=6)
  (ha:degreeOf 3 F≤11000)(hb:degreeOf 4 F≤24)
  (hx:6*(131071+h)-1+x≤altitude (131071+h) F)
  (hs:∀r:I→ℕ,z.dWt F 7 r→20*(∑i,r i)+29*z.dWK F≤20*(3*262144+327700)+29*x)
  (φ:Polynomial K →+* E)(hφ:Function.Injective φ)
  (Δ:Finset τ)(g:τ→ Polynomial K)(s:τ→K)
  (hg:∀t∈Δ,(g t).natDegree≤(131071+h))
  (hon:∀t∈Δ,sample (g t) (s t) (s t^2130706433) F=0)
  (akt:∀t∈Δ,z.aAN 178276 (s t) (s t^2130706433) (g t))
  {w:ℚ}(hquote:Quote Δ (fun t=> ![φ (Polynomial.C (s t)),φ (g t)]) w)
  (hw:0≤w)(hmax:w*418≤1/50):
  Δ.card+2130706433*5000*degreeOf 4 F<760*100000000000000:=by
 have hh:=dYX (by omega) hu
 have u:=aj0.of_prime (q:=5) (A:=1065353216) (B:=8175)
  (k:=(131071+h)) (U:=(19966911+300*h)) (m:=53) hF hz hq (by omega) (by omega) (by omega)
 have ad3:=dYP z u hl hu ha hb hx (hs _ (z.dY5 u))
 obtain⟨hwide,hfee⟩:=dTv ha hb
 have hh':(19966911+300*h)/(131071+h)+53*5=418:=by omega
 have hc:=z.dZi (q:=5) u hF hz hq ad3 (by omega) Dp
  Dp Dp hwide φ hφ Δ g s hg hon akt (by omega)
  hquote hw (by rw[hh'];norm_num;exact hmax)
 rw[hh'] at hc
 omega
end Q6
end a6D.adI
end
end
section
noncomputable section
namespace a6D.adI
open Polynomial Finset
open scoped Classical Polynomial
variable{K I J R:Type} [Field K][Fintype I][Fintype J][Fintype R]
variable{F:dTU K}{h H q:ℕ}{s:I→ℕ}{z:Sites K I J R h}
theorem Chart.dXo(β r:K):
  (Chart.agv β r).center=Rational.dXn β r:=by
 simp[Chart.agv,Chart.center,Chart.bind,Chart.lift,Rational.dXn,taylor_X]
theorem Sites.dWt.rows(ho:z.dWt F H s)
  (hz:MvPolynomial.degreeOf 2 F=1)(i:I)(v:Polar.R (Rational.Param K)):
  Polar.t _^(s i)∣Polar.sample 1
   (Rational.shift (z.x i) (z.r i) (Rational.bi K (axa 0 F)))
   (Rational.shift (z.x i) (z.r i) (Rational.bi K (axa 1 F))) v:=by
 have hd:=(ho i).1
 rw[Chart.dXo] at hd
 simpa only[Polar.sample,Polar.t,Polar.dXk,Nat.sub_self,pow_zero,one_mul,pow_one,
  Rational.dXl] using Rational.dXm hz hd v
theorem Sites.dWt.upper[Infinite K](ho:z.dWt F (q+1) s)
  (hz:MvPolynomial.degreeOf 2 F=1)(hF:Prime F)
  (hq:F.support.sup jet=q)(i:I):s i≤q+1:=by
 have hjet:∀j∈F.support,j 1+j 2≤q:=
  fun _ hj=>(le_sup (f:=jet) hj).trans hq.le
 have hpos:0<q:=by
  have h:MvPolynomial.degreeOf 2 F≤q:=MvPolynomial.degreeOf_le_iff.mpr <|
   fun j hj=>(Nat.le_add_left _ _).trans (hjet j hj)
  omega
 have hwhole:Within (q+1) 1 (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F) F:=by
  intro j hj
  have hz':=(MvPolynomial.monomial_le_degreeOf 2 hj).trans hz.le
  have:=hjet j hj
  exact⟨by omega,hz',MvPolynomial.monomial_le_degreeOf 3 hj,
   MvPolynomial.monomial_le_degreeOf 4 hj⟩
 have d:aj0 F q (q+1) 1 (q+1) 0 (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F)
   (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F):=
  ⟨horizontal hF hz,hpos,by simp,le_rfl,le_rfl,hwhole,hjet⟩
 have e:=z.data d i
 simpa only[one_mul] using e.ready.order e.prim (ho i).1
end a6D.adI
end
end
