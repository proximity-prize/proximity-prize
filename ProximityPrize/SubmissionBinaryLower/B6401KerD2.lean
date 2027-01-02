import ProximityPrize.SubmissionBinaryLower.WeightedDegree67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace ukp
open Polynomial ubi ubw umb NQ
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
section GlobalBounds
variable {F:Type*} [Field F]
lemma u8C(x0 y0:F)(f:BiPoly F)(g m:ℕ)
  (o:f.natDegree=g)(v:ave x0 y0 f m):
  (X-C x0)^(m-g)∣f.leadingCoeff:=by
 have d:(tU x0 y0 f).coeff g=f.leadingCoeff.comp (C x0+X):=by
  unfold tU
  have b:(f.map (Polynomial.compRingHom (C x0+X))).natDegree<=g:=
   Polynomial.natDegree_map_le.trans (le_of_eq o)
  have c:∀ (p:BiPoly F)(n:ℕ),p.natDegree<=n ->
    (p.comp (C (C y0)+X)).coeff n=p.coeff n:=by
   intro p n w
   conv_lhs=>rw[p.as_sum_range' (n+1) (by omega)]
   rw[Polynomial.sum_comp,udi]
   rw[Finset.sum_eq_single n]
   ·rw[monomial_comp,coeff_C_mul,add_comm,add_pow,udi,Finset.sum_eq_single n]
    ·simp[coeff_X_pow,Nat.choose_self]
    ·intro l z j
     have:X^l*(C (C y0):BiPoly F)^(n-l)*(Nat.choose n l:BiPoly F)=
       C (C (y0^(n-l)*(Nat.choose n l:F)))*X^l:=by
      simp only[map_mul,map_pow,map_natCast];ring
     rw[this,coeff_C_mul_X_pow,if_neg j.symm]
    ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
   ·intro k t j
    have u:k<n:=by have:=Finset.mem_range.mp t;omega
    rw[monomial_comp,coeff_C_mul]
    have r:((C (C y0)+X:BiPoly F)^k).natDegree<=k:=by
     refine Polynomial.natDegree_pow_le.trans ?_
     have:(C (C y0)+X:BiPoly F).natDegree<=1:=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
     nlinarith only[this]
    rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=(C (C y0)+X:BiPoly F)^k) (by omega),mul_zero]
   ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
  rw[c _ g b,Polynomial.coeff_map,Polynomial.leadingCoeff,o];rfl
 have e:X^(m-g)∣f.leadingCoeff.comp (C x0+X):=by
  rw[<- d,X_pow_dvd_iff];intro i y;exact v i g (by omega)
 rcases e with ⟨q,x⟩
 refine⟨q.comp (X-C x0), ?_⟩
 have a:=congrArg (fun p:Polynomial F=>p.comp (X-C x0)) x
 simp only[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
  Polynomial.mul_comp,Polynomial.pow_comp] at a
 have s:C x0+(X-C x0)=X:=by ring
 rw[s,Polynomial.comp_X] at a
 exact a
lemma bW3(x0:F)(p:Polynomial F)(m:ℕ)
  (h:X^m∣p.comp (C x0+X)):(X-C x0)^m∣p:=by
 rcases h with ⟨q,b⟩
 refine⟨q.comp (X-C x0), ?_⟩
 have a:=congrArg (fun r:Polynomial F=>r.comp (X-C x0)) b
 simp only[Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.C_comp,Polynomial.X_comp,
  Polynomial.mul_comp,Polynomial.pow_comp] at a
 rw[show C x0+(X-C x0)=X by ring,Polynomial.comp_X] at a
 exact a
lemma urX(wY h W_g a dg:ℕ)(f g:BiPoly F)
  (v:wdegBi wY f<=h)(w:wdegBi wY g<=W_g)
  (A:f.natDegree<=a)(B:g.natDegree<=dg):
  (Polynomial.resultant f g a dg).natDegree<=dg*h+a*W_g-a*dg*wY:=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _=> ?_
 rw[Units.smul_def,zsmul_eq_mul]
 refine(Polynomial.natDegree_mul_le).trans ?_
 have s:((↑(Equiv.Perm.sign σ):ℤ):Polynomial F).natDegree=0:=by
  rw[<- Polynomial.C_eq_intCast];exact Polynomial.natDegree_C _
 rw[s,zero_add]
 by_cases d:∃ j:Fin (a+dg),Polynomial.sylvester f g a dg (σ j) j=0
 ·obtain⟨j,hj⟩:=d
  rw[Finset.prod_eq_zero (f:=fun i=>Polynomial.sylvester f g a dg (σ i) i) (Finset.mem_univ j) hj,
   Polynomial.natDegree_zero];exact Nat.zero_le _
 ·push Not at d
  let n:Fin a->ℕ:=fun b=>(σ (Fin.castAdd dg b)).val-b.val
  let m:Fin dg->ℕ:=fun r=>(σ (Fin.natAdd a r)).val-r.val
  have c:
   (∀ b:Fin a,b.val<=(σ (Fin.castAdd dg b)).val /\
    (σ (Fin.castAdd dg b)).val<=b.val+dg /\
    Polynomial.sylvester f g a dg (σ (Fin.castAdd dg b)) (Fin.castAdd dg b)=g.coeff (n b)) /\
   (∀ r:Fin dg,r.val<=(σ (Fin.natAdd a r)).val /\
    (σ (Fin.natAdd a r)).val<=r.val+a /\
    Polynomial.sylvester f g a dg (σ (Fin.natAdd a r)) (Fin.natAdd a r)=f.coeff (m r)):=by
   constructor
   ·intro b;have e:=d (Fin.castAdd dg b)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at e ⊢
    split_ifs at e ⊢ with t; · exact⟨t.1,t.2,rfl⟩
    ·exact absurd rfl e
   ·intro r;have e:=d (Fin.natAdd a r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at e ⊢
    split_ifs at e ⊢ with t; · exact⟨t.1,t.2,rfl⟩
    ·exact absurd rfl e
  have u:(∑ r:Fin dg,m r)+(∑ b:Fin a,n b)=a*dg:=by
   have l: ∑ k:Fin (a+dg),(σ k).val= ∑ k:Fin (a+dg),k.val:=
    Equiv.sum_comp σ (fun k:Fin (a+dg)=>k.val)
   rw[Fin.sum_univ_add,Fin.sum_univ_add] at l
   have G:(∑ b:Fin a,n b)+(∑ b:Fin a,b.val)= ∑ b:Fin a,(σ (Fin.castAdd dg b)).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro b _
    have:=(c.1 b).1;dsimp[n];omega
   have E:(∑ r:Fin dg,m r)+(∑ r:Fin dg,r.val)= ∑ r:Fin dg,(σ (Fin.natAdd a r)).val:=by
    rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r _
    have:=(c.2 r).1;dsimp[m];omega
   have z: ∑ r:Fin dg,(Fin.natAdd a r).val=dg*a + ∑ r:Fin dg,r.val:=by
    simp only[Fin.val_natAdd,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,smul_eq_mul]
   have x:dg*a=a*dg:=mul_comm dg a
   simp only[Fin.val_castAdd] at l
   omega
  have p:∀ b:Fin a,(g.coeff (n b)).natDegree+n b*wY<=W_g:=fun b=>by
   have e:g.coeff (n b)≠0:=by rw[<- (c.1 b).2.2];exact d (Fin.castAdd dg b)
   have q:=Polynomial.leadingCoeff_ne_zero.mpr e
   exact(uoe wY W_g g).mp w (n b) _ q
  have o:∀ r:Fin dg,(f.coeff (m r)).natDegree+m r*wY<=h:=fun r=>by
   have e:f.coeff (m r)≠0:=by rw[<- (c.2 r).2.2];exact d (Fin.natAdd a r)
   have q:=Polynomial.leadingCoeff_ne_zero.mpr e
   exact(uoe wY h f).mp v (m r) _ q
  refine(Polynomial.natDegree_prod_le _ _).trans ?_
  rw[Fin.sum_univ_add]
  have C:(∑ b:Fin a,(Polynomial.sylvester f g a dg (σ (Fin.castAdd dg b)) (Fin.castAdd dg b)).natDegree) +
    (∑ b:Fin a,n b)*wY<=a*W_g:=by
   rw[Finset.sum_mul,<- Finset.sum_add_distrib]
   calc
    ∑ b:Fin a,((Polynomial.sylvester f g a dg (σ (Fin.castAdd dg b)) (Fin.castAdd dg b)).natDegree+n b*wY)
     <= ∑ _:Fin a,W_g:=Finset.sum_le_sum fun b _=>by rw[(c.1 b).2.2];exact p b
    _=a*W_g:=by simp
  have D:(∑ r:Fin dg,(Polynomial.sylvester f g a dg (σ (Fin.natAdd a r)) (Fin.natAdd a r)).natDegree) +
    (∑ r:Fin dg,m r)*wY<=dg*h:=by
   rw[Finset.sum_mul,<- Finset.sum_add_distrib]
   calc
    ∑ r:Fin dg,((Polynomial.sylvester f g a dg (σ (Fin.natAdd a r)) (Fin.natAdd a r)).natDegree+m r*wY)
     <= ∑ _:Fin dg,h:=Finset.sum_le_sum fun r _=>by rw[(c.2 r).2.2];exact o r
    _=dg*h:=by simp
  have y:(∑ r:Fin dg,m r)*wY+(∑ b:Fin a,n b)*wY=a*dg*wY:=by
   rw[<- add_mul,u]
  omega
lemma uxL{ι:Type*} [DecidableEq ι](x:ι ↪ F)(S:Finset ι)
  (R:Polynomial F)(f:R≠0)(m:ι->ℕ)
  (c:∀ i∈S,(X-C (x i))^m i∣R):
  ∑ i∈S,m i<=R.natDegree:=by
 have a:(∏ i∈S,(X-C (x i))^m i)∣R:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ d
   apply IsCoprime.pow
   have e:x j-x i≠0:=sub_ne_zero.mpr (fun h=>d (x.injective h.symm))
   refine⟨C (x j-x i)⁻¹,-C (x j-x i)⁻¹, ?_⟩
   calc
    C (x j-x i)⁻¹*(X-C (x i)) + -C (x j-x i)⁻¹*(X-C (x j))
     = C (x j-x i)⁻¹*C (x j-x i):=by rw[map_sub];ring
    _=1:=by rw[<- map_mul,inv_mul_cancel₀ e,map_one]
  ·exact c
 have b:(∏ i∈S,(X-C (x i))^m i).natDegree= ∑ i∈S,m i:=by
  rw[Polynomial.natDegree_prod _ _ (fun i _=>pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
  simp[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C]
 rw[<- b]
 exact Polynomial.natDegree_le_of_dvd a f
lemma u8v{ι:Type*} [DecidableEq ι](x:ι ↪ F)(Az:Finset ι)
  (wY b:ℕ)(h:BiPoly F)(P:Polynomial F)(m:ι->ℕ)
  (t:P.natDegree<=wY)(g:wdegBi wY h<=b)
  (l:h.eval P≠0)
  (w:∀ i∈Az,ave (x i) (P.eval (x i)) h (m i)):
  ∑ i∈Az,m i<=b:=by
 have e:∀ i∈Az,(X-C (x i))^m i∣h.eval P:=by
  intro i u
  apply bW3 (x i) (h.eval P) (m i)
  set Q:Polynomial F:=P.comp (C (x i)+X)-C (P.eval (x i))
  have k:X∣Q:=by
   rw[Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,
    Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_X,add_zero,sub_self]
  have a:(h.eval P).comp (C (x i)+X)=(tU (x i) (P.eval (x i)) h).eval Q:=by
   unfold tU
   rw[Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X]
   have c:C (P.eval (x i))+Q=P.comp (C (x i)+X):=by dsimp[Q];ring
   rw[c]
   exact(Polynomial.eval_map_apply (f:=Polynomial.compRingHom (C (x i)+X)) (x:=P) (p:=h)).symm
  rw[a,Polynomial.eval_eq_sum_range]
  apply Finset.dvd_sum;intro j _
  have q:X^(m i-j)∣(tU (x i) (P.eval (x i)) h).coeff j:=by
   simpa only[one_mul] using (u6K (x i) (P.eval (x i)) h (m i)).mp (w i u) j
  have r:X^j∣Q^j:=pow_dvd_pow_of_dvd k j
  have s:X^((m i-j)+j)∣(tU (x i) (P.eval (x i)) h).coeff j*Q^j:=by
   rw[pow_add];exact mul_dvd_mul q r
  exact(pow_dvd_pow X (by omega:m i<=(m i-j)+j)).trans s
 have d:(h.eval P).natDegree<=b:=by
  rw[Polynomial.eval_eq_sum_range]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _=> ?_
  by_cases o:h.coeff j=0
  ·simp[o]
  ·refine Polynomial.natDegree_mul_le.trans ?_
   have n:=Polynomial.leadingCoeff_ne_zero.mpr o
   have v:=(uoe wY b h).mp g j _ n
   have y:(P^j).natDegree<=j*wY:=Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j t)
   omega
 exact(uxL x Az (h.eval P) l m e).trans d
