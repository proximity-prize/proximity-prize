import ProximityPrize.SubmissionBinaryLower.LevelBalance71
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F}{B:ℕ}
lemma eOE(v:¬Pb S B)(W:F[X][X])(E:W.natDegree<=B)
 (zero:∀ (R:Type) [CommRing R] [CharP R 2](σ:F →+* R)(x y:R),
    y^S.ℓ=0->S.J.eval₂ σ x=0->S.U.eval₂ σ x=0->IsUnit (S.e.eval₂ σ x) ->
    see σ x y W=0)(i:ℕ):
 (Polynomial.X:F[X])^S.ℓ∣W.coeff i:=by
 apply X_pow_dvd_iff.mpr
 intro k r
 let T:F[X]:=∑ j∈Finset.range (B+1),C ((W.coeff j).coeff k)*Polynomial.X^j
 have h:T.natDegree<=B:=by
  unfold T
  apply natDegree_sum_le_of_forall_le
  intro j o
  exact(natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];exact Nat.le_of_lt_succ (Finset.mem_range.mp o))
 have D:T=0:=by
  by_contra u
  apply v
  refine⟨1,by decide,T,u,by omega,?_⟩
  intro R _ _ σ x y nil l m n
  rw[pow_one] at nil
  rw[nil,add_zero]
  let I:=Ideal.span ({((Polynomial.X:R[X])^S.ℓ)}:Set R[X])
  let A:=R[X] ⧸ I
  let q:R[X] →+* A:=Ideal.Quotient.mk I
  let z:R →+* A:=q.comp C
  let τ:F →+* A:=z.comp σ
  let V:R[X]:=∑ j∈Finset.range (B+1),(W.coeff j).map σ*C (x^j)
  have c:(Polynomial.X:R[X])^S.ℓ∣V:=by
   rw[<- Ideal.mem_span_singleton,<- Ideal.Quotient.eq_zero_iff_mem]
   change q V=0
   rcases subsingleton_or_nontrivial A with G|s
   ·exact Subsingleton.elim _ _
   letI:Nontrivial A:=s
   letI:CharP A 2:=charP_of_injective_ringHom τ.injective 2
   have w:(q Polynomial.X)^S.ℓ=0:=by
    rw[<-map_pow];exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
   have d (p:F[X]):p.eval₂ τ (z x)=z (p.eval₂ σ x):=by
    have e:eval₂RingHom τ (z x)=z.comp (eval₂RingHom σ x):=by ext<;>simp[τ]
    exact DFunLike.congr_fun e p
   have a:=zero A τ (z x) (q Polynomial.X) w
     (by rw[d,l,map_zero]) (by rw[d,m,map_zero]) (by rw[d];exact n.map z)
   have f:eval₂RingHom τ (q Polynomial.X)=q.comp (mapRingHom σ):=by
    ext<;>simp[τ,z]
   have b:W=∑ j∈Finset.range (B+1),C (W.coeff j)*Polynomial.X^j:=
    by simpa only[C_mul_X_pow_eq_monomial] using (as_sum_range' W (B+1) (Nat.lt_succ_of_le E))
   rw[b] at a
   unfold V
   rw[map_sum] at a ⊢
   apply Eq.trans _ a
   refine Finset.sum_congr rfl fun j _=>?_
   rw[map_mul,map_mul,map_pow (see _ _ _),ats,c0O]
   change _=eval₂RingHom τ (q Polynomial.X) _*_
   rw[f]
   simp[z]
  have g:=X_pow_dvd_iff.mp c k r
  simp only[V,finsetSum_coeff,coeff_mul_C,coeff_map] at g
  simpa [T] using g
 by_cases e:i<=B
 ·have t:=congrArg (fun p:F[X]=>p.coeff i) D
  simpa [T,finsetSum_coeff,coeff_C_mul_X_pow,Finset.mem_range,e] using t
 rw[coeff_eq_zero_of_natDegree_lt (show W.natDegree < i by omega),coeff_zero]
end
end ProximityPrize.SubmissionBinaryLower.DE.umB
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F}{B k c r D P:ℕ}{h l p:F[X]}
variable {ι:Type} [Fintype ι]
def aoe(P:ℕ)(a:ι->F[X]):Prop:=
 ∀ w:ι->F,(Polynomial.X:F[X])^P ∣ ∑i,C (w i)*a i -> ∀ i,w i=0
lemma via(no:¬Pb S B)
 (W:ι->F[X][X])(T:ι->F[X])(d a b:ℕ)
 (wd:∀i,(W i).natDegree<=c)(td:∀i,(T i).natDegree<=d)
 (p:∀ (R:Type) [CommRing R] [CharP R 2](σ:F →+* R)(x y:R),
    y^S.ℓ=0->S.J.eval₂ σ x=0->S.U.eval₂ σ x=0->IsUnit (S.e.eval₂ σ x) ->
    ∀i,(S.e.eval₂ σ x)^a*(eval₂RingHom σ (x+y)) (T i)=
       (S.e.eval₂ σ x)^b*see σ x y (W i))
 (test:aoe S.ℓ (fun i=>(W i).coeff c))
 (A:c+k<=B)(wa:0<r)(O:r<=S.ℓ)
 (I:d+k<(B+1)*r)(D:(c+k+1)*r<Fintype.card ι*(k+1)):False:=by
 let V (j:ι×Fin (k+1)):=W j.1*(Polynomial.X+C Polynomial.X)^j.2.val
 let Q (j:ι×Fin (k+1)):=T j.1*Polynomial.X^j.2.val
 have sd:((Polynomial.X:F[X][X])+C Polynomial.X).natDegree<=1:=
   natDegree_add_le _ _ |>.trans (max_le natDegree_X.le (by simp))
 have G (j:ι×Fin (k+1)):(V j).natDegree<=c+j.2.val:=
  natDegree_mul_le.trans (Nat.add_le_add (wd _) (by rw[natDegree_pow];simpa using Nat.mul_le_mul_left j.2.val sd))
 have H (j:ι×Fin (k+1)):(V j).natDegree<=c+k:=(G j).trans (by omega)
 obtain⟨w,wn,z⟩:=vanish V (c+k) r H (by simpa only[Fintype.card_prod,Fintype.card_fin] using D)
 let f:=∑j,C (C (w j))*V j
 let o:=∑j,C (w j)*Q j
 have sy:f.natDegree<=B:=(natDegree_sum_le_of_forall_le _ _ fun j _=>
    (natDegree_C_mul_le _ _).trans (H j)).trans A
 have ev (R:Type) [CommRing R] [CharP R 2](σ:F →+* R)(x y:R)
  (nil:y^S.ℓ=0)(K:S.J.eval₂ σ x=0)(L:S.U.eval₂ σ x=0)(E:IsUnit (S.e.eval₂ σ x)):
  (S.e.eval₂ σ x)^a*(eval₂RingHom σ (x+y)) o=(S.e.eval₂ σ x)^b*see σ x y f:=by
  unfold f o
  rw[map_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  simp only[Q,V,map_mul,map_add,map_pow,bY4,c0O,ats,eval₂_X]
  simp only[coe_eval₂RingHom,eval₂_C,eval₂_X]
  have h:=p R σ x y nil K L E j.1
  simp only[coe_eval₂RingHom] at h
  linear_combination σ (w j)*(x+y)^j.2.val*h
 have rz:o=0:=by
  by_contra P
  apply no
  refine⟨r,wa,o,P,?_,?_⟩
  ·apply lt_of_le_of_lt _ I
   apply natDegree_sum_le_of_forall_le
   intro i _
   refine(natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add (td _) ?_))
   rw[natDegree_X_pow];omega
  intro R _ _ σ x y nil K L E
  apply(E.pow a).mul_right_inj.mp
  rw[mul_zero,ev R σ x y (pow_eq_zero_of_le O nil) K L E,fTY σ x y r nil f z,mul_zero]
 have s (n:ℕ):(Polynomial.X:F[X])^S.ℓ∣f.coeff n:=by
  apply eOE no f sy _ n
  intro R _ _ σ x y nil K L E
  apply(E.pow b).mul_right_inj.mp
  rw[mul_zero,<-ev R σ x y nil K L E,rz,map_zero,mul_zero]
 have N (t:Fin (k+1))(up:∀i:ι,∀u:Fin (k+1),t.val<u.val->w (i,u)=0):
    ∀i,w (i,t)=0:=by
  have eq:f.coeff (c+t.val)=∑i:ι,C (w (i,t))*(W i).coeff c:=by
   unfold f
   rw[Fintype.sum_prod_type,finsetSum_coeff]
   refine Finset.sum_congr rfl fun i _=>?_
   rw[finsetSum_coeff,Finset.sum_eq_single t]
   ·rw[coeff_C_mul]
    unfold V
    rw[coeff_mul_add_eq_of_natDegree_le (wd i) (by rw[natDegree_pow];simpa using Nat.mul_le_mul_left t.val sd)]
    have q:=coeff_pow_of_natDegree_le (m:=t.val) sd
    simp at q
    dsimp only
    rw[q,mul_one]
   ·intro u _ P
    rw[coeff_C_mul]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne P) with l|g
    ·rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (G (i,u)) (by dsimp;omega)),mul_zero]
    rw[up i u g,map_zero,zero_mul]
   simp
  exact test (fun i=>w (i,t)) (eq ▸ s _)
 apply wn
 funext ⟨i,t⟩
 change w (i,t)=0
 suffices ∀u:Fin (k+1),∀i,w (i,u)=0 from this t i
 have M (n:ℕ)(u:Fin (k+1))(lt:k < u.val+n):∀i,w (i,u)=0:=by
  induction n generalizing u with
  | zero=>omega
  | succ n ih=>exact N u fun i v h=>ih v (by omega) i
 exact fun u=>M (k+1) u (by omega)
