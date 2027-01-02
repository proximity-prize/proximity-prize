import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.ProtocolBridge6410
import ProximityPrize.SubmissionBinaryLower.P64C7ProfileArithmetic
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace ucq
open Polynomial ubi ubw NQ
open BCHKSSubstitutionVanish Fa uiw
open scoped BigOperators
noncomputable def aQ4 {F:Type*} [Field F]:
  BiPoly (Polynomial F) →+* BiPoly (RatFunc F):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))
noncomputable def adY {F:Type*} [Field F]:
  ContactPoly (Polynomial F) →+* ContactPoly (RatFunc F):=
 Polynomial.mapRingHom aQ4
lemma ftG{F:Type*} [Field F]:
  Function.Injective (aQ4 (F:=F)):=
 Polynomial.map_injective _ (Polynomial.map_injective _
  (IsFractionRing.injective (Polynomial F) (RatFunc F)))
lemma lZ8{F:Type*} [Field F]:
  Function.Injective (adY (F:=F)):=
 Polynomial.map_injective _ ftG
lemma cL7{F:Type*} [Field F]
  (Fpoly a:ContactPoly (Polynomial F))(d s:ℕ)
  (B:Irreducible (adY Fpoly))
  (N:Fpoly.natDegree=d)(T:1<=d)
  (O:a.natDegree<=s)(P:a≠0)
  (G:¬ ∃ Q':ContactPoly (RatFunc F),adY a=adY Fpoly*Q'):
  Polynomial.resultant Fpoly a d s≠0:=by
 classical
 let A:=BiPoly (RatFunc F)
 let K:=FractionRing A
 have p:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 let f:A[X]:=adY Fpoly
 let j:A[X]:=adY a
 have e:f.natDegree=d:=by
  rw[show f=Fpoly.map aQ4 from rfl,
   Polynomial.natDegree_map_eq_of_injective ftG,N]
 have l:j.natDegree<=s:=by
  rw[show j=a.map aQ4 from rfl,
   Polynomial.natDegree_map_eq_of_injective ftG]
  exact O
 have y:f.IsPrimitive:=B.isPrimitive (by rw[e];omega)
 let b:K[X]:=f.map (algebraMap A K)
 let c:K[X]:=j.map (algebraMap A K)
 have t:Irreducible b:=y.irreducible_iff_irreducible_map_fraction_map.mp B
 have m:¬ f∣j:=fun⟨Q',hQ'⟩ => G ⟨Q',hQ'⟩
 have z:¬ b∣c:=fun h=>m (y.dvd_of_fraction_map_dvd_fraction_map h)
 have J:IsCoprime b c:=by
  let g:=EuclideanDomain.gcd b c
  have L:IsUnit g:=by
   rcases EuclideanDomain.gcd_dvd_left b c with ⟨v,Q⟩
   rcases t.isUnit_or_isUnit Q with M | M
   ·exact M
   ·exfalso;apply z
    rcases EuclideanDomain.gcd_dvd_right b c with ⟨w,S⟩
    obtain⟨u,rfl⟩:=M
    exact⟨(u⁻¹:K[X]ˣ)*w,by
     calc
      c=g*w:=S
      _=(g * ↑u)*(↑u⁻¹*w):=by rw[mul_assoc,Units.mul_inv_cancel_left]
      _=b*(↑u⁻¹*w):=by rw[<- Q]⟩
  obtain⟨u,M⟩:=L
  refine⟨EuclideanDomain.gcdA b c*(u⁻¹:K[X]ˣ),EuclideanDomain.gcdB b c*(u⁻¹:K[X]ˣ), ?_⟩
  have r:=EuclideanDomain.gcd_eq_gcd_ab b c
  change g=_ at r
  rw[<- M] at r
  calc
   EuclideanDomain.gcdA b c * ↑u⁻¹*b+EuclideanDomain.gcdB b c * ↑u⁻¹*c
    = (b*EuclideanDomain.gcdA b c+c*EuclideanDomain.gcdB b c) * ↑u⁻¹:=by ring
   _=↑u * ↑u⁻¹:=by rw[<- r]
   _=1:=Units.mul_inv u
 have n:b.resultant c≠0:=Polynomial.resultant_ne_zero b c J
 have o:b.natDegree=d:=by
  rw[Polynomial.natDegree_map_eq_of_injective p,e]
 have k:c.natDegree<=s:=by
  rw[Polynomial.natDegree_map_eq_of_injective p];exact l
 have C:b≠0:=t.ne_zero
 have q:b.coeff d≠0:=by
  rw[<- o,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr C
 have H:b.resultant c d s≠0:=by
  have I:c.natDegree+(s-c.natDegree)=s:=Nat.add_sub_of_le k
  rw[<- I,Polynomial.resultant_add_right_deg]
  ·refine mul_ne_zero (pow_ne_zero _ q) ?_
   rw[<- o]
   exact n
  ·exact le_rfl
 intro R
 apply H
 let φ:BiPoly (Polynomial F) →+* K:=(algebraMap A K).comp aQ4
 have x:=Polynomial.resultant_map_map Fpoly a d s φ
 rw[R,map_zero] at x
 have D:Fpoly.map φ=b:=by
  dsimp only[φ,b,f,adY];rw[<- Polynomial.map_map];rfl
 have E:a.map φ=c:=by
  dsimp only[φ,c,j,adY];rw[<- Polynomial.map_map];rfl
 rw[D,E] at x
 exact x
section WeightedDeg
variable {A:Type*} [CommRing A] [IsDomain A]
lemma ehM(k:ℕ):
  Fe.Gl.tG (0:Polynomial (Polynomial A)) k=0:=by
 simp[Fe.Gl.tG]
lemma mfD(k:ℕ):
  Fe.Gl.tG (1:Polynomial (Polynomial A)) k=0:=by
 classical
 apply Nat.le_zero.mp
 unfold Fe.Gl.tG
 apply Finset.sup_le;intro j c
 have a:j=0:=by
  by_contra b
  have:(1:Polynomial (Polynomial A)).coeff j=0:=by simp[coeff_one,b]
  exact(Polynomial.mem_support_iff.mp c) this
 subst a;simp
lemma mfC(p:Polynomial (Polynomial A))(k:ℕ):
  Fe.Gl.tG (-p) k =
   Fe.Gl.tG p k:=by
 unfold Fe.Gl.tG
 rw[Polynomial.support_neg]
 apply Finset.sup_congr rfl;intro j _
 simp[Polynomial.coeff_neg,Polynomial.natDegree_neg]
lemma mfz(p q:Polynomial (Polynomial A))(k:ℕ):
  Fe.Gl.tG (p+q) k <=
   max (Fe.Gl.tG p k)
     (Fe.Gl.tG q k):=by
 classical
 conv_lhs=>unfold Fe.Gl.tG
 apply Finset.sup_le;intro j e
 have c:p.coeff j+q.coeff j≠0:=by
  rw[<- Polynomial.coeff_add];exact Polynomial.mem_support_iff.mp e
 rw[Polynomial.coeff_add]
 by_cases a:p.coeff j=0
 ·rw[a,zero_add]
  have b:q.coeff j≠0:=by simpa [a] using c
  exact(Fe.Gl.ukg q k j b).trans (le_max_right _ _)
 ·by_cases b:q.coeff j=0
  ·rw[b,add_zero]
   exact(Fe.Gl.ukg p k j a).trans (le_max_left _ _)
  ·have d:(p.coeff j+q.coeff j).natDegree<=max (p.coeff j).natDegree (q.coeff j).natDegree:=
    Polynomial.natDegree_add_le _ _
   have f:=Fe.Gl.ukg p k j a
   have g:=Fe.Gl.ukg q k j b
   omega
lemma mfF(u:ℤˣ)(p:Polynomial (Polynomial A))(k:ℕ):
  Fe.Gl.tG (u • p) k <=
   Fe.Gl.tG p k:=by
 rw[Units.smul_def]
 rcases Int.units_eq_one_or u with rfl | rfl
 ·simp
 ·simp[mfC]
lemma mfE{α:Type*}(S:Finset α)
  (f:α->Polynomial (Polynomial A))(k B:ℕ)
  (b:∀ x∈S,Fe.Gl.tG (f x) k<=B):
  Fe.Gl.tG (∑ x∈S,f x) k<=B:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[ehM]
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact(mfz _ _ k).trans
    (max_le (b a (Finset.mem_insert_self a s))
     (ih fun x c=>b x (Finset.mem_insert_of_mem c)))
lemma hUr(p q:Polynomial (Polynomial A))(k:ℕ):
  Fe.Gl.tG (p*q) k <=
   Fe.Gl.tG p k+Fe.Gl.tG q k:=by
 by_cases a:p=0
 ·simp[a,ehM]
 by_cases b:q=0
 ·simp[b,ehM]
 exact Fe.Gl.fwR p q k a b
lemma hUs{α:Type*}(S:Finset α)
  (f:α->Polynomial (Polynomial A))(k:ℕ):
  Fe.Gl.tG (∏ x∈S,f x) k <=
   ∑ x∈S,Fe.Gl.tG (f x) k:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[mfD]
 | insert a s ha ih =>
   rw[Finset.prod_insert ha,Finset.sum_insert ha]
   exact(hUr _ _ k).trans (Nat.add_le_add_left ih _)
lemma hUq(Q:ContactPoly A)(wY W k:ℕ)
  (l:wdeg wY Q<=W)(n:Q.coeff k≠0):
  Fe.Gl.tG (Q.coeff k) wY+k*(wY-1)<=W:=by
 classical
 have h:Fe.Gl.tG (Q.coeff k) wY<=W-k*(wY-1) /\
   k*(wY-1)<=W:=by
  have f:k*(wY-1)<=W:=by
   have e:(Q.coeff k).coeff (Q.coeff k).natDegree≠0:=
    Polynomial.leadingCoeff_ne_zero.mpr n
   have d:((Q.coeff k).coeff (Q.coeff k).natDegree).coeff
     ((Q.coeff k).coeff (Q.coeff k).natDegree).natDegree≠0:=
    Polynomial.leadingCoeff_ne_zero.mpr e
   have a:=(ug4 wY W Q).mp l k (Q.coeff k).natDegree _ d
   omega
  refine⟨?_,f⟩
  unfold Fe.Gl.tG
  apply Finset.sup_le;intro j m
  have c:(Q.coeff k).coeff j≠0:=Polynomial.mem_support_iff.mp m
  have b:((Q.coeff k).coeff j).coeff ((Q.coeff k).coeff j).natDegree≠0:=
   Polynomial.leadingCoeff_ne_zero.mpr c
  have a:=(ug4 wY W Q).mp l k j _ b
  have g:wY*j=j*wY:=Nat.mul_comm wY j
  omega
 omega
lemma uu4(Fpoly a:ContactPoly A)
  (wY W_F W d s:ℕ)
  (x:wdeg wY Fpoly<=W_F)(y:wdeg wY a<=W)
  (m:d*(wY-1)<=W_F):
  Fe.Gl.tG (Polynomial.resultant Fpoly a d s) wY <=
   d*W+s*(W_F-d*(wY-1)):=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 apply mfE
 intro σ _
 refine(mfF _ _ wY).trans ?_
 by_cases e:∃ j:Fin (d+s),Polynomial.sylvester Fpoly a d s (σ j) j=0
 ·obtain⟨j,hj⟩:=e
  have E:(∏ i:Fin (d+s),Polynomial.sylvester Fpoly a d s (σ i) i)=0:=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[E,ehM];exact Nat.zero_le _
 ·push Not at e
  let l:Fin d->ℕ:=fun c=>(σ (Fin.castAdd s c)).val-c.val
  let h:Fin s->ℕ:=fun r=>(σ (Fin.natAdd d r)).val-r.val
  have b:
   (∀ c:Fin d,c.val<=(σ (Fin.castAdd s c)).val /\
    (σ (Fin.castAdd s c)).val<=c.val+s /\
    Polynomial.sylvester Fpoly a d s (σ (Fin.castAdd s c)) (Fin.castAdd s c) =
     a.coeff (l c)) /\
   (∀ r:Fin s,r.val<=(σ (Fin.natAdd d r)).val /\
    (σ (Fin.natAdd d r)).val<=r.val+d /\
    Polynomial.sylvester Fpoly a d s (σ (Fin.natAdd d r)) (Fin.natAdd d r) =
     Fpoly.coeff (h r)):=by
   constructor
   ·intro c
    have f:=e (Fin.castAdd s c)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at f ⊢
    split_ifs at f ⊢ with v
    ·exact⟨v.1,v.2,rfl⟩
    ·exact absurd rfl f
   ·intro r
    have f:=e (Fin.natAdd d r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at f ⊢
    split_ifs at f ⊢ with v
    ·exact⟨v.1,v.2,rfl⟩
    ·exact absurd rfl f
  have w:(∑ r:Fin s,h r)+(∑ c:Fin d,l c)=d*s:=by
   have n: ∑ k:Fin (d+s),(σ k).val = ∑ k:Fin (d+s),k.val:=
    Equiv.sum_comp σ (fun k:Fin (d+s)=>k.val)
   have p: ∑ k:Fin (d+s),(σ k).val =
     (∑ c:Fin d,(σ (Fin.castAdd s c)).val) +
     (∑ r:Fin s,(σ (Fin.natAdd d r)).val):=Fin.sum_univ_add _
   have o: ∑ k:Fin (d+s),k.val =
     (∑ c:Fin d,c.val)+(∑ r:Fin s,(d+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have J:(∑ c:Fin d,l c)+(∑ c:Fin d,c.val) =
     ∑ c:Fin d,(σ (Fin.castAdd s c)).val:=by
    rw[<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro c _
    have D:=(b.1 c).1;dsimp[l];omega
   have I:(∑ r:Fin s,h r)+(∑ r:Fin s,r.val) =
     ∑ r:Fin s,(σ (Fin.natAdd d r)).val:=by
    rw[<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r _
    have D:=(b.2 r).1;dsimp[h];omega
   have u: ∑ r:Fin s,(d+r.val)=s*d + ∑ r:Fin s,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have z:s*d=d*s:=mul_comm s d
   omega
  have t:Fe.Gl.tG
     (∏ j:Fin (d+s),Polynomial.sylvester Fpoly a d s (σ j) j) wY <=
    (∑ c:Fin d,Fe.Gl.tG (a.coeff (l c)) wY) +
    (∑ r:Fin s,Fe.Gl.tG (Fpoly.coeff (h r)) wY):=by
   rw[Fin.prod_univ_add]
   refine(hUr _ _ wY).trans ?_
   apply Nat.add_le_add
   ·refine(hUs _ _ wY).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro c _;rw[(b.1 c).2.2]
   ·refine(hUs _ _ wY).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r _;rw[(b.2 r).2.2]
  have C:(∑ c:Fin d,Fe.Gl.tG (a.coeff (l c)) wY) +
    (∑ c:Fin d,l c)*(wY-1)<=d*W:=by
   rw[Finset.sum_mul,<- Finset.sum_add_distrib]
   calc
    _ <= ∑ _r':Fin d,W:=Finset.sum_le_sum fun c _=>by
       have f:a.coeff (l c)≠0:=by
        rw[<- (b.1 c).2.2];exact e (Fin.castAdd s c)
       exact hUq a wY W (l c) y f
    _=d*W:=by simp
  have B:(∑ r:Fin s,Fe.Gl.tG (Fpoly.coeff (h r)) wY) +
    (∑ r:Fin s,h r)*(wY-1)<=s*W_F:=by
   rw[Finset.sum_mul,<- Finset.sum_add_distrib]
   calc
    _ <= ∑ _r:Fin s,W_F:=Finset.sum_le_sum fun r _=>by
       have f:Fpoly.coeff (h r)≠0:=by
        rw[<- (b.2 r).2.2];exact e (Fin.natAdd d r)
       exact hUq Fpoly wY W_F (h r) x f
    _=s*W_F:=by simp
  have q:s*(W_F-d*(wY-1))+d*s*(wY-1)=s*W_F:=by
   have D:s*(W_F-d*(wY-1))=s*W_F-s*(d*(wY-1)):=Nat.mul_sub_left_distrib s _ _
   have G:s*(d*(wY-1))<=s*W_F:=Nat.mul_le_mul_left s m
   have H:d*s*(wY-1)=s*(d*(wY-1)):=by ring
   omega
  have g:((∑ r:Fin s,h r)+(∑ c:Fin d,l c))*(wY-1)=d*s*(wY-1):=by
   rw[w]
  rw[Nat.add_mul] at g
  omega
lemma egX(Φ:Polynomial (Polynomial A))(wY:ℕ)
  (c:0<wY):
  Φ.natDegree<=Fe.Gl.tG Φ wY/wY:=by
 by_cases b:Φ=0
 ·simp[b]
 ·have a:Φ.coeff Φ.natDegree≠0:=by
   rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr b
  have d:=Fe.Gl.ukg Φ wY Φ.natDegree a
  rw[Nat.le_div_iff_mul_le c]
  have:Φ.natDegree*wY=wY*Φ.natDegree:=Nat.mul_comm _ _
  omega
end WeightedDeg
section DegZ
variable {F:Type*} [Field F]
def a5M(Q:BiPoly (Polynomial F))(D:ℕ):Prop:=
 ∀ j a,((Q.coeff j).coeff a).natDegree<=D
lemma fpL(D:ℕ):a5M (F:=F) 0 D:=by
 intro j a;simp
lemma iyO:a5M (F:=F) 1 0:=by
 intro j a
 by_cases c:j=0
 ·subst c;by_cases b:a=0
  ·subst b;simp
  ·simp[Polynomial.coeff_one,b]
 ·simp[Polynomial.coeff_one,c]
lemma iyM{P Q:BiPoly (Polynomial F)}{D:ℕ}
  (b:a5M P D)(c:a5M Q D):a5M (P+Q) D:=by
 intro j a
 rw[Polynomial.coeff_add,Polynomial.coeff_add]
 exact(Polynomial.natDegree_add_le _ _).trans (max_le (b j a) (c j a))
lemma iyN{P:BiPoly (Polynomial F)}{D:ℕ}(b:a5M P D):a5M (-P) D:=by
 intro j a
 rw[Polynomial.coeff_neg,Polynomial.coeff_neg,Polynomial.natDegree_neg]
 exact b j a
lemma luO(u:ℤˣ){P:BiPoly (Polynomial F)}{D:ℕ}(a:a5M P D):
  a5M (u • P) D:=by
 rw[Units.smul_def]
 rcases Int.units_eq_one_or u with rfl | rfl
 ·simpa using a
 ·simpa using iyN a
lemma iyP{α:Type*}(S:Finset α)(f:α->BiPoly (Polynomial F))(D:ℕ)
  (b:∀ x∈S,a5M (f x) D):a5M (∑ x∈S,f x) D:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[fpL]
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact iyM (b a (Finset.mem_insert_self a s))
    (ih fun x c=>b x (Finset.mem_insert_of_mem c))
lemma fNU{P Q:BiPoly (Polynomial F)}{b c:ℕ}
  (f:a5M P b)(g:a5M Q c):a5M (P*Q) (b+c):=by
 intro j a
 rw[Polynomial.coeff_mul,udi]
 refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
 dsimp only[Function.comp_apply]
 rw[Polynomial.coeff_mul]
 refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d _ => ?_)
 dsimp only[Function.comp_apply]
 exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (f e.1 d.1) (g e.2 d.2))
lemma hIh{α:Type*}(S:Finset α)(f:α->BiPoly (Polynomial F))(D:ℕ)
  (b:∀ x∈S,a5M (f x) D):a5M (∏ x∈S,f x) (S.card*D):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using iyO (F:=F)
 | insert a s ha ih =>
   rw[Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul,add_comm]
   exact fNU (b a (Finset.mem_insert_self a s))
    (ih fun x c=>b x (Finset.mem_insert_of_mem c))
lemma dhQ(Fpoly b:ContactPoly (Polynomial F))(d s D_ZF D_Z':ℕ)
  (e:∀ k j a,(((Fpoly.coeff k).coeff j).coeff a).natDegree<=D_ZF)
  (f:∀ k j a,(((b.coeff k).coeff j).coeff a).natDegree<=D_Z'):
  ∀ j a,(((Polynomial.resultant Fpoly b d s).coeff j).coeff a).natDegree <=
   d*D_Z'+s*D_ZF:=by
 classical
 change a5M (Polynomial.resultant Fpoly b d s) (d*D_Z'+s*D_ZF)
 rw[Polynomial.resultant,Matrix.det_apply]
 apply iyP
 intro σ _
 apply luO
 rw[Fin.prod_univ_add]
 apply fNU
 ·have c:=hIh (Finset.univ:Finset (Fin d))
   (fun g:Fin d=>Polynomial.sylvester Fpoly b d s (σ (Fin.castAdd s g)) (Fin.castAdd s g)) D_Z'
   (fun g _=>by
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc]
    split_ifs
    ·exact f _
    ·exact fpL D_Z')
  simpa only[Finset.card_univ,Fintype.card_fin] using c
 ·have c:=hIh (Finset.univ:Finset (Fin s))
   (fun r:Fin s=>Polynomial.sylvester Fpoly b d s (σ (Fin.natAdd d r)) (Fin.natAdd d r)) D_ZF
   (fun r _=>by
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc]
    split_ifs
    ·exact e _
    ·exact fpL D_ZF)
  simpa only[Finset.card_univ,Fintype.card_fin] using c
end DegZ
lemma hJD{F:Type*} [Field F]
  (H:ContactPoly (Polynomial F))(z:F)(P:Polynomial F):
  (H.map (uiw.bOt z P)).eval P.derivative =
   evalContact (ubu H z) P:=by
 unfold evalContact ubu uiw.bOt
 rw[Polynomial.map_map]
lemma uxP{F:Type*} [Field F]
  (Fpoly c:ContactPoly (Polynomial F))(d s:ℕ)
  (u:Fpoly.natDegree<=d)(v:c.natDegree<=s)(x:0<d+s)
  (z:F)(P:Polynomial F)
  (g:evalContact (ubu Fpoly z) P=0)
  (j:evalContact (ubu c z) P=0):
  triEval (Polynomial.resultant Fpoly c d s) z P=0:=by
 let ψ:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let φ:BiPoly (Polynomial F) →+* Polynomial F:=uiw.bOt z P
 let χ:BiPoly (Polynomial F) →+* RatFunc F:=ψ.comp φ
 have f:(Fpoly.map χ).eval (ψ P.derivative)=0:=by
  dsimp only[χ]
  rw[<- Polynomial.map_map,Polynomial.eval_map_apply,hJD,g,map_zero]
 have h:(c.map χ).eval (ψ P.derivative)=0:=by
  dsimp only[χ]
  rw[<- Polynomial.map_map,Polynomial.eval_map_apply,hJD,j,map_zero]
 have o:Polynomial.resultant (Fpoly.map χ) (c.map χ) d s=0:=by
  have l:(Fpoly.map χ).natDegree<=d:=Polynomial.natDegree_map_le.trans u
  have k:(c.map χ).natDegree<=s:=Polynomial.natDegree_map_le.trans v
  by_cases n:Fpoly.map χ≠0\/c.map χ≠0
  ·have p:Polynomial.resultant (Fpoly.map χ) (c.map χ)=0:=by
    rw[Polynomial.resultant_eq_zero_iff]
    refine⟨n, ?_⟩
    rintro⟨a,b,hab⟩
    have m:=congrArg (fun q:(RatFunc F)[X]=>q.eval (ψ P.derivative)) hab
    simp[Polynomial.eval_add,Polynomial.eval_mul,f,h] at m
   have y:(Fpoly.map χ).natDegree+(d-(Fpoly.map χ).natDegree)=d:=Nat.add_sub_of_le l
   have A:(c.map χ).natDegree+(s-(c.map χ).natDegree)=s:=Nat.add_sub_of_le k
   rw[<- y,<- A,Polynomial.resultant_add_left_deg]
   ·rw[Polynomial.resultant_add_right_deg]
    ·simp[p]
    ·exact le_rfl
   ·exact le_rfl
  ·push Not at n
   rcases n with ⟨r,t⟩
   rw[r,t]
   rcases d with _ | B<;>rcases s with _ | C<;>simp_all
 have e:=Polynomial.resultant_map_map Fpoly c d s χ
 rw[o] at e
 have w:ψ (triEval (Polynomial.resultant Fpoly c d s) z P)=0:=by
  exact e.symm
 exact(IsFractionRing.injective (Polynomial F) (RatFunc F)) (by rw[map_zero];exact w)
section Deg1LineOrd
variable {F:Type*} [Field F] [CharP F 2]
noncomputable def uiq (x0:F)(y0:Polynomial F):
  BiPoly (Polynomial F) →+* BiPoly (Polynomial F):=
 (Polynomial.mapRingHom (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x0)))).comp
  (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C y0)))
lemma u0S(x0:F)(y0:Polynomial F)(Q:BiPoly (Polynomial F)):
 uiq x0 y0 Q=ad8 Q x0 y0:=rfl
lemma hy4(x0:F)(y0:Polynomial F)(p:Polynomial (Polynomial F)):
  uiq x0 y0 (Polynomial.C p)=Polynomial.C (p.comp (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
 simp[uiq]
lemma u7h(x0:F)(y0 c:Polynomial F):
  uiq x0 y0 (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=by
 simp[uiq]
lemma egj(x0:F)(y0:Polynomial F):
  uiq x0 y0 Polynomial.X=Polynomial.X+Polynomial.C (Polynomial.C y0):=by
 simp[uiq]
lemma egi(x0:F)(y0:Polynomial F):
  uiq x0 y0 (Polynomial.C Polynomial.X) =
   Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0)):=by
 simp[uiq]
lemma unr{B:Type*} [CommRing B] [CharP B 2]
  (Fpoly d:B[X])(s:ℕ):
  Polynomial.resultant Fpoly d 1 s =
   ∑ j∈Finset.range (s+1),d.coeff j*Fpoly.coeff 0^j*Fpoly.coeff 1^(s-j):=by
 classical
 have U:(-1:B)=1:=by
  have h2:(2:B)=0:=CharTwo.two_eq_zero
  calc
   (-1:B)=-1+2:=by rw[h2,add_zero]
   _=1:=by ring
 have y:∀ (u:ℤˣ)(x:B),u • x=x:=by
  intro u x
  rcases Int.units_eq_one_or u with rfl | rfl
  ·simp
  ·rw[Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul,<- neg_one_mul,U,one_mul]
 let c (j:Fin (s+1)):Equiv.Perm (Fin (1+s)):=
  {toFun:=fun k =>
    if hk:k.val=0 then ⟨j.val,by omega⟩
    else if k.val-1<j.val then ⟨k.val-1,by omega⟩
    else ⟨k.val,by omega⟩
   invFun:=fun i =>
    if i.val=j.val then ⟨0,by omega⟩
    else if hij:i.val<j.val then ⟨i.val+1,by have:=j.isLt;omega⟩
    else ⟨i.val,by omega⟩
   left_inv:=fun k=>by
    ext;dsimp only
    by_cases hk:k.val=0
    ·simp[hk]
    ·by_cases e:k.val-1<j.val
     ·have K:k.val-1≠j.val:=by omega
      simp only[hk,e, ↓reduceDIte, ↓reduceIte,K];omega
     ·have K:k.val≠j.val:=by omega
      have o:¬ k.val<j.val:=by omega
      simp only[hk,e, ↓reduceDIte, ↓reduceIte,K,o]
   right_inv:=fun i=>by
    ext;dsimp only
    by_cases z:i.val=j.val
    ·simp[z]
    ·by_cases e:i.val<j.val
     ·have l:i.val+1≠0:=by omega
      have I:i.val+1-1<j.val:=by omega
      simp only[z,e, ↓reduceIte,l, ↓reduceDIte,I];omega
     ·have l:i.val≠0:=by omega
      have o:¬ i.val-1<j.val:=by omega
      simp only[z,e, ↓reduceIte,l, ↓reduceDIte,o]}
 have J:Function.Injective c:=by
  intro j1 j2 h
  have O:=congrArg (fun p:Equiv.Perm (Fin (1+s))=>(p ⟨0,by omega⟩).val) h
  simp[c] at O
  exact Fin.ext O
 have D:∀ j:Fin (s+1),
   (∏ k:Fin (1+s),Polynomial.sylvester Fpoly d 1 s (c j k) k) =
    d.coeff j.val*Fpoly.coeff 0^j.val*Fpoly.coeff 1^(s-j.val):=by
  intro j
  rw[Fin.prod_univ_add,Fin.prod_univ_one]
  have O:Polynomial.sylvester Fpoly d 1 s (c j (Fin.castAdd s 0)) (Fin.castAdd s 0) =
    d.coeff j.val:=by
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,c,
    Equiv.coe_fn_mk,Fin.val_castAdd,Fin.val_zero, ↓reduceDIte,Nat.zero_le,zero_add,
    Nat.le_of_lt_succ j.isLt,and_self, ↓reduceIte,Nat.sub_zero]
  rw[O]
  have N:(∏ r:Fin s,
    Polynomial.sylvester Fpoly d 1 s (c j (Fin.natAdd 1 r)) (Fin.natAdd 1 r)) =
    Fpoly.coeff 0^j.val*Fpoly.coeff 1^(s-j.val):=by
   have wj:∀ r:Fin s,
     Polynomial.sylvester Fpoly d 1 s (c j (Fin.natAdd 1 r)) (Fin.natAdd 1 r) =
      if r.val<j.val then Fpoly.coeff 0 else Fpoly.coeff 1:=by
    intro r
    have l:(Fin.natAdd 1 r).val≠0:=by simp
    have C:(Fin.natAdd 1 r).val-1=r.val:=by simp
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
     c,Equiv.coe_fn_mk,l, ↓reduceDIte,C]
    by_cases e:r.val<j.val
    ·have R:r.val<=r.val/\r.val<=r.val+1:=by omega
     simp only[e, ↓reduceIte,R,and_self,Nat.sub_self]
    ·have R:r.val<=(Fin.natAdd 1 r).val/\(Fin.natAdd 1 r).val<=r.val+1:=by simp;omega
     have wd:(Fin.natAdd 1 r).val-r.val=1:=by simp
     simp only[e, ↓reduceIte,R,and_self,wd]
   simp_rw[wj]
   rw[Finset.prod_ite,Finset.prod_const,Finset.prod_const]
   have F:(Finset.univ.filter fun r:Fin s=>r.val<j.val).card=j.val:=by
    have W:(Finset.univ.filter fun r:Fin s=>r.val<j.val) =
      (Finset.range j.val).attach.image fun x=>⟨x.1,by have:=Finset.mem_range.mp x.2;omega⟩:=by
     ext r;simp only[Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
      Finset.mem_attach,Subtype.exists,Finset.mem_range]
     constructor
     ·intro e;exact⟨r.val,e,Fin.ext rfl⟩
     ·rintro⟨a,ha,hEq⟩;rw[<- congrArg Fin.val hEq];exact ha
    rw[W,Finset.card_image_of_injective]
    ·simp
    ·intro a b h;exact Subtype.ext (congrArg Fin.val h)
   have wf:(Finset.univ.filter fun r:Fin s => ¬ r.val<j.val).card=s-j.val:=by
    have we:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin s)))
     (p:=fun r:Fin s=>r.val<j.val)
    simp only[Finset.card_univ,Fintype.card_fin,F] at we
    omega
   rw[F,wf]
  rw[N,mul_assoc]
 have v:∀ σ:Equiv.Perm (Fin (1+s)),(∀ j:Fin (s+1),σ≠c j) ->
   (∏ k:Fin (1+s),Polynomial.sylvester Fpoly d 1 s (σ k) k)=0:=by
  intro σ K
  by_contra E
  have wi:∀ k:Fin (1+s),Polynomial.sylvester Fpoly d 1 s (σ k) k≠0:=
   fun k hk=>E (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  have G:∀ r:Fin s,r.val<=(σ (Fin.natAdd 1 r)).val/\(σ (Fin.natAdd 1 r)).val<=r.val+1:=by
   intro r
   have h:=wi (Fin.natAdd 1 r)
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at h
   split_ifs at h with hc
   ·exact hc
   ·exact absurd rfl h
  let V:Fin (s+1):=⟨(σ ⟨0,by omega⟩).val,by have:=(σ ⟨0,by omega⟩).isLt;omega⟩
  have wa:∀ r:ℕ,(hr:r<s)->r<V.val->(σ (Fin.natAdd 1 ⟨r,hr⟩)).val=r:=by
   intro r
   induction r using Nat.strong_induction_on with
   | _ r ih =>
     intro hr e
     let m:Fin (1+s):=⟨r,by omega⟩
     let k:=σ.symm m
     have T:k.val≠0:=by
      intro O
      have A:k=⟨0,by omega⟩:=Fin.ext O
      have Q:=congrArg (fun x:Fin (1+s)=>x.val) (σ.apply_symm_apply m)
      rw[show σ (σ.symm m)=σ k from rfl,A] at Q
      dsimp[m,V] at Q e
      omega
     let n:Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
     have g:k=Fin.natAdd 1 n:=Fin.ext (by simp[n];omega)
     have f:(σ (Fin.natAdd 1 n)).val=r:=by
      rw[<- g];exact congrArg Fin.val (σ.apply_symm_apply m)
     have R:=G n
     rw[f] at R
     by_cases z:n.val=r
     ·have t:n=⟨r,hr⟩:=Fin.ext z
      rwa [t] at f
     ·have I:n.val < r:=by omega
      have q:=ih n.val I n.isLt (by omega)
      rw[show (⟨n.val,n.isLt⟩:Fin s)=n from rfl,f] at q
      omega
  have S:∀ M:ℕ,(wg:M<s)->V.val<=s-1-M ->
    (σ (Fin.natAdd 1 ⟨s-1-M,by omega⟩)).val=(s-1-M)+1:=by
   intro M
   induction M using Nat.strong_induction_on with
   | _ M ih =>
     intro wg wh
     let r:=s-1-M
     let m:Fin (1+s):=⟨r+1,by omega⟩
     let k:=σ.symm m
     have T:k.val≠0:=by
      intro O
      have A:k=⟨0,by omega⟩:=Fin.ext O
      have Q:=congrArg (fun x:Fin (1+s)=>x.val) (σ.apply_symm_apply m)
      rw[show σ (σ.symm m)=σ k from rfl,A] at Q
      dsimp[m,V,r] at Q wh
      omega
     let n:Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
     have g:k=Fin.natAdd 1 n:=Fin.ext (by simp[n];omega)
     have f:(σ (Fin.natAdd 1 n)).val=r+1:=by
      rw[<- g];exact congrArg Fin.val (σ.apply_symm_apply m)
     have R:=G n
     rw[f] at R
     by_cases z:n.val=r
     ·have t:n=⟨r,by omega⟩:=Fin.ext z
      rwa [t] at f
     ·have P:r < n.val:=by omega
      let w:=s-1-n.val
      have H:w<M:=by dsimp[w,r];omega
      have q:=ih w H (by dsimp[w];omega) (by dsimp[w,r] at P ⊢;omega)
      have L:(⟨s-1-w,by omega⟩:Fin s)=n:=Fin.ext (by dsimp[w];omega)
      rw[L,f] at q
      dsimp[w,r] at q P;omega
  apply K V
  ext k
  by_cases hk:k.val=0
  ·have T:k=⟨0,by omega⟩:=Fin.ext hk
   rw[T];simp[c,V]
  ·let r:Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
   have g:k=Fin.natAdd 1 r:=Fin.ext (by simp[r];omega)
   rw[g]
   have l:(Fin.natAdd 1 r).val≠0:=by simp
   have C:(Fin.natAdd 1 r).val-1=r.val:=by simp
   simp only[c,Equiv.coe_fn_mk,l, ↓reduceDIte,C]
   by_cases e:r.val<V.val
   ·simp only[e, ↓reduceIte]
    exact wa r.val r.isLt e
   ·simp only[e, ↓reduceIte]
    have wk:=r.isLt
    have Q:=S (s-1-r.val) (by omega) (by omega)
    have wc:(⟨s-1-(s-1-r.val),by omega⟩:Fin s)=r:=Fin.ext (by dsimp only;omega)
    rw[wc] at Q
    have wl:(Fin.natAdd 1 r).val=r.val+1:=by simp;omega
    omega
 rw[Polynomial.resultant,Matrix.det_apply]
 simp_rw[y]
 have hS:(Finset.univ.image c:Finset (Equiv.Perm (Fin (1+s))))⊆Finset.univ:=
  Finset.subset_univ _
 rw[<- Finset.sum_subset hS]
 ·rw[Finset.sum_image (fun a _ b _ h=>J h)]
  simp_rw[D]
  rw[Fin.sum_univ_eq_sum_range (fun j=>d.coeff j*Fpoly.coeff 0^j*Fpoly.coeff 1^(s-j)) (s+1)]
 ·intro σ _ wb
  apply v σ
  intro j hj
  exact wb (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,hj.symm⟩)
def ast{A:Type*} [CommRing A](S:BiPoly A)(r:ℕ):Prop:=
 ∀ a b,a+b < r->(S.coeff b).coeff a=0
lemma hFh{A:Type*} [CommRing A](S:BiPoly A):ast S 0:=by
 intro a b c;omega
lemma fmy{A:Type*} [CommRing A](r:ℕ):ast (0:BiPoly A) r:=by
 intro a b _;simp
lemma hFf{A:Type*} [CommRing A]{S:BiPoly A}{d e:ℕ}
  (h:d<=e)(f:ast S e):ast S d:=
 fun a b c=>f a b (lt_of_lt_of_le c h)
lemma edY{A:Type*} [CommRing A]{d e:BiPoly A}{r:ℕ}
  (h1:ast d r)(h2:ast e r):ast (d+e) r:=by
 intro a b c
 rw[Polynomial.coeff_add,Polynomial.coeff_add,h1 a b c,h2 a b c,add_zero]
lemma u6N{A α:Type*} [CommRing A](T:Finset α)(f:α->BiPoly A)(r:ℕ)
  (b:∀ x∈T,ast (f x) r):ast (∑ x∈T,f x) r:=by
 classical
 induction T using Finset.induction_on with
 | empty=>simp[fmy]
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact edY (b a (Finset.mem_insert_self a s))
    (ih fun x c=>b x (Finset.mem_insert_of_mem c))
lemma u6M{A:Type*} [CommRing A]{j k:BiPoly A}{h n:ℕ}
  (h1:ast j h)(h2:ast k n):ast (j*k) (h+n):=by
 intro a b o
 rw[Polynomial.coeff_mul,udi]
 apply Finset.sum_eq_zero;intro e g
 have m:e.1+e.2=b:=Finset.mem_antidiagonal.mp g
 rw[Polynomial.coeff_mul]
 apply Finset.sum_eq_zero;intro d f
 have l:d.1+d.2=a:=Finset.mem_antidiagonal.mp f
 by_cases c:d.1+e.1 < h
 ·rw[h1 d.1 e.1 c,zero_mul]
 ·rw[h2 d.2 e.2 (by omega),mul_zero]
lemma dhB{A:Type*} [CommRing A]{S:BiPoly A}{r:ℕ}
  (a:ast S r)(n:ℕ):ast (S^n) (n*r):=by
 induction n with
 | zero=>simp[hFh]
 | succ n ih =>
   rw[pow_succ,Nat.succ_mul]
   exact u6M ih a
lemma u6L{A:Type*} [CommRing A](c:A){S:BiPoly A}{r:ℕ}
  (a:ast S r):ast (Polynomial.C (Polynomial.C c)*S) r:=by
 simpa using u6M (hFh (Polynomial.C (Polynomial.C c))) a
lemma li1{A:Type*} [CommRing A]:ast (Polynomial.C (Polynomial.X^2):BiPoly A) 2:=by
 intro a b d
 by_cases c:b=0
 ·subst c
  rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X_pow]
  simp[show a≠2 by omega]
 ·rw[Polynomial.coeff_C,if_neg c,Polynomial.coeff_zero]
lemma li2{A:Type*} [CommRing A]:ast (Polynomial.X^2:BiPoly A) 2:=by
 intro a b c
 rw[Polynomial.coeff_X_pow]
 split_ifs with d
 ·omega
 ·simp
def aLo{A:Type*} [CommRing A](H:LocalPoly A)(d:ℕ):Prop:=
 ∀ p q j,(((H.coeff p).coeff q).coeff j)≠0->j<=2*p+d
lemma cL2{A:Type*} [CommRing A](c:A):aLo (locC c) 0:=by
 intro p q j a
 unfold locC at a
 by_cases d:p=0<;>by_cases e:q=0<;>by_cases b:j=0<;>
  simp_all [Polynomial.coeff_C]
lemma hPv{A:Type*} [CommRing A]:aLo (ags (A:=A)) 0:=by
 intro p q j a
 unfold ags at a
 rw[Polynomial.coeff_X] at a
 split_ifs at a with b
 ·subst b
  by_cases d:q=0<;>by_cases c:j=0<;>simp_all [Polynomial.coeff_one]
 ·simp at a
lemma hPw{A:Type*} [CommRing A]:aLo (aee (A:=A)) 0:=by
 intro p q j a
 unfold aee at a
 by_cases b:p=0
 ·subst b
  rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X] at a
  split_ifs at a with d
  ·by_cases c:j=0<;>simp_all [Polynomial.coeff_one]
  ·simp at a
 ·rw[Polynomial.coeff_C,if_neg b] at a;simp at a
lemma fu9{A:Type*} [CommRing A]:aLo (adW (A:=A)) 1:=by
 intro p q j a
 unfold adW at a
 by_cases b:p=0
 ·subst b;rw[Polynomial.coeff_C,if_pos rfl] at a
  by_cases c:q=0
  ·subst c;rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X] at a
   split_ifs at a with d<;>[omega;simp at a]
  ·rw[Polynomial.coeff_C,if_neg c] at a;simp at a
 ·rw[Polynomial.coeff_C,if_neg b] at a;simp at a
lemma fva{A:Type*} [CommRing A]{H:LocalPoly A}{d1 d2:ℕ}
  (c:d1<=d2)(b:aLo H d1):aLo H d2:=
 fun p q j a=>(b p q j a).trans (by omega)
lemma cL1{A:Type*} [CommRing A]{b c:LocalPoly A}{d:ℕ}
  (h1:aLo b d)(h2:aLo c d):aLo (b+c) d:=by
 intro p q j a
 rw[Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add] at a
 by_cases e:((b.coeff p).coeff q).coeff j=0
 ·apply h2 p q j;simpa [e] using a
 ·exact h1 p q j e
lemma u8L{A:Type*} [CommRing A]{d e:LocalPoly A}{d1 d2:ℕ}
  (h1:aLo d d1)(h2:aLo e d2):aLo (d*e) (d1+d2):=by
 intro p q j c
 rw[Polynomial.coeff_mul,udi,udi] at c
 obtain⟨pp,hpp,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero c
 have g:pp.1+pp.2=p:=Finset.mem_antidiagonal.mp hpp
 rw[Polynomial.coeff_mul,udi] at hne1
 obtain⟨qq,_,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
 rw[Polynomial.coeff_mul] at hne2
 obtain⟨jj,hjj,hne3⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne2
 have f:jj.1+jj.2=j:=Finset.mem_antidiagonal.mp hjj
 have a:((d.coeff pp.1).coeff qq.1).coeff jj.1≠0:=left_ne_zero_of_mul hne3
 have b:((e.coeff pp.2).coeff qq.2).coeff jj.2≠0:=right_ne_zero_of_mul hne3
 have h:=h1 pp.1 qq.1 jj.1 a
 have k:=h2 pp.2 qq.2 jj.2 b
 omega
lemma cL3{A:Type*} [CommRing A]{H:LocalPoly A}{d:ℕ}
  (a:aLo H d)(n:ℕ):aLo (H^n) (n*d):=by
 induction n with
 | zero =>
   rw[pow_zero,Nat.zero_mul]
   simpa [locC] using cL2 (1:A)
 | succ n ih =>
   rw[pow_succ,Nat.succ_mul]
   exact u8L ih a
lemma mif{A:Type*} [CommRing A]:aLo (localU (A:=A)) 0:=by
 unfold localU
 apply cL1
 ·simpa using cL3 (hPw (A:=A)) 2
 ·intro p q j b
  have d:=u8L (hPv (A:=A)) (cL3 (fu9 (A:=A)) 2)
  have a:(((ags (A:=A)*adW^2).coeff p).coeff q).coeff j =
    if p=1/\q=0/\j=2 then 1 else 0:=by
   unfold ags adW
   rw[<- map_pow,<- map_pow]
   cases p with
   | zero=>simp[Polynomial.coeff_X_mul_zero]
   | succ p' =>
     rw[Polynomial.coeff_X_mul]
     by_cases e:p'=0
     ·subst e
      simp only[Nat.reduceEqDiff, ↓reduceIte,true_and,Polynomial.coeff_C_zero,
       Polynomial.coeff_C,Polynomial.coeff_X_pow]
      by_cases f:q=0
      ·subst f;simp only[↓reduceIte,true_and];by_cases g:j=2<;>simp[g,eq_comm]
      ·simp[f]
     ·have c:p'+1≠1:=by omega
      simp only[e,c, ↓reduceIte,false_and,Polynomial.coeff_C,Polynomial.coeff_zero]
  rw[a] at b
  split_ifs at b with h
  ·omega
  ·exact absurd rfl b
lemma mig{A α:Type*} [CommRing A](T:Finset α)(f:α->LocalPoly A)(d:ℕ)
  (c:∀ x∈T,aLo (f x) d):aLo (∑ x∈T,f x) d:=by
 classical
 induction T using Finset.induction_on with
 | empty=>intro p q j b;simp at b
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact cL1 (c a (Finset.mem_insert_self a s))
    (ih fun x e=>c x (Finset.mem_insert_of_mem e))
lemma mie{A:Type*} [CommRing A](x0 y0:A)(e:ℕ×ℕ×ℕ×ℕ):
  aLo (udF x0 y0 e) (e.1+e.2.1):=by
 unfold udF
 have b:aLo (adW (A:=A)^e.1) e.1:=by simpa using cL3 fu9 e.1
 have c:aLo ((locC y0+locC x0*adW+aee)^e.2.1) e.2.1:=by
  have a:aLo (locC y0+locC x0*adW+aee) 1:=by
   apply cL1
   ·apply cL1 (fva (by omega) (cL2 y0))
    simpa using u8L (cL2 x0) fu9
   ·exact fva (by omega) hPw
  simpa using cL3 a e.2.1
 have d:aLo ((locC (x0^2)+ags)^e.2.2.2) 0:=by
  simpa using cL3 (cL1 (cL2 _) hPv) e.2.2.2
 have f:aLo ((locC (y0^2)+localU)^e.2.2.1) 0:=by
  simpa using cL3 (cL1 (cL2 _) mif) e.2.2.1
 simpa using u8L (u8L (u8L b c) d) f
private lemma lOL{K:Type*} [Field K](c v s:K)(d:s≠0)(p j:ℕ)
  (e:j<=2*p+1):
  c*s^(2*p+1-j)*v^j=s*(c*(v^j/s^j)*(s^2)^p):=by
 have a:s^(2*p+1-j)*s^j=s*(s^2)^p:=by
  rw[<- pow_mul,<- pow_succ',<- pow_add];congr 1;omega
 have b:s^j≠0:=pow_ne_zero j d
 apply mul_right_cancel₀ b
 calc
  c*s^(2*p+1-j)*v^j*s^j
   = c*v^j*(s^(2*p+1-j)*s^j):=by ring
  _=c*v^j*(s*(s^2)^p):=by rw[a]
  _=s*(c*(v^j/s^j*s^j)*(s^2)^p):=by rw[div_mul_cancel₀ _ b];ring
  _=s*(c*(v^j/s^j)*(s^2)^p)*s^j:=by ring
private lemma lOK{K:Type*} [Field K](s v a b:K)(c:s≠0):
  s*(a+b*(v/s))=v*b+s*a:=by
 calc
  s*(a+b*(v/s))
   = b*(v/s*s)+s*a:=by ring
  _=v*b+s*a:=by rw[div_mul_cancel₀ _ c];ring
private lemma hQg{R:Type*} [CommRing R](h2:(2:R)=0)(u v:R):
  (u+v)^2=u^2+v^2:=by
 linear_combination u*v*h2
private lemma mkV{R:Type*} [CommRing R](h2:(2:R)=0)(y0 x0 v a:R):
  y0+x0*a=(v+y0)+(v+x0*a):=by
 linear_combination -v*h2
private noncomputable def bi5 {K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K):
  LocalPoly (Polynomial F) →+* K:=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (ι.comp (Polynomial.C.comp Polynomial.C))
    (ι Polynomial.X/ι (Polynomial.C Polynomial.X)))
   (0:K))
  (ι (Polynomial.C (Polynomial.X^2)))
private noncomputable def buB {K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K)
  (x0:F)(y0:Polynomial F):ContactPoly (Polynomial F) →+* K:=
 Polynomial.eval₂RingHom (ι.comp (uiq x0 y0))
  (ι Polynomial.X/ι (Polynomial.C Polynomial.X))
private noncomputable def cPy (a:LocalPoly (Polynomial F)):BiPoly (Polynomial F):=
 ∑ p∈a.support, ∑ j∈((a.coeff p).coeff 0).support,
  Polynomial.C (Polynomial.C (((a.coeff p).coeff 0).coeff j)) *
   Polynomial.C (Polynomial.X^(2*p+1-j))*Polynomial.X^j
private lemma fOx{K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K)
  (c:Polynomial F):bi5 ι (locC c)=ι (Polynomial.C (Polynomial.C c)):=by
 simp only[bi5,locC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply]
private lemma fOy{K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K):
  bi5 ι adW=ι Polynomial.X/ι (Polynomial.C Polynomial.X):=by
 simp only[bi5,adW,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
private lemma fOA{K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K):
  bi5 ι aee=0:=by
 simp only[bi5,aee,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
private lemma fOz{K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K):
  bi5 ι ags=ι (Polynomial.C (Polynomial.X^2)):=by
 simp only[bi5,ags,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
private lemma mgX{K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K)
  (a:ι (Polynomial.C Polynomial.X)≠0):
  bi5 ι localU=ι (Polynomial.X^2):=by
 unfold localU
 rw[map_add,map_pow,map_mul,map_pow,fOA,fOz,fOy]
 simp only[zero_pow (by norm_num:2≠0),zero_add,div_pow,map_pow]
 exact mul_div_cancel₀ _ (pow_ne_zero 2 a)
private lemma mgW{K:Type*} [Field K] [CharP K 2]
  (ι:BiPoly (Polynomial F) →+* K)(a:ι (Polynomial.C Polynomial.X)≠0)
  (x0:F)(y0:Polynomial F)(e:ℕ×ℕ×ℕ×ℕ):
  bi5 ι (udF (C x0) y0 e)=buB ι x0 y0 (ucS e):=by
 have g:(2:K)=0:=CharTwo.two_eq_zero
 rcases e with ⟨n,o,m,l⟩
 unfold udF ucS
 simp only[map_mul,map_pow,map_add,fOy,fOx,fOA,fOz,
  mgX ι a,add_zero]
 have b:buB ι x0 y0 cR=ι Polynomial.X/ι (Polynomial.C Polynomial.X):=by
  simp only[buB,cR,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
 have c:buB ι x0 y0 cX=ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
  unfold buB cX
  rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,egi]
 have d:buB ι x0 y0 cY=ι (Polynomial.X+Polynomial.C (Polynomial.C y0)):=by
  unfold buB cY
  rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,egj]
 rw[b,c,d]
 have f:∀ u v:K,(u+v)^2=u^2+v^2:=hQg g
 have j:ι (Polynomial.C (Polynomial.C (C x0)))^2+ι (Polynomial.C Polynomial.X)^2 =
   ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0)))^2:=by
  rw[Polynomial.C_add,map_add,f,add_comm]
 have k:ι (Polynomial.C (Polynomial.C y0))^2+ι Polynomial.X^2 =
   ι (Polynomial.X+Polynomial.C (Polynomial.C y0))^2:=by
  rw[map_add,f,add_comm]
 have h:ι (Polynomial.C (Polynomial.C y0)) +
   ι (Polynomial.C (Polynomial.C (C x0)))*(ι Polynomial.X/ι (Polynomial.C Polynomial.X)) =
   ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) +
    ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))) *
     (ι Polynomial.X/ι (Polynomial.C Polynomial.X)):=by
  rw[Polynomial.C_add,map_add,map_add,add_mul]
  rw[mul_div_cancel₀ _ a]
  exact mkV g _ _ (ι Polynomial.X) (ι Polynomial.X/ι (Polynomial.C Polynomial.X))
 rw[j,k,h]
private lemma lpi{K:Type*} [Field K]
  (ι:BiPoly (Polynomial F) →+* K)(b:ι (Polynomial.C Polynomial.X)≠0)
  (x0:F)(y0:Polynomial F)(Fpoly:ContactPoly (Polynomial F))(a:Fpoly.natDegree<=1):
  ι (Polynomial.C Polynomial.X)*buB ι x0 y0 Fpoly =
   ι (Polynomial.X*ad8 (Fpoly.coeff 1) x0 y0 +
    Polynomial.C Polynomial.X*ad8 (Fpoly.coeff 0) x0 y0):=by
 have c:Fpoly=Polynomial.C (Fpoly.coeff 0)+Polynomial.C (Fpoly.coeff 1)*Polynomial.X:=by
  ext m
  cases m with
  | zero=>simp
  | succ m' =>
    cases m' with
    | zero=>simp
    | succ m'' =>
      have d:Fpoly.natDegree < m''.succ.succ:=lt_of_le_of_lt a (by omega)
      rw[Polynomial.coeff_eq_zero_of_natDegree_lt d]
      simp[Polynomial.coeff_mul_X]
 conv_lhs=>rw[c]
 simp only[buB,map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
  Polynomial.eval₂_X,RingHom.comp_apply,u0S]
 exact lOK (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X)
  (ι (ad8 (Fpoly.coeff 0) x0 y0)) (ι (ad8 (Fpoly.coeff 1) x0 y0)) b
private lemma l2s{K:Type*} [Field K]
  (ι:BiPoly (Polynomial F) →+* K)(b:ι (Polynomial.C Polynomial.X)≠0)
  (a:LocalPoly (Polynomial F))(d:aLo a 1):
  ι (cPy a)=ι (Polynomial.C Polynomial.X)*bi5 ι a:=by
 have c:bi5 ι a =
   ∑ p∈a.support, ∑ j∈((a.coeff p).coeff 0).support,
    ι (Polynomial.C (Polynomial.C (((a.coeff p).coeff 0).coeff j))) *
     (ι Polynomial.X/ι (Polynomial.C Polynomial.X))^j *
     ι (Polynomial.C (Polynomial.X^2))^p:=by
  unfold bi5
  change Polynomial.eval₂ _ _ a=_
  rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply Finset.sum_congr rfl;intro p _
  change Polynomial.eval₂ _ (0:K) (a.coeff p)*_=_
  rw[Polynomial.eval₂_at_zero]
  change Polynomial.eval₂ _ (ι Polynomial.X/ι (Polynomial.C Polynomial.X)) ((a.coeff p).coeff 0)*_=_
  rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro j _
  rfl
 rw[c,Finset.mul_sum]
 unfold cPy;rw[map_sum]
 apply Finset.sum_congr rfl;intro p _
 rw[map_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro j k
 have f:((a.coeff p).coeff 0).coeff j≠0:=Polynomial.mem_support_iff.mp k
 have e:j<=2*p+1:=d p 0 j f
 have g:ι (Polynomial.C (Polynomial.X^2))=ι (Polynomial.C Polynomial.X)^2:=by
  rw[<- map_pow,Polynomial.C_pow]
 have h:ι (Polynomial.C (Polynomial.X^(2*p+1-j))) =
   ι (Polynomial.C Polynomial.X)^(2*p+1-j):=by
  rw[<- map_pow,Polynomial.C_pow]
 rw[map_mul,map_mul,h,map_pow,g,div_pow]
 exact lOL (ι (Polynomial.C (Polynomial.C (((a.coeff p).coeff 0).coeff j))))
  (ι Polynomial.X) (ι (Polynomial.C Polynomial.X)) b p j e
private lemma li3{k:ℕ}(c:LocalPoly (Polynomial F))
  (d:aLo c 1)(g:twOrdGE c k):
  ast (cPy c) (2*k+1):=by
 unfold cPy
 apply u6N;intro p _
 apply u6N;intro j o
 have e:((c.coeff p).coeff 0).coeff j≠0:=Polynomial.mem_support_iff.mp o
 have m:j<=2*p+1:=d p 0 j e
 have r:k<=p:=by
  by_contra q
  have n:=g p 0 (by omega)
  exact e (by rw[show (c.coeff p).coeff 0=0 from n,Polynomial.coeff_zero])
 rw[mul_assoc]
 apply u6L
 have f:ast (Polynomial.C (Polynomial.X^(2*p+1-j))*Polynomial.X^j:BiPoly (Polynomial F))
   ((2*p+1-j)+j):=by
  apply u6M
  ·intro a b h
   by_cases l:b=0
   ·subst l;rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X_pow]
    simp[show a≠2*p+1-j by omega]
   ·rw[Polynomial.coeff_C,if_neg l,Polynomial.coeff_zero]
  ·intro a b h
   rw[Polynomial.coeff_X_pow]
   split_ifs with l
   ·omega
   ·simp
 exact hFf (by omega) f
private lemma l4P(e:ℕ×ℕ×ℕ×ℕ):
  (ucS (A:=Polynomial F) e).natDegree<=e.1+e.2.1:=by
 unfold ucS cR cY cX
 refine Polynomial.natDegree_mul_le.trans ?_
 have d:((Polynomial.C Polynomial.X^2:ContactPoly (Polynomial F))^e.2.2.1).natDegree=0:=by
  rw[<- map_pow,<- map_pow,Polynomial.natDegree_C]
 rw[d,add_zero]
 refine Polynomial.natDegree_mul_le.trans ?_
 have c:((Polynomial.C (Polynomial.C Polynomial.X)^2:ContactPoly (Polynomial F))^e.2.2.2).natDegree=0:=by
  rw[<- map_pow,<- map_pow,Polynomial.natDegree_C]
 rw[c,add_zero]
 have b:=Polynomial.natDegree_mul_le (p:=(Polynomial.X:ContactPoly (Polynomial F))^e.1)
  (q:=(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X)^e.2.1)
 have g:((Polynomial.X:ContactPoly (Polynomial F))^e.1).natDegree<=e.1:=
  Polynomial.natDegree_X_pow_le _
 have a:(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X:
   ContactPoly (Polynomial F)).natDegree<=1:=by
  refine(Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact Polynomial.natDegree_mul_le.trans (by simp)
 have f:((Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X:
   ContactPoly (Polynomial F))^e.2.1).natDegree<=e.2.1:=
  Polynomial.natDegree_pow_le.trans (by nlinarith)
 omega
private lemma li5{K:Type*} [Field K] [CharP K 2]
  (ι:BiPoly (Polynomial F) →+* K)(f:Function.Injective ι)
  {wY W_F k:ℕ}(s:0<wY)
  (x0:F)(y0:Polynomial F)
  (a:KerDIdx wY W_F 1->Polynomial F)
  (r:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (a e)*udF (C x0) y0 e.1) k):
  let Fpoly:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1
  let o:=ad8 (Fpoly.coeff 0) x0 y0
  let p:=ad8 (Fpoly.coeff 1) x0 y0
  ast (Polynomial.X*p+Polynomial.C Polynomial.X*o) (2*k+1):=by
 classical
 intro Fpoly o p
 have j:(Polynomial.C Polynomial.X:BiPoly (Polynomial F))≠0:=by
  intro u;exact Polynomial.X_ne_zero (Polynomial.C_eq_zero.mp u)
 have b:ι (Polynomial.C Polynomial.X)≠0:=by
  intro u;exact j (f (by rw[map_zero];exact u))
 set c:LocalPoly (Polynomial F):= ∑ e:KerDIdx wY W_F 1,locC (a e)*udF (C x0) y0 e.1
 have h:bi5 ι c=buB ι x0 y0 Fpoly:=by
  dsimp only[c,Fpoly]
  rw[map_sum,map_sum]
  apply Finset.sum_congr rfl;intro e _
  rw[map_mul,map_mul,fOx,mgW ι b x0 y0 e.1]
  have l:buB ι x0 y0 (cC (a e))=ι (Polynomial.C (Polynomial.C (a e))):=by
   unfold buB cC
   rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
  rw[l]
 have g:Fpoly.natDegree<=1:=by
  dsimp only[Fpoly]
  refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
  dsimp only[Function.comp_apply]
  have m:=(uew wY W_F 1 s e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine Polynomial.natDegree_mul_le.trans ?_
  have v:(cC (a e)).natDegree=0:=by unfold cC;simp
  have w:=l4P (F:=F) e.1
  omega
 have d:aLo c 1:=by
  apply mig;intro e _
  have m:=(uew wY W_F 1 s e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  have v:=u8L (cL2 (a e)) (mie (C x0) y0 e.1)
  rw[zero_add] at v
  exact fva m.2.1 v
 have t:=lpi ι b x0 y0 Fpoly g
 have n:=l2s ι b c d
 have q:Polynomial.X*p+Polynomial.C Polynomial.X*o=cPy c:=
  f (by rw[<- t,<- h,n])
 rw[q]
 exact li3 c d r
lemma hFg{wY W_F k:ℕ}(d:0<wY)
  (x0:F)(y0:Polynomial F)
  (a:KerDIdx wY W_F 1->Polynomial F)
  (c:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (a e)*udF (C x0) y0 e.1) k):
  let Fpoly:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1
  let f:=ad8 (Fpoly.coeff 0) x0 y0
  let g:=ad8 (Fpoly.coeff 1) x0 y0
  ast (Polynomial.X*g+Polynomial.C Polynomial.X*f) (2*k+1):=by
 let K:=FractionRing (BiPoly (Polynomial F))
 let ι:BiPoly (Polynomial F) →+* K:=algebraMap (BiPoly (Polynomial F)) K
 have b:Function.Injective ι:=IsFractionRing.injective (BiPoly (Polynomial F)) K
 haveI:CharP K 2:=charP_of_injective_ringHom b 2
 exact li5 ι b d x0 y0 a c
lemma dhC{wY W_F k:ℕ}(x:0<wY)
  (x0:F)(y0:Polynomial F)
  (c:KerDIdx wY W_F 1->Polynomial F)
  (v:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (c e)*udF (C x0) y0 e.1) k):
  let Fpoly:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W_F 1,cC (c e)*ucS e.1
  ast (ad8 (Fpoly.coeff 0) x0 y0) (2*k-1) /\
  ast (ad8 (Fpoly.coeff 1) x0 y0) (2*k-1):=by
 intro Fpoly
 let d:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have f:Function.Injective d:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 haveI:CharP (RatFunc F) 2:=charP_of_injective_ringHom f 2
 let h:LocalPoly (Polynomial F) →+* LocalPoly (RatFunc F):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom d))
 have m:twOrdGE (∑ e:KerDIdx wY W_F 1,
   locC (d (c e))*udF (d (C x0)) (d y0) e.1) k:=by
  have l:h (∑ e:KerDIdx wY W_F 1,locC (c e)*udF (C x0) y0 e.1) =
    ∑ e:KerDIdx wY W_F 1,locC (d (c e))*udF (d (C x0)) (d y0) e.1:=by
   rw[map_sum]
   apply Finset.sum_congr rfl;intro e _
   rw[map_mul];congr 1
   ·unfold locC;simp[h]
   ·unfold udF localU adW aee ags locC
    simp[h,map_mul,map_pow,map_add]
  intro p q w
  rw[<- l]
  unfold acO h
  simp only[Polynomial.coe_mapRingHom,Polynomial.coeff_map]
  rw[show ((∑ e:KerDIdx wY W_F 1,locC (c e)*udF (C x0) y0 e.1).coeff p).coeff q=0
   from v p q w,Polynomial.map_zero]
 have n:=NQ.dh7 (F:=RatFunc F) x (d (C x0)) (d y0)
  (fun e=>d (c e)) m
 have g:∀ r:ℕ,
   aQ4 (ad8 (Fpoly.coeff r) x0 y0) =
    tU (d (C x0)) (d y0)
     ((∑ e:KerDIdx wY W_F 1,cC (d (c e))*ucS e.1).coeff r):=by
  intro r
  have o:adY Fpoly = ∑ e:KerDIdx wY W_F 1,cC (d (c e))*ucS e.1:=by
   dsimp only[Fpoly]
   rw[map_sum]
   apply Finset.sum_congr rfl;intro e _
   rw[map_mul];congr 1
   ·unfold cC adY aQ4
    simp only[Polynomial.coe_mapRingHom,Polynomial.map_C]
    rfl
   ·unfold ucS cR cY cX adY aQ4
    simp only[Polynomial.coe_mapRingHom,Polynomial.map_mul,Polynomial.map_pow,
     Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  have j:aQ4 (Fpoly.coeff r) =
    (∑ e:KerDIdx wY W_F 1,cC (d (c e))*ucS e.1).coeff r:=by
   rw[<- o];simp[adY]
  rw[<- j]
  generalize Fpoly.coeff r=Q
  have s:(Polynomial.mapRingHom d).comp (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x0))) =
    (Polynomial.compRingHom (Polynomial.C (d (Polynomial.C x0))+Polynomial.X)).comp (Polynomial.mapRingHom d):=by
   apply RingHom.ext;intro p
   simp only[RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coe_compRingHom,
    Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,add_comm]
  unfold ad8 Polynomial.Bivariate.shift tU aQ4
  simp only[Polynomial.coe_mapRingHom,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,
   Polynomial.map_C,Polynomial.map_map]
  rw[s,add_comm (Polynomial.C (Polynomial.C (d y0))) Polynomial.X]
  simp only[Polynomial.coe_compRingHom,Polynomial.C_comp,Polynomial.map_C]
  rfl
 constructor
 ·intro a b u
  have t:=n.1 a b u
  rw[<- g 0] at t
  simp only[aQ4,Polynomial.coe_mapRingHom,Polynomial.coeff_map] at t
  exact f (t.trans (map_zero d).symm)
 ·intro a b u
  have t:=n.2 a b u
  rw[<- g 1] at t
  simp only[aQ4,Polynomial.coe_mapRingHom,Polynomial.coeff_map] at t
  exact f (t.trans (map_zero d).symm)
noncomputable def uio (c d:BiPoly (Polynomial F))(s:ℕ)
  (e:ℕ×ℕ×ℕ×ℕ):BiPoly (Polynomial F):=
 let(q,j,a,b):=e
 (Polynomial.X*d+Polynomial.C Polynomial.X*c)^q *
  c^j*d^(s-q-j)*(Polynomial.C (Polynomial.X^2))^a*(Polynomial.X^2)^b
lemma hFd(e f:BiPoly (Polynomial F))(k m s q j a b:ℕ)
  (w:q+j<=s)(v:m<=q+a+b)
  (u:ast (Polynomial.X*f+Polynomial.C Polynomial.X*e) (2*k+1))
  (h0:ast e (2*k-1))(h1:ast f (2*k-1)):
  ast (uio e f s (q,j,a,b))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 unfold uio
 have n:=dhB u q
 have o:=dhB h0 j
 have p:=dhB h1 (s-q-j)
 have r:=dhB (li1 (A:=Polynomial F)) a
 have t:=dhB (li2 (A:=Polynomial F)) b
 have c:=u6M (u6M (u6M (u6M n o) p) r) t
 apply hFf _ c
 split_ifs with l
 ·subst l;simp only[Nat.mul_zero,Nat.zero_add,mul_one,Nat.zero_sub,mul_zero,add_zero]
  omega
 ·have h:2*k+1=(2*k-1)+2:=by omega
  have g:q*(2*k+1)+j*(2*k-1)+(s-q-j)*(2*k-1)+a*2+b*2 =
    2*(q+a+b)+s*(2*k-1):=by
   have d:q+j+(s-q-j)=s:=by omega
   rw[h]
   calc
    q*((2*k-1)+2)+j*(2*k-1)+(s-q-j)*(2*k-1)+a*2+b*2
     = 2*(q+a+b)+(q+j+(s-q-j))*(2*k-1):=by ring
    _=2*(q+a+b)+s*(2*k-1):=by rw[d]
  rw[g]
  omega
private lemma mkT{R:Type*} [CommRing R](h2:(2:R)=0)(v s s0 a:R):
  s^2*s0^2=v^2*a^2+(v*a+s*s0)^2:=by
 linear_combination -(v*a*s*s0+v^2*a^2)*h2
private lemma mkU{R:Type*} [CommRing R](W s0 c x2 d:R)
  (q e a b t:ℕ)(f:x2*s0^2=d*c^2+W^2):
  W^q*s0^(e+2)*c^t*x2^(a+1)*d^b =
   W^q*s0^e*c^(t+2)*x2^a*d^(b+1) +
   W^(q+2)*s0^e*c^t*x2^a*d^b:=by
 rw[pow_add s0 e 2,pow_succ x2 a,pow_add c t 2,pow_succ d b,pow_add W q 2]
 linear_combination (W^q*s0^e*c^t*x2^a*d^b)*f
lemma lME(c d:BiPoly (Polynomial F))(s q j a b:ℕ)
  (l:q+j<=s)(m:2<=j):
  uio c d s (q,j,a+1,b) =
   uio c d s (q,j-2,a,b+1) +
   uio c d s (q+2,j-2,a,b):=by
 unfold uio
 dsimp only
 have h:(2:BiPoly (Polynomial F))=0:=by
  have:(2:Polynomial F)=0:=by simp[CharTwo.two_eq_zero]
  rw[show (2:BiPoly (Polynomial F))=Polynomial.C (Polynomial.C (2:Polynomial F)) by
   rw[show (2:BiPoly (Polynomial F))=1+1 by norm_num,
    show (2:Polynomial F)=1+1 by norm_num,map_add,map_one,map_add,map_one],
   this,map_zero,map_zero]
 have k:Polynomial.C (Polynomial.X^2)*c^2 =
   Polynomial.X^2*d^2+(Polynomial.X*d+Polynomial.C Polynomial.X*c)^2:=by
  rw[Polynomial.C_pow]
  exact mkT h Polynomial.X (Polynomial.C Polynomial.X) c d
 have g:c^j=c^(j-2+2):=congrArg (c ^ ·) (by omega)
 have f:s-q-(j-2)=(s-q-j)+2:=by omega
 have e:s-(q+2)-(j-2)=s-q-j:=by omega
 rw[g,f,e]
 exact mkU (Polynomial.X*d+Polynomial.C Polynomial.X*c)
  c d (Polynomial.C (Polynomial.X^2)) (Polynomial.X^2) q (j-2) a b (s-q-j) k
lemma edZ(d e:BiPoly (Polynomial F))
  (k m s q j a b:ℕ)(p:q+j<=s)
  (y:ast (Polynomial.X*e+Polynomial.C Polynomial.X*d) (2*k+1))
  (h0:ast d (2*k-1))(h1:ast e (2*k-1)):
  ast (uio d e s (q,j,a,b) -
   ∑ c:IL m s,
    Polynomial.C (Polynomial.C ((ufB m s q j a b c:ℕ):Polynomial F)) *
     uio d e s c.1)
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 induction a generalizing q j b with
 | zero =>
   by_cases w:q+0+b < m
   ·have o:(q,j,0,b)∈uvv m s:=
     (ujg m s q j 0 b).mpr ⟨p,w,Or.inr rfl⟩
    have f:(∑ c:IL m s,
      Polynomial.C (Polynomial.C ((ufB m s q j 0 b c:ℕ):Polynomial F)) *
       uio d e s c.1)=uio d e s (q,j,0,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,0,b),o⟩]
     ·simp[ufB]
     ·intro c _ t
      have g:c.1≠(q,j,0,b):=fun h=>t (Subtype.ext h)
      simp[ufB,g]
     ·intro h;exact absurd (Finset.mem_univ _) h
    rw[f,sub_self];exact fmy _
   ·have f:(∑ c:IL m s,
      Polynomial.C (Polynomial.C ((ufB m s q j 0 b c:ℕ):Polynomial F)) *
       uio d e s c.1)=0:=by
     apply Finset.sum_eq_zero;intro c _
     rcases c with ⟨⟨A,z,B,x⟩,v⟩
     have g:(A,z,B,x)≠(q,j,0,b):=by
      intro h;simp only[Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      have:=((ujg m s A z 0 x).mp v).2.1;omega
     simp[ufB,g]
    rw[f,sub_zero]
    exact hFd d e k m s q j 0 b p (by omega) y h0 h1
 | succ a ih =>
   by_cases n:m<=q+(a+1)+b
   ·have f:(∑ c:IL m s,
      Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b c:ℕ):Polynomial F)) *
       uio d e s c.1)=0:=by
     apply Finset.sum_eq_zero;intro c _
     simp[ufB,n]
    rw[f,sub_zero]
    exact hFd d e k m s q j (a+1) b p n y h0 h1
   ·by_cases r:j<2
    ·have o:(q,j,a+1,b)∈uvv m s:=
      (ujg m s q j (a+1) b).mpr ⟨p,by omega,Or.inl r⟩
     have f:(∑ c:IL m s,
       Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b c:ℕ):Polynomial F)) *
        uio d e s c.1)=uio d e s (q,j,a+1,b):=by
      rw[Finset.sum_eq_single ⟨(q,j,a+1,b),o⟩]
      ·simp[ufB,n,r]
      ·intro c _ t
       have g:c.1≠(q,j,a+1,b):=fun h=>t (Subtype.ext h)
       simp[ufB,n,r,g]
      ·intro h;exact absurd (Finset.mem_univ _) h
     rw[f,sub_self];exact fmy _
    ·have u:=lME d e s q j a b p (by omega)
     have l:(∑ c:IL m s,
       Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b c:ℕ):Polynomial F)) *
        uio d e s c.1) =
       (∑ c:IL m s,
        Polynomial.C (Polynomial.C ((ufB m s q (j-2) a (b+1) c:ℕ):Polynomial F)) *
         uio d e s c.1) +
       (∑ c:IL m s,
        Polynomial.C (Polynomial.C ((ufB m s (q+2) (j-2) a b c:ℕ):Polynomial F)) *
         uio d e s c.1):=by
      rw[<- Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro c _
      simp only[ufB,n,r, ↓reduceIte,Nat.cast_add,map_add,add_mul]
     rw[u,l,show ∀ x1 x2 y1 y2:BiPoly (Polynomial F),
      (x1+x2)-(y1+y2)=(x1-y1)+(x2-y2) by intros;ring]
     exact edY (ih q (j-2) (b+1) (by omega)) (ih (q+2) (j-2) b (by omega))
noncomputable def ur8 (a b:BiPoly (Polynomial F))(s:ℕ)
  (x0:F)(y0:Polynomial F)(c d:ℕ×ℕ×ℕ×ℕ):BiPoly (Polynomial F):=
 let(k1,r1,b1,a1):=c
 let(q2,j2,a2,b2):=d
 ∑ a'∈Finset.range (a1+1), ∑ b'∈Finset.range (b1+1),
  Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((Polynomial.C x0)^2)^(a1-a') *
   ((Nat.choose b1 b':Polynomial F)*(y0^2)^(b1-b')))) *
  (if r1=0 then
   uio a b s (q2,k1+j2,a'+a2,b'+b2)
   else
   Polynomial.C (Polynomial.C y0)*uio a b s (q2,k1+j2,a'+a2,b'+b2) +
   Polynomial.C (Polynomial.C (Polynomial.C x0))*uio a b s (q2,k1+1+j2,a'+a2,b'+b2) +
   uio a b s (q2+1,k1+j2,a'+a2,b'+b2))
private lemma lMD{K:Type*} [Field K]
  (x y d c:K)(e:c≠0)(s q j a b:ℕ)(h:q+j<=s):
  (y*c+x*d)^q*d^j*c^(s-q-j)*(x^2)^a*(y^2)^b =
   c^s*((y+x*(d/c))^q*(d/c)^j*(x^2)^a*(y^2)^b):=by
 have f:y*c+x*d=c*(y+x*(d/c)):=by field_simp[e]
 have g:c^q*c^(s-q-j)*c^j=c^s:=by
  rw[<- pow_add,<- pow_add,show q+(s-q-j)+j=s by omega]
 rw[f,mul_pow,div_pow,<- g]
 field_simp[e]
private lemma mkF{K:Type*} [Field K]
  (c e a:K)(d:a≠0)(s j:ℕ)(f:j<=s):
  c*e^j*a^(s-j)=a^s*(c*(e^j/a^j)):=by
 have b:a^(s-j)*a^j=a^s:=by rw[<- pow_add,Nat.sub_add_cancel f]
 rw[<- b]
 field_simp[d]
private lemma fAb{A:Type*} [CommRing A] [CharP A 2]{wY W s:ℕ}(d:0<wY)(c:KerDIdx wY W s->A):
  (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).natDegree<=s:=
 ((upr (by omega) _).mpr ⟨c,rfl,fun n f=>by
  funext ⟨⟨k,r,b,a⟩,he⟩
  have o:=((uew wY W s d k r b a).mp he).1
  rcases(show r=0\/r=1 by omega) with rfl|rfl
  ·have h:=congrArg (fun P:ContactPoly A=>((P.coeff k).coeff (2*b)).coeff (2*a)) f.symm
   rw[uha d,uha d] at h;simpa [he] using h
  ·have h:=congrArg (fun P:ContactPoly A=>((P.coeff k).coeff (2*b+1)).coeff (2*a)) f.symm
   rw[uha d,uha d] at h
   have g:(2*b+1)%2=1:=by omega
   have j:(2*a)%2=0:=by omega
   have l:(2*b+1)/2=b:=by omega
   have m:(2*a)/2=a:=by omega
   simpa [g,j,l,m,he] using h⟩).2.1
private lemma l0w{K:Type*} [Field K] [CharP K 2]
  (ι:BiPoly (Polynomial F) →+* K)(D:Function.Injective ι)
  {wY W_F W m s k:ℕ}(wc:0<wY)(hs:1<=s)
  (x0:F)(y0:Polynomial F)
  (g:KerDIdx wY W_F 1->Polynomial F)
  (n:KerDIdx wY W s->Polynomial F)
  (T:IL (m-k) (s-1)->Polynomial F)
  (ws:(∑ e:KerDIdx wY W_F 1,cC (g e)*ucS e.1).coeff 1≠0):
  let Fpoly:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W_F 1,cC (g e)*ucS e.1
  let f:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W s,cC (n e)*ucS e.1
  let o:BiPoly (Polynomial F):=ad8 (Fpoly.coeff 0) x0 y0
  let h:BiPoly (Polynomial F):=ad8 (Fpoly.coeff 1) x0 y0
  let U:BiPoly (Polynomial F):= ∑ e:KerDIdx wY W s,
   Polynomial.C (Polynomial.C (n e))*ur8 o h s x0 y0 e.1 (0,0,0,0)
  let J:BiPoly (Polynomial F):= ∑ b:IL (m-k) (s-1),
   Polynomial.C (Polynomial.C (T b)) *
    (∑ z:KerDIdx wY W_F 1,
     Polynomial.C (Polynomial.C (g z))*ur8 o h s x0 y0 z.1 b.1)
  ad8 (Polynomial.resultant Fpoly f 1 s) x0 y0=U-J:=by
 classical
 intro Fpoly f o h U J
 have V:(2:K)=0:=CharTwo.two_eq_zero
 have O:h≠0:=(u4k (Fpoly.coeff 1) x0 y0).not.mpr ws
 have w:ι h≠0:=fun h0=>O (D (by rw[map_zero];exact h0))
 let B:K:=ι o/ι h
 let d:LocalPoly (Polynomial F) →+* K:=
  Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (ι.comp (Polynomial.C.comp Polynomial.C)) B)
    (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*B))
   (ι (Polynomial.C (Polynomial.X^2)))
 have E:∀ c:Polynomial F,d (locC c)=ι (Polynomial.C (Polynomial.C c)):=fun c=>by
  simp[d,locC]
 have G:d adW=B:=by simp[d,adW]
 have I:d aee=ι Polynomial.X+ι (Polynomial.C Polynomial.X)*B:=by simp[d,aee]
 have H:d ags=ι (Polynomial.C (Polynomial.X^2)):=by simp[d,ags]
 have N:d localU=ι (Polynomial.X^2):=by
  unfold localU
  rw[map_add,map_pow,map_mul,map_pow,I,H,G]
  have wv:(ι Polynomial.X+ι (Polynomial.C Polynomial.X)*B)^2 =
    ι (Polynomial.X^2)+ι (Polynomial.C (Polynomial.X^2))*B^2:=by
   have:ι (Polynomial.C Polynomial.X)^2=ι (Polynomial.C (Polynomial.X^2)):=by
    simp only[<- map_pow]
   calc
    (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*B)^2
     = ι Polynomial.X^2+2*(ι Polynomial.X*(ι (Polynomial.C Polynomial.X)*B)) +
       ι (Polynomial.C Polynomial.X)^2*B^2:=by ring
    _=ι (Polynomial.X^2)+ι (Polynomial.C (Polynomial.X^2))*B^2:=by
       rw[V,this,<- map_pow];ring
  rw[wv]
  have wm:ι (Polynomial.C (Polynomial.X^2))*B^2 +
    ι (Polynomial.C (Polynomial.X^2))*B^2=0:=by
   calc
    _=(2:K)*(ι (Polynomial.C (Polynomial.X^2))*B^2):=by ring
    _=0:=by rw[V,zero_mul]
  rw[add_assoc,wm,add_zero]
 have l:∀ e:ℕ×ℕ×ℕ×ℕ,e.1+e.2.1<=s ->
   ι (uio o h s e)=(ι h)^s*d (SI e):=by
  rintro⟨q,j,a,b⟩ hqs
  dsimp only at hqs
  unfold uio SI
  simp only[map_mul,map_pow,map_add,I,G,H,N]
  exact lMD (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X)
   (ι o) (ι h) w s q j a b hqs
 have t:∀ (z e2:ℕ×ℕ×ℕ×ℕ),z.2.1<2->z.1+z.2.1+e2.1+e2.2.1<=s ->
   ι (ur8 o h s x0 y0 z e2) =
    (ι h)^s*d (udF (C x0) y0 z*SI e2):=by
  rintro⟨k1,r1,b1,a1⟩ ⟨q2,j2,a2,b2⟩ hr1 hqs
  dsimp only at hr1 hqs ⊢
  unfold ur8 udF
  have wa:(locC ((C x0)^2)+ags)^a1 =
    ∑ p∈Finset.range (a1+1),locC ((Nat.choose a1 p:Polynomial F)*((C x0)^2)^(a1-p))*ags^p:=by
   rw[add_comm,add_pow (R:=LocalPoly (Polynomial F))]
   apply Finset.sum_congr rfl;intro p _
   have hc:locC ((C x0)^2)^(a1-p)*(Nat.choose a1 p:LocalPoly (Polynomial F)) =
     locC ((Nat.choose a1 p:Polynomial F)*((C x0)^2)^(a1-p)):=by
    unfold locC;simp only[map_mul,map_pow,map_natCast];ring
   rw[mul_assoc,hc];ring
  have wb:(locC (y0^2)+localU)^b1 =
    ∑ r∈Finset.range (b1+1),locC ((Nat.choose b1 r:Polynomial F)*(y0^2)^(b1-r))*localU^r:=by
   rw[add_comm,add_pow (R:=LocalPoly (Polynomial F))]
   apply Finset.sum_congr rfl;intro r _
   have hc:locC (y0^2)^(b1-r)*(Nat.choose b1 r:LocalPoly (Polynomial F)) =
     locC ((Nat.choose b1 r:Polynomial F)*(y0^2)^(b1-r)):=by
    unfold locC;simp only[map_mul,map_pow,map_natCast];ring
   rw[mul_assoc,hc];ring
  rw[wa,wb]
  rcases(show r1=0\/r1=1 by omega) with rfl | rfl
  ·simp only[↓reduceIte,pow_zero,mul_one]
   have x:adW^k1 *
     (∑ p∈Finset.range (a1+1),locC ((Nat.choose a1 p:Polynomial F)*((C x0)^2)^(a1-p))*ags^p) *
     (∑ r∈Finset.range (b1+1),locC ((Nat.choose b1 r:Polynomial F)*(y0^2)^(b1-r))*localU^r) *
     SI (q2,j2,a2,b2) =
     ∑ p∈Finset.range (a1+1), ∑ r∈Finset.range (b1+1),
      locC ((Nat.choose a1 p:Polynomial F)*((C x0)^2)^(a1-p) *
       ((Nat.choose b1 r:Polynomial F)*(y0^2)^(b1-r))) *
       SI (q2,k1+j2,p+a2,r+b2):=by
    conv_lhs=>arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro p _
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro r _
    unfold SI locC;simp only[map_mul,pow_add];ring
   rw[x,map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro p _
   rw[map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro r _
   simp only[map_mul,E]
   rw[l (q2,k1+j2,p+a2,r+b2) (by dsimp;omega)]
   ring
  ·simp only[one_ne_zero, ↓reduceIte,pow_one]
   have x:adW^k1*(locC y0+locC (C x0)*adW+aee) *
     (∑ p∈Finset.range (a1+1),locC ((Nat.choose a1 p:Polynomial F)*((C x0)^2)^(a1-p))*ags^p) *
     (∑ r∈Finset.range (b1+1),locC ((Nat.choose b1 r:Polynomial F)*(y0^2)^(b1-r))*localU^r) *
     SI (q2,j2,a2,b2) =
     ∑ p∈Finset.range (a1+1), ∑ r∈Finset.range (b1+1),
      locC ((Nat.choose a1 p:Polynomial F)*((C x0)^2)^(a1-p) *
       ((Nat.choose b1 r:Polynomial F)*(y0^2)^(b1-r))) *
      (locC y0*SI (q2,k1+j2,p+a2,r+b2) +
       locC (C x0)*SI (q2,k1+1+j2,p+a2,r+b2) +
       SI (q2+1,k1+j2,p+a2,r+b2)):=by
    conv_lhs=>arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro p _
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro r _
    unfold SI locC;simp only[map_mul,pow_add,pow_succ];ring
   rw[x,map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro p _
   rw[map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro r _
   simp only[map_mul,map_add,E]
   rw[l (q2,k1+j2,p+a2,r+b2) (by dsimp;omega),
     l (q2,k1+1+j2,p+a2,r+b2) (by dsimp;omega),
     l (q2+1,k1+j2,p+a2,r+b2) (by dsimp;omega)]
   ring
 let χK:ContactPoly (Polynomial F) →+* K:=
  Polynomial.eval₂RingHom (ι.comp (uiq x0 y0)) B
 have y:∀ e:ℕ×ℕ×ℕ×ℕ,d (udF (C x0) y0 e)=χK (ucS e):=by
  intro⟨k1,r1,b1,a1⟩
  unfold udF ucS
  simp only[map_mul,map_pow,map_add,G,E,I,H,N]
  have wf:χK cR=B:=by simp[χK,cR]
  have wg:χK cX=ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
   simp[χK,cX,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,egi]
  have wh:χK cY=ι (Polynomial.X+Polynomial.C (Polynomial.C y0)):=by
   simp[χK,cY,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,egj]
  rw[wf,wg,wh]
  have wi:∀ u v:K,(u+v)^2=u^2+v^2:=hQg V
  have wq:ι (Polynomial.C (Polynomial.C (C x0)))^2+ι (Polynomial.C Polynomial.X)^2 =
    ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0)))^2:=by
   rw[Polynomial.C_add,map_add,wi,add_comm]
  have wr:ι (Polynomial.C (Polynomial.C y0))^2+ι Polynomial.X^2 =
    ι (Polynomial.X+Polynomial.C (Polynomial.C y0))^2:=by
   rw[map_add,wi,add_comm]
  have wl:ι (Polynomial.C (Polynomial.C y0))+ι (Polynomial.C (Polynomial.C (C x0)))*B +
     (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*B) =
    ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) +
     ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0)))*B:=by
   rw[Polynomial.C_add,map_add,map_add];ring
  rw[wq,wr,wl]
 have L:Fpoly.natDegree<=1:=fAb wc g
 have we:χK Fpoly=0:=by
  have wj:Fpoly=Polynomial.C (Fpoly.coeff 0)+Polynomial.C (Fpoly.coeff 1)*Polynomial.X:=by
   ext m
   cases m with
   | zero=>simp
   | succ m' =>
     cases m' with
     | zero=>simp
     | succ m'' =>
       have wt:Fpoly.natDegree < m''.succ.succ:=lt_of_le_of_lt L (by omega)
       rw[Polynomial.coeff_eq_zero_of_natDegree_lt wt]
       simp[Polynomial.coeff_mul_X]
  rw[wj]
  simp only[χK,map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,
   RingHom.comp_apply,u0S,B]
  change ι o+ι h*(ι o/ι h)=0
  rw[mul_div_cancel₀ _ w]
  calc
   ι o+ι o=(2:K)*ι o:=by ring
   _=0:=by rw[V,zero_mul]
 have P:ι J=0:=by
  dsimp only[J];rw[map_sum]
  apply Finset.sum_eq_zero;intro b _
  rw[map_mul,map_sum]
  have i:(∑ z:KerDIdx wY W_F 1,
    ι (Polynomial.C (Polynomial.C (g z))*ur8 o h s x0 y0 z.1 b.1))=0:=by
   have h1:∀ z:KerDIdx wY W_F 1,
     ι (Polynomial.C (Polynomial.C (g z))*ur8 o h s x0 y0 z.1 b.1) =
     (ι h)^s*d (SI b.1) *
      (χK (cC (g z)*ucS z.1)):=by
    intro z
    have wk:=(uew wY W_F 1 wc z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2).mp z.2
    have wu:=((ujg (m-k) (s-1) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
    rw[map_mul,t z.1 b.1 wk.1 (by omega),map_mul,y,map_mul]
    have S:χK (cC (g z))=ι (Polynomial.C (Polynomial.C (g z))):=by
     simp[χK,cC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
    rw[S];ring
   simp_rw[h1,<- Finset.mul_sum,<- map_sum]
   change (ι h)^s*d (SI b.1)*χK Fpoly=0
   rw[we,mul_zero]
  rw[i,mul_zero]
 have wd:ι U=(ι h)^s*χK f:=by
  dsimp only[U,f];rw[map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro e _
  have wo:=(uew wY W s wc e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rw[map_mul,t e.1 (0,0,0,0) wo.1 (by dsimp;omega),
   show SI (A:=Polynomial F) (0,0,0,0)=1 by simp[SI],
   mul_one,y,map_mul]
  have S:χK (cC (n e))=ι (Polynomial.C (Polynomial.C (n e))):=by
   simp[χK,cC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
  rw[S];ring
 have M:f.natDegree<=s:=fAb wc n
 have Q:ι (ad8 (Polynomial.resultant Fpoly f 1 s) x0 y0)=(ι h)^s*χK f:=by
  rw[unr Fpoly f s,<- u0S,map_sum,map_sum]
  have wp:χK f = ∑ j∈Finset.range (s+1),ι (ad8 (f.coeff j) x0 y0)*B^j:=by
   unfold χK
   change Polynomial.eval₂ _ B f=_
   rw[Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le M)]
   apply Finset.sum_congr rfl;intro j _;rfl
  rw[wp,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j hj
  have wn:j<=s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only[map_mul,map_pow,u0S,B,div_pow]
  change ι (ad8 (f.coeff j) x0 y0)*ι o^j*ι h^(s-j) =
   ι h^s*(ι (ad8 (f.coeff j) x0 y0)*(ι o^j/ι h^j))
  exact mkF (ι (ad8 (f.coeff j) x0 y0)) (ι o) (ι h) w s j wn
 exact D (by rw[map_sub,wd,P,sub_zero,Q])
private lemma mKe{R:Type*} [CommRing R](c a b x1 x2 x3 d e f:R):
 c*(a*x1+b*x2+x3)-(c*a*d+c*b*e+c*f) =
 c*(a*(x1-d)+b*(x2-e)+(x3-f)):=by ring
private lemma l4t{R:Type*} [CommRing R](c a b d f g e:R):
 c*(a*d+b*f+g)*e =
 c*a*(d*e)+c*b*(f*e)+c*(g*e):=by ring
private lemma mKh{R:Type*} [CommRing R](a b c d:R):
 (a-b)-((a-c)-(b-d))=c-d:=by ring
private lemma u5b{ι R:Type*} [CommRing R](s:Finset ι)(f g:ι->R):
  (∑ i∈s,(f i-g i))=(∑ i∈s,f i)-(∑ i∈s,g i):=
 Finset.sum_sub_distrib f g
private lemma cLI{R:Type*} [CommRing R](a b c:R):
 a*(b-c)=a*b-a*c:=mul_sub a b c
private lemma mKg{R:Type*} [CommRing R](a b c:R):
 (a-b)*c=a*c-b*c:=sub_mul a b c
private noncomputable def bFZ (m s:ℕ)(x0:F)(y0:Polynomial F)
  (b c:ℕ×ℕ×ℕ×ℕ)(a:IL m s):Polynomial F:=
 let(k1,r1,b1,a1):=b
 let(q2,j2,a2,b2):=c
 ∑ a'∈Finset.range (a1+1), ∑ b'∈Finset.range (b1+1),
  (Nat.choose a1 a':Polynomial F)*((C x0)^2)^(a1-a') *
  ((Nat.choose b1 b':Polynomial F)*(y0^2)^(b1-b')) *
  (if r1=0 then
   ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) a:ℕ):Polynomial F)
   else
   y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) a:ℕ):Polynomial F) +
   C x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) a:ℕ):Polynomial F) +
   ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) a:ℕ):Polynomial F))
private lemma mgy{wY W_F m s:ℕ}(x0:F)(y0:Polynomial F)
  (a:KerDIdx wY W_F 1->Polynomial F)(d:ℕ×ℕ×ℕ×ℕ)(b:IL m s):
  uhA (C x0) y0 a d b =
   ∑ c:KerDIdx wY W_F 1,a c*bFZ m s x0 y0 c.1 d b:=by
 rcases d with ⟨l,j,f,h⟩
 unfold uhA
 apply Finset.sum_congr rfl;intro c _
 rcases c with ⟨⟨k,n,g,e⟩,_⟩
 rfl
private lemma luL{wY W_F W m s k:ℕ}(r:0<wY)(v:1<=s)
  (x0:F)(y0:Polynomial F)
  (c:KerDIdx wY W_F 1->Polynomial F)
  (f:KerDIdx wY W s->Polynomial F)
  (d:IL (m-k) (s-1)->Polynomial F)
  (q:twOrdGE
   ((∑ e:KerDIdx wY W s,locC (f e)*udF (C x0) y0 e.1) -
    (∑ e1:KerDIdx wY W_F 1,locC (c e1)*udF (C x0) y0 e1.1) *
    (∑ b:IL (m-k) (s-1),locC (d b)*SI b.1)) m):
  ∀ a:IL m s,
   (∑ e:KerDIdx wY W s,f e*ugP m s (C x0) y0 e.1 a) =
   (∑ b:IL (m-k) (s-1),d b*uhA (C x0) y0 c b.1 a):=by
 classical
 have g:∀ a:IL m s,
   (∑ e:KerDIdx wY W s,f e*ugP m s (C x0) y0 e.1 a) -
   (∑ b:IL (m-k) (s-1),d b*uhA (C x0) y0 c b.1 a)=0:=by
  apply u4l m s
  have p:twOrdGE ((∑ e:KerDIdx wY W s,locC (f e)*udF (C x0) y0 e.1) -
    ∑ a:IL m s,locC (∑ e:KerDIdx wY W s,
     f e*ugP m s (C x0) y0 e.1 a)*SI a.1) m:=by
   have l:(∑ e:KerDIdx wY W s,locC (f e)*udF (C x0) y0 e.1) -
     ∑ a:IL m s,locC (∑ e:KerDIdx wY W s,
      f e*ugP m s (C x0) y0 e.1 a)*SI a.1 =
     ∑ e:KerDIdx wY W s,locC (f e) *
      (udF (C x0) y0 e.1 -
       ∑ a:IL m s,locC (ugP m s (C x0) y0 e.1 a)*SI a.1):=by
    simp_rw[locC,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<- u5b (R:=LocalPoly (Polynomial F))]
    apply Finset.sum_congr rfl;intro e _
    rw[cLI (R:=LocalPoly (Polynomial F))];congr 1
    refine(Finset.sum_congr rfl fun a _ => ?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[l];apply upx;intro e _
   have o:=(uew wY W s r e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C x0) y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 o.1 o.2.1)
  have n:twOrdGE ((∑ e1:KerDIdx wY W_F 1,locC (c e1)*udF (C x0) y0 e1.1) *
    (∑ b:IL (m-k) (s-1),locC (d b)*SI b.1) -
    ∑ a:IL m s,locC (∑ b:IL (m-k) (s-1),
     d b*uhA (C x0) y0 c b.1 a)*SI a.1) m:=by
   have l:(∑ e1:KerDIdx wY W_F 1,locC (c e1)*udF (C x0) y0 e1.1) *
     (∑ b:IL (m-k) (s-1),locC (d b)*SI b.1) -
     ∑ a:IL m s,locC (∑ b:IL (m-k) (s-1),
      d b*uhA (C x0) y0 c b.1 a)*SI a.1 =
     ∑ b:IL (m-k) (s-1),locC (d b) *
      ((∑ e1:KerDIdx wY W_F 1,locC (c e1)*udF (C x0) y0 e1.1)*SI b.1 -
       ∑ a:IL m s,locC (uhA (C x0) y0 c b.1 a)*SI a.1):=by
    rw[Finset.mul_sum]
    have t:(∑ a:IL m s,locC (∑ b:IL (m-k) (s-1),
       d b*uhA (C x0) y0 c b.1 a)*SI a.1) =
      ∑ b:IL (m-k) (s-1), ∑ a:IL m s,
       locC (d b*uhA (C x0) y0 c b.1 a)*SI a.1:=by
     trans∑a:IL m s, ∑ b:IL (m-k) (s-1),
       locC (d b*uhA (C x0) y0 c b.1 a)*SI a.1
     ·apply Finset.sum_congr rfl;intro a _;unfold locC;simp only[map_sum,Finset.sum_mul]
     ·exact Finset.sum_comm
    rw[t,<- u5b (R:=LocalPoly (Polynomial F))]
    apply Finset.sum_congr rfl;intro b _
    rw[cLI (R:=LocalPoly (Polynomial F))]
    refine congrArg₂ (· - ·) (by rw[<- mul_assoc,mul_comm _ (locC (d b)),mul_assoc]) ?_
    refine(Finset.sum_congr rfl fun a _ => ?_).trans (Finset.mul_sum _ _ _).symm
    unfold locC;simp only[map_mul,mul_assoc]
   rw[l];apply upx;intro b _
   have u:=((ujg (m-k) (s-1) _ _ _ _).mp b.2).1
   simpa using ulc (unY _)
    (cMv r v (C x0) y0 c b.1 u)
  have j:=uxQ q (uxQ p n)
  rw[mKh (R:=LocalPoly (Polynomial F))] at j
  have h:(∑ a:IL m s,
    locC ((∑ e:KerDIdx wY W s,f e*ugP m s (C x0) y0 e.1 a) -
     (∑ b:IL (m-k) (s-1),d b*uhA (C x0) y0 c b.1 a)) *
     SI a.1) =
    (∑ a:IL m s,locC (∑ e:KerDIdx wY W s,
     f e*ugP m s (C x0) y0 e.1 a)*SI a.1) -
    (∑ a:IL m s,locC (∑ b:IL (m-k) (s-1),
     d b*uhA (C x0) y0 c b.1 a)*SI a.1):=by
   rw[<- u5b (R:=LocalPoly (Polynomial F))]
   apply Finset.sum_congr rfl;intro a _
   unfold locC;simp only[map_sub];exact mKg (R:=LocalPoly (Polynomial F)) _ _ _
  rw[h];exact j
 intro a;exact sub_eq_zero.mp (g a)
private lemma hFe
  (b c:BiPoly (Polynomial F))(m s:ℕ){k:ℕ}(x0:F)(y0:Polynomial F)
  (j:ast (Polynomial.X*c+Polynomial.C Polynomial.X*b) (2*k+1))
  (g:ast b (2*k-1))
  (h:ast c (2*k-1))
  (y A:ℕ×ℕ×ℕ×ℕ)(I:y.2.1<2)(H:y.1+y.2.1+A.1+A.2.1<=s):
  ast (ur8 b c s x0 y0 y A -
   ∑ a:IL m s,Polynomial.C (Polynomial.C (bFZ m s x0 y0 y A a)) *
    uio b c s a.1)
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 rcases y with ⟨p,x,t,r⟩
 rcases A with ⟨q,o,l,n⟩
 dsimp only at I H ⊢
 have v:∀ (f:ℕ->ℕ->IL m s->BiPoly (Polynomial F)),
   (∑ a:IL m s, ∑ d∈Finset.range (r+1), ∑ e∈Finset.range (t+1),f d e a) =
   ∑ d∈Finset.range (r+1), ∑ e∈Finset.range (t+1), ∑ a:IL m s,f d e a:=by
  intro f;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro d _;rw[Finset.sum_comm]
 have B:ur8 b c s x0 y0 (p,x,t,r) (q,o,l,n) -
   ∑ a:IL m s,
    Polynomial.C (Polynomial.C (bFZ m s x0 y0 (p,x,t,r) (q,o,l,n) a)) *
    uio b c s a.1 =
   ∑ d∈Finset.range (r+1), ∑ e∈Finset.range (t+1),
    Polynomial.C (Polynomial.C ((Nat.choose r d:Polynomial F)*((C x0)^2)^(r-d) *
     ((Nat.choose t e:Polynomial F)*(y0^2)^(t-e)))) *
    (if x=0 then
     (uio b c s (q,p+o,d+l,e+n) -
      ∑ a:IL m s,
       Polynomial.C (Polynomial.C ((ufB m s q (p+o) (d+l) (e+n) a:ℕ):Polynomial F)) *
        uio b c s a.1)
     else
     Polynomial.C (Polynomial.C y0)*(uio b c s (q,p+o,d+l,e+n) -
      ∑ a:IL m s,
       Polynomial.C (Polynomial.C ((ufB m s q (p+o) (d+l) (e+n) a:ℕ):Polynomial F)) *
        uio b c s a.1) +
     Polynomial.C (Polynomial.C (C x0))*(uio b c s (q,p+1+o,d+l,e+n) -
      ∑ a:IL m s,
       Polynomial.C (Polynomial.C ((ufB m s q (p+1+o) (d+l) (e+n) a:ℕ):Polynomial F)) *
        uio b c s a.1) +
     (uio b c s (q+1,p+o,d+l,e+n) -
      ∑ a:IL m s,
       Polynomial.C (Polynomial.C ((ufB m s (q+1) (p+o) (d+l) (e+n) a:ℕ):Polynomial F)) *
        uio b c s a.1)):=by
  unfold ur8 bFZ
  simp_rw[map_sum,Finset.sum_mul]
  rw[v,<- u5b (R:=BiPoly (Polynomial F))]
  apply Finset.sum_congr rfl;intro d _
  rw[<- u5b (R:=BiPoly (Polynomial F))]
  apply Finset.sum_congr rfl;intro e _
  rcases(show x=0\/x=1 by omega) with rfl | rfl
  ·simp only[↓reduceIte]
   have w:(∑ a:IL m s,
     Polynomial.C (Polynomial.C (
      (Nat.choose r d:Polynomial F)*((C x0)^2)^(r-d) *
      ((Nat.choose t e:Polynomial F)*(y0^2)^(t-e)) *
      ((ufB m s q (p+o) (d+l) (e+n) a:ℕ):Polynomial F))) *
     uio b c s a.1) =
     Polynomial.C (Polynomial.C ((Nat.choose r d:Polynomial F)*((C x0)^2)^(r-d) *
      ((Nat.choose t e:Polynomial F)*(y0^2)^(t-e)))) *
     ∑ a:IL m s,
      Polynomial.C (Polynomial.C ((ufB m s q (p+o) (d+l) (e+n) a:ℕ):Polynomial F)) *
       uio b c s a.1:=by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro a _
    simp only[map_mul,mul_assoc]
   rw[w];exact(cLI (R:=BiPoly (Polynomial F)) _ _ _).symm
  ·simp only[one_ne_zero, ↓reduceIte]
   have M:∀ (D E G:IL m s->BiPoly (Polynomial F)),
     (∑ a,D a)+(∑ a,E a)+(∑ a,G a) = ∑ a,(D a+E a+G a):=by
    intro D E G;rw[<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
   set z:BiPoly (Polynomial F):=
    Polynomial.C (Polynomial.C ((Nat.choose r d:Polynomial F)*((C x0)^2)^(r-d) *
     ((Nat.choose t e:Polynomial F)*(y0^2)^(t-e))))
   set J:BiPoly (Polynomial F):= ∑ a:IL m s,
    Polynomial.C (Polynomial.C ((ufB m s q (p+o) (d+l) (e+n) a:ℕ):Polynomial F)) *
     uio b c s a.1
   set K:BiPoly (Polynomial F):= ∑ a:IL m s,
    Polynomial.C (Polynomial.C ((ufB m s q (p+1+o) (d+l) (e+n) a:ℕ):Polynomial F)) *
     uio b c s a.1
   set L:BiPoly (Polynomial F):= ∑ a:IL m s,
    Polynomial.C (Polynomial.C ((ufB m s (q+1) (p+o) (d+l) (e+n) a:ℕ):Polynomial F)) *
     uio b c s a.1
   have u:
     (∑ a:IL m s,
      Polynomial.C (Polynomial.C (
       (Nat.choose r d:Polynomial F)*((C x0)^2)^(r-d) *
       ((Nat.choose t e:Polynomial F)*(y0^2)^(t-e)) *
       (y0*((ufB m s q (p+o) (d+l) (e+n) a:ℕ):Polynomial F) +
        C x0*((ufB m s q (p+1+o) (d+l) (e+n) a:ℕ):Polynomial F) +
        ((ufB m s (q+1) (p+o) (d+l) (e+n) a:ℕ):Polynomial F)))) *
       uio b c s a.1) =
     z*Polynomial.C (Polynomial.C y0)*J +
      z*Polynomial.C (Polynomial.C (C x0))*K+z*L:=by
    dsimp only[z,J,K,L]
    simp_rw[Finset.mul_sum];rw[M]
    apply Finset.sum_congr rfl;intro a _
    simp only[map_mul,map_add]
    exact l4t (R:=BiPoly (Polynomial F)) _ _ _ _ _ _ _
   rw[u]
   exact mKe z (Polynomial.C (Polynomial.C y0)) (Polynomial.C (Polynomial.C (C x0))) _ _ _ J K L
 rw[B]
 apply u6N;intro d _;apply u6N;intro e _;apply u6L
 rcases(show x=0\/x=1 by omega) with rfl | rfl
 ·simp only[↓reduceIte]
  exact edZ b c k m s q (p+o) (d+l) (e+n)
   (by omega) j g h
 ·simp only[one_ne_zero, ↓reduceIte]
  apply edY
  ·apply edY
   ·exact u6L _ (edZ b c k m s q (p+o) (d+l) (e+n)
     (by omega) j g h)
   ·exact u6L _ (edZ b c k m s q (p+1+o) (d+l) (e+n)
     (by omega) j g h)
  ·exact edZ b c k m s (q+1) (p+o) (d+l) (e+n)
    (by omega) j g h
private lemma l0v{wY W_F W m s k:ℕ}(n:0<wY)(o:1<=s)
  (x0:F)(y0:Polynomial F)
  (a:KerDIdx wY W_F 1->Polynomial F)
  (c:KerDIdx wY W s->Polynomial F)
  (f:IL (m-k) (s-1)->Polynomial F)
  (l:(∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1).coeff 1≠0):
  let Fpoly:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1
  let g:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W s,cC (c e)*ucS e.1
  let h:BiPoly (Polynomial F):=ad8 (Fpoly.coeff 0) x0 y0
  let j:BiPoly (Polynomial F):=ad8 (Fpoly.coeff 1) x0 y0
  ad8 (Polynomial.resultant Fpoly g 1 s) x0 y0 =
   (∑ e:KerDIdx wY W s,
    Polynomial.C (Polynomial.C (c e))*ur8 h j s x0 y0 e.1 (0,0,0,0)) -
   (∑ b:IL (m-k) (s-1),
    Polynomial.C (Polynomial.C (f b)) *
     (∑ e1:KerDIdx wY W_F 1,
      Polynomial.C (Polynomial.C (a e1))*ur8 h j s x0 y0 e1.1 b.1)):=by
 let K:=FractionRing (BiPoly (Polynomial F))
 let ι:BiPoly (Polynomial F) →+* K:=algebraMap (BiPoly (Polynomial F)) K
 have d:Function.Injective ι:=IsFractionRing.injective (BiPoly (Polynomial F)) K
 have:CharP K 2:=charP_of_injective_ringHom d 2
 exact l0w ι d n o x0 y0 a c f l
private lemma luK{wY W m s k:ℕ}(q:0<wY)
  (c d:BiPoly (Polynomial F))(x0:F)(y0:Polynomial F)
  (a:KerDIdx wY W s->Polynomial F)
  (j:ast (Polynomial.X*d+Polynomial.C Polynomial.X*c) (2*k+1))
  (f:ast c (2*k-1))
  (g:ast d (2*k-1)):
  ast
   ((∑ e:KerDIdx wY W s,
     Polynomial.C (Polynomial.C (a e))*ur8 c d s x0 y0 e.1 (0,0,0,0)) -
    (∑ b:IL m s,
     Polynomial.C (Polynomial.C (∑ e:KerDIdx wY W s,a e*ugP m s (C x0) y0 e.1 b)) *
      uio c d s b.1))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 have p:
   (∑ e:KerDIdx wY W s,
     Polynomial.C (Polynomial.C (a e))*ur8 c d s x0 y0 e.1 (0,0,0,0)) -
   (∑ b:IL m s,
     Polynomial.C (Polynomial.C (∑ e:KerDIdx wY W s,a e*ugP m s (C x0) y0 e.1 b)) *
      uio c d s b.1) =
   ∑ e:KerDIdx wY W s,Polynomial.C (Polynomial.C (a e)) *
    (ur8 c d s x0 y0 e.1 (0,0,0,0) -
     ∑ b:IL m s,Polynomial.C (Polynomial.C (ugP m s (C x0) y0 e.1 b)) *
      uio c d s b.1):=by
  simp_rw[map_sum,Finset.sum_mul]
  rw[Finset.sum_comm,<- u5b (R:=BiPoly (Polynomial F))]
  apply Finset.sum_congr rfl;intro e _
  have l:(∑ b:IL m s,
     Polynomial.C (Polynomial.C (a e*ugP m s (C x0) y0 e.1 b)) *
      uio c d s b.1) =
    Polynomial.C (Polynomial.C (a e)) *
     ∑ b:IL m s,Polynomial.C (Polynomial.C (ugP m s (C x0) y0 e.1 b)) *
      uio c d s b.1:=by
   rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro b _
   simp only[map_mul,mul_assoc]
  rw[l]
  exact(cLI (R:=BiPoly (Polynomial F)) _ _ _).symm
 rw[p];apply u6N;intro e _;apply u6L
 have n:=(uew wY W s q e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 have h:=hFe c d m s x0 y0 j f g
  e.1 (0,0,0,0) n.1 (by dsimp;omega)
 have o:∀ b:IL m s,
   bFZ m s x0 y0 e.1 (0,0,0,0) b=ugP m s (C x0) y0 e.1 b:=by
  intro b;rcases e.1 with ⟨u,v,t,r⟩
  simp only[bFZ,ugP,add_zero,zero_add]
 simp_rw[o] at h
 exact h
private lemma luJ{wY W_F m s k:ℕ}(t:0<wY)(u:1<=s)
  (e f:BiPoly (Polynomial F))(x0:F)(y0:Polynomial F)
  (a:KerDIdx wY W_F 1->Polynomial F)
  (c:IL (m-k) (s-1)->Polynomial F)
  (n:ast (Polynomial.X*f+Polynomial.C Polynomial.X*e) (2*k+1))
  (j:ast e (2*k-1))
  (l:ast f (2*k-1)):
  ast
   ((∑ b:IL (m-k) (s-1),
     Polynomial.C (Polynomial.C (c b)) *
      (∑ g:KerDIdx wY W_F 1,
       Polynomial.C (Polynomial.C (a g))*ur8 e f s x0 y0 g.1 b.1)) -
    (∑ d:IL m s,
     Polynomial.C (Polynomial.C (∑ b:IL (m-k) (s-1),
      c b*uhA (C x0) y0 a b.1 d)) *
      uio e f s d.1))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 have q:
   (∑ b:IL (m-k) (s-1),
     Polynomial.C (Polynomial.C (c b)) *
      (∑ g:KerDIdx wY W_F 1,
       Polynomial.C (Polynomial.C (a g))*ur8 e f s x0 y0 g.1 b.1)) -
   (∑ d:IL m s,
     Polynomial.C (Polynomial.C (∑ b:IL (m-k) (s-1),
      c b*uhA (C x0) y0 a b.1 d)) *
      uio e f s d.1) =
   ∑ b:IL (m-k) (s-1),Polynomial.C (Polynomial.C (c b)) *
    (∑ g:KerDIdx wY W_F 1,Polynomial.C (Polynomial.C (a g)) *
     (ur8 e f s x0 y0 g.1 b.1 -
      ∑ d:IL m s,
       Polynomial.C (Polynomial.C (bFZ m s x0 y0 g.1 b.1 d)) *
       uio e f s d.1)):=by
  have h:(∑ d:IL m s,
     Polynomial.C (Polynomial.C (∑ b:IL (m-k) (s-1),
      c b*uhA (C x0) y0 a b.1 d))*uio e f s d.1) =
    ∑ b:IL (m-k) (s-1),
     ∑ d:IL m s,
      Polynomial.C (Polynomial.C (c b*uhA (C x0) y0 a b.1 d))*uio e f s d.1:=by
   trans∑d:IL m s, ∑ b:IL (m-k) (s-1),
     Polynomial.C (Polynomial.C (c b*uhA (C x0) y0 a b.1 d))*uio e f s d.1
   ·apply Finset.sum_congr rfl;intro d _
    simp only[map_sum,Finset.sum_mul]
   ·exact Finset.sum_comm
  rw[h,<- u5b (R:=BiPoly (Polynomial F))]
  apply Finset.sum_congr rfl;intro b _
  simp_rw[mgy]
  rw[Finset.mul_sum,Finset.mul_sum]
  have o:(∑ d:IL m s,
    Polynomial.C (Polynomial.C (c b *
     ∑ g:KerDIdx wY W_F 1,a g*bFZ m s x0 y0 g.1 b.1 d)) *
    uio e f s d.1) =
    ∑ g:KerDIdx wY W_F 1,Polynomial.C (Polynomial.C (c b)) *
     (Polynomial.C (Polynomial.C (a g)) *
      ∑ d:IL m s,
       Polynomial.C (Polynomial.C (bFZ m s x0 y0 g.1 b.1 d)) *
        uio e f s d.1):=by
   trans∑d:IL m s, ∑ g:KerDIdx wY W_F 1,
     Polynomial.C (Polynomial.C (c b)) *
      (Polynomial.C (Polynomial.C (a g)) *
       (Polynomial.C (Polynomial.C (bFZ m s x0 y0 g.1 b.1 d)) *
        uio e f s d.1))
   ·apply Finset.sum_congr rfl;intro d _
    simp only[map_mul,map_sum,Finset.mul_sum,Finset.sum_mul,mul_assoc]
   ·rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro g _
    rw[<- Finset.mul_sum,<- Finset.mul_sum]
  rw[o,<- u5b (R:=BiPoly (Polynomial F))]
  apply Finset.sum_congr rfl;intro g _
  rw[<- cLI (R:=BiPoly (Polynomial F)),<- cLI (R:=BiPoly (Polynomial F))]
 rw[q];apply u6N;intro b _;apply u6L
 apply u6N;intro g _;apply u6L
 have p:=(uew wY W_F 1 t g.1.1 g.1.2.1 g.1.2.2.1 g.1.2.2.2).mp g.2
 have r:=((ujg (m-k) (s-1) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
 exact hFe e f m s x0 y0 n j l
  g.1 b.1 p.1 (by omega)
private lemma li4{A:Type*} [CommRing A]{f g C:BiPoly A}{r:ℕ}
  (h1:ast (f-C) r)(h2:ast (g-C) r):ast (f-g) r:=by
 intro a b e
 have c:=h1 a b e
 have d:=h2 a b e
 rw[Polynomial.coeff_sub,Polynomial.coeff_sub,sub_eq_zero] at c d
 rw[Polynomial.coeff_sub,Polynomial.coeff_sub,c,d,sub_self]
set_option maxHeartbeats 2400000 in
lemma u2Y{wY W_F W m s k:ℕ}(o:0<wY)(A:1<=s)
  (x0:F)(y0:Polynomial F)
  (c:KerDIdx wY W_F 1->Polynomial F)
  (d:KerDIdx wY W s->Polynomial F)
  (f:IL (m-k) (s-1)->Polynomial F)
  (z:(∑ e:KerDIdx wY W_F 1,cC (c e)*ucS e.1).coeff 1≠0)
  (B:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (c e)*udF (C x0) y0 e.1) k)
  (x:twOrdGE
   ((∑ e:KerDIdx wY W s,locC (d e)*udF (C x0) y0 e.1) -
    (∑ e1:KerDIdx wY W_F 1,locC (c e1)*udF (C x0) y0 e1.1) *
    (∑ b:IL (m-k) (s-1),locC (f b)*SI b.1)) m):
  let Fpoly:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W_F 1,cC (c e)*ucS e.1
  let p:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W s,cC (d e)*ucS e.1
  ahY (Polynomial.resultant Fpoly p 1 s) x0 y0
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 intro Fpoly p
 let u:BiPoly (Polynomial F):=ad8 (Fpoly.coeff 0) x0 y0
 let v:BiPoly (Polynomial F):=ad8 (Fpoly.coeff 1) x0 y0
 have n:ast (Polynomial.X*v+Polynomial.C Polynomial.X*u) (2*k+1):=
  hFg o x0 y0 c B
 have g:=dhC o x0 y0 c B
 have w:=luL (m:=m) (k:=k) o A x0 y0 c d f x
 have q:=luK (m:=m) (k:=k) o u v x0 y0 d n g.1 g.2
 have h:=luJ (m:=m) (k:=k) o A u v x0 y0 c f n g.1 g.2
 have r:
   (∑ l:IL m s,
     Polynomial.C (Polynomial.C (∑ e:KerDIdx wY W s,d e*ugP m s (C x0) y0 e.1 l)) *
      uio u v s l.1) =
   (∑ l:IL m s,
     Polynomial.C (Polynomial.C (∑ b:IL (m-k) (s-1),
      f b*uhA (C x0) y0 c b.1 l)) *
      uio u v s l.1):=by
  apply Finset.sum_congr rfl;intro l _;rw[w l]
 rw[<- r] at h
 have j:=li4 q h
 have t:=l0v (m:=m) (k:=k) o A x0 y0 c d f z
 intro a b y
 rw[t]
 exact j a b y
lemma l0t{wY W_F W m s k:ℕ}(q:0<wY)(u:1<=s)
  (x0:F)(y0:Polynomial F)
  (a:KerDIdx wY W_F 1->Polynomial F)
  (c:KerDIdx wY W s->Polynomial F)
  (f:IL (m-k) (s-1)->Polynomial F)
  (p:(∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1).coeff 1≠0)
  (t:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (a e)*udF (C x0) y0 e.1) k)
  (n:twOrdGE
   ((∑ e:KerDIdx wY W s,locC (c e)*udF (C x0) y0 e.1) -
    (∑ e1:KerDIdx wY W_F 1,locC (a e1)*udF (C x0) y0 e1.1) *
    (∑ b:IL (m-k) (s-1),locC (f b)*SI b.1)) m)
  (r:Polynomial.resultant
   (∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1)
   (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1) 1 s≠0):
  let Fpoly:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1
  let d:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W s,cC (c e)*ucS e.1
  (2*(m:ℤ))+(s:ℤ)*(2*(k:ℤ)-1) <=
   (Da (Polynomial.resultant Fpoly d 1 s) x0 y0:ℤ):=by
 intro Fpoly d
 have l:=u2Y q u x0 y0 a c f p t n
 have h:(if k=0 then 2*m-s else 2*m+s*(2*k-1)) <=
   Da (Polynomial.resultant Fpoly d 1 s) x0 y0:=
  (aOZ r x0 y0 _).mp l
 by_cases j:k=0
 ·subst j
  simp only[↓reduceIte] at h
  have g:((2*m-s:ℕ):ℤ)<=(Da (Polynomial.resultant Fpoly d 1 s) x0 y0:ℤ):=by
   exact_mod_cast h
  omega
 ·simp only[j, ↓reduceIte] at h
  have g:((2*m+s*(2*k-1):ℕ):ℤ) <=
    (Da (Polynomial.resultant Fpoly d 1 s) x0 y0:ℤ):=by
   exact_mod_cast h
  have o:1<=2*k:=by omega
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub o] at g
  push_cast at g
  linarith
end Deg1LineOrd
section Concrete6401
open ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
