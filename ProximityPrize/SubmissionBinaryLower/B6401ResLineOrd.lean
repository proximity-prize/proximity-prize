import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.ProtocolBridge6410
import ProximityPrize.SubmissionBinaryLower.P64C7ProfileArithmetic
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace ucq
open Polynomial ubi ubw ucn
open BCHKSSubstitutionVanish ucV uiw
open scoped BigOperators
noncomputable def liftBiRat {F:Type*} [Field F] :
  BiPoly (Polynomial F) →+* BiPoly (RatFunc F) :=
 Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))
noncomputable def liftCRat {F:Type*} [Field F] :
  ContactPoly (Polynomial F) →+* ContactPoly (RatFunc F) :=
 Polynomial.mapRingHom liftBiRat
lemma uAhx {F:Type*} [Field F] :
  Function.Injective (liftBiRat (F:=F)) :=
 Polynomial.map_injective _ (Polynomial.map_injective _
  (IsFractionRing.injective (Polynomial F) (RatFunc F)))
lemma uCSO {F:Type*} [Field F] :
  Function.Injective (liftCRat (F:=F)) :=
 Polynomial.map_injective _ uAhx
lemma uABr {F:Type*} [Field F](Fpoly c:ContactPoly (Polynomial F))(d s:ℕ)(p:Irreducible (liftCRat Fpoly))(ah:Fpoly.natDegree=d)(hd:1<=d)(ai:c.natDegree <= s)(aj:c≠0)(ad:¬ ∃ Q':ContactPoly (RatFunc F),liftCRat c=liftCRat Fpoly*Q') :
  Polynomial.resultant Fpoly c d s≠0:=by
 classical
 let A:=BiPoly (RatFunc F)
 let K:=FractionRing A
 have m:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 let e:A[X]:=liftCRat Fpoly
 let f:A[X]:=liftCRat c
 have k:e.natDegree=d:=by
  rw[show e=Fpoly.map liftBiRat from rfl,
   Polynomial.natDegree_map_eq_of_injective uAhx,ah]
 have r:f.natDegree <= s:=by
  rw[show f=c.map liftBiRat from rfl,
   Polynomial.natDegree_map_eq_of_injective uAhx]
  exact ai
 have o:e.IsPrimitive:=p.isPrimitive (by rw[k];omega)
 let a:K[X]:=e.map (algebraMap A K)
 let b:K[X]:=f.map (algebraMap A K)
 have n:Irreducible a:=o.irreducible_iff_irreducible_map_fraction_map.mp p
 have t:¬ e∣f:=fun ⟨Q',hQ'⟩=>ad ⟨Q',hQ'⟩
 have z:¬ a∣b:=fun h=>t (o.dvd_of_fraction_map_dvd_fraction_map h)
 have af:IsCoprime a b:=by
  let g:=EuclideanDomain.gcd a b
  have ag:IsUnit g:=by
   rcases EuclideanDomain.gcd_dvd_left a b with ⟨v,hv⟩
   rcases n.isUnit_or_isUnit hv with hu | hu
   .exact hu
   .exfalso;apply z
    rcases EuclideanDomain.gcd_dvd_right a b with ⟨w,hw⟩
    obtain ⟨u,rfl⟩:=hu
    exact ⟨(u⁻¹:K[X]ˣ)*w,by
     calc
      b=g*w:=hw
      _=(g * ↑u)*(↑u⁻¹*w):=by rw[mul_assoc,Units.mul_inv_cancel_left]
      _=a*(↑u⁻¹*w):=by rw[<- hv]⟩
  obtain ⟨u,hu⟩:=ag
  refine ⟨EuclideanDomain.gcdA a b*(u⁻¹:K[X]ˣ),EuclideanDomain.gcdB a b*(u⁻¹:K[X]ˣ),?_⟩
  have i:=EuclideanDomain.gcd_eq_gcd_ab a b
  change g=_ at i
  rw[<- hu] at i
  calc
   EuclideanDomain.gcdA a b * ↑u⁻¹*a+EuclideanDomain.gcdB a b * ↑u⁻¹*b
    = (a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b) * ↑u⁻¹:=by ring
   _=↑u * ↑u⁻¹:=by rw[<- i]
   _=1:=Units.mul_inv u
 have x:a.resultant b≠0:=Polynomial.resultant_ne_zero a b af
 have l:a.natDegree=d:=by
  rw[Polynomial.natDegree_map_eq_of_injective m,k]
 have q:b.natDegree <= s:=by
  rw[Polynomial.natDegree_map_eq_of_injective m];exact r
 have aa:a≠0:=n.ne_zero
 have y:a.coeff d≠0:=by
  rw[<- l,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr aa
 have hresK:a.resultant b d s≠0:=by
  have ae:b.natDegree+(s-b.natDegree)=s:=Nat.add_sub_of_le q
  rw[<- ae,Polynomial.resultant_add_right_deg]
  .refine mul_ne_zero (pow_ne_zero _ y) ?_
   rw[<- l]
   exact x
  .exact le_rfl
 intro h0
 apply hresK
 let φ:BiPoly (Polynomial F) →+* K:=(algebraMap A K).comp liftBiRat
 have j:=Polynomial.resultant_map_map Fpoly c d s φ
 rw[h0,map_zero] at j
 have ab:Fpoly.map φ=a:=by
  dsimp only[φ,a,e,liftCRat];rw[<- Polynomial.map_map];rfl
 have ac:c.map φ=b:=by
  dsimp only[φ,b,f,liftCRat];rw[<- Polynomial.map_map];rfl
 rw[ab,ac] at j
 exact j
section WeightedDeg
variable {A:Type*} [CommRing A] [IsDomain A]
lemma uAX6 (k:ℕ) :
  ucT.Weighted.ubm (0:Polynomial (Polynomial A)) k=0:=by
 simp[ucT.Weighted.ubm]
lemma uD1U (k:ℕ) :
  ucT.Weighted.ubm (1:Polynomial (Polynomial A)) k=0:=by
 classical
 apply Nat.le_zero.mp;unfold ucT.Weighted.ubm;apply Finset.sup_le;intro j hj
 have a:j=0:=by
  by_contra hne
  have:(1:Polynomial (Polynomial A)).coeff j=0:=by simp[coeff_one,hne]
  exact (Polynomial.mem_support_iff.mp hj) this
 subst a;simp
lemma uD1T (p:Polynomial (Polynomial A))(k:ℕ) :
  ucT.Weighted.ubm (-p) k =
   ucT.Weighted.ubm p k:=by
 unfold ucT.Weighted.ubm;rw[Polynomial.support_neg];apply Finset.sup_congr rfl;intro j _
 simp[Polynomial.coeff_neg,Polynomial.natDegree_neg]
lemma uD1Q (p q:Polynomial (Polynomial A))(k:ℕ) :
  ucT.Weighted.ubm (p+q) k <=
   max (ucT.Weighted.ubm p k)
     (ucT.Weighted.ubm q k):=by
 classical
 conv_lhs=>unfold ucT.Weighted.ubm
 apply Finset.sup_le;intro j hj
 have c:p.coeff j+q.coeff j≠0:=by
  rw[<- Polynomial.coeff_add];exact Polynomial.mem_support_iff.mp hj
 rw[Polynomial.coeff_add]
 by_cases a:p.coeff j=0
 .rw[a,zero_add]
  have b:q.coeff j≠0:=by simpa [a] using c
  exact (ucT.Weighted.ukg q k j b).trans (le_max_right _ _)
 .by_cases b:q.coeff j=0
  .rw[b,add_zero]
   exact (ucT.Weighted.ukg p k j a).trans (le_max_left _ _)
  .have d:(p.coeff j+q.coeff j).natDegree <= max (p.coeff j).natDegree (q.coeff j).natDegree :=
    Polynomial.natDegree_add_le _ _
   have e:=ucT.Weighted.ukg p k j a;have f:=ucT.Weighted.ukg q k j b;omega
lemma uD1W (u:ℤˣ)(p:Polynomial (Polynomial A))(k:ℕ) :
  ucT.Weighted.ubm (u • p) k <=
   ucT.Weighted.ubm p k:=by
 rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl
 .simp
 .simp[uD1T]
lemma uD1V {α:Type*}(S:Finset α)(f:α -> Polynomial (Polynomial A))(k B:ℕ)(b:∀ x∈S,ucT.Weighted.ubm (f x) k<=B) :
  ucT.Weighted.ubm (∑ x∈S,f x) k<=B:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[uAX6]
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact (uD1Q _ _ k).trans
    (max_le (b a (Finset.mem_insert_self a s))
     (ih fun x hx=>b x (Finset.mem_insert_of_mem hx)))
lemma uBQF (p q:Polynomial (Polynomial A))(k:ℕ) :
  ucT.Weighted.ubm (p*q) k <=
   ucT.Weighted.ubm p k+ucT.Weighted.ubm q k:=by
 by_cases a:p=0
 .simp[a,uAX6]
 by_cases b:q=0
 .simp[b,uAX6]
 exact ucT.Weighted.uAnX p q k a b
lemma uBQG {α:Type*}(S:Finset α)(f:α -> Polynomial (Polynomial A))(k:ℕ) :
  ucT.Weighted.ubm (∏ x∈S,f x) k <=
   ∑ x∈S,ucT.Weighted.ubm (f x) k:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[uD1U]
 | insert a s ha ih =>
   rw[Finset.prod_insert ha,Finset.sum_insert ha];exact (uBQF _ _ k).trans (Nat.add_le_add_left ih _)
lemma uBQE (Q:ContactPoly A)(wY W k:ℕ)(a:wdeg wY Q<=W)(h:Q.coeff k≠0) :
  ucT.Weighted.ubm (Q.coeff k) wY+k*(wY-1)<=W:=by
 classical
 have l:ucT.Weighted.ubm (Q.coeff k) wY<=W-k*(wY-1) /\
   k*(wY-1)<=W:=by
  have g:k*(wY-1)<=W:=by
   have f:(Q.coeff k).coeff (Q.coeff k).natDegree≠0 :=
    Polynomial.leadingCoeff_ne_zero.mpr h
   have e:((Q.coeff k).coeff (Q.coeff k).natDegree).coeff
     ((Q.coeff k).coeff (Q.coeff k).natDegree).natDegree≠0 :=
    Polynomial.leadingCoeff_ne_zero.mpr f
   have b:=(ug4 wY W Q).mp a k (Q.coeff k).natDegree _ e;omega
  refine ⟨?_,g⟩;unfold ucT.Weighted.ubm;apply Finset.sup_le;intro j hj
  have d:(Q.coeff k).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have c:((Q.coeff k).coeff j).coeff ((Q.coeff k).coeff j).natDegree≠0 :=
   Polynomial.leadingCoeff_ne_zero.mpr d
  have b:=(ug4 wY W Q).mp a k j _ c;have i:wY*j=j*wY:=Nat.mul_comm wY j;omega
 omega
lemma uu4 (Fpoly a:ContactPoly A)(wY W_F W d s:ℕ)(n:wdeg wY Fpoly<=W_F)(o:wdeg wY a<=W)(l:d*(wY-1)<=W_F) :
  ucT.Weighted.ubm (Polynomial.resultant Fpoly a d s) wY <=
   d*W+s*(W_F-d*(wY-1)):=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 apply uD1V
 intro σ _
 refine (uD1W _ _ wY).trans ?_
 by_cases g:∃ j:Fin (d+s),Polynomial.sylvester Fpoly a d s (σ j) j=0
 .obtain ⟨j,hj⟩:=g
  have h0:(∏ i:Fin (d+s),Polynomial.sylvester Fpoly a d s (σ i) i)=0 :=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[h0,uAX6];exact Nat.zero_le _
 .push Not at g
  let e:Fin d -> ℕ:=fun r'=>(σ (Fin.castAdd s r')).val-r'.val
  let c:Fin s -> ℕ:=fun r=>(σ (Fin.natAdd d r)).val-r.val
  have f :
   (∀ r':Fin d,r'.val<=(σ (Fin.castAdd s r')).val /\
    (σ (Fin.castAdd s r')).val <= r'.val+s /\
    Polynomial.sylvester Fpoly a d s (σ (Fin.castAdd s r')) (Fin.castAdd s r') =
     a.coeff (e r')) /\
   (∀ r:Fin s,r.val<=(σ (Fin.natAdd d r)).val /\
    (σ (Fin.natAdd d r)).val <= r.val+d /\
    Polynomial.sylvester Fpoly a d s (σ (Fin.natAdd d r)) (Fin.natAdd d r) =
     Fpoly.coeff (c r)):=by
   constructor
   .intro r'
    have b:=g (Fin.castAdd s r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at b ⊢
    split_ifs at b ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl b
   .intro r
    have b:=g (Fin.natAdd d r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at b ⊢
    split_ifs at b ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl b
  have m:(∑ r:Fin s,c r)+(∑ r':Fin d,e r')=d*s:=by
   have p : ∑ k:Fin (d+s),(σ k).val = ∑ k:Fin (d+s),k.val :=
    Equiv.sum_comp σ (fun k:Fin (d+s)=>k.val)
   have t : ∑ k:Fin (d+s),(σ k).val =
     (∑ r':Fin d,(σ (Fin.castAdd s r')).val) +
     (∑ r:Fin s,(σ (Fin.natAdd d r)).val):=Fin.sum_univ_add _
   have q : ∑ k:Fin (d+s),k.val =
     (∑ r':Fin d,r'.val)+(∑ r:Fin s,(d+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have hG:(∑ r':Fin d,e r')+(∑ r':Fin d,r'.val) =
     ∑ r':Fin d,(σ (Fin.castAdd s r')).val:=by
    rw[<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r' _
    have h1:=(f.1 r').1;dsimp[e];omega
   have hF:(∑ r:Fin s,c r)+(∑ r:Fin s,r.val) =
     ∑ r:Fin s,(σ (Fin.natAdd d r)).val:=by
    rw[<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r _
    have h1:=(f.2 r).1;dsimp[c];omega
   have x : ∑ r:Fin s,(d+r.val)=s*d + ∑ r:Fin s,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have y:s*d=d*s:=mul_comm s d
   omega
  have w:ucT.Weighted.ubm
     (∏ j:Fin (d+s),Polynomial.sylvester Fpoly a d s (σ j) j) wY <=
    (∑ r':Fin d,ucT.Weighted.ubm (a.coeff (e r')) wY) +
    (∑ r:Fin s,ucT.Weighted.ubm (Fpoly.coeff (c r)) wY):=by
   rw[Fin.prod_univ_add]
   refine (uBQF _ _ wY).trans ?_
   apply Nat.add_le_add
   .refine (uBQG _ _ wY).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r' _;rw[(f.1 r').2.2]
   .refine (uBQG _ _ wY).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r _;rw[(f.2 r).2.2]
  have aa:(∑ r':Fin d,ucT.Weighted.ubm (a.coeff (e r')) wY) +
    (∑ r':Fin d,e r')*(wY-1)<=d*W:=by
   rw[Finset.sum_mul,<- Finset.sum_add_distrib]
   calc
    _ ≤ ∑ _r':Fin d,W:=Finset.sum_le_sum fun r' _=>by
       have b:a.coeff (e r')≠0:=by
        rw[<- (f.1 r').2.2];exact g (Fin.castAdd s r')
       exact uBQE a wY W (e r') o b
    _=d*W:=by simp
  have z:(∑ r:Fin s,ucT.Weighted.ubm (Fpoly.coeff (c r)) wY) +
    (∑ r:Fin s,c r)*(wY-1) <= s*W_F:=by
   rw[Finset.sum_mul,<- Finset.sum_add_distrib]
   calc
    _ ≤ ∑ _r:Fin s,W_F:=Finset.sum_le_sum fun r _=>by
       have b:Fpoly.coeff (c r)≠0:=by
        rw[<- (f.2 r).2.2];exact g (Fin.natAdd d r)
       exact uBQE Fpoly wY W_F (c r) n b
    _=s*W_F:=by simp
  have v:s*(W_F-d*(wY-1))+d*s*(wY-1)=s*W_F:=by
   have h1:s*(W_F-d*(wY-1))=s*W_F-s*(d*(wY-1)):=Nat.mul_sub_left_distrib s _ _
   have h2:s*(d*(wY-1)) <= s*W_F:=Nat.mul_le_mul_left s l
   have h3:d*s*(wY-1)=s*(d*(wY-1)):=by ring
   omega
  have h:((∑ r:Fin s,c r)+(∑ r':Fin d,e r'))*(wY-1)=d*s*(wY-1):=by
   rw[m]
  rw[Nat.add_mul] at h
  omega
lemma uAVb (Φ:Polynomial (Polynomial A))(wY:ℕ)(c:0<wY) :
  Φ.natDegree<=ucT.Weighted.ubm Φ wY/wY:=by
 by_cases a:Φ=0
 .simp[a]
 .have b:Φ.coeff Φ.natDegree≠0:=by
   rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr a
  have hw:=ucT.Weighted.ukg Φ wY Φ.natDegree b;rw[Nat.le_div_iff_mul_le c];have:Φ.natDegree*wY=wY*Φ.natDegree:=Nat.mul_comm _ _;omega
end WeightedDeg
section DegZ
variable {F:Type*} [Field F]
def DegZLe (Q:BiPoly (Polynomial F))(D:ℕ):Prop :=
 ∀ j a,((Q.coeff j).coeff a).natDegree<=D
lemma uAct (D:ℕ):DegZLe (F:=F) 0 D:=by intro j a;simp
lemma degZLe_one:DegZLe (F:=F) 1 0:=by
 intro j a
 by_cases c:j=0
 .subst c;by_cases b:a=0
  .subst b;simp
  .simp[Polynomial.coeff_one,b]
 .simp[Polynomial.coeff_one,c]
lemma degZLe_add {P Q:BiPoly (Polynomial F)} {D:ℕ}(b:DegZLe P D)(c:DegZLe Q D):DegZLe (P+Q) D:=by
 intro j a;rw[Polynomial.coeff_add,Polynomial.coeff_add];exact (Polynomial.natDegree_add_le _ _).trans (max_le (b j a) (c j a))
lemma degZLe_neg {P:BiPoly (Polynomial F)} {D:ℕ}(b:DegZLe P D):DegZLe (-P) D:=by
 intro j a;rw[Polynomial.coeff_neg,Polynomial.coeff_neg,Polynomial.natDegree_neg];exact b j a
lemma uBki (u:ℤˣ) {P:BiPoly (Polynomial F)} {D:ℕ}(a:DegZLe P D) :
  DegZLe (u • P) D:=by
 rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl
 .simpa using a
 .simpa using degZLe_neg a
lemma degZLe_sum {α:Type*}(S:Finset α)(f:α -> BiPoly (Polynomial F))(D:ℕ)(b:∀ x∈S,DegZLe (f x) D):DegZLe (∑ x∈S,f x) D:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[uAct]
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact degZLe_add (b a (Finset.mem_insert_self a s))
    (ih fun x hx=>b x (Finset.mem_insert_of_mem hx))
lemma degZLe_mul {P Q:BiPoly (Polynomial F)} {b c:ℕ}(d:DegZLe P b)(e:DegZLe Q c):DegZLe (P*Q) (b+c):=by
 intro j a;rw[Polynomial.coeff_mul,udi];refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun xy _=>?_)
 dsimp only[Function.comp_apply];rw[Polynomial.coeff_mul];refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun uv _=>?_)
 dsimp only[Function.comp_apply];exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (d xy.1 uv.1) (e xy.2 uv.2))
lemma uAsx {α:Type*}(S:Finset α)(f:α -> BiPoly (Polynomial F))(D:ℕ)(b:∀ x∈S,DegZLe (f x) D):DegZLe (∏ x∈S,f x) (S.card*D):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using degZLe_one (F:=F)
 | insert a s ha ih =>
   rw[Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul,add_comm]
   exact degZLe_mul (b a (Finset.mem_insert_self a s))
    (ih fun x hx=>b x (Finset.mem_insert_of_mem hx))
lemma uAEf (Fpoly b:ContactPoly (Polynomial F))(d s D_ZF c:ℕ)(f:∀ k j a,(((Fpoly.coeff k).coeff j).coeff a).natDegree<=D_ZF)(g:∀ k j a,(((b.coeff k).coeff j).coeff a).natDegree<=c) :
  ∀ j a,(((Polynomial.resultant Fpoly b d s).coeff j).coeff a).natDegree <=
   d*c+s*D_ZF:=by
 classical
 change DegZLe (Polynomial.resultant Fpoly b d s) (d*c+s*D_ZF);rw[Polynomial.resultant,Matrix.det_apply];apply degZLe_sum;intro σ _;apply uBki;rw[Fin.prod_univ_add];apply degZLe_mul
 .have e:=uAsx (Finset.univ:Finset (Fin d))
   (fun r':Fin d=>Polynomial.sylvester Fpoly b d s (σ (Fin.castAdd s r')) (Fin.castAdd s r')) c
   (fun r' _=>by
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc];split_ifs
    .exact g _
    .exact uAct c)
  simpa only [Finset.card_univ,Fintype.card_fin] using e
 .have e:=uAsx (Finset.univ:Finset (Fin s))
   (fun r:Fin s=>Polynomial.sylvester Fpoly b d s (σ (Fin.natAdd d r)) (Fin.natAdd d r)) D_ZF
   (fun r _=>by
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc];split_ifs
    .exact f _
    .exact uAct D_ZF)
  simpa only [Finset.card_univ,Fintype.card_fin] using e
end DegZ
lemma uAuQ {F:Type*} [Field F](H:ContactPoly (Polynomial F))(z:F)(P:Polynomial F) :
  (H.map (uiw.triEvalHom z P)).eval P.derivative =
   evalContact (ubu H z) P:=by
 unfold evalContact ubu uiw.triEvalHom;rw[Polynomial.map_map]
lemma uxP {F:Type*} [Field F](Fpoly c:ContactPoly (Polynomial F))(d s:ℕ)(p:Fpoly.natDegree<=d)(r:c.natDegree <= s)(w:0<d+s)(z:F)(P:Polynomial F)(h:evalContact (ubu Fpoly z) P=0)(j:evalContact (ubu c z) P=0) :
  triEval (Polynomial.resultant Fpoly c d s) z P=0:=by
 let ψ:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F);let φ:BiPoly (Polynomial F) →+* Polynomial F:=uiw.triEvalHom z P;let χ:BiPoly (Polynomial F) →+* RatFunc F:=ψ.comp φ
 have g:(Fpoly.map χ).eval (ψ P.derivative)=0:=by
  dsimp only[χ];rw[<- Polynomial.map_map,Polynomial.eval_map_apply,uAuQ,h,map_zero]
 have i:(c.map χ).eval (ψ P.derivative)=0:=by
  dsimp only[χ];rw[<- Polynomial.map_map,Polynomial.eval_map_apply,uAuQ,j,map_zero]
 have n:Polynomial.resultant (Fpoly.map χ) (c.map χ) d s=0:=by
  have l:(Fpoly.map χ).natDegree<=d:=Polynomial.natDegree_map_le.trans p;have k:(c.map χ).natDegree <= s:=Polynomial.natDegree_map_le.trans r
  by_cases e:Fpoly.map χ≠0\/c.map χ≠0
  .have o:Polynomial.resultant (Fpoly.map χ) (c.map χ)=0:=by
    rw[Polynomial.resultant_eq_zero_iff];refine ⟨e,?_⟩;rintro ⟨a,b,hab⟩;have m:=congrArg (fun q:(RatFunc F)[X]=>q.eval (ψ P.derivative)) hab
    simp[Polynomial.eval_add,Polynomial.eval_mul,g,i] at m
   have v:(Fpoly.map χ).natDegree+(d-(Fpoly.map χ).natDegree)=d:=Nat.add_sub_of_le l;have hn:(c.map χ).natDegree+(s-(c.map χ).natDegree)=s:=Nat.add_sub_of_le k;rw[<- v,<- hn,Polynomial.resultant_add_left_deg]
   .rw[Polynomial.resultant_add_right_deg]
    .simp[o]
    .exact le_rfl
   .exact le_rfl
  .push Not at e
   rcases e with ⟨h0F,h0G⟩;rw[h0F,h0G];rcases d with _ | d'<;>rcases s with _ | s'<;>simp_all
 have f:=Polynomial.resultant_map_map Fpoly c d s χ;rw[n] at f
 have t:ψ (triEval (Polynomial.resultant Fpoly c d s) z P)=0:=by
  exact f.symm
 exact (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by rw[map_zero];exact t)
section Deg1LineOrd
variable {F:Type*} [Field F] [CharP F 2]
noncomputable def uiq (x0:F)(y0:Polynomial F) :
  BiPoly (Polynomial F) →+* BiPoly (Polynomial F) :=
 (Polynomial.mapRingHom (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x0)))).comp
  (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C y0)))
lemma u0S (x0:F)(y0:Polynomial F)(Q:BiPoly (Polynomial F)) :
  uiq x0 y0 Q=lineShift Q x0 y0:=rfl
lemma uA28 (x0:F)(y0:Polynomial F)(p:Polynomial (Polynomial F)) :
  uiq x0 y0 (Polynomial.C p)=Polynomial.C (p.comp (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
 simp[uiq]
lemma u7h (x0:F)(y0 c:Polynomial F) :
  uiq x0 y0 (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=by
 simp[uiq]
lemma uAUi (x0:F)(y0:Polynomial F) :
  uiq x0 y0 Polynomial.X=Polynomial.X+Polynomial.C (Polynomial.C y0):=by
 simp[uiq]
lemma uAUh (x0:F)(y0:Polynomial F) :
  uiq x0 y0 (Polynomial.C Polynomial.X) =
   Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0)):=by
 simp[uiq]
lemma unr {B:Type*} [CommRing B] [CharP B 2](Fpoly f:B[X])(s:ℕ) :
  Polynomial.resultant Fpoly f 1 s =
   ∑ j∈Finset.range (s+1),f.coeff j*Fpoly.coeff 0 ^ j*Fpoly.coeff 1 ^ (s-j):=by
 classical
 have ap:(-1:B)=1:=by
  have h2:(2:B)=0:=CharTwo.two_eq_zero
  calc
   (-1:B) = -1+2:=by rw[h2,add_zero]
   _=1:=by ring
 have ai:∀ (u:ℤˣ) (x:B),u • x=x:=by
  intro u x
  rcases Int.units_eq_one_or u with rfl | rfl
  .simp
  .rw[Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul,<- neg_one_mul,ap,one_mul]
 let e (j:Fin (s+1)):Equiv.Perm (Fin (1+s)) :=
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
    .simp[hk]
    .by_cases d:k.val-1<j.val
     .have hne:k.val-1≠j.val:=by omega
      simp only[hk,d,↓reduceDIte,↓reduceIte,hne];omega
     .have hne:k.val≠j.val:=by omega
      have y:¬ k.val<j.val:=by omega
      simp only[hk,d,↓reduceDIte,↓reduceIte,hne,y]
   right_inv:=fun i=>by
    ext;dsimp only
    by_cases o:i.val=j.val
    .simp[o]
    .by_cases d:i.val<j.val
     .have n:i.val+1≠0:=by omega
      have ac:i.val+1-1<j.val:=by omega
      simp only[o,d,↓reduceIte,n,↓reduceDIte,ac];omega
     .have n:i.val≠0:=by omega
      have y:¬ i.val-1<j.val:=by omega
      simp only[o,d,↓reduceIte,n,↓reduceDIte,y] }
 have al:Function.Injective e:=by
  intro j1 j2 h
  have h0:=congrArg (fun p:Equiv.Perm (Fin (1+s))=>(p ⟨0,by omega⟩).val) h
  simp[e] at h0
  exact Fin.ext h0
 have aj:∀ j:Fin (s+1),
   (∏ k:Fin (1+s),Polynomial.sylvester Fpoly f 1 s (e j k) k) =
    f.coeff j.val*Fpoly.coeff 0 ^ j.val*Fpoly.coeff 1 ^ (s-j.val):=by
  intro j
  rw[Fin.prod_univ_add,Fin.prod_univ_one]
  have h0:Polynomial.sylvester Fpoly f 1 s (e j (Fin.castAdd s 0)) (Fin.castAdd s 0) =
    f.coeff j.val:=by
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,e,
    Equiv.coe_fn_mk,Fin.val_castAdd,Fin.val_zero,↓reduceDIte,Nat.zero_le,zero_add,
    Nat.le_of_lt_succ j.isLt,and_self,↓reduceIte,Nat.sub_zero]
  rw[h0]
  have an:(∏ r:Fin s,
    Polynomial.sylvester Fpoly f 1 s (e j (Fin.natAdd 1 r)) (Fin.natAdd 1 r)) =
    Fpoly.coeff 0 ^ j.val*Fpoly.coeff 1 ^ (s-j.val):=by
   have ay:∀ r:Fin s,
     Polynomial.sylvester Fpoly f 1 s (e j (Fin.natAdd 1 r)) (Fin.natAdd 1 r) =
      if r.val<j.val then Fpoly.coeff 0 else Fpoly.coeff 1:=by
    intro r
    have n:(Fin.natAdd 1 r).val≠0:=by simp
    have ab:(Fin.natAdd 1 r).val-1=r.val:=by simp
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
     e,Equiv.coe_fn_mk,n,↓reduceDIte,ab]
    by_cases d:r.val<j.val
    .have q:r.val <= r.val/\r.val <= r.val+1:=by omega
     simp only[d,↓reduceIte,q,and_self,Nat.sub_self]
    .have q:r.val<=(Fin.natAdd 1 r).val/\(Fin.natAdd 1 r).val <= r.val+1:=by simp;omega
     have hsub:(Fin.natAdd 1 r).val-r.val=1:=by simp
     simp only[d,↓reduceIte,q,and_self,hsub]
   simp_rw[ay]
   rw[Finset.prod_ite,Finset.prod_const,Finset.prod_const]
   have ag:(Finset.univ.filter fun r:Fin s=>r.val<j.val).card=j.val:=by
    have aq:(Finset.univ.filter fun r:Fin s=>r.val<j.val) =
      (Finset.range j.val).attach.image fun x=>⟨x.1,by have:=Finset.mem_range.mp x.2;omega⟩:=by
     ext r;simp only[Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
      Finset.mem_attach,Subtype.exists,Finset.mem_range]
     constructor
     .intro d;exact ⟨r.val,d,Fin.ext rfl⟩
     .rintro ⟨a,ha,hEq⟩;rw[<- congrArg Fin.val hEq];exact ha
    rw[aq,Finset.card_image_of_injective]
    .simp
    .intro a b h;exact Subtype.ext (congrArg Fin.val h)
   have aw:(Finset.univ.filter fun r:Fin s=>¬ r.val<j.val).card=s-j.val:=by
    have av:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin s)))
     (p:=fun r:Fin s=>r.val<j.val)
    simp only[Finset.card_univ,Fintype.card_fin,ag] at av
    omega
   rw[ag,aw]
  rw[an,mul_assoc]
 have ah:∀ σ:Equiv.Perm (Fin (1+s)),(∀ j:Fin (s+1),σ≠e j) ->
   (∏ k:Fin (1+s),Polynomial.sylvester Fpoly f 1 s (σ k) k)=0:=by
  intro σ hne
  by_contra hprod_ne
  have ax:∀ k:Fin (1+s),Polynomial.sylvester Fpoly f 1 s (σ k) k≠0 :=
   fun k hk=>hprod_ne (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  have ae:∀ r:Fin s,r.val<=(σ (Fin.natAdd 1 r)).val/\(σ (Fin.natAdd 1 r)).val <= r.val+1:=by
   intro r
   have h:=ax (Fin.natAdd 1 r)
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at h
   split_ifs at h with hc
   .exact hc
   .exact absurd rfl h
  let t:Fin (s+1):=⟨(σ ⟨0,by omega⟩).val,by have:=(σ ⟨0,by omega⟩).isLt;omega⟩
  have ar:∀ r:ℕ,(hr:r<s) -> r<t.val -> (σ (Fin.natAdd 1 ⟨r,hr⟩)).val=r:=by
   intro r
   induction r using Nat.strong_induction_on with
   | _ r ih =>
     intro hr d
     let g:Fin (1+s):=⟨r,by omega⟩
     let k:=σ.symm g
     have ad:k.val≠0:=by
      intro h0
      have aa:k=⟨0,by omega⟩:=Fin.ext h0
      have h1:=congrArg (fun x:Fin (1+s)=>x.val) (σ.apply_symm_apply g)
      rw[show σ (σ.symm g)=σ k from rfl,aa] at h1
      dsimp[g,t] at h1 d
      omega
     let c:Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
     have v:k=Fin.natAdd 1 c:=Fin.ext (by simp[c];omega)
     have m:(σ (Fin.natAdd 1 c)).val=r:=by
      rw[<- v];exact congrArg Fin.val (σ.apply_symm_apply g)
     have q:=ae c
     rw[m] at q
     by_cases o:c.val=r
     .have z:c=⟨r,hr⟩:=Fin.ext o
      rwa [z] at m
     .have ac:c.val < r:=by omega
      have w:=ih c.val ac c.isLt (by omega)
      rw[show (⟨c.val,c.isLt⟩:Fin s)=c from rfl,m] at w
      omega
  have ao:∀ d':ℕ,(hd':d'<s) -> t.val <= s-1-d' ->
    (σ (Fin.natAdd 1 ⟨s-1-d',by omega⟩)).val=(s-1-d')+1:=by
   intro d'
   induction d' using Nat.strong_induction_on with
   | _ d' ih =>
     intro hd' hge
     let r:=s-1-d'
     let g:Fin (1+s):=⟨r+1,by omega⟩
     let k:=σ.symm g
     have ad:k.val≠0:=by
      intro h0
      have aa:k=⟨0,by omega⟩:=Fin.ext h0
      have h1:=congrArg (fun x:Fin (1+s)=>x.val) (σ.apply_symm_apply g)
      rw[show σ (σ.symm g)=σ k from rfl,aa] at h1
      dsimp[g,t,r] at h1 hge
      omega
     let c:Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
     have v:k=Fin.natAdd 1 c:=Fin.ext (by simp[c];omega)
     have m:(σ (Fin.natAdd 1 c)).val=r+1:=by
      rw[<- v];exact congrArg Fin.val (σ.apply_symm_apply g)
     have q:=ae c
     rw[m] at q
     by_cases o:c.val=r
     .have z:c=⟨r,by omega⟩:=Fin.ext o
      rwa [z] at m
     .have af:r < c.val:=by omega
      let l:=s-1-c.val
      have ak:l<d':=by dsimp[l,r];omega
      have w:=ih l ak (by dsimp[l];omega) (by dsimp[l,r] at af ⊢;omega)
      have am:(⟨s-1-l,by omega⟩:Fin s)=c:=Fin.ext (by dsimp[l];omega)
      rw[am,m] at w
      dsimp[l,r] at w af;omega
  apply hne t
  ext k
  by_cases hk:k.val=0
  .have ad:k=⟨0,by omega⟩:=Fin.ext hk
   rw[ad];simp[e,t]
  .let r:Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
   have v:k=Fin.natAdd 1 r:=Fin.ext (by simp[r];omega)
   rw[v]
   have n:(Fin.natAdd 1 r).val≠0:=by simp
   have ab:(Fin.natAdd 1 r).val-1=r.val:=by simp
   simp only[e,Equiv.coe_fn_mk,n,↓reduceDIte,ab]
   by_cases d:r.val<t.val
   .simp only[d,↓reduceIte]
    exact ar r.val r.isLt d
   .simp only[d,↓reduceIte]
    have az:=r.isLt
    have h1:=ao (s-1-r.val) (by omega) (by omega)
    have au:(⟨s-1-(s-1-r.val),by omega⟩:Fin s)=r:=Fin.ext (by dsimp only;omega)
    rw[au] at h1
    have aA:(Fin.natAdd 1 r).val=r.val+1:=by simp;omega
    omega
 rw[Polynomial.resultant,Matrix.det_apply]
 simp_rw[ai]
 have hS:(Finset.univ.image e:Finset (Equiv.Perm (Fin (1+s)))) ⊆ Finset.univ :=
  Finset.subset_univ _
 rw[<- Finset.sum_subset hS]
 .rw[Finset.sum_image (fun a _ b _ h=>al h)]
  simp_rw[aj]
  rw[Fin.sum_univ_eq_sum_range (fun j=>f.coeff j*Fpoly.coeff 0 ^ j*Fpoly.coeff 1 ^ (s-j)) (s+1)]
 .intro σ _ hnot
  apply ah σ
  intro j hj
  exact hnot (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,hj.symm⟩)
def BiOrdGE {A:Type*} [CommRing A](S:BiPoly A)(r:ℕ):Prop :=
 ∀ a b,a+b < r -> (S.coeff b).coeff a=0
lemma uAps {A:Type*} [CommRing A](S:BiPoly A):BiOrdGE S 0:=by intro a b hab;omega
lemma uAZ7 {A:Type*} [CommRing A](r:ℕ):BiOrdGE (0:BiPoly A) r:=by intro a b _;simp
lemma uApq {A:Type*} [CommRing A] {S:BiPoly A} {c d:ℕ}(h:c <= d)(e:BiOrdGE S d):BiOrdGE S c :=
 fun a b hab=>e a b (lt_of_lt_of_le hab h)
lemma uASF {A:Type*} [CommRing A] {c d:BiPoly A} {r:ℕ}(h1:BiOrdGE c r)(h2:BiOrdGE d r):BiOrdGE (c+d) r:=by
 intro a b hab;rw[Polynomial.coeff_add,Polynomial.coeff_add,h1 a b hab,h2 a b hab,add_zero]
lemma u6N {A α:Type*} [CommRing A](T:Finset α)(f:α -> BiPoly A)(r:ℕ)(b:∀ x∈T,BiOrdGE (f x) r):BiOrdGE (∑ x∈T,f x) r:=by
 classical
 induction T using Finset.induction_on with
 | empty=>simp[uAZ7]
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact uASF (b a (Finset.mem_insert_self a s))
    (ih fun x hx=>b x (Finset.mem_insert_of_mem hx))
lemma u6M {A:Type*} [CommRing A] {e f:BiPoly A} {d g:ℕ}(h1:BiOrdGE e d)(h2:BiOrdGE f g):BiOrdGE (e*f) (d+g):=by
 intro a b hab;rw[Polynomial.coeff_mul,udi];apply Finset.sum_eq_zero;intro c hxy
 have j:c.1+c.2=b:=Finset.mem_antidiagonal.mp hxy;rw[Polynomial.coeff_mul];apply Finset.sum_eq_zero;intro uv huv
 have i:uv.1+uv.2=a:=Finset.mem_antidiagonal.mp huv
 by_cases h:uv.1+c.1 < d
 .rw[h1 uv.1 c.1 h,zero_mul]
 .rw[h2 uv.2 c.2 (by omega),mul_zero]
lemma uADu {A:Type*} [CommRing A] {S:BiPoly A} {r:ℕ}(a:BiOrdGE S r)(n:ℕ):BiOrdGE (S ^ n) (n*r):=by
 induction n with
 | zero=>simp[uAps]
 | succ n ih =>
   rw[pow_succ,Nat.succ_mul];exact u6M ih a
lemma u6L {A:Type*} [CommRing A](c:A) {S:BiPoly A} {r:ℕ}(a:BiOrdGE S r):BiOrdGE (Polynomial.C (Polynomial.C c)*S) r:=by simpa using u6M (uAps (Polynomial.C (Polynomial.C c))) a
lemma uBVK {A:Type*} [CommRing A]:BiOrdGE (Polynomial.C (Polynomial.X ^ 2):BiPoly A) 2:=by
 intro a b hab
 by_cases c:b=0
 .subst c
  rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X_pow];simp[show a≠2 by omega]
 .rw[Polynomial.coeff_C,if_neg c,Polynomial.coeff_zero]
lemma uBVL {A:Type*} [CommRing A]:BiOrdGE (Polynomial.X ^ 2:BiPoly A) 2:=by
 intro a b hab;rw[Polynomial.coeff_X_pow];split_ifs with hb
 .omega
 .simp
def RLeTwoPAdd {A:Type*} [CommRing A](H:LocalPoly A)(d:ℕ):Prop :=
 ∀ p q j,(((H.coeff p).coeff q).coeff j)≠0 -> j<=2*p+d
lemma uABk {A:Type*} [CommRing A](c:A):RLeTwoPAdd (locC c) 0:=by
 intro p q j hnz;unfold locC at hnz
 by_cases b:p=0<;>by_cases d:q=0<;>by_cases a:j=0 <;>
  simp_all [Polynomial.coeff_C]
lemma uBCr {A:Type*} [CommRing A]:RLeTwoPAdd (locT (A:=A)) 0:=by
 intro p q j hnz;unfold locT at hnz;rw[Polynomial.coeff_X] at hnz;split_ifs at hnz with hp
 .subst hp
  by_cases b:q=0<;>by_cases a:j=0<;>simp_all [Polynomial.coeff_one]
 .simp at hnz
lemma uBCs {A:Type*} [CommRing A]:RLeTwoPAdd (locW (A:=A)) 0:=by
 intro p q j hnz;unfold locW at hnz
 by_cases a:p=0
 .subst a
  rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X] at hnz;split_ifs at hnz with hq
  .by_cases b:j=0<;>simp_all [Polynomial.coeff_one]
  .simp at hnz
 .rw[Polynomial.coeff_C,if_neg a] at hnz;simp at hnz
lemma uAkt {A:Type*} [CommRing A]:RLeTwoPAdd (locR (A:=A)) 1:=by
 intro p q j hnz;unfold locR at hnz
 by_cases a:p=0
 .subst a;rw[Polynomial.coeff_C,if_pos rfl] at hnz
  by_cases b:q=0
  .subst b;rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X] at hnz
   split_ifs at hnz with hj<;>[omega;simp at hnz]
  .rw[Polynomial.coeff_C,if_neg b] at hnz;simp at hnz
 .rw[Polynomial.coeff_C,if_neg a] at hnz;simp at hnz
lemma uAku {A:Type*} [CommRing A] {H:LocalPoly A} {a b:ℕ}(d:a<=b)(c:RLeTwoPAdd H a):RLeTwoPAdd H b :=
 fun p q j hnz=>(c p q j hnz).trans (by omega)
lemma uABj {A:Type*} [CommRing A] {a b:LocalPoly A} {d:ℕ}(h1:RLeTwoPAdd a d)(h2:RLeTwoPAdd b d):RLeTwoPAdd (a+b) d:=by
 intro p q j hnz;rw[Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add] at hnz
 by_cases c:((a.coeff p).coeff q).coeff j=0
 .apply h2 p q j;simpa [c] using hnz
 .exact h1 p q j c
lemma u8L {A:Type*} [CommRing A] {a b:LocalPoly A} {c d:ℕ}(h1:RLeTwoPAdd a c)(h2:RLeTwoPAdd b d):RLeTwoPAdd (a*b) (c+d):=by
 intro p q j hnz;rw[Polynomial.coeff_mul,udi,udi] at hnz;obtain ⟨pp,hpp,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz;have h:pp.1+pp.2=p:=Finset.mem_antidiagonal.mp hpp;rw[Polynomial.coeff_mul,udi] at hne1;obtain ⟨qq,_,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1;rw[Polynomial.coeff_mul] at hne2;obtain ⟨jj,hjj,hne3⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne2;have g:jj.1+jj.2=j:=Finset.mem_antidiagonal.mp hjj;have e:((a.coeff pp.1).coeff qq.1).coeff jj.1≠0:=left_ne_zero_of_mul hne3;have f:((b.coeff pp.2).coeff qq.2).coeff jj.2≠0:=right_ne_zero_of_mul hne3;have i:=h1 pp.1 qq.1 jj.1 e;have k:=h2 pp.2 qq.2 jj.2 f;omega
lemma uABl {A:Type*} [CommRing A] {H:LocalPoly A} {d:ℕ}(a:RLeTwoPAdd H d)(n:ℕ):RLeTwoPAdd (H ^ n) (n*d):=by
 induction n with
 | zero =>
   rw[pow_zero,Nat.zero_mul];simpa [locC] using uABk (1:A)
 | succ n ih =>
   rw[pow_succ,Nat.succ_mul];exact u8L ih a
lemma uDCG {A:Type*} [CommRing A]:RLeTwoPAdd (localU (A:=A)) 0:=by
 unfold localU;apply uABj
 .simpa using uABl (uBCs (A:=A)) 2
 .intro p q j hnz
  have f:=u8L (uBCr (A:=A)) (uABl (uAkt (A:=A)) 2)
  have c:(((locT (A:=A)*locR ^ 2).coeff p).coeff q).coeff j =
    if p=1/\q=0/\j=2 then 1 else 0:=by
   unfold locT locR;rw[<- map_pow,<- map_pow]
   cases p with
   | zero=>simp[Polynomial.coeff_X_mul_zero]
   | succ p' =>
     rw[Polynomial.coeff_X_mul]
     by_cases a:p'=0
     .subst a
      simp only[Nat.reduceEqDiff,↓reduceIte,true_and,Polynomial.coeff_C_zero,
       Polynomial.coeff_C,Polynomial.coeff_X_pow]
      by_cases b:q=0
      .subst b;simp only[↓reduceIte,true_and];by_cases e:j=2<;>simp[e,eq_comm]
      .simp[b]
     .have d:p'+1≠1:=by omega
      simp only[a,d,↓reduceIte,false_and,Polynomial.coeff_C,Polynomial.coeff_zero]
  rw[c] at hnz;split_ifs at hnz with h
  .omega
  .exact absurd rfl hnz
lemma uDCH {A α:Type*} [CommRing A](T:Finset α)(f:α -> LocalPoly A)(d:ℕ)(b:∀ x∈T,RLeTwoPAdd (f x) d):RLeTwoPAdd (∑ x∈T,f x) d:=by
 classical
 induction T using Finset.induction_on with
 | empty=>intro p q j hnz;simp at hnz
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact uABj (b a (Finset.mem_insert_self a s))
    (ih fun x hx=>b x (Finset.mem_insert_of_mem hx))
lemma uDCF {A:Type*} [CommRing A](x0 y0:A)(e:ℕ × ℕ × ℕ × ℕ) :
  RLeTwoPAdd (udF x0 y0 e) (e.1+e.2.1):=by
 unfold udF;have h1:RLeTwoPAdd (locR (A:=A) ^ e.1) e.1:=by simpa using uABl uAkt e.1
 have h2:RLeTwoPAdd ((locC y0+locC x0*locR+locW) ^ e.2.1) e.2.1:=by
  have a:RLeTwoPAdd (locC y0+locC x0*locR+locW) 1:=by
   apply uABj
   .apply uABj (uAku (by omega) (uABk y0))
    simpa using u8L (uABk x0) uAkt
   .exact uAku (by omega) uBCs
  simpa using uABl a e.2.1
 have h3:RLeTwoPAdd ((locC (x0 ^ 2)+locT) ^ e.2.2.2) 0:=by
  simpa using uABl (uABj (uABk _) uBCr) e.2.2.2
 have h4:RLeTwoPAdd ((locC (y0 ^ 2)+localU) ^ e.2.2.1) 0:=by
  simpa using uABl (uABj (uABk _) uDCG) e.2.2.1
 simpa using u8L (u8L (u8L h1 h2) h3) h4
private lemma uCDC {K:Type*} [Field K](c v s:K)(d:s≠0)(p j:ℕ)(e:j<=2*p+1) :
  c*s ^ (2*p+1-j)*v ^ j=s*(c*(v ^ j/s ^ j)*(s ^ 2) ^ p):=by
 have b:s ^ (2*p+1-j)*s ^ j=s*(s ^ 2) ^ p:=by
  rw[<- pow_mul,<- pow_succ',<- pow_add];congr 1;omega
 have a:s ^ j≠0:=pow_ne_zero j d
 apply mul_right_cancel₀ a
 calc
  c*s ^ (2*p+1-j)*v ^ j*s ^ j
   = c*v ^ j*(s ^ (2*p+1-j)*s ^ j):=by ring
  _=c*v ^ j*(s*(s ^ 2) ^ p):=by rw[b]
  _=s*(c*(v ^ j/s ^ j*s ^ j)*(s ^ 2) ^ p):=by rw[div_mul_cancel₀ _ a];ring
  _=s*(c*(v ^ j/s ^ j)*(s ^ 2) ^ p)*s ^ j:=by ring
private lemma uCDB {K:Type*} [Field K](s v a b:K)(c:s≠0) :
  s*(a+b*(v/s))=v*b+s*a:=by
 calc
  s*(a+b*(v/s))
   = b*(v/s*s)+s*a:=by ring
  _=v*b+s*a:=by rw[div_mul_cancel₀ _ c];ring
private lemma uBE0 {R:Type*} [CommRing R](h2:(2:R)=0)(u v:R) :
  (u+v) ^ 2=u ^ 2+v ^ 2:=by
 linear_combination u*v*h2
private lemma uDHx {R:Type*} [CommRing R](h2:(2:R)=0)(y0 x0 v a:R) :
  y0+x0*a=(v+y0)+(v+x0*a):=by
 linear_combination -v*h2
private noncomputable def psiVS {K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K) :
  LocalPoly (Polynomial F) →+* K :=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (ι.comp (Polynomial.C.comp Polynomial.C))
    (ι Polynomial.X/ι (Polynomial.C Polynomial.X)))
   (0:K))
  (ι (Polynomial.C (Polynomial.X ^ 2)))
private noncomputable def chiVS {K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K)(x0:F)(y0:Polynomial F):ContactPoly (Polynomial F) →+* K :=
 Polynomial.eval₂RingHom (ι.comp (uiq x0 y0))
  (ι Polynomial.X/ι (Polynomial.C Polynomial.X))
private noncomputable def biOrdSliceS (a:LocalPoly (Polynomial F)):BiPoly (Polynomial F) :=
 ∑ p∈a.support,∑ j∈((a.coeff p).coeff 0).support,
  Polynomial.C (Polynomial.C (((a.coeff p).coeff 0).coeff j)) *
   Polynomial.C (Polynomial.X ^ (2*p+1-j))*Polynomial.X ^ j
private lemma psiVS_locC {K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K)(c:Polynomial F):psiVS ι (locC c)=ι (Polynomial.C (Polynomial.C c)):=by simp only[psiVS,locC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply]
private lemma psiVS_locR {K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K) :
  psiVS ι locR=ι Polynomial.X/ι (Polynomial.C Polynomial.X):=by
 simp only[psiVS,locR,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
private lemma psiVS_locW {K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K) :
  psiVS ι locW=0:=by
 simp only[psiVS,locW,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
private lemma psiVS_locT {K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K) :
  psiVS ι locT=ι (Polynomial.C (Polynomial.X ^ 2)):=by
 simp only[psiVS,locT,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
private lemma uDAf {K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K)(a:ι (Polynomial.C Polynomial.X)≠0) :
  psiVS ι localU=ι (Polynomial.X ^ 2):=by
 unfold localU;rw[map_add,map_pow,map_mul,map_pow,psiVS_locW,psiVS_locT,psiVS_locR];simp only[zero_pow (by norm_num:2≠0),zero_add,div_pow,map_pow]
 exact mul_div_cancel₀ _ (pow_ne_zero 2 a)
private lemma uDAe {K:Type*} [Field K] [CharP K 2](ι:BiPoly (Polynomial F) →+* K)(a:ι (Polynomial.C Polynomial.X)≠0)(x0:F)(y0:Polynomial F)(e:ℕ × ℕ × ℕ × ℕ) :
  psiVS ι (udF (C x0) y0 e)=chiVS ι x0 y0 (ucS e):=by
 have c:(2:K)=0:=CharTwo.two_eq_zero;rcases e with ⟨k1,r1,b1,a1⟩;unfold udF ucS
 simp only[map_mul,map_pow,map_add,psiVS_locR,psiVS_locC,psiVS_locW,psiVS_locT,
  uDAf ι a,add_zero]
 have d:chiVS ι x0 y0 cR=ι Polynomial.X/ι (Polynomial.C Polynomial.X):=by
  simp only[chiVS,cR,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
 have f:chiVS ι x0 y0 cX=ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
  unfold chiVS cX;rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,uAUh]
 have g:chiVS ι x0 y0 cY=ι (Polynomial.X+Polynomial.C (Polynomial.C y0)):=by
  unfold chiVS cY;rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,uAUi]
 rw[d,f,g];have b:∀ u v:K,(u+v) ^ 2=u ^ 2+v ^ 2:=uBE0 c
 have i:ι (Polynomial.C (Polynomial.C (C x0))) ^ 2+ι (Polynomial.C Polynomial.X) ^ 2 =
   ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))) ^ 2:=by
  rw[Polynomial.C_add,map_add,b,add_comm]
 have j:ι (Polynomial.C (Polynomial.C y0)) ^ 2+ι Polynomial.X ^ 2 =
   ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) ^ 2:=by
  rw[map_add,b,add_comm]
 have h:ι (Polynomial.C (Polynomial.C y0)) +
   ι (Polynomial.C (Polynomial.C (C x0)))*(ι Polynomial.X/ι (Polynomial.C Polynomial.X)) =
   ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) +
    ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))) *
     (ι Polynomial.X/ι (Polynomial.C Polynomial.X)):=by
  rw[Polynomial.C_add,map_add,map_add,add_mul];rw[mul_div_cancel₀ _ a];exact uDHx c _ _ (ι Polynomial.X) (ι Polynomial.X/ι (Polynomial.C Polynomial.X))
 rw[i,j,h]
private lemma uBdD {K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K)(b:ι (Polynomial.C Polynomial.X)≠0)(x0:F)(y0:Polynomial F)(Fpoly:ContactPoly (Polynomial F))(a:Fpoly.natDegree<=1) :
  ι (Polynomial.C Polynomial.X)*chiVS ι x0 y0 Fpoly =
   ι (Polynomial.X*lineShift (Fpoly.coeff 1) x0 y0 +
    Polynomial.C Polynomial.X*lineShift (Fpoly.coeff 0) x0 y0):=by
 have c:Fpoly=Polynomial.C (Fpoly.coeff 0)+Polynomial.C (Fpoly.coeff 1)*Polynomial.X:=by
  ext m
  cases m with
  | zero=>simp
  | succ m' =>
    cases m' with
    | zero=>simp
    | succ m'' =>
      have d:Fpoly.natDegree < m''.succ.succ:=lt_of_le_of_lt a (by omega)
      rw[Polynomial.coeff_eq_zero_of_natDegree_lt d];simp[Polynomial.coeff_mul_X]
 conv_lhs=>rw[c]
 simp only[chiVS,map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
  Polynomial.eval₂_X,RingHom.comp_apply,u0S]
 exact uCDB (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X)
  (ι (lineShift (Fpoly.coeff 0) x0 y0)) (ι (lineShift (Fpoly.coeff 1) x0 y0)) b
private lemma uCWg {K:Type*} [Field K](ι:BiPoly (Polynomial F) →+* K)(b:ι (Polynomial.C Polynomial.X)≠0)(a:LocalPoly (Polynomial F))(d:RLeTwoPAdd a 1) :
  ι (biOrdSliceS a)=ι (Polynomial.C Polynomial.X)*psiVS ι a:=by
 have c:psiVS ι a =
   ∑ p∈a.support,∑ j∈((a.coeff p).coeff 0).support,
    ι (Polynomial.C (Polynomial.C (((a.coeff p).coeff 0).coeff j))) *
     (ι Polynomial.X/ι (Polynomial.C Polynomial.X)) ^ j *
     ι (Polynomial.C (Polynomial.X ^ 2)) ^ p:=by
  unfold psiVS;change Polynomial.eval₂ _ _ a=_;rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def];apply Finset.sum_congr rfl;intro p _
  change Polynomial.eval₂ _ (0:K) (a.coeff p)*_=_;rw[Polynomial.eval₂_at_zero];change Polynomial.eval₂ _ (ι Polynomial.X/ι (Polynomial.C Polynomial.X)) ((a.coeff p).coeff 0)*_=_;rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul];apply Finset.sum_congr rfl;intro j _
  rfl
 rw[c,Finset.mul_sum];unfold biOrdSliceS;rw[map_sum]
 apply Finset.sum_congr rfl;intro p _
 rw[map_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj
 have f:((a.coeff p).coeff 0).coeff j≠0:=Polynomial.mem_support_iff.mp hj;have e:j<=2*p+1:=d p 0 j f
 have g:ι (Polynomial.C (Polynomial.X ^ 2))=ι (Polynomial.C Polynomial.X) ^ 2:=by
  rw[<- map_pow,Polynomial.C_pow]
 have h:ι (Polynomial.C (Polynomial.X ^ (2*p+1-j))) =
   ι (Polynomial.C Polynomial.X) ^ (2*p+1-j):=by
  rw[<- map_pow,Polynomial.C_pow]
 rw[map_mul,map_mul,h,map_pow,g,div_pow]
 exact uCDC (ι (Polynomial.C (Polynomial.C (((a.coeff p).coeff 0).coeff j))))
  (ι Polynomial.X) (ι (Polynomial.C Polynomial.X)) b p j e
private lemma uBVM {k:ℕ}(c:LocalPoly (Polynomial F))(f:RLeTwoPAdd c 1)(h:twOrdGE c k) :
  BiOrdGE (biOrdSliceS c) (2*k+1):=by
 unfold biOrdSliceS;apply u6N;intro p _
 apply u6N;intro j hj
 have e:((c.coeff p).coeff 0).coeff j≠0:=Polynomial.mem_support_iff.mp hj;have i:j<=2*p+1:=f p 0 j e
 have l:k<=p:=by
  by_contra hlt
  have h0:=h p 0 (by omega)
  exact e (by rw[show (c.coeff p).coeff 0=0 from h0,Polynomial.coeff_zero])
 rw[mul_assoc];apply u6L
 have g:BiOrdGE (Polynomial.C (Polynomial.X ^ (2*p+1-j))*Polynomial.X ^ j:BiPoly (Polynomial F))
   ((2*p+1-j)+j):=by
  apply u6M
  .intro a b hab
   by_cases d:b=0
   .subst d;rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X_pow]
    simp[show a≠2*p+1-j by omega]
   .rw[Polynomial.coeff_C,if_neg d,Polynomial.coeff_zero]
  .intro a b hab
   rw[Polynomial.coeff_X_pow];split_ifs with d
   .omega
   .simp
 exact uApq (by omega) g
private lemma uCZJ (e:ℕ × ℕ × ℕ × ℕ) :
  (ucS (A:=Polynomial F) e).natDegree<=e.1+e.2.1:=by
 unfold ucS cR cY cX;refine Polynomial.natDegree_mul_le.trans ?_
 have a:((Polynomial.C Polynomial.X ^ 2:ContactPoly (Polynomial F)) ^ e.2.2.1).natDegree=0:=by
  rw[<- map_pow,<- map_pow,Polynomial.natDegree_C]
 rw[a,add_zero];refine Polynomial.natDegree_mul_le.trans ?_
 have ha:((Polynomial.C (Polynomial.C Polynomial.X) ^ 2:ContactPoly (Polynomial F)) ^ e.2.2.2).natDegree=0:=by
  rw[<- map_pow,<- map_pow,Polynomial.natDegree_C]
 rw[ha,add_zero]
 have c:=Polynomial.natDegree_mul_le (p:=(Polynomial.X:ContactPoly (Polynomial F)) ^ e.1)
  (q:=(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X) ^ e.2.1)
 have f:((Polynomial.X:ContactPoly (Polynomial F)) ^ e.1).natDegree<=e.1 :=
  Polynomial.natDegree_X_pow_le _
 have b:(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
   ContactPoly (Polynomial F)).natDegree<=1:=by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact Polynomial.natDegree_mul_le.trans (by simp)
 have d:((Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
   ContactPoly (Polynomial F)) ^ e.2.1).natDegree<=e.2.1 :=
  Polynomial.natDegree_pow_le.trans (by nlinarith)
 omega
private lemma uBVO {K:Type*} [Field K] [CharP K 2](ι:BiPoly (Polynomial F) →+* K)(g:Function.Injective ι)
  {wY W_F k:ℕ}(i:0<wY)(x0:F)(y0:Polynomial F)(a:KerDIdx wY W_F 1 -> Polynomial F)(q:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (a e)*udF (C x0) y0 e.1) k) :
  let Fpoly:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1;let c:=lineShift (Fpoly.coeff 0) x0 y0;let d:=lineShift (Fpoly.coeff 1) x0 y0
  BiOrdGE (Polynomial.X*d+Polynomial.C Polynomial.X*c) (2*k+1):=by
 classical
 intro Fpoly c d
 have m:(Polynomial.C Polynomial.X:BiPoly (Polynomial F))≠0:=by
  intro h0;exact Polynomial.X_ne_zero (Polynomial.C_eq_zero.mp h0)
 have b:ι (Polynomial.C Polynomial.X)≠0:=by
  intro h0;exact m (g (by rw[map_zero];exact h0))
 set Floc:LocalPoly (Polynomial F):=∑ e:KerDIdx wY W_F 1,locC (a e)*udF (C x0) y0 e.1
 have l:psiVS ι Floc=chiVS ι x0 y0 Fpoly:=by
  dsimp only[Floc,Fpoly];rw[map_sum,map_sum];apply Finset.sum_congr rfl;intro e _
  rw[map_mul,map_mul,psiVS_locC,uDAe ι b x0 y0 e.1]
  have n:chiVS ι x0 y0 (cC (a e))=ι (Polynomial.C (Polynomial.C (a e))):=by
   unfold chiVS cC;rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
  rw[n]
 have j:Fpoly.natDegree<=1:=by
  dsimp only[Fpoly];refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>?_)
  dsimp only[Function.comp_apply];have h:=(uew wY W_F 1 i e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2;refine Polynomial.natDegree_mul_le.trans ?_;have h1:(cC (a e)).natDegree=0:=by unfold cC;simp
  have h2:=uCZJ (F:=F) e.1;omega
 have f:RLeTwoPAdd Floc 1:=by
  apply uDCH;intro e _
  have h:=(uew wY W_F 1 i e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2;have h1:=u8L (uABk (a e)) (uDCF (C x0) y0 e.1);rw[zero_add] at h1;exact uAku h.2.1 h1
 have r:=uBdD ι b x0 y0 Fpoly j;have o:=uCWg ι b Floc f
 have p:Polynomial.X*d+Polynomial.C Polynomial.X*c=biOrdSliceS Floc :=
  g (by rw[<- r,<- l,o])
 rw[p];exact uBVM Floc f q
lemma uApr {wY W_F k:ℕ}(d:0<wY)(x0:F)(y0:Polynomial F)(a:KerDIdx wY W_F 1 -> Polynomial F)(c:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (a e)*udF (C x0) y0 e.1) k) :
  let Fpoly:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1;let f:=lineShift (Fpoly.coeff 0) x0 y0;let g:=lineShift (Fpoly.coeff 1) x0 y0
  BiOrdGE (Polynomial.X*g+Polynomial.C Polynomial.X*f) (2*k+1):=by
 let K:=FractionRing (BiPoly (Polynomial F));let ι:BiPoly (Polynomial F) →+* K:=algebraMap (BiPoly (Polynomial F)) K;have b:Function.Injective ι:=IsFractionRing.injective (BiPoly (Polynomial F)) K
 haveI:CharP K 2:=charP_of_injective_ringHom b 2
 exact uBVO ι b d x0 y0 a c
lemma uADv {wY W_F k:ℕ}(t:0<wY)(x0:F)(y0:Polynomial F)(d:KerDIdx wY W_F 1 -> Polynomial F)(s:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (d e)*udF (C x0) y0 e.1) k) :
  let Fpoly:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W_F 1,cC (d e)*ucS e.1
  BiOrdGE (lineShift (Fpoly.coeff 0) x0 y0) (2*k-1) /\
  BiOrdGE (lineShift (Fpoly.coeff 1) x0 y0) (2*k-1):=by
 intro Fpoly;let c:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F);have g:Function.Injective c:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 haveI:CharP (RatFunc F) 2:=charP_of_injective_ringHom g 2
 let f:LocalPoly (Polynomial F) →+* LocalPoly (RatFunc F) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom c))
 have m:twOrdGE (∑ e:KerDIdx wY W_F 1,
   locC (c (d e))*udF (c (C x0)) (c y0) e.1) k:=by
  have l:f (∑ e:KerDIdx wY W_F 1,locC (d e)*udF (C x0) y0 e.1) =
    ∑ e:KerDIdx wY W_F 1,locC (c (d e))*udF (c (C x0)) (c y0) e.1:=by
   rw[map_sum];apply Finset.sum_congr rfl;intro e _
   rw[map_mul];congr 1
   .unfold locC;simp[f]
   .unfold udF localU locR locW locT locC
    simp[f,map_mul,map_pow,map_add]
  intro p q hpq;rw[<- l];unfold twCoeff f;simp only[Polynomial.coe_mapRingHom,Polynomial.coeff_map]
  rw[show ((∑ e:KerDIdx wY W_F 1,locC (d e)*udF (C x0) y0 e.1).coeff p).coeff q=0
   from s p q hpq,Polynomial.map_zero]
 have i:=ucn.uAF0 (F:=RatFunc F) t (c (C x0)) (c y0)
  (fun e=>c (d e)) m
 have h:∀ r:ℕ,
   liftBiRat (lineShift (Fpoly.coeff r) x0 y0) =
    shiftBi (c (C x0)) (c y0)
     ((∑ e:KerDIdx wY W_F 1,cC (c (d e))*ucS e.1).coeff r):=by
  intro r
  have n:liftCRat Fpoly = ∑ e:KerDIdx wY W_F 1,cC (c (d e))*ucS e.1:=by
   dsimp only[Fpoly];rw[map_sum];apply Finset.sum_congr rfl;intro e _
   rw[map_mul];congr 1
   .unfold cC liftCRat liftBiRat
    simp only[Polynomial.coe_mapRingHom,Polynomial.map_C]
    rfl
   .unfold ucS cR cY cX liftCRat liftBiRat
    simp only[Polynomial.coe_mapRingHom,Polynomial.map_mul,Polynomial.map_pow,
     Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  have j:liftBiRat (Fpoly.coeff r) =
    (∑ e:KerDIdx wY W_F 1,cC (c (d e))*ucS e.1).coeff r:=by
   rw[<- n];simp[liftCRat]
  rw[<- j]
  generalize Fpoly.coeff r=Q
  have o:(Polynomial.mapRingHom c).comp (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x0))) =
    (Polynomial.compRingHom (Polynomial.C (c (Polynomial.C x0))+Polynomial.X)).comp (Polynomial.mapRingHom c):=by
   apply RingHom.ext;intro p
   simp only[RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coe_compRingHom,
    Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,add_comm]
  unfold lineShift Polynomial.Bivariate.shift shiftBi liftBiRat
  simp only[Polynomial.coe_mapRingHom,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,
   Polynomial.map_C,Polynomial.map_map]
  rw[o,add_comm (Polynomial.C (Polynomial.C (c y0))) Polynomial.X];simp only[Polynomial.coe_compRingHom,Polynomial.C_comp,Polynomial.map_C]
  rfl
 constructor
 .intro a b hab
  have h0:=i.1 a b hab;rw[<- h 0] at h0;simp only[liftBiRat,Polynomial.coe_mapRingHom,Polynomial.coeff_map] at h0;exact g (h0.trans (map_zero c).symm)
 .intro a b hab
  have h0:=i.2 a b hab;rw[<- h 1] at h0;simp only[liftBiRat,Polynomial.coe_mapRingHom,Polynomial.coeff_map] at h0;exact g (h0.trans (map_zero c).symm)
noncomputable def uio (c d:BiPoly (Polynomial F))(s:ℕ)(e:ℕ × ℕ × ℕ × ℕ):BiPoly (Polynomial F) :=
 let (q,j,a,b):=e
 (Polynomial.X*d+Polynomial.C Polynomial.X*c) ^ q *
  c ^ j*d ^ (s-q-j)*(Polynomial.C (Polynomial.X ^ 2)) ^ a*(Polynomial.X ^ 2) ^ b
lemma uApo (c d:BiPoly (Polynomial F))(k m s q j a b:ℕ)(v:q+j <= s)(t:m<=q+a+b)(r:BiOrdGE (Polynomial.X*d+Polynomial.C Polynomial.X*c) (2*k+1))(h0:BiOrdGE c (2*k-1))(h1:BiOrdGE d (2*k-1)) :
  BiOrdGE (uio c d s (q,j,a,b))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 unfold uio
 have i:=uADu r q
 have l:=uADu h0 j
 have n:=uADu h1 (s-q-j)
 have o:=uADu (uBVK (A:=Polynomial F)) a
 have p:=uADu (uBVL (A:=Polynomial F)) b
 have e:=u6M (u6M (u6M (u6M i l) n) o) p
 apply uApq _ e
 split_ifs with hk0
 .subst hk0;simp only[Nat.mul_zero,Nat.zero_add,mul_one,Nat.zero_sub,mul_zero,add_zero]
  omega
 .have h:2*k+1=(2*k-1)+2:=by omega
  have g:q*(2*k+1)+j*(2*k-1)+(s-q-j)*(2*k-1)+a*2+b*2 =
    2*(q+a+b)+s*(2*k-1):=by
   have f:q+j+(s-q-j)=s:=by omega
   rw[h]
   calc
    q*((2*k-1)+2)+j*(2*k-1)+(s-q-j)*(2*k-1)+a*2+b*2
     = 2*(q+a+b)+(q+j+(s-q-j))*(2*k-1):=by ring
    _=2*(q+a+b)+s*(2*k-1):=by rw[f]
  rw[g]
  omega
private lemma uDHv {R:Type*} [CommRing R](h2:(2:R)=0)(v s s0 a:R) :
  s ^ 2*s0 ^ 2=v ^ 2*a ^ 2+(v*a+s*s0) ^ 2:=by
 linear_combination -(v*a*s*s0+v ^ 2*a ^ 2)*h2
private lemma uDHw {R:Type*} [CommRing R](W s0 c x2 d:R)(q e a b t:ℕ)(f:x2*s0 ^ 2=d*c ^ 2+W ^ 2) :
  W ^ q*s0 ^ (e+2)*c ^ t*x2 ^ (a+1)*d ^ b =
   W ^ q*s0 ^ e*c ^ (t+2)*x2 ^ a*d ^ (b+1) +
   W ^ (q+2)*s0 ^ e*c ^ t*x2 ^ a*d ^ b:=by
 rw[pow_add s0 e 2,pow_succ x2 a,pow_add c t 2,pow_succ d b,pow_add W q 2];linear_combination (W ^ q*s0 ^ e*c ^ t*x2 ^ a*d ^ b)*f
lemma uCAo (c d:BiPoly (Polynomial F))(s q j a b:ℕ)(k:q+j <= s)(l:2<=j) :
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
 have i:Polynomial.C (Polynomial.X ^ 2)*c ^ 2 =
   Polynomial.X ^ 2*d ^ 2+(Polynomial.X*d+Polynomial.C Polynomial.X*c) ^ 2:=by
  rw[Polynomial.C_pow]
  exact uDHv h Polynomial.X (Polynomial.C Polynomial.X) c d
 have g:c ^ j=c ^ (j-2+2):=congrArg (c ^ ·) (by omega)
 have f:s-q-(j-2)=(s-q-j)+2:=by omega
 have e:s-(q+2)-(j-2)=s-q-j:=by omega
 rw[g,f,e]
 exact uDHw (Polynomial.X*d+Polynomial.C Polynomial.X*c)
  c d (Polynomial.C (Polynomial.X ^ 2)) (Polynomial.X ^ 2) q (j-2) a b (s-q-j) i
lemma uASG (c d:BiPoly (Polynomial F))(k m s q j a b:ℕ)(i:q+j <= s)(o:BiOrdGE (Polynomial.X*d+Polynomial.C Polynomial.X*c) (2*k+1))(h0:BiOrdGE c (2*k-1))(h1:BiOrdGE d (2*k-1)) :
  BiOrdGE (uio c d s (q,j,a,b) -
   ∑ idx:LocalBasisIdx m s,
    Polynomial.C (Polynomial.C ((ufB m s q j a b idx:ℕ):Polynomial F)) *
     uio c d s idx.1)
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 induction a generalizing q j b with
 | zero =>
   by_cases t:q+0+b < m
   .have n:(q,j,0,b)∈uvv m s :=
     (ujg m s q j 0 b).mpr ⟨i,t,Or.inr rfl⟩
    have e:(∑ idx:LocalBasisIdx m s,
      Polynomial.C (Polynomial.C ((ufB m s q j 0 b idx:ℕ):Polynomial F)) *
       uio c d s idx.1)=uio c d s (q,j,0,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,0,b),n⟩]
     .simp[ufB]
     .intro idx _ hne
      have f:idx.1≠(q,j,0,b):=fun h=>hne (Subtype.ext h)
      simp[ufB,f]
     .intro h;exact absurd (Finset.mem_univ _) h
    rw[e,sub_self];exact uAZ7 _
   .have e:(∑ idx:LocalBasisIdx m s,
      Polynomial.C (Polynomial.C ((ufB m s q j 0 b idx:ℕ):Polynomial F)) *
       uio c d s idx.1)=0:=by
     apply Finset.sum_eq_zero;intro idx _
     rcases idx with ⟨⟨q',j',a',b'⟩,hidx⟩
     have f:(q',j',a',b')≠(q,j,0,b):=by
      intro h;simp only[Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩;have:=((ujg m s q' j' 0 b').mp hidx).2.1;omega
     simp[ufB,f]
    rw[e,sub_zero];exact uApo c d k m s q j 0 b i (by omega) o h0 h1
 | succ a ih =>
   by_cases g:m<=q+(a+1)+b
   .have e:(∑ idx:LocalBasisIdx m s,
      Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b idx:ℕ):Polynomial F)) *
       uio c d s idx.1)=0:=by
     apply Finset.sum_eq_zero;intro idx _
     simp[ufB,g]
    rw[e,sub_zero];exact uApo c d k m s q j (a+1) b i g o h0 h1
   .by_cases l:j<2
    .have n:(q,j,a+1,b)∈uvv m s :=
      (ujg m s q j (a+1) b).mpr ⟨i,by omega,Or.inl l⟩
     have e:(∑ idx:LocalBasisIdx m s,
       Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b idx:ℕ):Polynomial F)) *
        uio c d s idx.1)=uio c d s (q,j,a+1,b):=by
      rw[Finset.sum_eq_single ⟨(q,j,a+1,b),n⟩]
      .simp[ufB,g,l]
      .intro idx _ hne
       have f:idx.1≠(q,j,a+1,b):=fun h=>hne (Subtype.ext h)
       simp[ufB,g,l,f]
      .intro h;exact absurd (Finset.mem_univ _) h
     rw[e,sub_self];exact uAZ7 _
    .have r:=uCAo c d s q j a b i (by omega)
     have p:(∑ idx:LocalBasisIdx m s,
       Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b idx:ℕ):Polynomial F)) *
        uio c d s idx.1) =
       (∑ idx:LocalBasisIdx m s,
        Polynomial.C (Polynomial.C ((ufB m s q (j-2) a (b+1) idx:ℕ):Polynomial F)) *
         uio c d s idx.1) +
       (∑ idx:LocalBasisIdx m s,
        Polynomial.C (Polynomial.C ((ufB m s (q+2) (j-2) a b idx:ℕ):Polynomial F)) *
         uio c d s idx.1):=by
      rw[<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro idx _
      simp only[ufB,g,l,↓reduceIte,Nat.cast_add,map_add,add_mul]
     rw[r,p,show ∀ x1 x2 y1 y2:BiPoly (Polynomial F),
      (x1+x2)-(y1+y2)=(x1-y1)+(x2-y2) by intros;ring]
     exact uASF (ih q (j-2) (b+1) (by omega)) (ih (q+2) (j-2) b (by omega))
noncomputable def ur8 (a b:BiPoly (Polynomial F))(s:ℕ)(x0:F)(y0:Polynomial F)(c d:ℕ × ℕ × ℕ × ℕ):BiPoly (Polynomial F) :=
 let (k1,r1,b1,a1):=c;let (q2,j2,a2,b2):=d
 ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
  Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((Polynomial.C x0) ^ 2) ^ (a1-a') *
   ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')))) *
  (if r1=0 then
   uio a b s (q2,k1+j2,a'+a2,b'+b2)
   else
   Polynomial.C (Polynomial.C y0)*uio a b s (q2,k1+j2,a'+a2,b'+b2) +
   Polynomial.C (Polynomial.C (Polynomial.C x0))*uio a b s (q2,k1+1+j2,a'+a2,b'+b2) +
   uio a b s (q2+1,k1+j2,a'+a2,b'+b2))
private lemma uCAn {K:Type*} [Field K](x y d c:K)(e:c≠0)(s q j a b:ℕ)(f:q+j <= s) :
  (y*c+x*d) ^ q*d ^ j*c ^ (s-q-j)*(x ^ 2) ^ a*(y ^ 2) ^ b =
   c ^ s*((y+x*(d/c)) ^ q*(d/c) ^ j*(x ^ 2) ^ a*(y ^ 2) ^ b):=by
 have h1:y*c+x*d=c*(y+x*(d/c)):=by field_simp[e]
 have h2:c ^ q*c ^ (s-q-j)*c ^ j=c ^ s:=by
  rw[<- pow_add,<- pow_add,show q+(s-q-j)+j=s by omega]
 rw[h1,mul_pow,div_pow,<- h2];field_simp[e]
private lemma uDHk {K:Type*} [Field K](c b a:K)(e:a≠0)(s j:ℕ)(f:j <= s) :
  c*b ^ j*a ^ (s-j)=a ^ s*(c*(b ^ j/a ^ j)):=by
 have d:a ^ (s-j)*a ^ j=a ^ s:=by rw[<- pow_add,Nat.sub_add_cancel f]
 rw[<- d];field_simp[e]
private lemma uCSt {K:Type*} [Field K] [CharP K 2](ι:BiPoly (Polynomial F) →+* K)(ai:Function.Injective ι)
  {wY W_F W m s k:ℕ}(x:0<wY)(hs:1 <= s)(x0:F)(y0:Polynomial F)(l:KerDIdx wY W_F 1 -> Polynomial F)(n:KerDIdx wY W s -> Polynomial F)(aq:LocalBasisIdx (m-k) (s-1) -> Polynomial F)(aL:(∑ e:KerDIdx wY W_F 1,cC (l e)*ucS e.1).coeff 1≠0) :
  let Fpoly:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W_F 1,cC (l e)*ucS e.1
  let h:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W s,cC (n e)*ucS e.1
  let g:BiPoly (Polynomial F):=lineShift (Fpoly.coeff 0) x0 y0
  let d:BiPoly (Polynomial F):=lineShift (Fpoly.coeff 1) x0 y0
  let t:BiPoly (Polynomial F):=∑ e:KerDIdx wY W s,
   Polynomial.C (Polynomial.C (n e))*ur8 g d s x0 y0 e.1 (0,0,0,0)
  let r:BiPoly (Polynomial F):=∑ b:LocalBasisIdx (m-k) (s-1),
   Polynomial.C (Polynomial.C (aq b)) *
    (∑ e1:KerDIdx wY W_F 1,
     Polynomial.C (Polynomial.C (l e1))*ur8 g d s x0 y0 e1.1 b.1)
  lineShift (Polynomial.resultant Fpoly h 1 s) x0 y0=t-r:=by
 classical
 intro Fpoly h g d t r
 have w:(2:K)=0:=CharTwo.two_eq_zero
 have an:d≠0:=(u4k (Fpoly.coeff 1) x0 y0).not.mpr aL
 have y:ι d≠0:=fun h0=>an (ai (by rw[map_zero];exact h0))
 let f:K:=ι g/ι d
 let i:LocalPoly (Polynomial F) →+* K :=
  Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (ι.comp (Polynomial.C.comp Polynomial.C)) f)
    (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*f))
   (ι (Polynomial.C (Polynomial.X ^ 2)))
 have aa:∀ c:Polynomial F,i (locC c)=ι (Polynomial.C (Polynomial.C c)):=fun c=>by
  simp[i,locC]
 have ab:i locR=f:=by simp[i,locR]
 have ad:i locW=ι Polynomial.X+ι (Polynomial.C Polynomial.X)*f:=by simp[i,locW]
 have ac:i locT=ι (Polynomial.C (Polynomial.X ^ 2)):=by simp[i,locT]
 have aj:i localU=ι (Polynomial.X ^ 2):=by
  unfold localU
  rw[map_add,map_pow,map_mul,map_pow,ad,ac,ab]
  have aN:(ι Polynomial.X+ι (Polynomial.C Polynomial.X)*f) ^ 2 =
    ι (Polynomial.X ^ 2)+ι (Polynomial.C (Polynomial.X ^ 2))*f ^ 2:=by
   have:ι (Polynomial.C Polynomial.X) ^ 2=ι (Polynomial.C (Polynomial.X ^ 2)):=by
    simp only[<- map_pow]
   calc
    (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*f) ^ 2
     = ι Polynomial.X ^ 2+2*(ι Polynomial.X*(ι (Polynomial.C Polynomial.X)*f)) +
       ι (Polynomial.C Polynomial.X) ^ 2*f ^ 2:=by ring
    _=ι (Polynomial.X ^ 2)+ι (Polynomial.C (Polynomial.X ^ 2))*f ^ 2:=by
       rw[w,this,<- map_pow];ring
  rw[aN]
  have aE:ι (Polynomial.C (Polynomial.X ^ 2))*f ^ 2 +
    ι (Polynomial.C (Polynomial.X ^ 2))*f ^ 2=0:=by
   calc
    _=(2:K)*(ι (Polynomial.C (Polynomial.X ^ 2))*f ^ 2):=by ring
    _=0:=by rw[w,zero_mul]
  rw[add_assoc,aE,add_zero]
 have o:∀ e:ℕ × ℕ × ℕ × ℕ,e.1+e.2.1 <= s ->
   ι (uio g d s e)=(ι d) ^ s*i (udE e):=by
  rintro ⟨q,j,a,b⟩ hqs
  dsimp only at hqs
  unfold uio udE
  simp only[map_mul,map_pow,map_add,ad,ab,ac,aj]
  exact uCAn (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X)
   (ι g) (ι d) y s q j a b hqs
 have ag:∀ (e1 e2:ℕ × ℕ × ℕ × ℕ),e1.2.1<2 -> e1.1+e1.2.1+e2.1+e2.2.1 <= s ->
   ι (ur8 g d s x0 y0 e1 e2) =
    (ι d) ^ s*i (udF (C x0) y0 e1*udE e2):=by
  rintro ⟨k1,r1,b1,a1⟩ ⟨q2,j2,a2,b2⟩ hr1 hqs
  dsimp only at hr1 hqs ⊢
  unfold ur8 udF
  have au:(locC ((C x0) ^ 2)+locT) ^ a1 =
    ∑ a'∈Finset.range (a1+1),locC ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a'))*locT ^ a':=by
   rw[add_comm,add_pow (R:=LocalPoly (Polynomial F))]
   apply Finset.sum_congr rfl;intro a' _
   have hc:locC ((C x0) ^ 2) ^ (a1-a')*(Nat.choose a1 a':LocalPoly (Polynomial F)) =
     locC ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a')):=by
    unfold locC;simp only[map_mul,map_pow,map_natCast];ring
   rw[mul_assoc,hc];ring
  have av:(locC (y0 ^ 2)+localU) ^ b1 =
    ∑ b'∈Finset.range (b1+1),locC ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*localU ^ b':=by
   rw[add_comm,add_pow (R:=LocalPoly (Polynomial F))]
   apply Finset.sum_congr rfl;intro b' _
   have hc:locC (y0 ^ 2) ^ (b1-b')*(Nat.choose b1 b':LocalPoly (Polynomial F)) =
     locC ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')):=by
    unfold locC;simp only[map_mul,map_pow,map_natCast];ring
   rw[mul_assoc,hc];ring
  rw[au,av]
  rcases (show r1=0\/r1=1 by omega) with rfl | rfl
  .simp only[↓reduceIte,pow_zero,mul_one]
   have z:locR ^ k1 *
     (∑ a'∈Finset.range (a1+1),locC ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a'))*locT ^ a') *
     (∑ b'∈Finset.range (b1+1),locC ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*localU ^ b') *
     udE (q2,j2,a2,b2) =
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      locC ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
       ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))) *
       udE (q2,k1+j2,a'+a2,b'+b2):=by
    conv_lhs=>arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE locC;simp only[map_mul,pow_add];ring
   rw[z,map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro a' _
   rw[map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro b' _
   simp only[map_mul,aa]
   rw[o (q2,k1+j2,a'+a2,b'+b2) (by dsimp;omega)]
   ring
  .simp only[one_ne_zero,↓reduceIte,pow_one]
   have z:locR ^ k1*(locC y0+locC (C x0)*locR+locW) *
     (∑ a'∈Finset.range (a1+1),locC ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a'))*locT ^ a') *
     (∑ b'∈Finset.range (b1+1),locC ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*localU ^ b') *
     udE (q2,j2,a2,b2) =
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      locC ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
       ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))) *
      (locC y0*udE (q2,k1+j2,a'+a2,b'+b2) +
       locC (C x0)*udE (q2,k1+1+j2,a'+a2,b'+b2) +
       udE (q2+1,k1+j2,a'+a2,b'+b2)):=by
    conv_lhs=>arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE locC;simp only[map_mul,pow_add,pow_succ];ring
   rw[z,map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro a' _
   rw[map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro b' _
   simp only[map_mul,map_add,aa]
   rw[o (q2,k1+j2,a'+a2,b'+b2) (by dsimp;omega),
     o (q2,k1+1+j2,a'+a2,b'+b2) (by dsimp;omega),
     o (q2+1,k1+j2,a'+a2,b'+b2) (by dsimp;omega)]
   ring
 let χK:ContactPoly (Polynomial F) →+* K :=
  Polynomial.eval₂RingHom (ι.comp (uiq x0 y0)) f
 have ah:∀ e:ℕ × ℕ × ℕ × ℕ,i (udF (C x0) y0 e)=χK (ucS e):=by
  intro ⟨k1,r1,b1,a1⟩
  unfold udF ucS
  simp only[map_mul,map_pow,map_add,ab,aa,ad,ac,aj]
  have ay:χK cR=f:=by simp[χK,cR]
  have az:χK cX=ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
   simp[χK,cX,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,uAUh]
  have aA:χK cY=ι (Polynomial.X+Polynomial.C (Polynomial.C y0)):=by
   simp[χK,cY,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,uAUi]
  rw[ay,az,aA]
  have ak:∀ u v:K,(u+v) ^ 2=u ^ 2+v ^ 2:=uBE0 w
  have aJ:ι (Polynomial.C (Polynomial.C (C x0))) ^ 2+ι (Polynomial.C Polynomial.X) ^ 2 =
    ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))) ^ 2:=by
   rw[Polynomial.C_add,map_add,ak,add_comm]
  have aK:ι (Polynomial.C (Polynomial.C y0)) ^ 2+ι Polynomial.X ^ 2 =
    ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) ^ 2:=by
   rw[map_add,ak,add_comm]
  have aD:ι (Polynomial.C (Polynomial.C y0))+ι (Polynomial.C (Polynomial.C (C x0)))*f +
     (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*f) =
    ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) +
     ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0)))*f:=by
   rw[Polynomial.C_add,map_add,map_add];ring
  rw[aJ,aK,aD]
 have al:Fpoly.natDegree<=1:=by
  dsimp[Fpoly]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>?_)
  dsimp only[Function.comp_apply]
  have ae:=(uew wY W_F 1 x e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1:(cC (l e)).natDegree=0:=by unfold cC;simp
  have h2:(ucS (A:=Polynomial F) e.1).natDegree<=e.1.1+e.1.2.1:=by
   unfold ucS cR cY cX
   refine Polynomial.natDegree_mul_le.trans ?_
   have hb:((Polynomial.C Polynomial.X ^ 2:ContactPoly (Polynomial F)) ^ e.1.2.2.1).natDegree=0:=by
    rw[<- map_pow,<- map_pow,Polynomial.natDegree_C]
   rw[hb,add_zero]
   refine Polynomial.natDegree_mul_le.trans ?_
   have ha:((Polynomial.C (Polynomial.C Polynomial.X) ^ 2:ContactPoly (Polynomial F)) ^ e.1.2.2.2).natDegree=0:=by
    rw[<- map_pow,<- map_pow,Polynomial.natDegree_C]
   rw[ha,add_zero]
   have aH:=Polynomial.natDegree_mul_le (p:=(Polynomial.X:ContactPoly (Polynomial F)) ^ e.1.1)
    (q:=(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X) ^ e.1.2.1)
   have hx:((Polynomial.X:ContactPoly (Polynomial F)) ^ e.1.1).natDegree<=e.1.1 :=
    Polynomial.natDegree_X_pow_le _
   have aG:(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
     ContactPoly (Polynomial F)).natDegree<=1:=by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
   have hp:((Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
     ContactPoly (Polynomial F)) ^ e.1.2.1).natDegree<=e.1.2.1 :=
    Polynomial.natDegree_pow_le.trans (by nlinarith)
   omega
  omega
 have ax:χK Fpoly=0:=by
  have aB:Fpoly=Polynomial.C (Fpoly.coeff 0)+Polynomial.C (Fpoly.coeff 1)*Polynomial.X:=by
   ext m
   cases m with
   | zero=>simp
   | succ m' =>
     cases m' with
     | zero=>simp
     | succ m'' =>
       have aM:Fpoly.natDegree < m''.succ.succ:=lt_of_le_of_lt al (by omega)
       rw[Polynomial.coeff_eq_zero_of_natDegree_lt aM]
       simp[Polynomial.coeff_mul_X]
  rw[aB]
  simp only[χK,map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,
   RingHom.comp_apply,u0S,f]
  change ι g+ι d*(ι g/ι d)=0
  rw[mul_div_cancel₀ _ y]
  calc
   ι g+ι g=(2:K)*ι g:=by ring
   _=0:=by rw[w,zero_mul]
 have ao:ι r=0:=by
  dsimp only[r];rw[map_sum]
  apply Finset.sum_eq_zero;intro b _
  rw[map_mul,map_sum]
  have ar:(∑ e1:KerDIdx wY W_F 1,
    ι (Polynomial.C (Polynomial.C (l e1))*ur8 g d s x0 y0 e1.1 b.1))=0:=by
   have h1:∀ e1:KerDIdx wY W_F 1,
     ι (Polynomial.C (Polynomial.C (l e1))*ur8 g d s x0 y0 e1.1 b.1) =
     (ι d) ^ s*i (udE b.1) *
      (χK (cC (l e1)*ucS e1.1)):=by
    intro e1
    have aC:=(uew wY W_F 1 x e1.1.1 e1.1.2.1 e1.1.2.2.1 e1.1.2.2.2).mp e1.2
    have aO:=((ujg (m-k) (s-1) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
    rw[map_mul,ag e1.1 b.1 aC.1 (by omega),map_mul,ah,map_mul]
    have af:χK (cC (l e1))=ι (Polynomial.C (Polynomial.C (l e1))):=by
     simp[χK,cC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
    rw[af];ring
   simp_rw[h1,<- Finset.mul_sum,<- map_sum]
   change (ι d) ^ s*i (udE b.1)*χK Fpoly=0
   rw[ax,mul_zero]
  rw[ar,mul_zero]
 have aw:ι t=(ι d) ^ s*χK h:=by
  dsimp only[t,h];rw[map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro e _
  have ae:=(uew wY W s x e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rw[map_mul,ag e.1 (0,0,0,0) ae.1 (by dsimp;omega),
   show udE (A:=Polynomial F) (0,0,0,0)=1 by simp[udE],
   mul_one,ah,map_mul]
  have af:χK (cC (n e))=ι (Polynomial.C (Polynomial.C (n e))):=by
   simp[χK,cC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
  rw[af];ring
 have am:h.natDegree <= s:=by
  dsimp[h]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>?_)
  dsimp only[Function.comp_apply]
  have ae:=(uew wY W s x e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1:(cC (n e)).natDegree=0:=by unfold cC;simp
  have h2:(ucS (A:=Polynomial F) e.1).natDegree<=e.1.1+e.1.2.1:=by
   unfold ucS cR cY cX
   refine Polynomial.natDegree_mul_le.trans ?_
   have hb:((Polynomial.C Polynomial.X ^ 2:ContactPoly (Polynomial F)) ^ e.1.2.2.1).natDegree=0:=by
    rw[<- map_pow,<- map_pow,Polynomial.natDegree_C]
   rw[hb,add_zero]
   refine Polynomial.natDegree_mul_le.trans ?_
   have ha:((Polynomial.C (Polynomial.C Polynomial.X) ^ 2:ContactPoly (Polynomial F)) ^ e.1.2.2.2).natDegree=0:=by
    rw[<- map_pow,<- map_pow,Polynomial.natDegree_C]
   rw[ha,add_zero]
   have aH:=Polynomial.natDegree_mul_le (p:=(Polynomial.X:ContactPoly (Polynomial F)) ^ e.1.1)
    (q:=(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X) ^ e.1.2.1)
   have hx:((Polynomial.X:ContactPoly (Polynomial F)) ^ e.1.1).natDegree<=e.1.1 :=
    Polynomial.natDegree_X_pow_le _
   have aG:(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
     ContactPoly (Polynomial F)).natDegree<=1:=by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
   have hp:((Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
     ContactPoly (Polynomial F)) ^ e.1.2.1).natDegree<=e.1.2.1 :=
    Polynomial.natDegree_pow_le.trans (by nlinarith)
   omega
  omega
 have ap:ι (lineShift (Polynomial.resultant Fpoly h 1 s) x0 y0)=(ι d) ^ s*χK h:=by
  rw[unr Fpoly h s,<- u0S,map_sum,map_sum]
  have aI:χK h = ∑ j∈Finset.range (s+1),ι (lineShift (h.coeff j) x0 y0)*f ^ j:=by
   unfold χK
   change Polynomial.eval₂ _ f h=_
   rw[Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le am)]
   apply Finset.sum_congr rfl;intro j _;rfl
  rw[aI,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j hj
  have aF:j <= s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only[map_mul,map_pow,u0S,f,div_pow]
  change ι (lineShift (h.coeff j) x0 y0)*ι g ^ j*ι d ^ (s-j) =
   ι d ^ s*(ι (lineShift (h.coeff j) x0 y0)*(ι g ^ j/ι d ^ j))
  exact uDHk (ι (lineShift (h.coeff j) x0 y0)) (ι g) (ι d) y s j aF
 exact ai (by rw[map_sub,aw,ao,sub_zero,ap])
private lemma uDgu {R:Type*} [CommRing R](c a b x1 x2 x3 d e f:R) :
  c*(a*x1+b*x2+x3)-(c*a*d+c*b*e+c*f) =
  c*(a*(x1-d)+b*(x2-e)+(x3-f)):=by ring
private lemma uCYx {R:Type*} [CommRing R](c a b d f g e:R) :
  c*(a*d+b*f+g)*e =
  c*a*(d*e)+c*b*(f*e)+c*(g*e):=by ring
private lemma uDgx {R:Type*} [CommRing R](a b c d:R) :
  (a-b)-((a-c)-(b-d))=c-d:=by ring
private lemma u5b {ι R:Type*} [CommRing R](s:Finset ι)(f g:ι -> R) :
  (∑ i∈s,(f i-g i))=(∑ i∈s,f i)-(∑ i∈s,g i) :=
 Finset.sum_sub_distrib f g
private lemma uABG {R:Type*} [CommRing R](a b c:R) :
  a*(b-c)=a*b-a*c:=mul_sub a b c
private lemma uDgw {R:Type*} [CommRing R](a b c:R) :
  (a-b)*c=a*c-b*c:=sub_mul a b c
private noncomputable def prodNFEntry (m s:ℕ)(x0:F)(y0:Polynomial F)(b c:ℕ × ℕ × ℕ × ℕ)(a:LocalBasisIdx m s):Polynomial F :=
 let (k1,r1,b1,a1):=b;let (q2,j2,a2,b2):=c
 ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
  (Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
  ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')) *
  (if r1=0 then
   ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) a:ℕ):Polynomial F)
   else
   y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) a:ℕ):Polynomial F) +
   C x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) a:ℕ):Polynomial F) +
   ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) a:ℕ):Polynomial F))
private lemma uDAC {wY W_F m s:ℕ}(x0:F)(y0:Polynomial F)(b:KerDIdx wY W_F 1 -> Polynomial F)(a:ℕ × ℕ × ℕ × ℕ)(c:LocalBasisIdx m s) :
  uhA (C x0) y0 b a c =
   ∑ e1:KerDIdx wY W_F 1,b e1*prodNFEntry m s x0 y0 e1.1 a c:=by
 rcases a with ⟨q2,j2,a2,b2⟩;unfold uhA;apply Finset.sum_congr rfl;intro e1 _
 rcases e1 with ⟨⟨k1,r1,b1,a1⟩,_⟩
 rfl
private lemma uBkf {wY W_F W m s k:ℕ}(i:0<wY)(t:1 <= s)(x0:F)(y0:Polynomial F)(a:KerDIdx wY W_F 1 -> Polynomial F)(d:KerDIdx wY W s -> Polynomial F)(c:LocalBasisIdx (m-k) (s-1) -> Polynomial F)(p:twOrdGE
   ((∑ e:KerDIdx wY W s,locC (d e)*udF (C x0) y0 e.1) -
    (∑ e1:KerDIdx wY W_F 1,locC (a e1)*udF (C x0) y0 e1.1) *
    (∑ b:LocalBasisIdx (m-k) (s-1),locC (c b)*udE b.1)) m) :
  ∀ idx:LocalBasisIdx m s,
   (∑ e:KerDIdx wY W s,d e*ugP m s (C x0) y0 e.1 idx) =
   (∑ b:LocalBasisIdx (m-k) (s-1),c b*uhA (C x0) y0 a b.1 idx):=by
 classical
 have j:∀ idx:LocalBasisIdx m s,
   (∑ e:KerDIdx wY W s,d e*ugP m s (C x0) y0 e.1 idx) -
   (∑ b:LocalBasisIdx (m-k) (s-1),c b*uhA (C x0) y0 a b.1 idx)=0:=by
  apply u4l m s
  have o:twOrdGE ((∑ e:KerDIdx wY W s,locC (d e)*udF (C x0) y0 e.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,
     d e*ugP m s (C x0) y0 e.1 idx)*udE idx.1) m:=by
   have f:(∑ e:KerDIdx wY W s,locC (d e)*udF (C x0) y0 e.1) -
     ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,
      d e*ugP m s (C x0) y0 e.1 idx)*udE idx.1 =
     ∑ e:KerDIdx wY W s,locC (d e) *
      (udF (C x0) y0 e.1 -
       ∑ idx:LocalBasisIdx m s,locC (ugP m s (C x0) y0 e.1 idx)*udE idx.1):=by
    simp_rw[locC,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<- u5b (R:=LocalPoly (Polynomial F))]
    apply Finset.sum_congr rfl;intro e _
    rw[uABG (R:=LocalPoly (Polynomial F))];congr 1
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[f];apply upx;intro e _
   have h:=(uew wY W s i e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C x0) y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 h.1 h.2.1)
  have n:twOrdGE ((∑ e1:KerDIdx wY W_F 1,locC (a e1)*udF (C x0) y0 e1.1) *
    (∑ b:LocalBasisIdx (m-k) (s-1),locC (c b)*udE b.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-1),
     c b*uhA (C x0) y0 a b.1 idx)*udE idx.1) m:=by
   have f:(∑ e1:KerDIdx wY W_F 1,locC (a e1)*udF (C x0) y0 e1.1) *
     (∑ b:LocalBasisIdx (m-k) (s-1),locC (c b)*udE b.1) -
     ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-1),
      c b*uhA (C x0) y0 a b.1 idx)*udE idx.1 =
     ∑ b:LocalBasisIdx (m-k) (s-1),locC (c b) *
      ((∑ e1:KerDIdx wY W_F 1,locC (a e1)*udF (C x0) y0 e1.1)*udE b.1 -
       ∑ idx:LocalBasisIdx m s,locC (uhA (C x0) y0 a b.1 idx)*udE idx.1):=by
    rw[Finset.mul_sum]
    have q:(∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-1),
       c b*uhA (C x0) y0 a b.1 idx)*udE idx.1) =
      ∑ b:LocalBasisIdx (m-k) (s-1),∑ idx:LocalBasisIdx m s,
       locC (c b*uhA (C x0) y0 a b.1 idx)*udE idx.1:=by
     trans ∑ idx:LocalBasisIdx m s,∑ b:LocalBasisIdx (m-k) (s-1),
       locC (c b*uhA (C x0) y0 a b.1 idx)*udE idx.1
     .apply Finset.sum_congr rfl;intro idx _;unfold locC;simp only[map_sum,Finset.sum_mul]
     .exact Finset.sum_comm
    rw[q,<- u5b (R:=LocalPoly (Polynomial F))]
    apply Finset.sum_congr rfl;intro b _
    rw[uABG (R:=LocalPoly (Polynomial F))]
    refine congrArg₂ (· - ·) (by rw[<- mul_assoc,mul_comm _ (locC (c b)),mul_assoc]) ?_
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    unfold locC;simp only[map_mul,mul_assoc]
   rw[f];apply upx;intro b _
   have r:=((ujg (m-k) (s-1) _ _ _ _).mp b.2).1
   simpa using ulc (unY _)
    (uACZ i t (C x0) y0 a b.1 r)
  have g:=uxQ p (uxQ o n)
  rw[uDgx (R:=LocalPoly (Polynomial F))] at g
  have l:(∑ idx:LocalBasisIdx m s,
    locC ((∑ e:KerDIdx wY W s,d e*ugP m s (C x0) y0 e.1 idx) -
     (∑ b:LocalBasisIdx (m-k) (s-1),c b*uhA (C x0) y0 a b.1 idx)) *
     udE idx.1) =
    (∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,
     d e*ugP m s (C x0) y0 e.1 idx)*udE idx.1) -
    (∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-1),
     c b*uhA (C x0) y0 a b.1 idx)*udE idx.1):=by
   rw[<- u5b (R:=LocalPoly (Polynomial F))]
   apply Finset.sum_congr rfl;intro idx _
   unfold locC;simp only[map_sub];exact uDgw (R:=LocalPoly (Polynomial F)) _ _ _
  rw[l];exact g
 intro idx;exact sub_eq_zero.mp (j idx)
private lemma uApp
  (a b:BiPoly (Polynomial F))(m s:ℕ) {k:ℕ}(x0:F)(y0:Polynomial F)(h:BiOrdGE (Polynomial.X*b+Polynomial.C Polynomial.X*a) (2*k+1))(e:BiOrdGE a (2*k-1))(g:BiOrdGE b (2*k-1))(c d:ℕ × ℕ × ℕ × ℕ)(p:c.2.1<2)(o:c.1+c.2.1+d.1+d.2.1 <= s) :
  BiOrdGE (ur8 a b s x0 y0 c d -
   ∑ idx:LocalBasisIdx m s,Polynomial.C (Polynomial.C (prodNFEntry m s x0 y0 c d idx)) *
    uio a b s idx.1)
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 rcases c with ⟨k1,r1,b1,a1⟩;rcases d with ⟨q2,j2,a2,b2⟩;dsimp only at p o ⊢
 have j:∀ (f:ℕ -> ℕ -> LocalBasisIdx m s -> BiPoly (Polynomial F)),
   (∑ idx:LocalBasisIdx m s,∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),f a' b' idx) =
   ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),∑ idx:LocalBasisIdx m s,f a' b' idx:=by
  intro f;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro a' _;rw[Finset.sum_comm]
 have n:ur8 a b s x0 y0 (k1,r1,b1,a1) (q2,j2,a2,b2) -
   ∑ idx:LocalBasisIdx m s,
    Polynomial.C (Polynomial.C (prodNFEntry m s x0 y0 (k1,r1,b1,a1) (q2,j2,a2,b2) idx)) *
    uio a b s idx.1 =
   ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
    Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
     ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')))) *
    (if r1=0 then
     (uio a b s (q2,k1+j2,a'+a2,b'+b2) -
      ∑ idx:LocalBasisIdx m s,
       Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
        uio a b s idx.1)
     else
     Polynomial.C (Polynomial.C y0)*(uio a b s (q2,k1+j2,a'+a2,b'+b2) -
      ∑ idx:LocalBasisIdx m s,
       Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
        uio a b s idx.1) +
     Polynomial.C (Polynomial.C (C x0))*(uio a b s (q2,k1+1+j2,a'+a2,b'+b2) -
      ∑ idx:LocalBasisIdx m s,
       Polynomial.C (Polynomial.C ((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
        uio a b s idx.1) +
     (uio a b s (q2+1,k1+j2,a'+a2,b'+b2) -
      ∑ idx:LocalBasisIdx m s,
       Polynomial.C (Polynomial.C ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
        uio a b s idx.1)):=by
  unfold ur8 prodNFEntry
  simp_rw[map_sum,Finset.sum_mul]
  rw[j,<- u5b (R:=BiPoly (Polynomial F))];apply Finset.sum_congr rfl;intro a' _
  rw[<- u5b (R:=BiPoly (Polynomial F))];apply Finset.sum_congr rfl;intro b' _
  rcases (show r1=0\/r1=1 by omega) with rfl | rfl
  .simp only[↓reduceIte]
   have l:(∑ idx:LocalBasisIdx m s,
     Polynomial.C (Polynomial.C (
      (Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
      ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')) *
      ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))) *
     uio a b s idx.1) =
     Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
      ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')))) *
     ∑ idx:LocalBasisIdx m s,
      Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
       uio a b s idx.1:=by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,mul_assoc]
   rw[l];exact (uABG (R:=BiPoly (Polynomial F)) _ _ _).symm
  .simp only[one_ne_zero,↓reduceIte]
   have h3:∀ (f1 f2 f3:LocalBasisIdx m s -> BiPoly (Polynomial F)),
     (∑ idx,f1 idx)+(∑ idx,f2 idx)+(∑ idx,f3 idx) = ∑ idx,(f1 idx+f2 idx+f3 idx):=by
    intro f1 f2 f3;rw[<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
   set cc:BiPoly (Polynomial F) :=
    Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
     ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))))
   set s1:BiPoly (Polynomial F):=∑ idx:LocalBasisIdx m s,
    Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
     uio a b s idx.1
   set s2:BiPoly (Polynomial F):=∑ idx:LocalBasisIdx m s,
    Polynomial.C (Polynomial.C ((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
     uio a b s idx.1
   set s3:BiPoly (Polynomial F):=∑ idx:LocalBasisIdx m s,
    Polynomial.C (Polynomial.C ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
     uio a b s idx.1
   have i :
     (∑ idx:LocalBasisIdx m s,
      Polynomial.C (Polynomial.C (
       (Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
       ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')) *
       (y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F) +
        C x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F) +
        ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)))) *
       uio a b s idx.1) =
     cc*Polynomial.C (Polynomial.C y0)*s1 +
      cc*Polynomial.C (Polynomial.C (C x0))*s2+cc*s3:=by
    dsimp only[cc,s1,s2,s3]
    simp_rw[Finset.mul_sum];rw[h3]
    apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,map_add];exact uCYx (R:=BiPoly (Polynomial F)) _ _ _ _ _ _ _
   rw[i];exact uDgu cc (Polynomial.C (Polynomial.C y0)) (Polynomial.C (Polynomial.C (C x0))) _ _ _ s1 s2 s3
 rw[n];apply u6N;intro a' _;apply u6N;intro b' _;apply u6L
 rcases (show r1=0\/r1=1 by omega) with rfl | rfl
 .simp only[↓reduceIte]
  exact uASG a b k m s q2 (k1+j2) (a'+a2) (b'+b2)
   (by omega) h e g
 .simp only[one_ne_zero,↓reduceIte]
  apply uASF
  .apply uASF
   .exact u6L _ (uASG a b k m s q2 (k1+j2) (a'+a2) (b'+b2)
     (by omega) h e g)
   .exact u6L _ (uASG a b k m s q2 (k1+1+j2) (a'+a2) (b'+b2)
     (by omega) h e g)
  .exact uASG a b k m s (q2+1) (k1+j2) (a'+a2) (b'+b2)
    (by omega) h e g
private lemma uCSs {wY W_F W m s k:ℕ}(l:0<wY)(n:1 <= s)(x0:F)(y0:Polynomial F)(a:KerDIdx wY W_F 1 -> Polynomial F)(c:KerDIdx wY W s -> Polynomial F)(f:LocalBasisIdx (m-k) (s-1) -> Polynomial F)(j:(∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1).coeff 1≠0) :
  let Fpoly:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1;let i:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W s,cC (c e)*ucS e.1;let g:BiPoly (Polynomial F):=lineShift (Fpoly.coeff 0) x0 y0;let h:BiPoly (Polynomial F):=lineShift (Fpoly.coeff 1) x0 y0
  lineShift (Polynomial.resultant Fpoly i 1 s) x0 y0 =
   (∑ e:KerDIdx wY W s,
    Polynomial.C (Polynomial.C (c e))*ur8 g h s x0 y0 e.1 (0,0,0,0)) -
   (∑ b:LocalBasisIdx (m-k) (s-1),
    Polynomial.C (Polynomial.C (f b)) *
     (∑ e1:KerDIdx wY W_F 1,
      Polynomial.C (Polynomial.C (a e1))*ur8 g h s x0 y0 e1.1 b.1)):=by
 let K:=FractionRing (BiPoly (Polynomial F));let ι:BiPoly (Polynomial F) →+* K:=algebraMap (BiPoly (Polynomial F)) K;have d:Function.Injective ι:=IsFractionRing.injective (BiPoly (Polynomial F)) K;have:CharP K 2:=charP_of_injective_ringHom d 2;exact uCSt ι d l n x0 y0 a c f j
private lemma uBke {wY W m s k:ℕ}(o:0<wY)(a b:BiPoly (Polynomial F))(x0:F)(y0:Polynomial F)(c:KerDIdx wY W s -> Polynomial F)(g:BiOrdGE (Polynomial.X*b+Polynomial.C Polynomial.X*a) (2*k+1))(d:BiOrdGE a (2*k-1))(f:BiOrdGE b (2*k-1)) :
  BiOrdGE
   ((∑ e:KerDIdx wY W s,
     Polynomial.C (Polynomial.C (c e))*ur8 a b s x0 y0 e.1 (0,0,0,0)) -
    (∑ idx:LocalBasisIdx m s,
     Polynomial.C (Polynomial.C (∑ e:KerDIdx wY W s,c e*ugP m s (C x0) y0 e.1 idx)) *
      uio a b s idx.1))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 have n :
   (∑ e:KerDIdx wY W s,
     Polynomial.C (Polynomial.C (c e))*ur8 a b s x0 y0 e.1 (0,0,0,0)) -
   (∑ idx:LocalBasisIdx m s,
     Polynomial.C (Polynomial.C (∑ e:KerDIdx wY W s,c e*ugP m s (C x0) y0 e.1 idx)) *
      uio a b s idx.1) =
   ∑ e:KerDIdx wY W s,Polynomial.C (Polynomial.C (c e)) *
    (ur8 a b s x0 y0 e.1 (0,0,0,0) -
     ∑ idx:LocalBasisIdx m s,Polynomial.C (Polynomial.C (ugP m s (C x0) y0 e.1 idx)) *
      uio a b s idx.1):=by
  simp_rw[map_sum,Finset.sum_mul]
  rw[Finset.sum_comm,<- u5b (R:=BiPoly (Polynomial F))];apply Finset.sum_congr rfl;intro e _
  have i:(∑ idx:LocalBasisIdx m s,
     Polynomial.C (Polynomial.C (c e*ugP m s (C x0) y0 e.1 idx)) *
      uio a b s idx.1) =
    Polynomial.C (Polynomial.C (c e)) *
     ∑ idx:LocalBasisIdx m s,Polynomial.C (Polynomial.C (ugP m s (C x0) y0 e.1 idx)) *
      uio a b s idx.1:=by
   rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro idx _
   simp only[map_mul,mul_assoc]
  rw[i];exact (uABG (R:=BiPoly (Polynomial F)) _ _ _).symm
 rw[n];apply u6N;intro e _;apply u6L
 have j:=(uew wY W s o e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 have h:=uApp a b m s x0 y0 g d f
  e.1 (0,0,0,0) j.1 (by dsimp;omega)
 have l:∀ idx:LocalBasisIdx m s,
   prodNFEntry m s x0 y0 e.1 (0,0,0,0) idx=ugP m s (C x0) y0 e.1 idx:=by
  intro idx;rcases e.1 with ⟨k1,r1,b1,a1⟩
  simp only[prodNFEntry,ugP,add_zero,zero_add]
 simp_rw[l] at h
 exact h
private lemma uBkd {wY W_F m s k:ℕ}(o:0<wY)(q:1 <= s)(a c:BiPoly (Polynomial F))(x0:F)(y0:Polynomial F)(d:KerDIdx wY W_F 1 -> Polynomial F)(e:LocalBasisIdx (m-k) (s-1) -> Polynomial F)(i:BiOrdGE (Polynomial.X*c+Polynomial.C Polynomial.X*a) (2*k+1))(g:BiOrdGE a (2*k-1))(h:BiOrdGE c (2*k-1)) :
  BiOrdGE
   ((∑ b:LocalBasisIdx (m-k) (s-1),
     Polynomial.C (Polynomial.C (e b)) *
      (∑ e1:KerDIdx wY W_F 1,
       Polynomial.C (Polynomial.C (d e1))*ur8 a c s x0 y0 e1.1 b.1)) -
    (∑ idx:LocalBasisIdx m s,
     Polynomial.C (Polynomial.C (∑ b:LocalBasisIdx (m-k) (s-1),
      e b*uhA (C x0) y0 d b.1 idx)) *
      uio a c s idx.1))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 have n :
   (∑ b:LocalBasisIdx (m-k) (s-1),
     Polynomial.C (Polynomial.C (e b)) *
      (∑ e1:KerDIdx wY W_F 1,
       Polynomial.C (Polynomial.C (d e1))*ur8 a c s x0 y0 e1.1 b.1)) -
   (∑ idx:LocalBasisIdx m s,
     Polynomial.C (Polynomial.C (∑ b:LocalBasisIdx (m-k) (s-1),
      e b*uhA (C x0) y0 d b.1 idx)) *
      uio a c s idx.1) =
   ∑ b:LocalBasisIdx (m-k) (s-1),Polynomial.C (Polynomial.C (e b)) *
    (∑ e1:KerDIdx wY W_F 1,Polynomial.C (Polynomial.C (d e1)) *
     (ur8 a c s x0 y0 e1.1 b.1 -
      ∑ idx:LocalBasisIdx m s,
       Polynomial.C (Polynomial.C (prodNFEntry m s x0 y0 e1.1 b.1 idx)) *
       uio a c s idx.1)):=by
  have f:(∑ idx:LocalBasisIdx m s,
     Polynomial.C (Polynomial.C (∑ b:LocalBasisIdx (m-k) (s-1),
      e b*uhA (C x0) y0 d b.1 idx))*uio a c s idx.1) =
    ∑ b:LocalBasisIdx (m-k) (s-1),
     ∑ idx:LocalBasisIdx m s,
      Polynomial.C (Polynomial.C (e b*uhA (C x0) y0 d b.1 idx))*uio a c s idx.1:=by
   trans ∑ idx:LocalBasisIdx m s,∑ b:LocalBasisIdx (m-k) (s-1),
     Polynomial.C (Polynomial.C (e b*uhA (C x0) y0 d b.1 idx))*uio a c s idx.1
   .apply Finset.sum_congr rfl;intro idx _
    simp only[map_sum,Finset.sum_mul]
   .exact Finset.sum_comm
  rw[f,<- u5b (R:=BiPoly (Polynomial F))];apply Finset.sum_congr rfl;intro b _
  simp_rw[uDAC]
  rw[Finset.mul_sum,Finset.mul_sum]
  have j:(∑ idx:LocalBasisIdx m s,
    Polynomial.C (Polynomial.C (e b *
     ∑ e1:KerDIdx wY W_F 1,d e1*prodNFEntry m s x0 y0 e1.1 b.1 idx)) *
    uio a c s idx.1) =
    ∑ e1:KerDIdx wY W_F 1,Polynomial.C (Polynomial.C (e b)) *
     (Polynomial.C (Polynomial.C (d e1)) *
      ∑ idx:LocalBasisIdx m s,
       Polynomial.C (Polynomial.C (prodNFEntry m s x0 y0 e1.1 b.1 idx)) *
        uio a c s idx.1):=by
   trans ∑ idx:LocalBasisIdx m s,∑ e1:KerDIdx wY W_F 1,
     Polynomial.C (Polynomial.C (e b)) *
      (Polynomial.C (Polynomial.C (d e1)) *
       (Polynomial.C (Polynomial.C (prodNFEntry m s x0 y0 e1.1 b.1 idx)) *
        uio a c s idx.1))
   .apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,map_sum,Finset.mul_sum,Finset.sum_mul,mul_assoc]
   .rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro e1 _
    rw[<- Finset.mul_sum,<- Finset.mul_sum]
  rw[j,<- u5b (R:=BiPoly (Polynomial F))];apply Finset.sum_congr rfl;intro e1 _
  rw[<- uABG (R:=BiPoly (Polynomial F)),<- uABG (R:=BiPoly (Polynomial F))]
 rw[n];apply u6N;intro b _;apply u6L
 apply u6N;intro e1 _;apply u6L
 have l:=(uew wY W_F 1 o e1.1.1 e1.1.2.1 e1.1.2.2.1 e1.1.2.2.2).mp e1.2;have p:=((ujg (m-k) (s-1) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
 exact uApp a c m s x0 y0 i g h
  e1.1 b.1 l.1 (by omega)
private lemma uBVN {A:Type*} [CommRing A] {e f C:BiPoly A} {r:ℕ}(h1:BiOrdGE (e-C) r)(h2:BiOrdGE (f-C) r):BiOrdGE (e-f) r:=by
 intro a b hab;have c:=h1 a b hab;have d:=h2 a b hab;rw[Polynomial.coeff_sub,Polynomial.coeff_sub,sub_eq_zero] at c d;rw[Polynomial.coeff_sub,Polynomial.coeff_sub,c,d,sub_self]
set_option maxHeartbeats 2400000 in
lemma u2Y {wY W_F W m s k:ℕ}(f:0<wY)(l:1 <= s)(x0:F)(y0:Polynomial F)(c:KerDIdx wY W_F 1 -> Polynomial F)(d:KerDIdx wY W s -> Polynomial F)(g:LocalBasisIdx (m-k) (s-1) -> Polynomial F)(z:(∑ e:KerDIdx wY W_F 1,cC (c e)*ucS e.1).coeff 1≠0)(q:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (c e)*udF (C x0) y0 e.1) k)(y:twOrdGE
   ((∑ e:KerDIdx wY W s,locC (d e)*udF (C x0) y0 e.1) -
    (∑ e1:KerDIdx wY W_F 1,locC (c e1)*udF (C x0) y0 e1.1) *
    (∑ b:LocalBasisIdx (m-k) (s-1),locC (g b)*udE b.1)) m) :
  let Fpoly:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W_F 1,cC (c e)*ucS e.1;let p:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W s,cC (d e)*ucS e.1
  OrdGE (Polynomial.resultant Fpoly p 1 s) x0 y0
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 intro Fpoly p;let h:BiPoly (Polynomial F):=lineShift (Fpoly.coeff 0) x0 y0;let i:BiPoly (Polynomial F):=lineShift (Fpoly.coeff 1) x0 y0
 have o:BiOrdGE (Polynomial.X*i+Polynomial.C Polynomial.X*h) (2*k+1) :=
  uApr f x0 y0 c q
 have j:=uADv f x0 y0 c q;have x:=uBkf (m:=m) (k:=k) f l x0 y0 c d g y;have t:=uBke (m:=m) (k:=k) f h i x0 y0 d o j.1 j.2;have n:=uBkd (m:=m) (k:=k) f l h i x0 y0 c g o j.1 j.2
 have v :
   (∑ idx:LocalBasisIdx m s,
     Polynomial.C (Polynomial.C (∑ e:KerDIdx wY W s,d e*ugP m s (C x0) y0 e.1 idx)) *
      uio h i s idx.1) =
   (∑ idx:LocalBasisIdx m s,
     Polynomial.C (Polynomial.C (∑ b:LocalBasisIdx (m-k) (s-1),
      g b*uhA (C x0) y0 c b.1 idx)) *
      uio h i s idx.1):=by
  apply Finset.sum_congr rfl;intro idx _;rw[x idx]
 rw[<- v] at n;have r:=uBVN t n;have w:=uCSs (m:=m) (k:=k) f l x0 y0 c d g z;intro a b hab;rw[w];exact r a b hab
lemma uCSq {wY W_F W m s k:ℕ}(p:0<wY)(t:1 <= s)(x0:F)(y0:Polynomial F)(a:KerDIdx wY W_F 1 -> Polynomial F)(d:KerDIdx wY W s -> Polynomial F)(h:LocalBasisIdx (m-k) (s-1) -> Polynomial F)(o:(∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1).coeff 1≠0)(r:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (a e)*udF (C x0) y0 e.1) k)(l:twOrdGE
   ((∑ e:KerDIdx wY W s,locC (d e)*udF (C x0) y0 e.1) -
    (∑ e1:KerDIdx wY W_F 1,locC (a e1)*udF (C x0) y0 e1.1) *
    (∑ b:LocalBasisIdx (m-k) (s-1),locC (h b)*udE b.1)) m)(q:Polynomial.resultant
   (∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1)
   (∑ e:KerDIdx wY W s,cC (d e)*ucS e.1) 1 s≠0) :
  let Fpoly:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W_F 1,cC (a e)*ucS e.1;let c:ContactPoly (Polynomial F):=∑ e:KerDIdx wY W s,cC (d e)*ucS e.1
  (2*(m:ℤ))+(s:ℤ)*(2*(k:ℤ)-1) <=
   (lineOrd (Polynomial.resultant Fpoly c 1 s) x0 y0:ℤ):=by
 intro Fpoly c;have j:=u2Y p t x0 y0 a d h o r l
 have f:(if k=0 then 2*m-s else 2*m+s*(2*k-1)) <=
   lineOrd (Polynomial.resultant Fpoly c 1 s) x0 y0 :=
  (ordGE_iff q x0 y0 _).mp j
 by_cases i:k=0
 .subst i
  simp only[↓reduceIte] at f
  have g:((2*m-s:ℕ):ℤ)<=(lineOrd (Polynomial.resultant Fpoly c 1 s) x0 y0:ℤ):=by
   exact_mod_cast f
  omega
 .simp only[i,↓reduceIte] at f
  have g:((2*m+s*(2*k-1):ℕ):ℤ) <=
    (lineOrd (Polynomial.resultant Fpoly c 1 s) x0 y0:ℤ):=by
   exact_mod_cast f
  have n:1<=2*k:=by omega
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub n] at g
  push_cast at g
  linarith
end Deg1LineOrd
section Concrete6401
open ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
