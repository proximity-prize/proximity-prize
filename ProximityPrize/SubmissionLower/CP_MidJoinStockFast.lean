import ProximityPrize.SubmissionLower.CP_MidJoinStockLedger
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockFreeRows0_b4ef5cc009453c8a
set_option Elab.async false

-- merge9 module CP_MidJoinStockWords
section Merged_CP_MidJoinStockWords

set_option Elab.async false

namespace Checkpoint.MidJoinStockWords

open Research6969

namespace Rates
open K1 (I)
abbrev seedWeight (d U:ℕ):ℕ:=⌈MarkedAdaptive.price (Fintype.card I) d 179720*U⌉₊+4
abbrev ordWeight (d r:ℕ):ℕ:=⌈MarkedAdaptive.price (Fintype.card I) d 179720*r+
  ((Fintype.card I-d:ℕ):ℚ)/(179720-d:ℕ)⌉₊+4
end Rates

-- Source: EmbeddingDegree
section Z6969Source0837
set_option autoImplicit true
namespace EmbeddingDegree
noncomputable section
open MvPolynomial Filter
open scoped BigOperators Topology

/-- The degree of all of one ordinate and two seeds in the fixed bidegree embedding. -/
theorem ambient {F:Type*} [Field F] {a b:ℕ} (ha:0<a) (hb:0<b) :
    affineDegree (RingHom.ker (bidegreeMap (Fin 2) F a b)) ≤ (3*a*b^2 : ℕ) := by
  let I:=RingHom.ker (bidegreeMap (Fin 2) F a b)
  have dim : (affineHilbertPolynomial I).natDegree=3 := by
    simpa [I,Nat.card_eq_fintype_card] using
      (natDegree_affineHilbertPolynomial_ker_bidegreeMap (σ:=Fin 2) (k:=F) ha hb)
  let c₃ : ℚ := (a:ℚ)*b^2/2
  let c₂ : ℚ := (3*(a:ℚ)*b+b^2)/2
  let c₁ : ℚ := (2*(a:ℚ)+3*b)/2
  let P : Polynomial ℚ := Polynomial.monomial 3 c₃ + Polynomial.monomial 2 c₂ +
    Polynomial.monomial 1 c₁ + 1
  have pd : P.natDegree≤3 := by
    dsimp [P]
    compute_degree
  have coeff : P.coeff 3=c₃ := by
    simp [P,Polynomial.coeff_one]
  have size (N:ℕ) : affineHilbertFunction I N≤(a*N+1)*(b*N+2).choose 2 := by
    rw [show I=(⊥:Ideal (MvPolynomial (Option (Fin 2)) F)).comap (bidegreeMap (Fin 2) F a b) from
      RingHom.ker_eq_comap_bot _]
    apply (affineHilbertFunction_comap_bidegreeMap_le _ a b N).trans
    apply (Submodule.finrank_map_le _ _).trans
    simpa only [finrank_restrictBidegree,Nat.card_eq_fintype_card,Fintype.card_fin] using
      (le_rfl : Module.finrank F (restrictBidegree (Fin 2) F (a*N) (b*N))≤_)
  have evaluated (N:ℕ) : P.eval (N:ℚ)=((a*N+1)*(b*N+2).choose 2:ℕ) := by
    have bin:=Nat.choose_succ_right_eq (b*N+2) 1
    rw [Nat.choose_one_right,show b*N+2-1=b*N+1 from by omega] at bin
    have castBin : (2:ℚ)*((b*N+2).choose 2:ℕ)=((b*N:ℕ)+1:ℚ)*((b*N:ℕ)+2:ℚ) := by
      exact_mod_cast (show 2*(b*N+2).choose 2=(b*N+1)*(b*N+2) by nlinarith only [bin])
    simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    dsimp [c₁,c₂,c₃]
    push_cast at castBin ⊢
    linear_combination -((a:ℚ)*N+1)/2*castBin
  have bound:=affineDegree_le_of_eventually_affineHilbertFunction_le dim pd
    (Filter.Eventually.of_forall (fun N=>by rw [evaluated];exact_mod_cast size N))
  rw [coeff] at bound
  calc _ ≤ (Nat.factorial 3:ℚ)*c₃ := bound
    _ = _ := by dsimp [c₃];norm_num;push_cast;ring

end
end EmbeddingDegree
end Z6969Source0837

-- Source: AmbientWords
section Z6969Source0838
set_option autoImplicit true
namespace AmbientWords
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open MarkedAdaptive (Coordinates price)
open MvPolynomial Finset
open scoped Classical Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds
set_option maxRecDepth 6000

/-- The unrestricted regular-word price in the same fixed embedding used on individual surfaces. -/
theorem count {r u d a:ℕ} (rp:1≤r) (up:0<u) (dp:0<d) (gap:d<a) (possible:a≤Fintype.card I) (tame:d<p)
    (A B:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 2→FX) (recv:I→K)
    (original:∀ x∈W,x=monomialPoint (bidegreeExponents (Fin 2) r u)
      (OdeEmbedding.point (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (enough:∀ x∈W,a≤(univ.filter (fun i=>(words x).eval (node i)=recv i)).card) :
    (W.card:ℚ)≤((3*r*u^2:ℕ):ℚ)*price (Fintype.card I) d a^3 := by
  classical
  let M:=bidegreeMap (Fin 2) FX r u
  let Q:=RingHom.ker M
  have prime:Q.IsPrime:=RingHom.ker_isPrime M
  have dim:(affineHilbertPolynomial Q).natDegree=3:=by
    simpa [Q,M,Nat.card_eq_fintype_card] using
      (natDegree_affineHilbertPolynomial_ker_bidegreeMap (k:=FX) (σ:=Fin 2) rp up)
  have tests:=MarkedAdaptive.supplies_tests rp dp gap tame A B ay byDeg az bz W words params recv original
    distinct degree fixed law regular enough
  have nz:1≤price (Fintype.card I) d a:=by
    rw [price,le_div_iff₀ (by exact_mod_cast dp.trans gap : (0:ℚ)<a),one_mul]
    exact_mod_cast (show a≤2*Fintype.card I*d from possible.trans
      ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans (Nat.le_mul_of_pos_right _ dp)))
  have on (x) (hx:x∈W):x∈zeroLocus FX Q:=by
    intro f hf
    rw [original x hx,aeval_monomialPoint,←bidegreeMap_eq_monomialMap r u]
    change M f=0 at hf
    rw [hf,map_zero]
  have result:=AdaptiveIncidence.prime_count W nz tests Q W (fun _ h=>h) on
  rw [dim] at result
  exact result.trans (mul_le_mul_of_nonneg_right (EmbeddingDegree.ambient rp up)
    (pow_nonneg (zero_le_one.trans nz) _))

end
end AmbientWords
end Z6969Source0838

-- Source: NativeAmbient
section Z6969Source0839
set_option autoImplicit true
namespace NativeAmbient
noncomputable section
open K1 (K I p)
open K1_14 (FX L Jet Equation atX seedEmbedding)
open K1_14_3 (SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open NonlinearMarkDegrees (cap)
open NativeSurfaceCount (label label_fixed)
open MarkedAdaptive (Coordinates price)
open Finset Polynomial
open scoped Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500

private theorem total_cap {u:ℕ} {Q:Equation} (bound:∀i,(Q.coeff i).totalDegree≤u):cap (fun _=>1) u Q:=by
  intro i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  rw [←Finsupp.degree_eq_weight_one]
  exact (MvPolynomial.le_totalDegree hm).trans (bound i)

theorem regular {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d U:ℕ}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:0<U)
    (hU:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (ode:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (regular:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0) :
    (T.card:ℚ) ≤ ((3*(G.graphDegree-1)*U^2:ℕ):ℚ)*price (Fintype.card I) d agreement^3 := by
  classical
  let r:=G.graphDegree-1
  have rp:1≤r:=by dsimp [r];omega
  have li : Function.Injective M.label := fun x y same=>sub_left_injective (b:=M.shift) same
  let encode (z:K):Coordinates r U:=MvPolynomial.monomialPoint
    (MvPolynomial.bidegreeExponents (Fin 2) r U) (OdeEmbedding.point (label (M.label z)) (atX (F.scalar z)))
  have inject : Function.Injective encode := by
    intro z y same
    have eq:=MvPolynomial.monomialPoint_injective (fun i=>MvPolynomial.single_mem_bidegreeExponents rp up i)
      (show encode z=encode y from same)
    exact li (seedEmbedding.injective (congrFun eq (some 0)))
  let W:=T.image encode
  let back:=Function.invFun encode
  have inverse (z:K):back (encode z)=z:=Function.leftInverse_invFun inject z
  have membership {x} (hx:x∈W) : back x∈T ∧ encode (back x)=x := by
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
    rw [inverse]
    exact ⟨hz,rfl⟩
  have fam {x} (hx:x∈W):back x∈Γ:=sub ((membership hx).1)
  obtain ⟨dy,ny⟩:=NativeGraphMarks.equation_degrees N gp
  have hdeg {x} (hx:x∈W) : (F.scalar (back x)).natDegree≤d := by
    rcases (F.mark _ (fam hx)).scalar_degree with zero|bnd
    · simp [zero]
    · change ((F.scalar (back x)).natDegree:ℤ)≤131071+M.overhead at bnd
      omega
  have counted:=AmbientWords.count rp up dp gap possible tame (den N) (rhs N) dy
    (ny.trans (by dsimp [r];omega)) (total_cap (hU 1)) (total_cap (fun i=>by
      simpa [rhs,coeff_neg] using hU 0 i))
    W (fun x=>F.scalar (back x)) (fun x=>label (M.label (back x))) M.word
    (fun _ hx=>(membership hx).2.symm) (by
      intro x hx y hy eq
      have same:=F.distinct (fam hx) (fam hy) eq
      exact (membership hx).2.symm.trans ((congrArg encode same).trans (membership hy).2))
    (fun _ hx=>hdeg hx) (fun _ _=>label_fixed _)
    (fun _ hx=>ode _ ((membership hx).1)) (fun _ hx=>regular _ (membership hx).1)
    (by
      intro x hx
      let mark:=F.mark _ (fam hx)
      refine mark.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mark.scalar_hits i hi⟩)
  rwa [show W.card=T.card from card_image_of_injective _ inject] at counted


theorem round {t r u d:ℕ} (bound:(t:ℚ)≤((3*r*u^2:ℕ):ℚ)*price (Fintype.card I) d 179720^3) :
    t≤3*Rates.ordWeight d r*Rates.seedWeight d u^2:=by
  let R:=price (Fintype.card I) d 179720
  have z:0≤R:=by unfold R price;positivity
  have xs:R*u≤(Rates.seedWeight d u:ℚ):=by
    unfold Rates.seedWeight;push_cast
    have cp:=Nat.le_ceil (R*u);linarith
  have ys:R*r≤(Rates.ordWeight d r:ℚ):=by
    unfold Rates.ordWeight
    let extra:ℚ:=((Fintype.card I-d:ℕ):ℚ)/(179720-d:ℕ)
    have en:0≤extra:=by dsimp [extra];positivity
    have cp:=Nat.le_ceil (R*r+extra)
    push_cast
    linarith
  have squared: (R*u)^2≤(Rates.seedWeight d u:ℚ)^2:=by
    rw [pow_two,pow_two];exact mul_le_mul xs xs (by positivity) (by positivity)
  have prod:=mul_le_mul ys squared (sq_nonneg _) (Nat.cast_nonneg _)
  have cmp:(t:ℚ)≤(3:ℚ)*Rates.ordWeight d r*(Rates.seedWeight d u:ℚ)^2:=by
    push_cast at bound
    change (t:ℚ)≤3*(r:ℚ)*u^2*R^3 at bound
    linarith only [bound,prod]
  exact_mod_cast cmp

end
end NativeAmbient
end Z6969Source0839

-- Source: BoxEmbedding
section Z6969Source0840
set_option autoImplicit true
namespace BoxEmbedding
noncomputable section
open Finset MvPolynomial Module
open scoped BigOperators Pointwise
open Research6966.WordSurfaceInterpolation (rect in_rect rectangle_dimension)
variable {F σ:Type*} [Field F] [Fintype σ] [DecidableEq σ]

def exps (w:σ→ℕ) : Set (σ→₀ℕ) := {m|∀ i,m i≤w i}
instance (w:σ→ℕ) : Finite (exps w) :=
  Finite.of_injective (fun m:exps w=>fun i:σ=>(⟨m.val i,Nat.lt_succ_of_le (m.property i)⟩:Fin (w i+1)))
  (by intro a b h;apply Subtype.ext;ext i;exact congrArg Fin.val (congrFun h i))

theorem singles {w:σ→ℕ} (positive:∀ i,0<w i) (i:σ) : Finsupp.single i 1∈exps w := by
  intro j
  by_cases eq:i=j
  · subst j;simp only [Finsupp.single_eq_same];exact Nat.succ_le_of_lt (positive i)
  · simp [eq]

private theorem lift_monomial (w:σ→ℕ) (m:σ→₀ℕ) (k:ℕ) (fits:∀ i,m i≤w i*k) :
    ∃ q:MvPolynomial (exps w) F, q.totalDegree≤k ∧ monomialMap F (exps w) q=monomial m 1 := by
  classical
  induction k generalizing m with
  | zero =>
    have zero:m=0:=by ext i;simpa using fits i
    exact ⟨1,by simp,by simp [zero]⟩
  | succ k ih =>
    let first:σ→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun j=>min (m j) (w j))
    have small : ∀ i,(m-first) i≤w i*k := by
      intro i
      have h:=fits i
      rw [Nat.mul_succ] at h
      change m i-min (m i) (w i)≤_
      omega
    obtain ⟨q,hq,img⟩:=ih (m-first) small
    let j:exps w:=⟨first,fun i=>min_le_right (m i) (w i)⟩
    have split : first+(m-first)=m := by
      ext i;change min (m i) (w i)+(m i-min (m i) (w i))=m i;omega
    refine ⟨MvPolynomial.X j*q,(totalDegree_mul _ _).trans ?_,?_⟩
    · rw [totalDegree_X];omega
    · rw [map_mul,img,monomialMap_X,monomial_mul_monomial,one_mul]
      exact congrArg (fun v=>monomial v (1:F)) split

theorem exists_lift (w:σ→ℕ) (k:ℕ) (f:MvPolynomial σ F)
    (bounds:∀ j,f.degreeOf j≤w j*k) :
    ∃ q:MvPolynomial (exps w) F, q.totalDegree≤k ∧ monomialMap F (exps w) q=f := by
  classical
  have get (m:f.support) := lift_monomial (F:=F) w m.val k
    (fun i=> (MvPolynomial.degreeOf_le_iff.mp (bounds i)) _ m.property)
  choose q deg im using get
  refine ⟨∑ m:f.support,C (f.coeff m.val)*q m,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add];exact deg i)
  · simp only [map_sum,map_mul,monomialMap,aeval_C,algebraMap_eq] at im ⊢
    simp_rw [im,C_mul_monomial,mul_one]
    rw [Finset.sum_coe_sort f.support (fun m=>monomial m (f.coeff m))]
    exact f.support_sum_monomial_coeff

private theorem axes_nsmul (w:σ→ℕ) (k:ℕ) {m:σ→₀ℕ} (hm:m∈k • exps w) :
    ∀ j,m j≤w j*k := by
  induction k generalizing m with
  | zero =>
    have eq:m=0:=by simpa using hm
    simp [eq]
  | succ k ih =>
    rw [succ_nsmul] at hm
    obtain ⟨u,hu,v,hv,rfl⟩:=Set.mem_add.mp hm
    intro j
    rw [Finsupp.add_apply,Nat.mul_succ]
    exact Nat.add_le_add (ih hu j) (hv j)

def imageRect (J:Ideal (MvPolynomial σ F)) (w:σ→ℕ) :=
  (rect σ F w).map (Ideal.Quotient.mkₐ F J).toLinearMap

instance (J:Ideal (MvPolynomial σ F)) (w:σ→ℕ) : Module.Finite F (imageRect J w) := by
  unfold imageRect
  infer_instance

theorem hilbert_le (J:Ideal (MvPolynomial σ F)) (w:σ→ℕ) (k:ℕ) :
    affineHilbertFunction (J.comap (monomialMap F (exps w))) k ≤ finrank F (imageRect J (fun j=>w j*k)) := by
  let g:=Ideal.quotientMapₐ J (monomialMap F (exps w)) le_rfl
  let L : quotientDegreeLE (J.comap (monomialMap F (exps w))) k →ₗ[F] imageRect J (fun j=>w j*k) :=
    (g.toLinearMap.domRestrict _).codRestrict _ (fun x=>by
      obtain ⟨q,deg,eq⟩:=mem_quotientDegreeLE.mp x.property
      rw [LinearMap.domRestrict_apply,AlgHom.toLinearMap_apply,←eq]
      refine ⟨monomialMap F (exps w) q,?_,rfl⟩
      apply in_rect.mpr
      intro j
      apply degreeOf_le_iff.mpr
      intro e he
      have h:=monomialMap_mem_restrictSupport_nsmul (R:=F) (S:=exps w)
        (show 0∈exps w from fun _=>Nat.zero_le _) deg
      exact axes_nsmul w k (h he) j)
  exact LinearMap.finrank_le_finrank_of_injective (f:=L)
    (fun x y h=>Subtype.ext (Ideal.quotientMap_injective (congrArg Subtype.val h)))

theorem box_difference (H:MvPolynomial σ F) (hn:H≠0) (v cap:σ→ℕ)
    (bounds:∀ j,H.degreeOf j≤v j) (room:∀ j,v j≤cap j) :
    finrank F (imageRect (Ideal.span {H}) cap) + ∏ j,(cap j-v j+1) ≤ ∏ j,(cap j+1) := by
  let V:=rect σ F cap
  let U:=rect σ F (fun j=>cap j-v j)
  let p:V→ₗ[F](MvPolynomial σ F ⧸ Ideal.span {H}):=(Ideal.Quotient.mkₐ F _).toLinearMap.domRestrict V
  let mul:U→ₗ[F]V:=((LinearMap.mulLeft F H).domRestrict U).codRestrict V (fun x=>by
    apply in_rect.mpr
    intro j
    exact (degreeOf_mul_le j H x.val).trans ((Nat.add_le_add (bounds j)
      (in_rect.mp x.property j)).trans (by have:=room j;omega)))
  have inject:Function.Injective mul:=fun x y eq=>Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val eq))
  have subset:mul.range≤p.ker:=by
    rintro x ⟨q,rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have rank:=p.finrank_range_add_finrank_ker
  have lower:finrank F U ≤finrank F p.ker:=(LinearMap.finrank_range_of_inj inject).symm.trans_le (Submodule.finrank_mono subset)
  have equal:p.range=imageRect (Ideal.span {H}) cap:=LinearMap.range_domRestrict ..
  rw [equal] at rank
  simp only [U,V,rectangle_dimension] at lower rank
  omega

end
end BoxEmbedding
end Z6969Source0840

-- Source: EmbeddedCount
section Z6969Source0841
set_option autoImplicit true
namespace EmbeddedCount
noncomputable section
open MvPolynomial Finset
open scoped BigOperators Classical
variable {F σ τ ι:Type*} [Field F] [Finite σ] [Finite τ]

/-- The dimension induction on all components of a projected hypersurface. -/
theorem hypersurface (φ:MvPolynomial σ F →ₐ[F] MvPolynomial τ F) (onto:Function.Surjective φ)
    (h:MvPolynomial τ F) (nz:h≠0) {d:ℕ} (arity:Nat.card τ=d+1)
    {D R:ℚ} (bound:affineDegree ((Ideal.span {h}).comap φ)≤D) (one:1≤R)
    (W:Finset (σ→F)) (tests:AdaptiveIncidence.Tests (ι:=ι) W R)
    (on:∀ x∈W,x∈zeroLocus F ((Ideal.span {h}).comap φ)) :
    (W.card:ℚ)≤D*R^d := by
  classical
  let J:Ideal (MvPolynomial τ F):=Ideal.span {h}
  let K:=J.comap φ
  by_cases ht:J=⊤
  · have empty:W=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx':x∈zeroLocus F K:=on x hx
      have zero:=hx' (1:MvPolynomial σ F) (by simp [K,ht])
      simpa using zero
    rw [empty,card_empty,Nat.cast_zero]
    exact mul_nonneg ((affineDegree_nonneg _).trans bound) (pow_nonneg (zero_le_one.trans one) d)
  have dim:(affineHilbertPolynomial K).natDegree=d := by
    have t:=natDegree_affineHilbertPolynomial_comap_span_singleton_add_one_of_surjective φ onto nz ht
    change (affineHilbertPolynomial K).natDegree+1=Nat.card τ at t
    omega
  have full:=sum_affineDegree_minimalPrimes_comap_span_singleton_le_of_surjective φ onto h
  apply card_le_mul_pow_of_forall_mem_zeroLocus K.minimalPrimesFinset
    (fun Q hQ => (natDegree_affineHilbertPolynomial_le_of_le (Ideal.mem_minimalPrimesFinset.mp hQ).le).trans_eq dim)
    (full.trans bound) one W
  · intro x hx
    obtain ⟨Q,hQ,yes⟩:=exists_retainedMinimalPrime_of_mem_zeroLocus K 1 x (on x hx) (by simp)
    exact ⟨Q,Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,yes⟩
  · intro Q hQ
    have : Q.IsPrime:=(Ideal.mem_minimalPrimesFinset.mp hQ).isPrime
    rw [K1_11.ncard_inter_filter]
    exact AdaptiveIncidence.prime_count W one tests Q _ (filter_subset _ _) (fun _ hx=>(mem_filter.mp hx).2)

end
end EmbeddedCount
end Z6969Source0841

-- Source: OneSeed
section Z6969Source0842
set_option autoImplicit true
namespace OneSeed
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open Research6966 Research6966.NonlinearMarkRows Research6966.NonlinearMarkDegrees
open MvPolynomial Finset
open scoped BigOperators Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

private theorem degree_one (m:Fin 1→₀ℕ) : m.degree=m 0 := by
  change m.sum (fun _ n=>n)=m 0
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_one]

def widths (r u:ℕ) (v:Option (Fin 1)):=v.elim r (fun _=>u)

private theorem exponents (r u:ℕ) :
    BoxEmbedding.exps (widths r u)=bidegreeExponents (Fin 1) r u := by
  ext m
  rw [mem_bidegreeExponents,degree_one]
  constructor
  · intro h
    exact ⟨h none,h (some 0)⟩
  · rintro ⟨hy,hs⟩ i
    cases i with
    | none=>exact hy
    | some i=>fin_cases i;exact hs

private theorem lift (r u k:ℕ) (H:MvPolynomial (Option (Fin 1)) FX)
    (fits:H∈restrictBidegree (Fin 1) FX (r*k) (u*k)) :
    ∃ Q:MvPolynomial (bidegreeExponents (Fin 1) r u) FX,
    Q.totalDegree≤k ∧ monomialMap FX (bidegreeExponents (Fin 1) r u) Q=H := by
  rw [←exponents]
  apply BoxEmbedding.exists_lift
  intro i
  apply degreeOf_le_iff.mpr
  intro m hm
  have ⟨a,b⟩:=mem_restrictBidegree.mp fits m hm
  rw [degree_one] at b
  cases i with
  | none=>exact a
  | some i=>fin_cases i;exact b

abbrev Coordinates (r u:ℕ):=bidegreeExponents (Fin 1) r u→FX

theorem tests {r u d a:ℕ} (rp:0<r) (dp:0<d) (gap:d<a) (tame:d<p)
    (A B:Eqn (Fin 1) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 1→FX) (received:I→K)
    (original:∀x∈W,x=monomialPoint (bidegreeExponents (Fin 1) r u) (OdeEmbedding.point (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀x∈W,(words x).natDegree≤d)
    (fixed:∀x∈W,∀j,Differential.deriv (params x j)=0)
    (law:∀x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative=evaluate (params x) (atX (words x)) B)
    (regular:∀x∈W,evaluate (params x) (atX (words x)) A≠0)
    (enough:∀x∈W,a≤(univ.filter fun i=>(words x).eval (node i)=received i).card) :
    AdaptiveIncidence.Tests (ι:=I) W (MarkedAdaptive.price (Fintype.card I) d a) := by
  apply MarkedAdaptive.supplies_from_nodes dp gap W words received distinct degree enough
  intro sites t short td i
  obtain ⟨Q,ord,axes,detect⟩:=ShortenedOdeRows.exists_test sites received d t short (td.trans_lt tame) rp A B ay byDeg i
  have hy:(2*t-1)*r+1≤r*max 1 (2*t):=by
    cases t with
    | zero=>simpa using (show 1≤r by omega)
    | succ t=>
      rw [max_eq_right (by omega:1≤2*(t+1)),Nat.mul_comm r]
      calc _ ≤ (2*(t+1)-1)*r+r := by omega
           _ = _ := by rw [←Nat.succ_mul];exact congrArg (fun n=>n*r) (by omega)
  have hu:(2*t-1)*u≤u*max 1 (2*t):=
    (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (le_max_right 1 (2*t)))).trans_eq (Nat.mul_comm ..)
  obtain ⟨cut,fee,eq⟩:=lift r u (max 1 (2*t)) (OdeEmbedding.poly Q)
    (mem_restrictBidegree_mono (OdeEmbedding.poly_bound ord (axes _ _ az bz)) hy hu)
  refine ⟨cut,fee,?_⟩
  intro x hx common
  conv_lhs => rw [original x hx,aeval_monomialPoint,eq,OdeEmbedding.evaluate_poly]
  exact detect _ _ (fixed x hx) (degree x hx) common (law x hx) (regular x hx)

theorem curve {r u g v:ℕ} (rp:0<r) (up:0<u) (H:Eqn (Fin 1) FX) (hn:H≠0)
    (hy:H.natDegree≤g) (hz:cap (fun _=>1) v H)
    (W:Finset (Coordinates r u)) (ys:Coordinates r u→FX) (seeds:Coordinates r u→Fin 1→FX)
    (original:∀x∈W,x=monomialPoint (bidegreeExponents (Fin 1) r u) (OdeEmbedding.point (seeds x) (ys x)))
    (zero:∀x∈W,evaluate (seeds x) (ys x) H=0) {R:ℚ} (one:1≤R) (cuts:AdaptiveIncidence.Tests (ι:=I) W R) :
    (W.card:ℚ)≤((g*u+r*v:ℕ):ℚ)*R := by
  let h:=OdeEmbedding.poly H
  have nz:h≠0:=fun eq=>hn ((optionEquivLeft FX (Fin 1)).symm.injective (by simpa [h,OdeEmbedding.poly] using eq))
  have fee:=affineDegree_comap_bidegreeMap_span_singleton_le rp up nz (OdeEmbedding.poly_bound hy hz)
  have total:=EmbeddedCount.hypersurface (bidegreeMap (Fin 1) FX r u) (bidegreeMap_surjective rp up) h nz
    (by simp [Nat.card_eq_fintype_card]:Nat.card (Option (Fin 1))=1+1) fee one W cuts (by
      intro x hx f hf
      rw [original x hx,aeval_monomialPoint,←bidegreeMap_eq_monomialMap r u]
      have owned : Ideal.span {h}≤RingHom.ker (aeval (R:=FX) (OdeEmbedding.point (seeds x) (ys x))) :=
        (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ((OdeEmbedding.evaluate_poly H ..).trans (zero x hx)))
      exact RingHom.mem_ker.mp (owned hf))
  simpa [Nat.card_eq_fintype_card,Nat.mul_comm v r] using total


/-- The complete one-seed plane pays two incidences per unit of the two
Taylor degrees. This also covers a surface depending on the discarded seed. -/
theorem ambient_degree {r u:ℕ} (rp:0<r) (up:0<u) :
    affineDegree (RingHom.ker (bidegreeMap (Fin 1) FX r u))≤((2*r*u:ℕ):ℚ) := by
  let J:=RingHom.ker (bidegreeMap (Fin 1) FX r u)
  have dim:(affineHilbertPolynomial J).natDegree=2:=by
    simpa [J,Nat.card_eq_fintype_card] using (natDegree_affineHilbertPolynomial_ker_bidegreeMap (σ:=Fin 1) (k:=FX) rp up)
  let c:ℚ:=(r:ℚ)*u
  let P:Polynomial ℚ:=Polynomial.monomial 2 c+Polynomial.monomial 1 ((r:ℚ)+u)+1
  have pd:P.natDegree≤2:=by dsimp [P];compute_degree
  have pc:P.coeff 2=c:=by simp [P,Polynomial.coeff_one]
  have size (N:ℕ):affineHilbertFunction J N≤(r*N+1)*(u*N+1):=by
    rw [show J=(⊥:Ideal (MvPolynomial (Option (Fin 1)) FX)).comap (bidegreeMap (Fin 1) FX r u) from rfl]
    apply (affineHilbertFunction_comap_bidegreeMap_le _ _ _ _).trans
    apply (Submodule.finrank_map_le _ _).trans
    simp [finrank_restrictBidegree,Nat.card_eq_fintype_card]
  have evaluated (N:ℕ):P.eval (N:ℚ)=(((r*N+1)*(u*N+1):ℕ):ℚ):=by
    simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_one]
    dsimp [c]
    push_cast
    ring
  have bound:=affineDegree_le_of_eventually_affineHilbertFunction_le dim pd
    (Filter.Eventually.of_forall (fun N=>by rw [evaluated];exact_mod_cast size N))
  rw [pc] at bound
  simpa [c,Nat.factorial,mul_assoc] using bound

theorem plane {r u:ℕ} (rp:0<r) (up:0<u) (W:Finset (Coordinates r u))
    (ys:Coordinates r u→FX) (seeds:Coordinates r u→Fin 1→FX)
    (original:∀x∈W,x=monomialPoint (bidegreeExponents (Fin 1) r u) (OdeEmbedding.point (seeds x) (ys x)))
    {R:ℚ} (one:1≤R) (cuts:AdaptiveIncidence.Tests (ι:=I) W R) :
    (W.card:ℚ)≤((2*r*u:ℕ):ℚ)*R^2 := by
  let J:=RingHom.ker (bidegreeMap (Fin 1) FX r u)
  have on (x) (hx:x∈W):x∈zeroLocus FX J:=by
    intro f hf
    rw [original x hx,aeval_monomialPoint,←bidegreeMap_eq_monomialMap r u,RingHom.mem_ker.mp hf,map_zero]
  have dim:(affineHilbertPolynomial J).natDegree=2:=by
    simpa [J,Nat.card_eq_fintype_card] using (natDegree_affineHilbertPolynomial_ker_bidegreeMap (σ:=Fin 1) (k:=FX) rp up)
  have : J.IsPrime:=RingHom.ker_isPrime _
  have total:=AdaptiveIncidence.prime_count W one cuts J W (fun _ x=>x) on
  rw [dim] at total
  exact total.trans (mul_le_mul_of_nonneg_right (ambient_degree rp up) (sq_nonneg _))

end
end OneSeed
end Z6969Source0842

-- Source: OneSeedSpecialization
section Z6969Source0843
set_option autoImplicit true
namespace OneSeed
noncomputable section
open K1 (K I p)
open K1_14 (FX atX)
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open MvPolynomial Finset
open scoped Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

def fold (P:Eqn (Fin 2) FX):Eqn (Fin 1) FX :=
  P.map (MvPolynomial.rename (fun _:Fin 2=>(0:Fin 1))).toRingHom

def supportedOn (j:Fin 2) (P:Eqn (Fin 2) FX):Prop :=
  ∀ n k, k≠j → (P.coeff n).degreeOf k=0

theorem restored (j:Fin 2) (P:Eqn (Fin 2) FX) (support:supportedOn j P) :
    (fold P).map (MvPolynomial.rename (fun _:Fin 1=>j)).toRingHom=P := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map,fold,Polynomial.coeff_map]
  let f: MvPolynomial (Fin 2) FX →+* MvPolynomial (Fin 2) FX :=
    (MvPolynomial.rename (fun _:Fin 1=>j)).toRingHom.comp (MvPolynomial.rename (fun _:Fin 2=>(0:Fin 1))).toRingHom
  change f (P.coeff n)=(RingHom.id _) (P.coeff n)
  apply MvPolynomial.hom_congr_vars (p₁:=P.coeff n) (p₂:=P.coeff n) (by ext c;simp [f]) _ rfl
  intro k hk _
  have same:k=j:=by
    by_contra ne
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hk) (support n k ne)
  subst k
  simp [f]

theorem eval_fold (j:Fin 2) (P:Eqn (Fin 2) FX) (support:supportedOn j P) (z:Fin 2→FX) (y:FX) :
    evaluate (fun _:Fin 1=>z j) y (fold P)=evaluate z y P := by
  conv_rhs=>rw [←restored j P support]
  change _=Polynomial.eval₂ _ y (Polynomial.map _ _)
  rw [Polynomial.eval₂_map]
  have maps:(MvPolynomial.eval z).comp (MvPolynomial.rename (fun _:Fin 1=>j)).toRingHom =
      MvPolynomial.eval (fun _:Fin 1=>z j):=by ext <;>simp
  rw [maps]
  rfl

theorem fold_cap {j:Fin 2} {P:Eqn (Fin 2) FX} {u:ℕ} (support:supportedOn j P)
    (active:∀n,(P.coeff n).degreeOf j≤u) : cap (fun _=>1) u (fold P) := by
  intro n
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  have bd:(P.coeff n).totalDegree≤u:=by
    apply Finset.sup_le
    intro v hv
    have other (k:Fin 2) (ne:k≠j) : v k=0:=
      Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_le_iff.mp (le_of_eq (support n k ne))) _ hv)
    have one: v.degree=v j:=by
      change v.sum (fun _ n=>n)=v j
      rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]
      fin_cases j
      · simp [other 1 (by decide)]
      · simp [other 0 (by decide)]
    change v.degree≤u
    rw [one]
    exact MvPolynomial.degreeOf_le_iff.mp (active n) _ hv
  have all:((fold P).coeff n).totalDegree≤u:=by
    rw [fold,Polynomial.coeff_map]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans bd
  have v:= (MvPolynomial.le_totalDegree hm).trans all
  simpa [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using v

theorem fold_ne {j:Fin 2} {P:Eqn (Fin 2) FX} (support:supportedOn j P) (hn:P≠0) : fold P≠0 := by
  intro eq
  exact hn ((restored j P support).symm.trans (by rw [eq,Polynomial.map_zero]))

end
end OneSeed
end Z6969Source0843

-- Source: OneSeedNative
section Z6969Source0844
set_option autoImplicit true
namespace OneSeed
noncomputable section
open K1 (K I p)
open K1_14 (FX atX)
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open MvPolynomial Finset
open scoped Differential Classical BigOperators
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds
set_option maxHeartbeats 1200000

/-- A genuine marked word is encoded using only its ordinate and the
single seed coordinate present in its differential equation. -/
theorem native_at {u₀:P1.Words} {del:Finset I} {height a d r U g v:ℕ}
    {M:P1.ModelAt height u₀ del} {Γ T:Finset K} (F:P1.FamilyAt a M Γ) (subset:T⊆Γ)
    (param:K→Fin 2→FX) (fixed:∀ z i,Differential.deriv (param z i)=0)
    (j:Fin 2) (rp:0<r) (up:0<U) (dp:0<d) (gap:d<a) (possible:a≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (sa:supportedOn j A) (sb:supportedOn j B)
    (az:∀i,(A.coeff i).degreeOf j≤U) (bz:∀i,(B.coeff i).degreeOf j≤U)
    (hn:H≠0) (hy:H.natDegree≤g) (hz:∀i,(H.coeff i).degreeOf j≤v)
    (degree:∀ z∈T,(F.scalar z).natDegree≤d)
    (law:∀ z∈T,evaluate (param z) (atX (F.scalar z)) A * atX (F.scalar z).derivative=
      evaluate (param z) (atX (F.scalar z)) B)
    (regular:∀ z∈T,evaluate (param z) (atX (F.scalar z)) A≠0)
    (surface:∀ z∈T,evaluate (param z) (atX (F.scalar z)) H=0) :
    let R:=MarkedAdaptive.price (Fintype.card I) d a
    (T.card:ℚ) ≤ if supportedOn j H then ((g*U+r*v:ℕ):ℚ)*R else ((2*r*U:ℕ):ℚ)*R^2 := by
  classical
  let val (z:K):Fin 1→FX:=fun _=>param z j
  let encode (z:K):Coordinates r U:=monomialPoint (bidegreeExponents (Fin 1) r U) (OdeEmbedding.point (val z) (atX (F.scalar z)))
  have inj:Set.InjOn encode (T:Set K):=by
    intro x hx y hy eq
    have h:=monomialPoint_injective (fun i=>single_mem_bidegreeExponents rp up i) (show encode x=encode y from eq)
    exact F.distinct (subset hx) (subset hy) (K1_14_3.scalar_atX_injective (congrFun h none))
  let W:=T.image encode
  let back (x:Coordinates r U):K:=if h:x∈W then Classical.choose (mem_image.mp h) else 0
  have recover (x) (hx:x∈W):back x∈T ∧ encode (back x)=x:=by
    dsimp [back]
    rw [dif_pos hx]
    exact Classical.choose_spec (mem_image.mp hx)
  let words (x:Coordinates r U) := F.scalar (back x)
  let params (x:Coordinates r U):=val (back x)
  have original x (hx:x∈W):
      x=monomialPoint (bidegreeExponents (Fin 1) r U) (OdeEmbedding.point (params x) (atX (words x))) :=
    (recover x hx).2.symm
  have cuts:=tests rp dp gap tame (fold A) (fold B) (Polynomial.natDegree_map_le.trans ay)
    (Polynomial.natDegree_map_le.trans byDeg) (fold_cap sa az) (fold_cap sb bz) W words params M.word original
    (by intro x hx y hy eq
        have eq':back x=back y:=F.distinct (subset (recover x hx).1) (subset (recover y hy).1) eq
        exact (recover x hx).2.symm.trans ((congrArg encode eq').trans (recover y hy).2))
    (fun x hx=>degree _ (recover x hx).1)
    (fun _ _ _=>fixed _ _) (by
      intro x hx
      have e:=law _ (recover x hx).1
      rw [←eval_fold j A sa,←eval_fold j B sb] at e
      exact e) (by
      intro x hx
      have e:=regular _ (recover x hx).1
      rw [←eval_fold j A sa] at e
      exact e) (by
      intro x hx
      let mark:=F.mark _ (subset (recover x hx).1)
      refine mark.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mark.scalar_hits i hi⟩)
  have one:1≤MarkedAdaptive.price (Fintype.card I) d a:=by
    rw [MarkedAdaptive.price,le_div_iff₀ (by exact_mod_cast dp.trans gap : (0:ℚ)<a),one_mul]
    exact_mod_cast (show a≤2*Fintype.card I*d from possible.trans
      ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans (Nat.le_mul_of_pos_right _ dp)))
  rw [←show W.card=T.card from card_image_of_injOn inj]
  split_ifs with sh
  · apply curve rp up (fold H) (fold_ne sh hn) (Polynomial.natDegree_map_le.trans hy) (fold_cap sh hz)
      W (fun x=>atX (words x)) params original _ one cuts
    intro x hx
    have e:=surface _ (recover x hx).1
    rw [←eval_fold j H sh] at e
    exact e
  · exact plane rp up W (fun x=>atX (words x)) params original one cuts

theorem native {u₀:P1.Words} {del:Finset I} {height a d r U g v:ℕ}
    {M:P1.ModelAt height u₀ del} {Γ T:Finset K} (F:P1.FamilyAt a M Γ) (subset:T⊆Γ)
    (j:Fin 2) (rp:0<r) (up:0<U) (dp:0<d) (gap:d<a) (possible:a≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (sa:supportedOn j A) (sb:supportedOn j B)
    (az:∀i,(A.coeff i).degreeOf j≤U) (bz:∀i,(B.coeff i).degreeOf j≤U)
    (hn:H≠0) (hy:H.natDegree≤g) (hz:∀i,(H.coeff i).degreeOf j≤v)
    (degree:∀ z∈T,(F.scalar z).natDegree≤d)
    (law:∀ z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) A * atX (F.scalar z).derivative=
      evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) B)
    (regular:∀ z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) A≠0)
    (surface:∀ z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) H=0) :
    let R:=MarkedAdaptive.price (Fintype.card I) d a
    (T.card:ℚ) ≤ if supportedOn j H then ((g*U+r*v:ℕ):ℚ)*R else ((2*r*U:ℕ):ℚ)*R^2 :=
  native_at F subset (fun z=>NativeSurfaceCount.label (M.label z)) (fun z=>NativeSurfaceCount.label_fixed _) j
    rp up dp gap possible tame A B H ay byDeg sa sb az bz hn hy hz degree law regular surface

end
end OneSeed
end Z6969Source0844


-- merged module Z6969Pack0636
section Merged_Z6969Pack0636

set_option Elab.async false

-- Source: ZeroSeeds
section Z6969Source0845
set_option autoImplicit true
namespace ZeroSeeds
noncomputable section
open K1 (I K p)
open K1_14 (FX atX)
open OneSeed
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Finset MvPolynomial
open scoped Classical Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500

def coefficients (P:Eqn (Fin 2) FX):Polynomial FX:=P.map (eval (fun _=>0))

theorem source_eq (P:Eqn (Fin 2) FX) (empty:∀i,(P.coeff i).totalDegree=0) :
    (coefficients P).map MvPolynomial.C=P := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map,coefficients,Polynomial.coeff_map]
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (empty n),MvPolynomial.eval_C]

theorem read (P:Eqn (Fin 2) FX) (empty:∀i,(P.coeff i).totalDegree=0) (z:Fin 2→FX) (y:FX) :
    evaluate z y P=(coefficients P).eval y := by
  conv_lhs=>rw [←source_eq P empty]
  change Polynomial.eval₂ _ y ((coefficients P).map _)=_
  rw [Polynomial.eval₂_map]
  have h:(MvPolynomial.eval z).comp (MvPolynomial.C:FX→+*MvPolynomial (Fin 2) FX) = RingHom.id _:=by ext;simp
  rw [h,Polynomial.eval₂_id]

private theorem supported (P:Eqn (Fin 2) FX) (empty:∀i,(P.coeff i).totalDegree=0) (j:Fin 2):supportedOn j P := by
  intro n k _
  exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_le_totalDegree _ _).trans_eq (empty n))

/-- When the differential equation has no seed, every regular word lies
on the dummy zero-seed line. Its point count costs only the ordinate degree. -/
theorem line {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ) (sub:T⊆Γ)
    {r d:ℕ} (rp:0<r) (dp:0<d) (gap:d<179720) (tame:d<p)
    (A B:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:∀i,(A.coeff i).totalDegree=0) (bz:∀i,(B.coeff i).totalDegree=0)
    (degree:∀z∈T,(F.scalar z).natDegree≤d)
    (laws:∀z∈T,let ev:=evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z))
      (ev A*atX (F.scalar z).derivative=ev B) ∧ ev A≠0) :
    (T.card:ℚ)≤(r:ℚ)*MarkedAdaptive.price (Fintype.card I) d 179720 := by
  let H:Eqn (Fin 2) FX:=Polynomial.C (MvPolynomial.X 0)
  have hm:supportedOn 0 H:=by
    intro n k hk
    cases n with
    | zero=>simp [H,MvPolynomial.degreeOf_X,Ne.symm hk,hk]
    | succ n=>simp [H]
  have hv (i:ℕ):(H.coeff i).degreeOf 0≤1:=by
    cases i <;>simp [H,MvPolynomial.degreeOf_X]
  have size:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
  have pair (z) (hz:z∈T):
      evaluate (fun _=>0) (atX (F.scalar z)) A * atX (F.scalar z).derivative =
        evaluate (fun _=>0) (atX (F.scalar z)) B ∧ evaluate (fun _=>0) (atX (F.scalar z)) A≠0:=by
    simpa only [read A az,read B bz] using laws z hz
  have bound:=OneSeed.native_at F sub (fun _ _=>0) (fun _ _=>map_zero _) 0 rp (by decide : 0<1)
    dp gap size tame A B H ay byDeg (supported A az 0) (supported B bz 0)
    (fun i=>((MvPolynomial.degreeOf_le_totalDegree _ _).trans_eq (az i)).trans (by decide:0≤1))
    (fun i=>((MvPolynomial.degreeOf_le_totalDegree _ _).trans_eq (bz i)).trans (by decide:0≤1))
    (show H≠0 by simp [H]) (show H.natDegree≤0 by simp [H]) hv degree
    (fun z hz=>(pair z hz).1) (fun z hz=>(pair z hz).2)
    (fun z _=>by simp [H,evaluate])
  simpa [hm] using bound

/-- A seed-independent retained equation has at most its degree many
distinct marked words, regardless of the number of labels. -/
theorem roots {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) (H:Eqn (Fin 2) FX) (hn:H≠0) (empty:∀i,(H.coeff i).totalDegree=0)
    (hits:∀z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) H=0) : T.card≤H.natDegree:=by
  classical
  have nz:coefficients H≠0:=fun zero=>hn ((source_eq H empty).symm.trans (by rw [zero,Polynomial.map_zero]))
  have inject:Set.InjOn (fun z=>atX (F.scalar z)) (T:Set K):=
    K1_14_3.scalar_atX_injective.comp_injOn (F.distinct.mono sub)
  rw [←card_image_of_injOn inject]
  apply (Polynomial.card_le_degree_of_subset_roots (p:=coefficients H) ?_).trans Polynomial.natDegree_map_le
  rintro x hx
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
  exact (Polynomial.mem_roots nz).mpr ((read H empty _ _).symm.trans (hits z hz))

end
end ZeroSeeds
end Z6969Source0845

-- Source: WordRates
section Z6969Source0847
set_option autoImplicit true
namespace WordRates
noncomputable section
open K1 (K I p)
open K1_14 (FX Equation Jet atX jetAt)
open K1_14_3 (SeedField)
open Research6966
open Research6966.NativeGraphExceptional (den rhs)
open Research6966.NonlinearMarkRows (evaluate)
open NativeSurfaceCount (label)
open Finset Polynomial
open scoped Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 9500
set_option maxHeartbeats 1600000

variable {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
variable {G:Pade.Row SeedField} (N:Research6966.PadeNativeQuotient.Native G)

abbrev ev (z:K):Equation→+*FX:=evaluate (label (M.label z)) (atX (F.scalar z))
def regular (z:K):Prop:=ev F z (den N)≠0
def law (z:K):Prop:=ev F z (den N)*atX (F.scalar z).derivative=ev F z (rhs N)

theorem good (gp:G.primitive) {width:ℕ} (cap:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width)
    (char:(2*G.graphDegree-1)*width<p) (laws:∀z∈T,law F N z) :
    ∃S:Finset K,S⊆T ∧ (∀z∈S,regular F N z) ∧ T.card≤(2*G.graphDegree-1)*((p+1)*width)+S.card:=by
  classical
  let bad:=T.filter (fun z=>ev F z (den N)=0)
  have id:Function.Injective M.label:=fun _ _ e=>sub_left_inj.mp e
  have charge:=NativeGraphExceptional.singular_count N gp (fun _=>width)
    (fun j i z=>(MvPolynomial.degreeOf_le_totalDegree ..).trans (cap j i)) char bad _ id.injOn
    (fun z=>atX (F.scalar z)) (fun z h=>(mem_filter.mp h).2) (by
      intro z hz;have e:=laws z (mem_filter.mp hz).1
      change ev F z (den N)*atX (F.scalar z).derivative=ev F z (rhs N) at e
      rw [(mem_filter.mp hz).2,zero_mul] at e;exact e.symm)
  have badBound:bad.card≤(2*G.graphDegree-1)*((p+1)*width):=by
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_comm width] using charge
  have club:(T\bad).card+bad.card=T.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
  exact ⟨T\bad,sdiff_subset,fun z hz zero=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,zero⟩),by omega⟩

private theorem degree {d:ℕ} (phys:131071+M.overhead≤(d:ℤ)) (sub:T⊆Γ) {z:K} (hz:z∈T):(F.scalar z).natDegree≤d:=by
  rcases (F.mark z (sub hz)).scalar_degree with zero|bound
  · simp [zero]
  · change ((F.scalar z).natDegree:ℤ)≤131071+M.overhead at bound;omega

theorem constant_regular {d:ℕ} (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    (empty:∀j i,((N.poly.coeff j).coeff i).totalDegree≤0) (sub:T⊆Γ) (phys:131071+M.overhead≤(d:ℤ))
    (dp:0<d) (gap:d<179720) (tame:d<p) (laws:∀z∈T,law F N z) (reg:∀z∈T,regular F N z) :
    T.card≤Rates.ordWeight d (G.graphDegree-1):=by
  obtain ⟨ord,rh⟩:=NativeGraphMarks.equation_degrees N gp
  have raw:=ZeroSeeds.line F sub (by omega:0<G.graphDegree-1) dp gap tame (den N) (rhs N) ord
    (rh.trans (by omega)) (fun i=>Nat.eq_zero_of_le_zero (empty 1 i))
    (fun i=>by simpa only [rhs,coeff_neg,MvPolynomial.totalDegree_neg] using Nat.eq_zero_of_le_zero (empty 0 i))
    (fun _ hz=>degree F phys sub hz) (fun z hz=>⟨laws z hz,reg z hz⟩)
  let R:=MarkedAdaptive.price (Fintype.card I) d 179720
  have ceil:=Nat.le_ceil (R*(G.graphDegree-1:ℕ)+((Fintype.card I-d:ℕ):ℚ)/(179720-d:ℕ))
  have extra:(0:ℚ)≤((Fintype.card I-d:ℕ):ℚ)/(179720-d:ℕ):=by positivity
  have bound:(T.card:ℚ)≤(Rates.ordWeight d (G.graphDegree-1):ℚ):=by
    change (T.card:ℚ)≤((G.graphDegree-1:ℕ):ℚ)*R at raw
    unfold Rates.ordWeight
    change (T.card:ℚ)≤((⌈R*(G.graphDegree-1:ℕ)+((Fintype.card I-d:ℕ):ℚ)/(179720-d:ℕ)⌉₊+4:ℕ):ℚ)
    push_cast;linarith
  exact_mod_cast bound

theorem ambient {d width:ℕ} (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    (cap:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width) (char:(2*G.graphDegree-1)*width<p)
    (sub:T⊆Γ) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p)
    (laws:∀z∈T,law F N z) :
    T.card≤(2*G.graphDegree-1)*((p+1)*width)+3*Rates.ordWeight d (G.graphDegree-1)*Rates.seedWeight d width^2:=by
  obtain ⟨S,part,good,split⟩:=good F N gp cap char laws
  apply split.trans
  apply Nat.add_le_add_left
  by_cases zero:width=0
  · subst width
    have word:=constant_regular F N gp nonlinear cap (part.trans sub) phys dp gap tame
      (fun z hz=>laws z (part hz)) good
    rw [show Rates.seedWeight d 0=4 by simp [Rates.seedWeight]]
    exact word.trans ((Nat.le_mul_of_pos_left _ (by decide:0<3)).trans (Nat.le_mul_of_pos_right _ (by decide:0<4^2)))
  · have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
    exact NativeAmbient.round (NativeAmbient.regular F (part.trans sub) N gp nonlinear (Nat.pos_of_ne_zero zero)
      cap phys dp gap fit tame (fun z hz=>laws z (part hz)) good)

theorem on_surface {d width:ℕ} (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    (cap:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width) (char:(2*G.graphDegree-1)*width<p)
    (sub:T⊆Γ) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p)
    {H:Equation} (hn:H≠0) (laws:∀z∈T,law F N z) (roots:∀z∈T,ev F z H=0) :
    T.card≤(2*G.graphDegree-1)*((p+1)*width)+H.natDegree*Rates.seedWeight d width^2+
      2*K1_14_4.seedDegree H*Rates.seedWeight d width*Rates.ordWeight d (G.graphDegree-1) := by
  by_cases zero:width=0
  · subst width
    rw [Nat.mul_zero,Nat.mul_zero,Nat.zero_add,show Rates.seedWeight d 0=4 by simp [Rates.seedWeight]]
    by_cases s0:K1_14_4.seedDegree H=0
    · have m:=ZeroSeeds.roots F sub H hn (fun i=>Nat.eq_zero_of_le_zero ((K1_14_4.seedDegree_le_iff ..).mp s0.le i)) roots
      simp only [s0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      exact m.trans (Nat.le_mul_of_pos_right _ (by decide))
    · obtain ⟨S,part,reg,split⟩:=good F N gp cap char laws
      have n:=constant_regular F N gp nonlinear cap (part.trans sub) phys dp gap tame (fun z hz=>laws z (part hz)) reg
      simp only [Nat.mul_zero,Nat.zero_add] at split
      exact (split.trans n).trans ((Nat.le_mul_of_pos_left _ (show 0<2*K1_14_4.seedDegree H*4 by positivity)).trans (Nat.le_add_left ..))
  · have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
    exact NativeSurfaceCount.round_price (NativeSurfaceCount.price_equation F sub hn N gp nonlinear (Nat.pos_of_ne_zero zero)
      cap ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) char phys dp gap fit tame laws roots)

end
end WordRates
end Z6969Source0847


end Merged_Z6969Pack0636

#print axioms WordRates.on_surface
#print axioms WordRates.ambient
end Checkpoint.MidJoinStockWords

end Merged_CP_MidJoinStockWords

-- merge9 module CP_MidJoinStockPair
section Merged_CP_MidJoinStockPair

namespace Lower6960.Stock6971Early
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet atX jetAt)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_3 (Surface Parent)
open Mid6971RescueGeometry (Model Family OnSurface)
open Stock6971Rescue (graphShape regular)
open Research6969 Research6966
open scoped Classical Differential BigOperators

theorem compensate (w c n v : ℕ) (cap : n ≤ v) :
    w*n ≤ c*n+(w-c)*v := by
  have le : w ≤ c+(w-c) := by omega
  exact (Nat.mul_le_mul_right n le).trans (by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _)

theorem graph_exit {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) {G : Jet} (prime : Prime G) (slope : G.natDegree=1)
    {a U d : ℕ} (low : 2≤K1_14_2_2_2_1.jetDegree G) (hp : 0<U) (caps : RowCaps G (graphShape a U))
    (physical : 131071+M.overhead≤(d:ℤ)) (dp : 0<d) (gap : d<179720) (tame : d<p)
    {S : Finset Surface} (geo : ∀q∈S,Parent q)
    (src : Finset (Ideal Ambient)) (active : ∀J∈src,Active J)
    (origin : ∀q∈S,∃J∈src,q.asIdeal=J.comap toJet)
    (on : ∀γ∈T,∃q∈S,OnSurface F q γ)
    (roots : ∀γ∈T,jetAt G (M.label γ) (F.scalar γ)=0)
    (reg : ∀γ∈T,regular G (M.label γ) (F.scalar γ))
    (credit : Fin 4→ℕ) {e v : ℕ} (ec : mass src 0 ≤ e) (vc : mass src 1 ≤ v) :
    T.card ≤ (∑k,credit k*mass src k)+
      (Checkpoint.MidJoinStockWords.Rates.seedWeight d U^2-credit 0)*e+
      (2*Checkpoint.MidJoinStockWords.Rates.seedWeight d U*Checkpoint.MidJoinStockWords.Rates.ordWeight d (a-1)-credit 1)*v := by
  obtain ⟨H,N,gp,eq,degree⟩ := HelperGraph.of_prime prime slope
  have hg : K1_14_2_2_2_1.jetDegree G ≤ a :=
    (K1_14_2_2_2_1.jetDegree_le G a).mpr fun j i hn => (caps j i hn).1
  have nonlinear : 2≤H.graphDegree := degree.symm ▸ low
  obtain ⟨f,proj⟩ := JointProjection.exists_product S geo
  have measures := JointProjection.measures proj src active origin
  have width (j i : ℕ) : ((N.poly.coeff j).coeff i).totalDegree≤U := by
    rw [eq]
    by_cases hz : (G.coeff j).coeff i = 0
    · simp [hz]
    · exact (caps j i hz).2.2
  have fit : 179720≤Fintype.card I := by
    rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)]
    decide
  have counted := NativeSurfaceCount.regular_equation F sub proj.primitive.ne_zero
    N gp nonlinear hp width ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) physical dp gap fit tame
    (fun γ mem => by simpa only [NativeGraphExceptional.den,NativeGraphExceptional.rhs,eq] using
      Stock6971Rescue.graph_law slope (roots γ mem))
    (fun γ mem => by
      obtain ⟨q,hq,mark⟩ := on γ mem
      have hit := mark _ (proj.vanishes hq)
      simpa [jetAt,NonlinearMarkRows.evaluate,NativeSurfaceCount.label,K1_14.graphEval] using hit)
    (fun γ mem => by simpa only [NativeGraphExceptional.den,eq,regular,Stock6971Rescue.denominator,
      NativeLostCurve.seed,NativeSurfaceCount.label] using reg γ mem)
  have rounded := NativeSurfaceCount.round_price (bad:=0) (marks:=T.card) (g:=f.natDegree)
    (v:=K1_14_4.seedDegree f) (r:=H.graphDegree-1) (u:=U) (n:=Fintype.card I)
    (a:=179720) (d:=d) (by simpa using counted)
  simp only [Nat.zero_add] at rounded
  change T.card≤f.natDegree*Checkpoint.MidJoinStockWords.Rates.seedWeight d U^2+
    2*K1_14_4.seedDegree f*Checkpoint.MidJoinStockWords.Rates.seedWeight d U*Checkpoint.MidJoinStockWords.Rates.ordWeight d (H.graphDegree-1) at rounded
  have ord : Checkpoint.MidJoinStockWords.Rates.ordWeight d (H.graphDegree-1) ≤ Checkpoint.MidJoinStockWords.Rates.ordWeight d (a-1) := by
    apply Nat.add_le_add_right
    apply Int.toNat_le_toNat
    apply Int.ceil_mono
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast Nat.sub_le_sub_right (degree.trans_le hg) 1
    · unfold MarkedAdaptive.price
      positivity
  have payE := compensate (Checkpoint.MidJoinStockWords.Rates.seedWeight d U^2) (credit 0) (mass src 0) e ec
  have payV := compensate (2*Checkpoint.MidJoinStockWords.Rates.seedWeight d U*Checkpoint.MidJoinStockWords.Rates.ordWeight d (a-1))
    (credit 1) (mass src 1) v vc
  have nd := rounded.trans (Nat.add_le_add (Nat.mul_le_mul_right _ measures.1)
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 measures.2)) ord))
  rw [show mass src 0 * Checkpoint.MidJoinStockWords.Rates.seedWeight d U ^ 2 =
    Checkpoint.MidJoinStockWords.Rates.seedWeight d U ^ 2 * mass src 0 by ring,
    show 2 * mass src 1 * Checkpoint.MidJoinStockWords.Rates.seedWeight d U * Checkpoint.MidJoinStockWords.Rates.ordWeight d (a-1) =
    (2*Checkpoint.MidJoinStockWords.Rates.seedWeight d U*Checkpoint.MidJoinStockWords.Rates.ordWeight d (a-1))*mass src 1 by ring] at nd
  simp only [Fin.sum_univ_four]
  omega


end
end Lower6960.Stock6971Early
section Z6969Source0643
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.Stock6971Pair
noncomputable section

open Finset Polynomial
open K1 (K)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated nodeL)
open K1_14_2 (UsesSeed toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open P1_7_4 (massQ)
open Mid6971RescueGeometry (Model Family OnSurface word)
open Stock6971Main (Band)
open PrefixRows (Common)
open Research6966
open scoped Classical

def zeros {u del} {M : Model u del} {Γ} (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

def zeros_family {u del} {M : Model u del} {Γ} (F : Family M Γ) (G : Jet) :
    Family M (zeros F G) :=
  ⟨F.scalar, fun γ hγ => F.mark γ (mem_filter.mp hγ).1, F.distinct.mono (filter_subset _ _)⟩

/-- One paired production theorem for every saved early rescue event. -/
theorem produce {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {first extra a low floor : ℕ} {outer : P1_7.Bank} {band : Band}
    {main : Stock6971Main.Plan} {mp : Stock6971Main.Pricing}
    (mainValid : main.Valid) (mainPrice : mp.Valid main band)
    (mainSource : main.Sources first band.last outer extra a low floor)
    {rescue : Stock6971Rescue.Plan} {rp : Stock6971Rescue.EarlyPrice}
    (rescueSource : rescue.Sources first band.last) (rescuePrice : rp.Valid rescue band)
    (firstPos : 0 < first)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ band.last)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G rescue.primeShape)
    (known : Common (evaluated Crt (word M) outer.shape
      (HelperSource.cutoffCount outer.shape 179720 M.overhead.toNat 10-1)) G)
    (mainDegree : a ≤ jetDegree G) (mainSeed : low ≤ seedDegree G)
    (mainFloor : floor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (rescueDegree : rescue.degree ≤ jetDegree G) (rescueSeed : rescue.seedFloor ≤ seedDegree G)
    (rescueFloor : rescue.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ (R : Stock6971Main.Rows main F Crt) (I : Stock6971Main.Initial R)
      (Q : Stock6971Rescue.Run (zeros_family F G) Crt G rescue)
      (B : Stock6971Rescue.Book Q) (paid : Finset K) (A S : Finset Surface),
      B.final=Q.live rp.stop ∧
      paid.card + mp.charge I.final + Stock6971Rescue.Invoice.charge B rp.credit ≤ mp.fee+rp.fee ∧
      (∀ k, massQ I.final k ≤ main.history main.last k) ∧
      (∀ k, massQ B.final k ≤ rescue.history rp.stop k) ∧
      (∀ q∈A, Parent q ∧ Stock6971Main.SurfacePass Crt (word M) q) ∧
      (∀ q∈A, ∃ J∈I.final, q.asIdeal=J.comap toJet) ∧
      (∀ q∈S, Parent q ∧ G∈q.asIdeal ∧ ∃ J∈B.final, q.asIdeal=J.comap toJet) ∧
      ∀ γ∈Γ, γ∈paid ∨ (jetAt G (M.label γ) (F.scalar γ) ≠ 0 ∧ ∃ q∈A, OnSurface F q γ) ∨
        (jetAt G (M.label γ) (F.scalar γ) = 0 ∧ Stock6971Rescue.regular G (M.label γ) (F.scalar γ) ∧
          ∃ q∈S, OnSurface F q γ) := by
  obtain ⟨R, I, C, A, identity, mainCount, mainMass, mainGeom, mainOrigin, mainCover⟩ :=
    Stock6971Main.main_prefix F Crt main mainValid band mp mainPrice mainSource firstPos lo hi
      noPole residues phys known mainDegree mainSeed mainFloor
  have subRes : ∀ γ∈zeros F G, MarkResidues D (M.label γ) ((zeros_family F G).scalar γ) :=
    fun γ hγ => residues γ (mem_filter.mp hγ).1
  have roots : ∀ γ∈zeros F G, jetAt G (M.label γ) ((zeros_family F G).scalar γ) = 0 :=
    fun γ hγ => (mem_filter.mp hγ).2
  obtain ⟨Q, B, S, bend, rescueCount, rescueMass, rescueGeom, rescueCover⟩ :=
    Stock6971Rescue.early_prefix (zeros_family F G) (Crt := Crt) rescueSource rescuePrice lo hi noPole subRes
      phys prime slope seeded caps rescueDegree rescueSeed rescueFloor roots
  refine ⟨R, I, Q, B, C.paid ∪ Stock6971Rescue.Invoice.paid B, A, S, bend,
    ?_, mainMass, rescueMass, mainGeom, mainOrigin, rescueGeom, ?_⟩
  · have union := card_union_le C.paid (Stock6971Rescue.Invoice.paid B)
    omega
  · intro γ hγ
    by_cases root : jetAt G (M.label γ) (F.scalar γ) = 0
    · rcases rescueCover γ (mem_filter.mpr ⟨hγ, root⟩) with paid | ⟨reg, on⟩
      · exact Or.inl (mem_union_right _ paid)
      · exact Or.inr (Or.inr ⟨root, reg, on⟩)
    · have inMain : γ∈R.marks := mem_filter.mpr ⟨hγ, by simpa only [identity] using root⟩
      rcases mainCover γ inMain with paid | on
      · exact Or.inl (mem_union_left _ paid)
      · exact Or.inr (Or.inl ⟨root, on⟩)

end
end Lower6960.Stock6971Pair
end Z6969Source0643

end Merged_CP_MidJoinStockPair

-- merge9 module CP_MidJoinStockRouterBase
section Merged_CP_MidJoinStockRouterBase

section Z6969Source0683
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000

namespace Lower6960.Stock6971Outer
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

/-- Split using the actual outer prefix, and derive the native physical
baseline of every nontrivial exception at the middle endpoint. -/
theorem split {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2433 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2579)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ R : Stock6971Refit.Rows F Crt, R.out.exception = 1 ∨
      ∃ phys : HelperPhysicalModel.Model Crt R.out.exception,
        PrefixRows.Common (evaluated Crt (word M) Stock6971Helper.helperBank.shape
          (Stock6971Helper.helperCutoff M.overhead.toNat)) R.out.exception ∧
        R.out.exception.natDegree = 1 ∧
        1 ≤ jetDegree R.out.exception ∧ jetDegree R.out.exception ≤ 7 ∧
        1 ≤ seedDegree R.out.exception ∧ seedDegree R.out.exception ≤ 61 ∧
        (2 ≤ jetDegree R.out.exception → seedDegree R.out.exception ≤ 56) ∧
        jetDegree R.out.exception * 128492 - 1 ≤ RawPhysicalDegree.weight
          (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw := by
  obtain ⟨R⟩ := Stock6971Refit.rows F Crt lo hi noPole residues
  refine ⟨R, ?_⟩
  rcases R.out.kind with unit | common
  · exact Or.inl unit
  have hiAll : M.overhead.toNat ≤ 33775 := hi.trans (by decide)
  obtain ⟨line, jd, jmax, sd, smax, nonlinear⟩ :=
    Stock6971Helper.helper_common_caps Crt (word M) lo hiAll
      common.1 common.2.2.1 common.2.1 common.2.2.2
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model Crt common.1 common.2.1
  have hraw : 0 < 131071-M.overhead.toNat := by omega
  have lower := HelperWeightCap.weight_lower phys common.1.ne_zero _ hraw
  have endpoint : 128492 ≤ 131071-M.overhead.toNat := by omega
  have m := Nat.mul_le_mul_left (jetDegree R.out.exception) endpoint
  rw [Nat.mul_comm (jetDegree R.out.exception) (131071-M.overhead.toNat)] at m
  rw [line] at lower
  exact Or.inr ⟨phys, common, line, jd, jmax, sd, smax, nonlinear, by omega⟩

end
end Lower6960.Stock6971Outer
end Z6969Source0683

section Z6969Source0684
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.Stock6971Transfer
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet Equation jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open Mid6971RescueGeometry (Model Family OnSurface word)
open Stock6971Main (Pricing Band)
open Stock6971Rescue (EarlyPrice graphShape)
open Research6969 Research6966
open scoped Classical BigOperators

abbrev fee : ℕ := 231373953658241386
abbrev ordCredit : ℕ := 131528572298280
abbrev seedCredit : ℕ := 1592972508796
abbrev grade : ℕ := 342
abbrev width : ℕ := 6105

structure Packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) where
  paid : Finset K
  parents : Finset Surface
  projected : Equation
  project : JointProjection.Product parents projected
  geo : ∀ q∈parents,Parent q
  terminal : ∀ q∈parents,TerminalBanks.Pass Crt (word M) 179720 Research6969.SpreadCatalogue.shape q
  degree_cap : projected.natDegree ≤ grade
  seed_cap : K1_14_4.seedDegree projected ≤ width
  bill : paid.card+ordCredit*projected.natDegree+seedCredit*K1_14_4.seedDegree projected≤fee
  cover : ∀ z∈Γ,z∈paid ∨ ∃q∈parents,OnSurface F q z

private theorem cap_nat {n k : ℕ} {q : ℚ}
    (cap : (n : ℚ) ≤ q) (rounded : q < (k : ℚ)+1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast cap.trans_lt rounded

structure Budget (mp : Pricing) (rp : EarlyPrice) where
  mDegree : ℕ
  mWidth : ℕ
  rDegree : ℕ
  rWidth : ℕ
  marked : Bool

def Budget.extra {mp rp} (b : Budget mp rp) : ℕ :=
  if b.marked then
    (JointLedger.coefficient b.rDegree-rp.credit 1)*b.rWidth+2*b.rDegree^2
  else
    (Checkpoint.MidJoinStockWords.Rates.seedWeight 133650 rp.seed^2-rp.credit 0)*b.rDegree+
    (2*Checkpoint.MidJoinStockWords.Rates.seedWeight 133650 rp.seed*Checkpoint.MidJoinStockWords.Rates.ordWeight 133650 (rp.degree-1)-rp.credit 1)*b.rWidth

def Budget.adjust {mp rp} (b : Budget mp rp) : ℕ :=
  (ordCredit-mp.retainedCredit 0)*b.mDegree+(seedCredit-mp.retainedCredit 1)*b.mWidth

structure Budget.Valid {mp rp} (b : Budget mp rp) (main : Stock6971Main.Plan)
    (rescue : Stock6971Rescue.Plan) : Prop where
  mDegree : main.history main.last 0 < (b.mDegree : ℚ)+1
  mWidth : main.history main.last 1 < (b.mWidth : ℚ)+1
  rDegree : rescue.history rp.stop 0 < (b.rDegree : ℚ)+1
  rWidth : rescue.history rp.stop 1 < (b.rWidth : ℚ)+1
  grade : b.mDegree ≤ grade
  width : b.mWidth ≤ width
  paid_graph : b.marked=false
  fee : mp.fee+rp.fee+b.extra+b.adjust≤fee

theorem settle {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {main : Stock6971Main.Plan} {mp : Pricing}
    (mainValid : main.Valid) (mainPrice : mp.Valid main Band.middle)
    {extra a low floor : ℕ}
    (mainSource : main.Sources 2433 2579 Stock6971Helper.helperBank extra a low floor)
    {rescue : Stock6971Rescue.Plan} {rp : EarlyPrice}
    (rescueSource : rescue.Sources 2433 2579) (rescuePrice : rp.Valid rescue Band.middle)
    (b : Budget mp rp) (checks : b.Valid main rescue)
    (lo : 2433 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2579)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G rescue.primeShape)
    (known : PrefixRows.Common (evaluated Crt (word M) Stock6971Helper.helperBank.shape
      (Stock6971Helper.helperCutoff M.overhead.toNat)) G)
    (nonlinear : 2 ≤ jetDegree G)
    (mainDegree : a ≤ jetDegree G) (mainSeed : low ≤ seedDegree G)
    (mainFloor : floor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (rescueDegree : rescue.degree ≤ jetDegree G) (rescueSeed : rescue.seedFloor ≤ seedDegree G)
    (rescueFloor : rescue.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (Packet F Crt) := by
  obtain ⟨R,J,Q,B,paid,A,S,_,pay,ms,rs,mg,mo,rg,covered⟩ :=
    Stock6971Pair.produce F Crt mainValid mainPrice mainSource rescueSource rescuePrice (by decide)
      lo hi noPole residues phys prime slope seeded caps known mainDegree mainSeed mainFloor
      rescueDegree rescueSeed rescueFloor
  have ma (P) (mem : P∈J.final) : Active P := (J.kept_geom (mem_filter.mp mem).1).1
  have ra (P) (mem : P∈B.final) : Active P :=
    (Q.parent_geom (Stock6971Rescue.Invoice.Book.final_initial B mem)).1
  let T := Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ)=0 ∧
    Stock6971Rescue.regular G (M.label γ) (F.scalar γ) ∧ ∃q∈S,OnSurface F q γ)
  have tr : T⊆Γ := filter_subset _ _
  have rgeo : ∀ q∈S,Parent q := fun q h => (rg q h).1
  have rorigin : ∀ q∈S,∃P∈B.final,q.asIdeal=P.comap toJet := fun q h => (rg q h).2.2
  have ton : ∀γ∈T,∃q∈S,OnSurface F q γ := fun _ h => (mem_filter.mp h).2.2.2
  have rd := cap_nat (rs 0) checks.rDegree
  have rw := cap_nat (rs 1) checks.rWidth
  have exit : T.card ≤ Stock6971Rescue.Invoice.charge B rp.credit+b.extra := by
    have cc : RowCaps G (graphShape rp.degree rp.seed) := rescuePrice.graph_shape ▸ caps
    have ph : 131071+M.overhead≤(133650:ℤ) := by omega
    simpa only [Budget.extra,checks.paid_graph,Bool.false_eq_true,ite_false,Stock6971Rescue.Invoice.charge,add_assoc] using
      Stock6971Early.graph_exit F tr prime slope nonlinear rescuePrice.seed_pos cc ph
        (by decide) (by decide) (by decide) rgeo B.final ra rorigin ton
        (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2.1) rp.credit rd rw
  obtain ⟨f,project⟩ := JointProjection.exists_product A (fun q h => (mg q h).1)
  have measures := JointProjection.measures project J.final ma mo
  have md := cap_nat (ms 0) checks.mDegree
  have mv := cap_nat (ms 1) checks.mWidth
  have cov0 := Stock6971Early.compensate ordCredit (mp.retainedCredit 0) (mass J.final 0) b.mDegree md
  have cov1 := Stock6971Early.compensate seedCredit (mp.retainedCredit 1) (mass J.final 1) b.mWidth mv
  have adj : ordCredit*f.natDegree+seedCredit*K1_14_4.seedDegree f ≤ mp.charge J.final+b.adjust := by
    have pr0 := Nat.mul_le_mul_left ordCredit measures.1
    have pr1 := Nat.mul_le_mul_left seedCredit measures.2
    unfold Pricing.charge Budget.adjust
    simp only [Fin.sum_univ_four]
    omega
  refine ⟨⟨paid∪T,A,f,project,fun q h=>(mg q h).1,fun q h=>(mg q h).2,
    (measures.1.trans md).trans checks.grade,(measures.2.trans mv).trans checks.width,?_,?_⟩⟩
  · have union := card_union_le paid T
    have total := checks.fee
    omega
  · intro γ mem
    rcases covered γ mem with taken|⟨_,q,hq,on⟩|resc
    · exact Or.inl (mem_union_left _ taken)
    · exact Or.inr ⟨q,hq,on⟩
    · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem,resc⟩))

end
end Lower6960.Stock6971Transfer
end Z6969Source0684

section Z6969Source0685
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Stock6971Transfer
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (toJet)
open K1_14_2_2 (Active mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open Mid6971RescueGeometry (Model Family OnSurface word)
open Research6969 Research6966
open scoped Classical BigOperators Differential

abbrev affineFee : ℕ :=
  p*61+(3*(133650*61)^2*(262144-133650)^3)/(179720-133650)^3

private theorem affine_roots {u deleted} {M : Model u deleted} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) (hi : M.overhead.toNat≤2579)
    {G : Jet} (prime : Prime G) (slope : G.natDegree=1) (affine : jetDegree G=1)
    (width : seedDegree G≤61) (roots : ∀γ∈T,jetAt G (M.label γ) (F.scalar γ)=0) :
    T.card≤affineFee := by
  obtain ⟨graph,N,gp,eq,deg⟩ := HelperGraph.of_prime prime slope
  let ev (γ : K) := eval₂RingHom (eval₂RingHom (graphEval (M.label γ)) (atX (F.scalar γ)))
    (atX (F.scalar γ).derivative)
  let q (γ : K) : Surface := ⟨RingHom.ker (ev γ), RingHom.ker_isPrime _⟩
  have own : NativeAffineRows.Owned F T (T.image q) N := by
    intro z hz
    refine ⟨q z,mem_image.mpr ⟨z,hz,rfl⟩,?_,fun _ h=>h⟩
    rw [eq]
    exact roots z hz
  have cap j i : (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _=>1) 61 := by
    rw [eq]
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    rw [←Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hm).trans ((K1_14_2_2_2_1.seedDegree_le G 61).mp width j i)
  exact NativeAffineTariff.price_floor F sub N gp (deg.trans affine) 61 (by decide) cap
    (by decide) 133650 (by omega) (by decide) (by decide) (by decide) (by decide) own

/-- The refitted actual main packet transfers when the outer exception is
a unit or its affine zero marks have been paid. -/
theorem ordinary {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Stock6971Refit.Rows F Crt)
    (hi : M.overhead.toNat≤2579)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (mode : R.out.exception=1 ∨ Prime R.out.exception ∧ R.out.exception.natDegree=1 ∧
      jetDegree R.out.exception=1 ∧ seedDegree R.out.exception≤61) :
    Nonempty (Packet F Crt) := by
  obtain ⟨J,C,A,pay,ms,mg,mo,covered⟩:=R.main_prefix hi noPole residues
  let T := Γ.filter (fun γ=>jetAt R.out.exception (M.label γ) (F.scalar γ)=0)
  have affinePay : T.card≤affineFee := by
    rcases mode with unit | ⟨prime,slope,affine,width⟩
    · have empty : T=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro γ mem
        have root := (mem_filter.mp mem).2
        simpa [unit,jetAt] using root
      simp [empty]
    · exact affine_roots F (filter_subset _ _) hi prime slope affine width
        (fun _ h=>(mem_filter.mp h).2)
  have ma (P) (mem : P∈J.final) : Active P := (J.kept_geom (mem_filter.mp mem).1).1
  obtain ⟨f,project⟩ := JointProjection.exists_product A (fun q h => (mg q h).1)
  have measures := JointProjection.measures project J.final ma mo
  have md : mass J.final 0≤335 := by
    apply Nat.le_of_lt_succ
    have q := ms 0
    change (mass J.final 0:ℚ)≤459151/1369 at q
    exact_mod_cast q.trans_lt (by decide +kernel : (459151:ℚ)/1369<336)
  have mv : mass J.final 1≤4559 := by
    apply Nat.le_of_lt_succ
    have q := ms 1
    change (mass J.final 1:ℚ)≤12482743/2738 at q
    exact_mod_cast q.trans_lt (by decide +kernel : (12482743:ℚ)/2738<4560)
  let w := Stock6971Refit.retainedCredit
  let adjust := (ordCredit-w 0)*335+(seedCredit-w 1)*4559
  have adj : ordCredit*f.natDegree+seedCredit*K1_14_4.seedDegree f ≤
      Stock6971Refit.retainedCharge J.final+adjust := by
    have cov0 := Stock6971Early.compensate ordCredit (w 0) (mass J.final 0) 335 md
    have cov1 := Stock6971Early.compensate seedCredit (w 1) (mass J.final 1) 4559 mv
    have pr0 := Nat.mul_le_mul_left ordCredit measures.1
    have pr1 := Nat.mul_le_mul_left seedCredit measures.2
    unfold Stock6971Refit.retainedCharge adjust
    change _ ≤ (∑k,w k*mass J.final k)+_
    simp only [Fin.sum_univ_four]
    omega
  have total : Stock6971Refit.prefixCap+adjust+affineFee≤fee := by decide +kernel
  refine ⟨⟨C.paid∪T,A,f,project,fun q h=>(mg q h).1,fun q h=>(mg q h).2,
    (measures.1.trans md).trans (by decide),(measures.2.trans mv).trans (by decide),?_,?_⟩⟩
  · have union := card_union_le C.paid T
    omega
  · intro γ mem
    by_cases root : jetAt R.out.exception (M.label γ) (F.scalar γ)=0
    · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem,root⟩))
    · rcases covered γ (mem_filter.mpr ⟨mem,root⟩) with paid | surface
      · exact Or.inl (mem_union_left _ paid)
      · exact Or.inr surface

end
end Lower6960.Stock6971Transfer
end Z6969Source0685

section Z6969Source0686
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.Stock6971Transfer
noncomputable section

open Finset Polynomial
open K1_14 (Jet Seeds Equation)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Stock6971Main (Band)
open Stock6971Rescue (graphShape)
open Research6966

/-- All fields are closed bank, interval and fee certificates from an actual saved event. -/
structure Case (a l u : ℕ) where
  main : Stock6971Main.Plan
  mp : Stock6971Main.Pricing
  valid : main.Valid
  mainPrice : mp.Valid main Band.middle
  mainSource : main.Sources 2433 2579 Stock6971Helper.helperBank 128491 a l (a*128492-1)
  rescue : Stock6971Rescue.Plan
  rp : Stock6971Rescue.EarlyPrice
  rescueSource : rescue.Sources 2433 2579
  rescuePrice : rp.Valid rescue Band.middle
  rdegree : rescue.degree=a
  rshape : rescue.primeShape=graphShape a u
  rseed : rescue.seedFloor=l
  rfloor : rescue.physicalFloor=a*128492-1
  budget : Budget mp rp
  checks : budget.Valid main rescue

theorem prime_of_irred {G : Jet} (irr : Irreducible G) : Prime G := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
  exact irr.prime

theorem Case.run {a l u : ℕ} (c : Case a l u)
    {u₀ del} {M : Model u₀ del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2433 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2579)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (known : PrefixRows.Common (evaluated Crt (word M) Stock6971Helper.helperBank.shape
      (Stock6971Helper.helperCutoff M.overhead.toNat)) G)
    (slope : G.natDegree=1) (degree : jetDegree G=a) (nonlinear : 2≤a)
    (seed : l≤seedDegree G) (upper : seedDegree G≤u)
    (floor : a*128492-1≤RawPhysicalDegree.weight
      (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (Packet F Crt) := by
  have caps : RowCaps G c.rescue.primeShape := by
    rw [c.rshape]
    intro j i hn
    have h : G.coeff j ≠ 0 := fun eq => hn (by simp [eq])
    exact ⟨(K1_14_2_2_2_1.jetDegree_le G a).mp degree.le j i hn,
      (le_natDegree_of_ne_zero h).trans slope.le,
      (K1_14_2_2_2_1.seedDegree_le G u).mp upper j i⟩
  exact settle F Crt c.valid c.mainPrice c.mainSource c.rescueSource c.rescuePrice
    c.budget c.checks lo hi noPole residues phys (prime_of_irred known.1) slope known.2.2.1 caps known
    (degree.symm ▸ nonlinear) degree.ge seed floor
    (c.rdegree.symm ▸ degree.ge) (c.rseed.symm ▸ seed) (c.rfloor.symm ▸ floor)

end
end Lower6960.Stock6971Transfer
end Z6969Source0686

end Merged_CP_MidJoinStockRouterBase

-- merge9 module CP_MidJoinStockFast
section Merged_CP_MidJoinStockFast

namespace Checkpoint.Stock6971Hist
open P1_7_4
open K1_14_2_2_4 (highCap highScale pairCap residualShape)

def qf (a : ℕ × ℕ) : ℚ := (a.1 : ℚ) / (a.2 : ℚ)

def fmax (a b : ℕ × ℕ) : ℕ × ℕ := cond (Nat.ble (Nat.mul b.1 a.2) (Nat.mul a.1 b.2)) a b
def fmin (a b : ℕ × ℕ) : ℕ × ℕ := cond (Nat.ble (Nat.mul a.1 b.2) (Nat.mul b.1 a.2)) a b

theorem fmax_eq (a b : ℕ × ℕ) : fmax a b = if b.1 * a.2 ≤ a.1 * b.2 then a else b := by
  unfold fmax
  by_cases h : b.1 * a.2 ≤ a.1 * b.2
  · simp [Nat.ble_eq, Nat.mul_eq, h]
  · simp [Nat.ble_eq, Nat.mul_eq, h]
theorem fmin_eq (a b : ℕ × ℕ) : fmin a b = if a.1 * b.2 ≤ b.1 * a.2 then a else b := by
  unfold fmin
  by_cases h : a.1 * b.2 ≤ b.1 * a.2
  · simp [Nat.ble_eq, Nat.mul_eq, h]
  · simp [Nat.ble_eq, Nat.mul_eq, h]

theorem qf_le {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) :
    qf a ≤ qf b ↔ a.1 * b.2 ≤ b.1 * a.2 := by
  unfold qf
  rw [div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact_mod_cast Iff.rfl

theorem max_qf {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : max (qf a) (qf b) = qf (fmax a b) := by
  rw [fmax_eq]
  by_cases h : b.1 * a.2 ≤ a.1 * b.2
  · rw [if_pos h]; exact max_eq_left ((qf_le hb ha).2 h)
  · rw [if_neg h]; exact max_eq_right (((qf_le ha hb)).2 (by omega))

theorem min_qf {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : min (qf a) (qf b) = qf (fmin a b) := by
  rw [fmin_eq]
  by_cases h : a.1 * b.2 ≤ b.1 * a.2
  · rw [if_pos h]; exact min_eq_left ((qf_le ha hb).2 h)
  · rw [if_neg h]; exact min_eq_right ((qf_le hb ha).2 (by omega))

theorem fmax_pos {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (fmax a b).2 := by
  rw [fmax_eq]; split <;> assumption
theorem fmin_pos {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (fmin a b).2 := by
  rw [fmin_eq]; split <;> assumption

theorem foldl_max (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, 0 < x.2) (init : ℕ × ℕ) (hi : 0 < init.2) :
    L.foldl (fun acc x => max acc (qf x)) (qf init) = qf (L.foldl fmax init) ∧ 0 < (L.foldl fmax init).2 := by
  induction L generalizing init with
  | nil => exact ⟨rfl, hi⟩
  | cons x L ih =>
    have hx := hL x (by simp)
    simp only [List.foldl_cons]
    rw [max_qf hi hx]
    exact ih (fun y hy => hL y (by simp [hy])) _ (fmax_pos hi hx)

theorem foldl_min (L : List ℕ) (g : ℕ → ℚ) (f : ℕ → ℕ × ℕ) (hg : ∀ x ∈ L, g x = qf (f x))
    (hL : ∀ x ∈ L, 0 < (f x).2) (init : ℕ × ℕ) (hi : 0 < init.2) :
    L.foldl (fun acc x => min acc (g x)) (qf init) = qf (L.foldl (fun acc x => fmin acc (f x)) init) ∧
      0 < (L.foldl (fun acc x => fmin acc (f x)) init).2 := by
  induction L generalizing init with
  | nil => exact ⟨rfl, hi⟩
  | cons x L ih =>
    have hx := hL x (by simp)
    simp only [List.foldl_cons]
    rw [hg x (by simp), min_qf hi hx]
    exact ih (fun y hy => hg y (by simp [hy])) (fun y hy => hL y (by simp [hy])) _ (fmin_pos hi hx)

def hcF (x z : ℕ) (k : Fin 4) : ℕ :=
  match k.val with
  | 0 => z
  | 1 => x
  | 2 => Nat.mul (Nat.mul 2 x) z
  | _ => Nat.mul x x

def hsF (r : ℕ) (k : Fin 4) : ℕ :=
  match k.val with
  | 0 => r
  | 1 => r
  | _ => Nat.mul r r

def pcF (sB sJ sU tB tJ tU : ℕ) (k : Fin 4) : ℕ :=
  match k.val with
  | 0 => Nat.sub (Nat.add (Nat.mul sB tJ) (Nat.mul tB sJ)) (Nat.mul sJ tJ)
  | 1 => Nat.add (Nat.mul sU tJ) (Nat.mul tU sJ)
  | 2 => Nat.add (Nat.mul sU tB) (Nat.mul tU sB)
  | _ => Nat.mul sU tU

theorem hcF_eq (x z : ℕ) (k : Fin 4) : hcF x z k = highCap x z k := by
  unfold hcF highCap; fin_cases k <;> rfl
theorem hsF_eq (r : ℕ) (k : Fin 4) : hsF r k = highScale r k := by
  unfold hsF highScale; fin_cases k <;> simp [Nat.mul_eq, pow_two]
theorem pcF_eq (s t : K1_14.Shape) (x z : ℕ) (k : Fin 4) :
    pcF (s.B - z) (min s.J (s.B - z)) (s.U - x) (t.B - z) (min t.J (t.B - z)) (t.U - x) k =
      pairCap (residualShape s x z) (residualShape t x z) k := by
  unfold pcF pairCap residualShape; fin_cases k <;> rfl

def sharedF (s t : K1_14.Shape) (x z r m : ℕ) (square : Bool) (k : Fin 4) : ℕ × ℕ :=
  let n := m + 1 - r
  let d := if (square || k == 3) = true then n ^ 2 else n
  (highCap x z k * d + highScale r k * pairCap (residualShape s x z) (residualShape t x z) k,
    highScale r k * d)

theorem highScale_pos {r : ℕ} (hr : 0 < r) (k : Fin 4) : 0 < highScale r k := by
  unfold highScale
  fin_cases k <;> simp [hr]

theorem shared_eq (s t : K1_14.Shape) (x z r m : ℕ) (square : Bool) (k : Fin 4) (hr : 0 < r) (hrm : r ≤ m) :
    sharedBound s t x z r m square k = qf (sharedF s t x z r m square k) ∧
      0 < (sharedF s t x z r m square k).2 := by
  have hs := highScale_pos hr k
  have hd : 0 < (if (square || k == 3) = true then (m + 1 - r) ^ 2 else m + 1 - r) := by
    split
    · exact pow_pos (by omega) _
    · omega
  refine ⟨?_, Nat.mul_pos hs hd⟩
  unfold sharedBound sharedF qf
  simp only
  rw [div_add_div _ _ (by exact_mod_cast hs.ne') (by exact_mod_cast hd.ne')]
  push_cast
  rfl

def cornerF (s t : K1_14.Shape) (r m : ℕ) (square : Bool) (k : Fin 4) : ℕ × ℕ :=
  let xs := [0, pairMinSeed s t]
  let zMax := pairMinOrdinate s t
  let zs := [0, zMax, min zMax (s.B - s.J), min zMax (t.B - t.J)]
  (xs.flatMap fun x => zs.map fun z => sharedF s t x z r m square k).foldl fmax (0, 1)

theorem corner_eq (s t : K1_14.Shape) (r m : ℕ) (square : Bool) (k : Fin 4) (hr : 0 < r) (hrm : r ≤ m) :
    cornerBound s t r m square k = qf (cornerF s t r m square k) ∧ 0 < (cornerF s t r m square k).2 := by
  unfold cornerBound cornerF
  simp only
  have h : ∀ x z, sharedBound s t x z r m square k = qf (sharedF s t x z r m square k) :=
    fun x z => (shared_eq s t x z r m square k hr hrm).1
  simp only [h]
  have e : (List.flatMap (fun x => List.map (fun z => qf (sharedF s t x z r m square k))
      [0, pairMinOrdinate s t, min (pairMinOrdinate s t) (s.B - s.J), min (pairMinOrdinate s t) (t.B - t.J)])
      [0, pairMinSeed s t]) =
      (List.flatMap (fun x => List.map (fun z => sharedF s t x z r m square k)
      [0, pairMinOrdinate s t, min (pairMinOrdinate s t) (s.B - s.J), min (pairMinOrdinate s t) (t.B - t.J)])
      [0, pairMinSeed s t]).map qf := by
    simp [List.map_flatMap, List.map_map, Function.comp_def]
  rw [e, List.foldl_map]
  have := foldl_max (List.flatMap (fun x => List.map (fun z => sharedF s t x z r m square k)
      [0, pairMinOrdinate s t, min (pairMinOrdinate s t) (s.B - s.J), min (pairMinOrdinate s t) (t.B - t.J)])
      [0, pairMinSeed s t]) (by
        intro y hy
        simp only [List.mem_flatMap, List.mem_map] at hy
        obtain ⟨x, _, z, _, rfl⟩ := hy
        exact (shared_eq s t x z r m square k hr hrm).2) (0, 1) (by decide)
  have h0 : (0 : ℚ) = qf (0, 1) := by simp [qf]
  rw [h0]
  exact this

def pairedF (s t : K1_14.Shape) (reserve : ℕ) (square : Bool) (k : Fin 4) : ℕ × ℕ :=
  let m := reserve + 1
  (List.range m).foldl (fun a r => fmin a (cornerF s t (r + 1) m square k)) (cornerF s t 1 m square k)

theorem paired_eq (s t : K1_14.Shape) (reserve : ℕ) (square : Bool) (k : Fin 4) :
    pairedCap s t reserve square k = qf (pairedF s t reserve square k) ∧ 0 < (pairedF s t reserve square k).2 := by
  unfold pairedCap pairedF
  simp only
  have h1 := corner_eq s t 1 (reserve + 1) square k (by omega) (by omega)
  rw [h1.1]
  exact foldl_min (List.range (reserve + 1)) (fun r => cornerBound s t (r + 1) (reserve + 1) square k)
    (fun r => cornerF s t (r + 1) (reserve + 1) square k)
    (fun r hr => (corner_eq s t (r + 1) (reserve + 1) square k (by omega) (by simp at hr; omega)).1)
    (fun r hr => (corner_eq s t (r + 1) (reserve + 1) square k (by omega) (by simp at hr; omega)).2)
    _ h1.2



def dF (sq : Bool) (k : Fin 4) (m r : ℕ) : ℕ :=
  let n := Nat.sub (Nat.add m 1) r
  cond (sq || Nat.beq k.val 3) (Nat.mul n n) n

theorem dF_eq (sq : Bool) (k : Fin 4) (m r : ℕ) :
    dF sq k m r = if (sq || k == 3) = true then (m + 1 - r) ^ 2 else m + 1 - r := by
  unfold dF
  cases sq <;> fin_cases k <;> simp [pow_two]

def cornerList (s t : K1_14.Shape) (k : Fin 4) : List (ℕ × ℕ) :=
  [0, Nat.min s.U t.U].flatMap fun x =>
    [0, Nat.min s.B t.B, Nat.min (Nat.min s.B t.B) (Nat.sub s.B s.J), Nat.min (Nat.min s.B t.B) (Nat.sub t.B t.J)].map fun z =>
      (hcF x z k, pcF (Nat.sub s.B z) (Nat.min s.J (Nat.sub s.B z)) (Nat.sub s.U x)
        (Nat.sub t.B z) (Nat.min t.J (Nat.sub t.B z)) (Nat.sub t.U x) k)

def cornerG (cs : List (ℕ × ℕ)) (hs d : ℕ) : ℕ × ℕ :=
  (cs.map fun c => (Nat.add (Nat.mul c.1 d) (Nat.mul hs c.2), Nat.mul hs d)).foldl fmax (0, 1)

theorem cornerG_eq (s t : K1_14.Shape) (r m : ℕ) (sq : Bool) (k : Fin 4) :
    cornerG (cornerList s t k) (hsF r k) (dF sq k m r) = cornerF s t r m sq k := by
  unfold cornerG cornerList cornerF
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  have h : ∀ x z, (Nat.add (Nat.mul (hcF x z k) (dF sq k m r))
      (Nat.mul (hsF r k) (pcF (Nat.sub s.B z) (Nat.min s.J (Nat.sub s.B z)) (Nat.sub s.U x)
        (Nat.sub t.B z) (Nat.min t.J (Nat.sub t.B z)) (Nat.sub t.U x) k)), Nat.mul (hsF r k) (dF sq k m r))
      = sharedF s t x z r m sq k := by
    intro x z
    unfold sharedF
    rw [dF_eq, hcF_eq, hsF_eq, ← pcF_eq]
    rfl
  simp only [h]
  rfl

def pairedG (s t : K1_14.Shape) (reserve : ℕ) (sq : Bool) (k : Fin 4) : ℕ × ℕ :=
  let m := reserve + 1
  let cs := cornerList s t k
  (List.range m).foldl (fun a r => fmin a (cornerG cs (hsF (r + 1) k) (dF sq k m (r + 1))))
    (cornerG cs (hsF 1 k) (dF sq k m 1))

theorem pairedG_eq (s t : K1_14.Shape) (reserve : ℕ) (sq : Bool) (k : Fin 4) :
    pairedG s t reserve sq k = pairedF s t reserve sq k := by
  unfold pairedG pairedF
  simp only [cornerG_eq]

private theorem foldMin_le_start (rows : List ℕ) (cost : ℕ → ℚ) (a : ℚ) :
    rows.foldl (fun acc r => min acc (cost r)) a ≤ a := by
  induction rows generalizing a with
  | nil => exact le_rfl
  | cons r rows ih => exact (ih _).trans (min_le_left _ _)

private theorem foldMin_le_member (rows : List ℕ) (cost : ℕ → ℚ) (a : ℚ) {r : ℕ}
    (hr : r ∈ rows) : rows.foldl (fun acc j => min acc (cost j)) a ≤ cost r := by
  induction rows generalizing a with
  | nil => simp at hr
  | cons j rows ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (foldMin_le_start rows cost _).trans (min_le_right _ _)
    · exact ih _ hr

private def lePair (a b : ℕ × ℕ) : Bool :=
  Nat.ble (Nat.mul a.1 b.2) (Nat.mul b.1 a.2)

private theorem lePair_sound {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2)
    (h : lePair a b = true) : qf a ≤ qf b :=
  (qf_le ha hb).2 (Nat.le_of_ble_eq_true h)

/-- Propose a split by comparing the two costs at the midpoint. -/
private def chooseSplit (cost : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if Nat.ble hi lo then lo
    else
      let mid := Nat.div (Nat.add lo hi) 2
      if lePair (cost mid) (cost (mid + 1)) then chooseSplit cost fuel lo mid
      else chooseSplit cost fuel (mid + 1) hi

private def splitOK (cost : ℕ → ℕ × ℕ) (m : ℕ) (ceiling : ℕ × ℕ) : Bool :=
  let r := chooseSplit cost 16 0 (m - 1)
  (Nat.blt r m && lePair (cost r) ceiling) ||
    (List.range m).any (fun r => lePair (cost r) ceiling)

private theorem splitOK_witness {cost : ℕ → ℕ × ℕ} {m : ℕ} {ceiling : ℕ × ℕ}
    (h : splitOK cost m ceiling = true) :
    ∃ r, r < m ∧ lePair (cost r) ceiling = true := by
  unfold splitOK at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have ⟨hr, hc⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_, by simpa only [Nat.blt_eq] using hr, hc⟩
  · obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    exact ⟨r, List.mem_range.mp hr, h⟩

private def splitCost (s t : K1_14.Shape) (m : ℕ) (square : Bool) (k : Fin 4)
    (r : ℕ) : ℕ × ℕ :=
  cornerG (cornerList s t k) (hsF (r + 1) k) (dF square k m (r + 1))

private theorem paired_le_split (s t : K1_14.Shape) (reserve : ℕ) (square : Bool) (k : Fin 4)
    {r : ℕ} (hr : r < reserve + 1) {ceiling : ℕ × ℕ} (hc : 0 < ceiling.2)
    (h : lePair (splitCost s t (reserve + 1) square k r) ceiling = true) :
    pairedCap s t reserve square k ≤ qf ceiling := by
  unfold splitCost at h
  rw [cornerG_eq] at h
  obtain ⟨he, hd⟩ := corner_eq s t (r + 1) (reserve + 1) square k (by omega) (by omega)
  have hm : pairedCap s t reserve square k ≤ cornerBound s t (r + 1) (reserve + 1) square k :=
    foldMin_le_member (List.range (reserve + 1)) (fun j => cornerBound s t (j+1) (reserve+1) square k)
      (cornerBound s t 1 (reserve+1) square k) (List.mem_range.mpr hr)
  rw [he] at hm
  exact hm.trans (lePair_sound hd hc h)

open Lower6960.Stock6971Main in
/-- A history entry bounds the previous entry or a single reserve split. -/
def histOKUsing (s : Plan) (hints : Array ℕ) : Bool :=
  (List.finRange s.last).all fun i =>
    (List.finRange 4).all fun k =>
      let j : Fin s.count := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      let h := s.history i.val k
      let h' := s.history (i.val + 1) k
      let ceiling := (h'.num.toNat, h'.den)
      decide (0 ≤ h.num) && decide (0 ≤ h'.num) &&
        (lePair (h.num.toNat, h.den) ceiling ||
          (let m := s.reserve j + 1
           let cost := splitCost (s.freeShape j) (s.movingShape j) m true k
           let r := hints[4 * i.val + k.val]?.getD m
           (Nat.blt r m && lePair (cost r) ceiling) || splitOK cost m ceiling))

theorem rat_eq_qf (h : ℚ) (hn : 0 ≤ h.num) : h = qf (h.num.toNat, h.den) := by
  unfold qf
  simp only
  have : ((h.num.toNat : ℕ) : ℚ) = (h.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [this]
  exact (Rat.num_div_den h).symm

open Lower6960.Stock6971Main in
theorem history_step_of_fast_using (s : Plan) (hints : Array ℕ)
    (h : histOKUsing s hints = true) :
    ∀ (i : Fin s.last) (k : Fin 4),
      let j : Fin s.count := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      min (s.history i.val k)
        (pairedCap (s.freeShape j) (s.movingShape j) (s.reserve j) true k) ≤
          s.history (i.val + 1) k := by
  intro i k j
  unfold histOKUsing at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_finRange i)
  rw [List.all_eq_true] at h1
  have h2 := h1 k (List.mem_finRange k)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨hn, hn'⟩, check⟩ := h2
  rw [rat_eq_qf _ hn']
  rcases Bool.or_eq_true_iff.mp check with first | split
  · apply (min_le_left _ _).trans
    rw [rat_eq_qf _ hn]
    exact lePair_sound (Rat.den_pos _) (Rat.den_pos _) first
  · rcases Bool.or_eq_true_iff.mp split with hint | fallback
    · have ⟨hr, pass⟩ := Bool.and_eq_true_iff.mp hint
      have hr' := Nat.le_of_ble_eq_true hr
      exact (min_le_right _ _).trans (paired_le_split (s.freeShape j) (s.movingShape j) (s.reserve j) true k hr' (Rat.den_pos _) pass)
    · obtain ⟨r, hr, pass⟩ := splitOK_witness fallback
      exact (min_le_right _ _).trans (paired_le_split (s.freeShape j) (s.movingShape j) (s.reserve j) true k hr (Rat.den_pos _) pass)

open Lower6960.Stock6971Main in
abbrev histOK (s : Plan) : Bool := histOKUsing s #[]

open Lower6960.Stock6971Main in
theorem history_step_of_fast (s : Plan) (h : histOK s = true) :
    ∀ (i : Fin s.last) (k : Fin 4),
      let j : Fin s.count := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      min (s.history i.val k)
        (pairedCap (s.freeShape j) (s.movingShape j) (s.reserve j) true k) ≤
          s.history (i.val + 1) k :=
  history_step_of_fast_using s #[] h


end Checkpoint.Stock6971Hist
section Z6969Source0690
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Lower6960.Stock6971Main.Pricing
noncomputable section

open K1 (p)

private def ratio (a : ℕ) : ℚ := (a : ℚ) / ((p+1 : ℕ) : ℚ)
private def slope (b : Band) : ℚ := 2*(1+2*b.lambda)
private def constant (b : Band) : ℚ := b.mu-(1+2*b.lambda)

def quadratic (b : Band) (a : ℕ) : ℚ := ratio a * slope b
def linear (b : Band) (a : ℕ) : ℚ := slope b - ratio a * constant b

private def raw (b : Band) (a : ℕ) (g : ℚ) : ℚ :=
  (1-ratio a*g)*(slope b*g+constant b)

private theorem unit_eq (b : Band) (g : ℕ) :
    b.curveUnit g = slope b*(g : ℚ)+constant b := by
  cases b
  · change (2*(g:ℚ)-1)*(1+2*Stock6971Rates.density*Stock6971Rates.endpointDegree)+
      Stock6971Math.mu = _
    unfold slope constant Band.lambda Band.mu Stock6971Rates.density
    norm_num [Band.last, Band.mu, Stock6971Rates.endpointDegree, Stock6971Math.mu, Stock6971Rates.siteRatio]; ring

private theorem unit_nonneg (b : Band) {g : ℕ} (pg : 0 < g) :
    0 ≤ b.curveUnit g := by
  rw [unit_eq]
  have h : (1 : ℚ) ≤ g := by exact_mod_cast pg
  have l : 0 ≤ 1 + 2*b.lambda := by linarith [b.lambda_nonneg]
  unfold slope constant
  have m : 0 ≤ (2*(g:ℚ)-1)*(1+2*b.lambda) :=
    mul_nonneg (by linarith only [h]) l
  linarith only [m, b.mu_nonneg]

private theorem raw_difference (b : Band) (a : ℕ) (g k : ℚ) :
    raw b a g - raw b a k = (g-k)*(linear b a - quadratic b a*(g+k)) := by
  unfold raw linear quadratic
  ring

private theorem fold_bound {r : ℚ} (hr : 0 ≤ r) (l : List ℚ) (h : ∀ z∈l,z ≤ r) :
    l.foldr max 0 ≤ r := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    exact max_le (h _ (List.mem_cons_self ..)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- Three scalar inequalities at the discrete maximum bound all 80 rates. -/
theorem height_from_critical (b : Band) (a k h : ℕ)
    (pk : 0 < k) (_kl : k ≤ 80)
    (left : k=1 ∨ 0 ≤ linear b a - quadratic b a*(2*(k:ℚ)-1))
    (right : k=80 ∨ linear b a - quadratic b a*(2*(k:ℚ)+1) ≤ 0)
    (top : max 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ)) * b.curveUnit k ≤ h) :
    heightBound b a ≤ h := by
  have qa : 0 ≤ quadratic b a := by
    unfold quadratic ratio slope
    have l := b.lambda_nonneg
    positivity
  have rawTop : raw b a k ≤ h := by
    have q := mul_le_mul_of_nonneg_right
      (le_max_right 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ))) (unit_nonneg b pk)
    rw [unit_eq] at q
    apply le_trans _ (q.trans (by simpa only [unit_eq] using top))
    unfold raw ratio
    rw [div_mul_eq_mul_div]
  have point (g : ℕ) (pg : 0 < g) (hg : g ≤ 80) : raw b a g ≤ raw b a k := by
    have nd : raw b a g - raw b a k ≤ 0 := by
      rw [raw_difference]
      rcases lt_trichotomy g k with gl | eq | gr
      · have glq : (g:ℚ) ≤ (k:ℚ)-1 := by
          have gnext : g+1 ≤ k := gl
          have gn : (g:ℚ)+1 ≤ k := by exact_mod_cast gnext
          linarith
        have before := left.resolve_left (by omega)
        refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
        have m := mul_le_mul_of_nonneg_left (show (g:ℚ)+k ≤ 2*(k:ℚ)-1 by linarith) qa
        linarith only [m, before]
      · rw [eq, sub_self, zero_mul]
      · have grq : (k:ℚ)+1 ≤ (g:ℚ) := by exact_mod_cast (show k+1 ≤ g from gr)
        have after := right.resolve_left (by omega)
        refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
        have m := mul_le_mul_of_nonneg_left (show 2*(k:ℚ)+1 ≤ (g:ℚ)+k by linarith) qa
        linarith only [m, after]
    linarith only [nd]
  unfold heightBound
  refine fold_bound (Nat.cast_nonneg _) _ ?_
  intro g mem
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  have ip : 0 < i+1 := Nat.succ_pos _
  have il : i+1 ≤ 80 := List.mem_range.mp hi
  have nonneg := unit_nonneg b ip
  change max 0 (1-(a:ℚ)*(i+1:ℕ)/((p+1:ℕ):ℚ)) * b.curveUnit (i+1) ≤ h
  rw [max_mul_of_nonneg _ _ nonneg, zero_mul]
  apply max_le (Nat.cast_nonneg _)
  have cmp := (point _ ip il).trans rawTop
  unfold raw ratio at cmp
  rw [div_mul_eq_mul_div] at cmp
  simpa only [unit_eq] using cmp


def CriticalHeight (b : Band) (a k h : ℕ) : Prop :=
  0 < k ∧ k ≤ 80 ∧
    (k = 1 ∨ 0 ≤ linear b a - quadratic b a * (2*(k:ℚ)-1)) ∧
    (k = 80 ∨ linear b a - quadratic b a * (2*(k:ℚ)+1) ≤ 0) ∧
    max 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ)) * b.curveUnit k ≤ h

instance (b : Band) (a k h : ℕ) : Decidable (CriticalHeight b a k h) := by
  unfold CriticalHeight
  infer_instance

def CriticalTable (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ) : Prop :=
  ∀ i : Fin s.count, CriticalHeight b (x.degreeRate i) (ks.getD i 0) (x.heightRate i)

instance (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ) :
    Decidable (CriticalTable b x s ks) := by
  unfold CriticalTable
  infer_instance

theorem height_from_table (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ)
    (h : CriticalTable b x s ks) (i : Fin s.count) :
    heightBound b (x.degreeRate i) ≤ (x.heightRate i : ℚ) := by
  obtain ⟨lo, hi, left, right, top⟩ := h i
  exact height_from_critical _ _ _ _ lo hi left right top

end
end Lower6960.Stock6971Main.Pricing
end Z6969Source0690

namespace Lower6960.Stock6971Main
noncomputable section
open K1 (p)
open P1_7_4 (dotQ)

/-- First two conjuncts of `Pricing.Valid.rates`, decided once for all stages
(the shared `seedLimit` is then evaluated a single time). -/
def RatesAB (x : Pricing) (s : Plan) : Prop :=
  ∀ i : Fin s.count, ((p+1 : ℕ) : ℚ)/81 ≤ (x.degreeRate i.val : ℚ) ∧
      min s.seedLimit (dotQ (s.cutWeight 0 i.val) (s.history i.val)) ≤ (x.degreeRate i.val : ℚ)

instance (x : Pricing) (s : Plan) : Decidable (RatesAB x s) := by unfold RatesAB; infer_instance

end

end Lower6960.Stock6971Main

end Merged_CP_MidJoinStockFast
