import ProximityPrize.SubmissionLower.Jet88Price
import ProximityPrize.SubmissionLower.JetSlopeVolume

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

open Research6966 _root_.Research6966.NonlinearMarkRows _root_.Research6966.NonlinearMarkDegrees
open K1_14 (Equation Jet FX atX)
open K1 (K I p node)
open scoped Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 7000

open Finset

/-- A representative on the cylinder after clearing the derivative denominator. -/
def slopeShape (A B H : Equation) (j g v : ℕ) : Prop :=
  ∃ L ∈ box FX j g v, cylinder A B ∣ plane H - (2 * plane A)^j * L

theorem countSlope {r u d agreement g v j:ℕ} (rp:1≤r) (up:0<u) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B)
    (prime:Prime (cylinder A B)) (an:A≠0) (nonzero:H≠0) (shape : slopeShape A B H j g v)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 2→FX) (received:I→K)
    (original:∀ x∈W,x=monomialPoint (pts 1 r u)
      (node88 (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (surface:∀ x∈W,evaluate (params x) (atX (words x)) H=0)
    (enough:∀ x∈W,agreement≤(univ.filter (fun i=> (words x).eval (K1.node i)=received i)).card) :
    (W.card:ℚ) ≤ ((rateSlope r u g v j:ℕ):ℚ) * price (Fintype.card I) d agreement ^ 2 := by
  classical
  let R:=price (Fintype.card I) d agreement
  have apos : (0:ℚ)<agreement:=by exact_mod_cast dp.trans gap
  have one : 1≤R := by
    change 1≤(Fintype.card I:ℚ)*(d+1)/agreement
    rw [le_div_iff₀ apos,one_mul]
    exact_mod_cast (show agreement≤Fintype.card I*(d+1) from
      possible.trans (Nat.le_mul_of_pos_right _ (by omega)))
  rcases W.eq_empty_or_nonempty with empty|⟨x₀,h₀⟩
  · rw [empty,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨L,bL,C,hC⟩ := shape
  have ndvd : ¬ cylinder A B ∣ L := by
    intro dvd
    apply cylinder_ndvd (B:=B) an nonzero
    rw [sub_eq_iff_eq_add.mp hC]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right dvd _)
  let J := cut (cylinder A B) L
  let M := pack FX r u
  let D := J.comap M
  have actual (x) (hx:x∈W) : node88 (params x) (atX (words x))∈zeroLocus FX J := by
    apply mem_zeroLocus_iff_le_ker_aeval.mpr
    have zero : MvPolynomial.eval (node88 (params x) (atX (words x))) (cylinder A B) = 0 := by
      have dx:Differential.deriv (atX (words x))=atX (words x).derivative := by
        rw [atX,GenericPhysicalCentre.physical_poly]
        simp [atX,K1_14.liftPoly]
      rw [cylinder,map_sub,map_mul,plane_eval,plane_eval,zz,eval_X]
      exact sub_eq_zero.mpr (by change evaluate _ _ A * Differential.deriv (atX (words x)) = _; rw [dx];exact law x hx)
    apply sup_le
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact RingHom.mem_ker.mpr zero
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply RingHom.mem_ker.mpr
      change MvPolynomial.eval (node88 (params x) (atX (words x))) L = 0
      have h2 : (2 : FX) ≠ 0 := by
        intro h
        have := (CharP.cast_eq_zero_iff FX p 2).mp h
        have := Nat.le_of_dvd (by decide) this
        change p ≤ 2 at this
        norm_num [p] at this
      have he := congrArg (MvPolynomial.eval (node88 (params x) (atX (words x)))) hC
      rw [map_sub, map_mul, map_pow, map_mul, map_ofNat, plane_eval, plane_eval,
          map_mul, zero, zero_mul, surface x hx, zero_sub, neg_eq_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (mul_ne_zero h2 (regular x hx)))
  have sumBound : (∑ Q∈D.minimalPrimesFinset,affineDegree Q)≤((rateSlope r u g v j:ℕ):ℚ) :=
    chargesSlope prime ndvd rp up (cylinder_cap ay byDeg az bz) bL
  have tests:=supplies_tests rp dp gap tame A B ay byDeg az bz W words params received
    original distinct degree fixed law regular enough
  apply card_le_mul_pow_of_forall_mem_zeroLocus D.minimalPrimesFinset
    (fun Q hQ=>(clean prime ndvd rp up Q hQ).1.le)
    sumBound one W
  · intro x hx
    have on : x∈zeroLocus FX D := by
      intro f hf
      rw [original x hx,aeval_monomialPoint]
      exact actual x hx (M f) hf
    obtain ⟨Q,hQ,yes⟩:=exists_retainedMinimalPrime_of_mem_zeroLocus D 1 x on (by simp)
    exact ⟨Q,Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,yes⟩
  · intro Q hQ
    have : Q.IsPrime := (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime
    rw [K1_11.ncard_inter_filter]
    exact AdaptiveIncidence.prime_count W one tests Q _ (filter_subset _ _)
      (fun x hx=>(mem_filter.mp hx).2)

end Research6969.Jet88


noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

open K1 (K I node p)
open K1_14 (FX L Jet Equation atX liftPoly seedEmbedding graphEval jetAt)
open K1_14_3 (Surface ProjectedProduct SeedField)
open Research6966
open _root_.Research6966.PadeNativeQuotient (Native)
open _root_.Research6966.NativeGraphExceptional (den rhs)
open _root_.Research6966.NonlinearMarkRows (evaluate)
open _root_.Research6966.NonlinearMarkDegrees (cap)
open Research6969.NativeSurfaceCount (label label_fixed)
open Finset Polynomial
open scoped Classical BigOperators Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000


private theorem slope_total_cap {u:ℕ} {Q:Equation} (caps:∀ i,(Q.coeff i).totalDegree≤u) :
    cap (fun _=>1) u Q := by
  intro i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  have d: m.degree≤u := (MvPolynomial.le_totalDegree hm).trans (caps i)
  simpa [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using d

/-- Price regular words on any nonzero ordinate equation over the native seeds. -/
theorem regular_slope {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d U V j g:ℕ}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ) {H:Equation} (hn:H≠0)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:0<U)
    (hU:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (hV : slopeShape (den N) (rhs N) H j g V)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (ode:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (on:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) H=0)
    (regular:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0) :
    (T.card:ℚ) ≤ ((rateSlope (G.graphDegree-1) U g V j:ℕ):ℚ)*price (Fintype.card I) d agreement^2 := by
  classical
  let r:=G.graphDegree-1
  have rp:1≤r:=by dsimp [r];omega
  have li : Function.Injective M.label := fun x y same=>sub_left_injective (b:=M.shift) same
  let encode (z:K):Coordinates r U:=MvPolynomial.monomialPoint
    (pts 1 r U) (node88 (label (M.label z)) (atX (F.scalar z)))
  have inject : Function.Injective encode := by
    intro z y same
    have eq:=MvPolynomial.monomialPoint_injective (fun i=>single_mem rp up i)
      (show encode z=encode y from same)
    exact li (seedEmbedding.injective (congrFun eq (some (some 0))))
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
  have pr : Prime N.poly := by
    let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
    let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
    letI : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
    exact (NativeWitnessBank.irreducible N gp).prime
  have counted:=Jet88.countSlope rp up dp gap possible tame (den N) (rhs N) H dy
    (ny.trans (by dsimp [r];omega)) (slope_total_cap (hU 1)) (slope_total_cap (fun i=>by
      simpa [rhs,Polynomial.coeff_neg] using hU 0 i))
      (cylinder_prime (NativeGraphMarks.slope_degree N gp) pr)
      (NativeGraphExceptional.den_ne N gp) hn hV
    W (fun x=>F.scalar (back x)) (fun x=>label (M.label (back x))) M.word
    (fun _ hx=>(membership hx).2.symm) (by
      intro x hx y hy eq
      have same:=F.distinct (fam hx) (fam hy) eq
      exact (membership hx).2.symm.trans ((congrArg encode same).trans (membership hy).2))
    (fun _ hx=>hdeg hx) (fun _ _=>label_fixed _)
    (fun _ hx=>ode _ ((membership hx).1)) (fun _ hx=>regular _ (membership hx).1)
    (fun _ hx=>on _ ((membership hx).1)) (by
      intro x hx
      let mark:=F.mark _ (fam hx)
      refine mark.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mark.scalar_hits i hi⟩)
  rwa [show W.card=T.card from card_image_of_injective _ inject] at counted

theorem price_slope {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d U V j g:ℕ}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ) {H:Equation} (hn:H≠0)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:0<U)
    (hU:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (hV : slopeShape (den N) (rhs N) H j g V) (small:(2*G.graphDegree-1)*U<p)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (ode:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (on:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) H=0) :
    (T.card:ℚ) ≤ ((2*G.graphDegree-1)*((p+1)*U):ℕ)+
      ((rateSlope (G.graphDegree-1) U g V j:ℕ):ℚ)*price (Fintype.card I) d agreement^2 := by
  classical
  let ev (z:K):=evaluate (label (M.label z)) (atX (F.scalar z))
  let bad:=T.filter (fun z=>ev z (den N)=0)
  let good:=T\bad
  have goodsub:good⊆T:=sdiff_subset
  have ordinary z (hz:z∈good) : ev z (den N)≠0 :=
    fun zero=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨goodsub hz,zero⟩)
  have li : Function.Injective M.label := fun x y same=>sub_left_injective (b:=M.shift) same
  have badcap:=NativeGraphExceptional.singular_count N gp (fun _=>U)
    (fun j i z=>(MvPolynomial.degreeOf_le_totalDegree ..).trans (hU j i)) small bad _ li.injOn
    (fun z=>atX (F.scalar z)) (fun z h=>(mem_filter.mp h).2) (by
      intro z hz
      have eq:=ode z (mem_filter.mp hz).1
      rw [(mem_filter.mp hz).2,zero_mul] at eq
      exact eq.symm)
  have counted:=regular_slope F (goodsub.trans sub) hn N gp nonlinear up hU hV physical dp gap possible tame
    (fun z hz=>ode z (goodsub hz)) (fun z hz=>on z (goodsub hz)) ordinary
  have total:good.card+bad.card=T.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [←total,Nat.cast_add,add_comm (good.card:ℚ)]
  have singular : bad.card≤(2*G.graphDegree-1)*((p+1)*U) := by
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_comm U] using badcap
  exact add_le_add (by exact_mod_cast singular) counted


end Research6969.Jet88
