import ProximityPrize.SubmissionLower.FrontBranch3

/-!
Rank and puncturing at 179633 agreements.

Based on our Port79_15 and the generic syndrome, saturation, column,
graph and contact lemmas of SinatrasC and earlier contributors to the
public 69.78 lower proof (26c6d073d738677eb8e5153916914e9453bd6ffc).
This module uses the compact FrontBranch3 import chain. The rank and
height calculations follow r2wholek01, PROOF §§4–6, with separate
interpolation widths for the nine ordered seed degrees.

The (1,1) case needs height 24281 after division by the fixed locator.
For the other eight shapes the original height suffices. The smallest
surplus is 550. Each Y derivative lowers both the surface degree bound
and the Taylor cut bound. We sum the five resulting fees and charge
abnormal slopes only once. All marks keep their actual supports.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Part15
noncomputable section
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators
export P0 (K I Words node p blockLength k Frac Bivar TypeAtMostOne coefficientBlocks
  extendSeed IsCommonGCD atSlope seed liftX twist amplitudeDegree sixNorm columnRank
  threeU threeV sameDirection relationOn)

abbrev agreement:ℕ:=179633
abbrev t:ℕ:=82511
/-- Hankel row count, equal to agreement minus the code dimension. -/
abbrev L:ℕ:=48561
abbrev heightCap:ℕ:=33949
abbrev rankFee:ℕ:=72335352742478
abbrev tariff:ℕ:=164879641928663100
abbrev scalarCap:ℕ:=274878345084460474

section
open Polynomial Matrix
abbrev BadMarkAt:=P1.BadMarkAt
abbrev BadMark:=BadMarkAt agreement
def BadFamily (u:Words) (Γ:Finset K):Prop:=
  ∀ γ ∈ Γ,Nonempty (BadMark u γ)
def ordinary (u:Words):=hankel node (u 0) (u 1) L t
def twoBlock (u:Words):=stacked p node (u 0) (u 1) L t
def firstRank (u:Words):=GenericLayer.genericRank (ordinary u)
def stackRank (u:Words):=GenericLayer.genericRank (twoBlock u)
def nullity (u:Words):=GenericLayer.genericNullity (twoBlock u)
def Normal (u:Words) (γ:K):Prop:=
  ((twoBlock u).map (evalRingHom γ)).rank = stackRank u
def normalSlopes (u:Words) (Γ:Finset K):Finset K:=by
  classical exact Γ.filter (Normal u)
def abnormalSlopes (u:Words) (Γ:Finset K):Finset K:=by
  classical exact Γ.filter (fun γ => ¬ Normal u γ)
def HomogeneousPrincipal (u:Words):Prop:=
  ∃ (a:ℕ) (g: (Polynomial Frac)),g ≠ 0 ∧ g.natDegree ≤ a ∧ a ≤ t ∧
    ∀ P: (Polynomial Frac),P.natDegree ≤ t →
      (((twoBlock u).map (algebraMap (Polynomial K) Frac)).mulVec (fun i => P.coeff i.val) = 0 ↔
        ∃ Q: (Polynomial Frac),Q.natDegree ≤ t - a ∧ P = g * Q)
def FrontRemainder (u:Words):Prop:=2 ≤ nullity u ∧ firstRank u = L

structure TwoActive (u:Words) where
  a:ℕ
  b:ℕ
  c:ℕ
  ab:a ≤ b
  active:b ≤ t
  inactive:t < c
  top:c ≤ k
  degreeSum:a + b + c = 2 * k + 2
  nullitySum:nullity u + a + b = 2 * (t + 1)
  level:Strata.HasLevelHilbertFunction
    (fun s j => algebraMap (Polynomial K) Frac (Principal.parameterSyndromes p node (u 0) (u 1) s j))
    k a b c

def TwoActive.height {u:Words} (T:TwoActive u):= (k + 1) - T.c
abbrev Relation {u:Words} (T:TwoActive u):=
  Strata.PolynomialRelationCertificate p node (u 0) (u 1) k T.height
def leftU {u:Words} {T:TwoActive u} (R:Relation T):Bivar:=
  Principal.assemble (fun j => R.coefficients (0,j))
def leftV {u:Words} {T:TwoActive u} (R:Relation T):Bivar:=
  Principal.assemble (fun j => R.coefficients (1,j))
def fixedNodes {u:Words} {T:TwoActive u} (R:Relation T):Finset I:=by
  classical
  exact Finset.univ.filter fun i =>
    (leftU R).eval (C (node i)) = 0 ∧ (leftV R).eval (C (node i)) = 0

/-- A common factor of strictly larger degree than the fixed locator.
This test also covers any extra fixed factor. -/
def MovingGCD {u:Words} {T:TwoActive u} (R:Relation T):Prop:=
  ∃ G: (Polynomial Frac),G ≠ 0 ∧ G ∣ extendSeed (leftU R) ∧
    G ∣ extendSeed (leftV R) ∧ (fixedNodes R).card < G.natDegree

structure SaturatedAt {u:Words} {T:TwoActive u} (R:Relation T)
    {γ:K} (M:BadMark u γ):Prop where
  U_ne:atSlope (leftU R) γ ≠ 0
  V_ne:atSlope (leftV R) γ ≠ 0
  degree_eq:max (atSlope (leftU R) γ).natDegree (atSlope (leftV R) γ).natDegree =
    T.height
  gcd_errors: ∃ errors:Finset I,
    (∀ i ∈ errors,M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i) ∧
    IsCommonGCD (locator node errors) (atSlope (leftU R) γ) (atSlope (leftV R) γ)
  fixed_errors: ∀ i ∈ fixedNodes R,M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i
def NormalSaturation {u:Words} {T:TwoActive u} (R:Relation T):Prop:=
  ∀ γ,Normal u γ → ∀ M:BadMark u γ,SaturatedAt R M

structure Reduction (u:Words) (T:TwoActive u) (R:Relation T) where
  U:Bivar
  V:Bivar
  output:Bivar
  height:ℕ
  height_eq:height + (fixedNodes R).card = T.height
  max_degree:max U.natDegree V.natDegree = height
  U_ne:U ≠ 0
  V_ne:V ≠ 0
  coprime:IsCoprime (extendSeed U) (extendSeed V)
  U_factor:leftU R = liftX (locator node (fixedNodes R)) * U
  V_factor:leftV R = liftX (locator node (fixedNodes R)) * V
  output_factor:R.output = liftX (locator node (fixedNodes R)) * output
  output_degree:output.degree < (k + height:ℕ)
  deleted_error: ∀ γ,Normal u γ → ∀ M:BadMark u γ,∀ i ∈ fixedNodes R,
    M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i

structure RankThree (u:Words) (T:TwoActive u) (R:Relation T)
    (D:Reduction u T R) where
  rank_eq:columnRank D.U D.V = 3
  α:Fin 2 → (Polynomial K)
  β:Fin 2 → (Polynomial K)
  a: (Polynomial K)
  b: (Polynomial K)
  a_ne:a ≠ 0
  b_ne:b ≠ 0
  α_primitive:IsCoprime (α 0) (α 1)
  β_primitive:IsCoprime (β 0) (β 1)
  first_degree:a.natDegree + amplitudeDegree (β 0) (β 1) ≤ D.height
  second_degree:b.natDegree + amplitudeDegree (α 0) (α 1) ≤ D.height
  same_direction:sameDirection D.U D.V (threeU a β) (threeV b α)
  output:Bivar
  output_degree:output.degree < (k + D.height:ℕ)
  nodes:relationOn u (fixedNodes R) (threeU a β) (threeV b α) output
def Parallel {u T R D} (B:RankThree u T R D):Prop:=
  B.α = B.β
def Nonparallel {u T R D} (B:RankThree u T R D):Prop:=
  B.α 0 * B.β 1 - B.α 1 * B.β 0 ≠ 0

/- The rank exception bound is only used once two levels are active. -/
theorem bad_slope (u:Words) (γ:K)
    (hγ:Nonempty (BadMark u γ)) :
    Principal.BadSlope node (u 0) (u 1) k agreement γ:=by
  obtain ⟨M⟩:=hγ
  exact ⟨M.support,M.agreement,⟨M.decoder,M.degree,M.hits⟩,M.nonjoint⟩

theorem bad_mark (u:Words) (Γ:Finset K) (hΓ:BadFamily u Γ) (γ:K) (hγ:γ ∈ Γ) :
    Nonempty (BadMark u γ):=
  hΓ γ hγ

theorem firstRank_le (u:Words):firstRank u ≤ L:=by
  simpa only [firstRank,GenericLayer.genericRank,Fintype.card_fin] using
    Matrix.rank_le_card_height ((ordinary u).map (algebraMap (Polynomial K) Frac))

theorem actual_stackRank (u:Words):stackRank u = t + 1 - nullity u:=by
  have h:=GenericLayer.rank_add_nullity (twoBlock u)
  simp only [Fintype.card_fin] at h
  change stackRank u + nullity u = t + 1 at h
  omega

theorem relation_height_balance {u:Words} (T:TwoActive u) :
    L + T.height + nullity u = t + 1:=by
  exact Strata.relation_degree_nullity_balance k L t (nullity u) T.a T.b T.c
    (by decide) T.top T.degreeSum (by have:=T.nullitySum; omega)

theorem relation_height_le {u:Words} (hu:FrontRemainder u) (T:TwoActive u) :
    T.height ≤ heightCap:=by
  have h:=relation_height_balance T
  have hr:=hu.1
  change 48561 + T.height + nullity u = 82512 at h
  change T.height ≤ 33949
  omega
def relation_of_two_active {u:Words} (hu:FrontRemainder u) (T:TwoActive u) :
    Relation T:=by
  have hline:=Strata.generic_relation_line_of_level p node (u 0) (u 1)
    k T.a T.b T.c T.top T.degreeSum T.ab (T.active.trans_lt T.inactive)
    ((show 1 ≤ t by decide).trans_lt T.inactive) T.level
  have hH:=relation_height_le hu T
  apply Strata.polynomialRelationCertificate_of_nullity_one p (by decide)
    node (u 0) (u 1) node.injective Native.native_domain_fixed
    k k T.height (by rw [IRSProfile.card_index]; decide)
    (hH.trans (by decide)) _ hline
  rw [Sol1.C64.native_field_card]
  exact (Nat.mul_le_mul_right p (show 2 * T.height + 2 ≤ 2 * heightCap + 2 by omega)).trans_lt
    (by decide)

theorem rank_fee_exact:L + p * heightCap = rankFee:=by decide

theorem rank_exceptions (u:Words) (hu:FrontRemainder u) (Γ:Finset K) :
    (abnormalSlopes u Γ).card ≤ rankFee:=by
  classical
  have h:=Strata.two_block_rank_exception_count p node (u 0) (u 1) L t (nullity u)
    (actual_stackRank u) hu.2 (abnormalSlopes u Γ) (fun γ hγ => by
      rw [← actual_stackRank u]
      exact (Finset.mem_filter.mp hγ).2)
  have hs:t + 1 - nullity u - L ≤ heightCap:=by
    have hr:=hu.1
    change 82512 - nullity u - 48561 ≤ 33949
    omega
  exact h.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left p hs) L).trans_eq rank_fee_exact)
open P0 (type_one_bad_count_of_syndromes)

theorem type_one_count (u:Words) (htype:TypeAtMostOne u)
    (Γ:Finset K) (hΓ:BadFamily u Γ):Γ.card ≤ 1:=by
  have hk:k ≤ Fintype.card I:=by rw [IRSProfile.card_index]; decide
  exact type_one_bad_count_of_syndromes node (u 0) (u 1) node.injective
    k agreement p hk (by decide) htype Γ (fun γ hγ => bad_slope u γ (hΓ γ hγ))

theorem deficient_count (u:Words) (Γ:Finset K) (hrank:firstRank u < L)
    (hΓ:BadFamily u Γ):Γ.card ≤ 310704:=by
  have h:=K1_3.deficient_hankel_count node (u 0) (u 1) node.injective
    k L t (firstRank u) (by rw [IRSProfile.card_index]; decide) hrank rfl Γ
    (fun γ hγ => bad_slope u γ (hΓ γ hγ))
  rw [IRSProfile.card_index] at h
  exact h.trans (Nat.add_le_add_left (Nat.le_of_lt_succ hrank) blockLength)

theorem principal_count (u:Words) (Γ:Finset K) (hprincipal:HomogeneousPrincipal u)
    (hΓ:BadFamily u Γ):Γ.card ≤ 734358625665615:=by
  obtain ⟨a,g,hg,hga,ha,hkernel⟩:=hprincipal
  have hsum:a + (t - a) = t:=by omega
  let φ:=algebraMap (Polynomial K) Frac
  have hcertificate:Principal.PrincipalAt
      (fun b j => φ (Principal.parameterSyndromes p node (u 0) (u 1) b j)) k a (t - a):=by
    refine { generator:=g,nonzero:=hg,degree_bound:=hga,kernel_eq:= ?_ }
    intro f
    rw [hsum,Principal.recurrence_kernel_iff_matrix,Principal.recurrenceMatrix_parameter]
    change (f.natDegree ≤ t ∧ ((twoBlock u).map φ).mulVec (fun i => f.coeff i.val) = 0) ↔
      ∃ Q: (Polynomial Frac),Q.natDegree ≤ t - a ∧ f = g * Q
    constructor
    · rintro ⟨hf,hker⟩
      exact (hkernel f hf).mp hker
    · rintro ⟨Q,hQ,rfl⟩
      have hdegree: (g * Q).natDegree ≤ t:=
        natDegree_mul_le.trans ((Nat.add_le_add hga hQ).trans_eq hsum)
      exact ⟨hdegree,(hkernel _ hdegree).mpr ⟨Q,hQ,rfl⟩⟩
  have h:=Principal.generic_principal_bad_count_coarse φ
    (IsFractionRing.injective (Polynomial K) Frac) p (by decide) node node.injective
    Native.native_domain_fixed (u 0) (u 1) k k a (t - a)
    (by rw [IRSProfile.card_index]; decide)
    (hsum.trans_lt (show t < k by decide)) hcertificate Γ (fun γ hγ => by
      rw [hsum]
      exact bad_slope u γ (hΓ γ hγ))
  rw [IRSProfile.card_index] at h
  exact h.trans ((Nat.mul_le_mul_left p (Nat.add_le_add_left ha blockLength)).trans (by decide))
open P0 (nativeMoments independent_nativeMoments)
open K1_1

private theorem locator_matrix (u:Words) :
    Principal.recurrenceMatrix (nativeMoments u) k t =
      (twoBlock u).map (algebraMap (Polynomial K) Frac):=
  Principal.recurrenceMatrix_parameter (algebraMap (Polynomial K) Frac)
    p node (u 0) (u 1) k t

private theorem locator_nullity (u:Words) :
    sliceDim (nativeMoments u) k (t + 1) = nullity u:=by
  rw [sliceDim_succ (nativeMoments u) k t,locator_matrix]
  rfl

private theorem principal_of_one_active (u:Words) (a:ℕ) (ha:a ≤ t)
    (hone:sliceDim (nativeMoments u) k (a+1) = 1)
    (hnull:nullity u = (t + 1)-a):HomogeneousPrincipal u:=by
  have hpos:0 < sliceDim (nativeMoments u) k (a+1):=by omega
  have hdim:sliceDim (nativeMoments u) k (t + 1) = (t-a)+1:=by
    rw [locator_nullity]
    omega
  obtain ⟨g,hg,hdeg,hfac⟩:=principal_of_slice (nativeMoments u) k a t
    ha (by decide) hpos hdim
  refine ⟨a,g,hg,hdeg,ha,fun P hP => ?_⟩
  rw [← locator_matrix]
  exact hfac P hP

theorem two_active_of_positive (u:Words) (hpos:0 < nullity u)
    (hind: ¬ TypeAtMostOne u) (hnp: ¬ HomogeneousPrincipal u):Nonempty (TwoActive u):=by
  obtain ⟨a,b,c,hab,hbc,hc,hsum,hdim⟩:=level_profile
    (nativeMoments u) k (independent_nativeMoments u hind)
  have hloc:=hdim (t + 1) (by decide)
  rw [locator_nullity] at hloc
  have hthree:3 * t < 2 * k + 2:=by decide
  have hinactive:t < c:=by omega
  have ha:a ≤ t:=by omega
  have hb:b ≤ t:=by
    by_contra hb
    have hsmall:=hdim (a+1) (by omega)
    exact hnp (principal_of_one_active u a ha (by omega) (by omega))
  refine ⟨⟨a,b,c,hab,hb,hinactive,hc,hsum,by omega,?_⟩⟩
  exact level_of_profile _ _ _ _ _ hdim

theorem two_active_nullity {u:Words} (T:TwoActive u):2 ≤ nullity u:=by
  have:=T.ab
  have:=T.active
  have:=T.nullitySum
  omega
open P1 (excludes_full_rank)

private theorem bad_excludes_full_rank (u:Words) (γ:K) (M:BadMark u γ) :
    ((twoBlock u).map (evalRingHom γ)).rank ≠ t + 1:=by
  classical
  let S:=Finset.univ \ M.support
  have hs:S.card ≤ t:=by
    dsimp [S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,IRSProfile.card_index]
    have:=M.agreement
    change 179633 ≤ _ at this
    change 262144 - _ ≤ 82511
    omega
  exact excludes_full_rank p node node.injective Native.native_domain_fixed (u 0) (u 1) γ k L t
    (by rw [IRSProfile.card_index]; decide) M.decoder M.degree S hs
    (fun i hi => (M.hits i (by simpa [S] using hi)).symm)

theorem full_column_count (u:Words) (Γ:Finset K) (hfirst:firstRank u = L)
    (hz:nullity u = 0) (hΓ:BadFamily u Γ):Γ.card ≤ 72339614155344:=by
  have hr:=actual_stackRank u
  rw [hz] at hr
  apply (Strata.two_block_rank_exception_count p node (u 0) (u 1) L t 0 hr hfirst Γ ?_).trans_eq
  · decide
  · intro γ hγ
    obtain ⟨M⟩:=bad_mark u Γ hΓ γ hγ
    exact bad_excludes_full_rank u γ M

theorem shortened_guards {u T R} (D:Reduction u T R) (hu:FrontRemainder u) :
    k + 3 * D.height ≤ blockLength - (fixedNodes R).card ∧
    k + D.height ≤ agreement ∧ D.height < p - 1:=by
  have hb:=relation_height_le hu T
  have he:=D.height_eq
  change T.height ≤ 33949 at hb
  change 131072 + 3 * D.height ≤ 262144 - _ ∧ 131072 + D.height ≤ 179633 ∧ D.height < 0x7f000000
  omega

theorem mem_normalSlopes {u:Words} {Γ:Finset K} {γ:K} :
    γ ∈ normalSlopes u Γ ↔ γ ∈ Γ ∧ Normal u γ:=by
  classical exact Finset.mem_filter

theorem normal_badFamily {u:Words} {Γ:Finset K} (hΓ:BadFamily u Γ) :
    BadFamily u (normalSlopes u Γ):=
  fun γ hγ => hΓ γ (mem_normalSlopes.mp hγ).1

theorem normal_on_normalSlopes {u:Words} {Γ:Finset K} :
    ∀ γ ∈ normalSlopes u Γ,Normal u γ:=
  fun _ hγ => (mem_normalSlopes.mp hγ).2

theorem add_rank_exceptions (u:Words) (hu:FrontRemainder u) (Γ:Finset K)
    (b:ℕ) (hb: (normalSlopes u Γ).card ≤ b) :
    Γ.card ≤ b + rankFee:=by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s:=Γ) (p:=Normal u)]
  exact Nat.add_le_add hb (rank_exceptions u hu Γ)
end

/- Saturation by the actual error set, for every decoder on a normal label. -/
section
open Polynomial Matrix
open P1_1 (eval_atSlope commonGCD_of_roots)

private theorem twoBlock_atSlope (u:Words) (γ:K) :
    ((twoBlock u).map (evalRingHom γ)) =
      Strata.conjugateHankel (Strata.twoConjugations (frobenius K p))
        node (fun i => u 0 i + γ * u 1 i) L t:=by
  rw [twoBlock,Strata.stacked_eq_frobeniusStacked,Strata.frobeniusStacked_eval]
  have h: (fun b:Fin 2 => iterateFrobenius K p b.val) =
      Strata.twoConjugations (frobenius K p):=by
    funext b
    fin_cases b
    · exact iterateFrobenius_zero K p
    · exact iterateFrobenius_one K p
  rw [h]

private theorem rank_at_normal {u:Words} (T:TwoActive u) {γ:K} (hγ:Normal u γ) :
    ((twoBlock u).map (evalRingHom γ)).rank = L + T.height:=by
  change _ = stackRank u at hγ
  rw [hγ,actual_stackRank]
  have h:=relation_height_balance T
  omega

private theorem error_rank {u:Words} {γ:K} (M:BadMark u γ)
    (E:Finset I) (hE:E.card ≤ t)
    (hEagree: ∀ i ∉ E,u 0 i + γ * u 1 i = M.decoder.eval (node i)) :
    ((twoBlock u).map (evalRingHom γ)).rank =
      (Strata.errorTwoMatrix (frobenius K p) (fun i:E => node i.val)
        (fun i:E => u 0 i.val + γ * u 1 i.val - M.decoder.eval (node i.val)) L).rank:=by
  have hfix: ∀ b i,Strata.twoConjugations (frobenius K p) b (node i) = node i:=by
    intro b i
    fin_cases b <;> simp [Strata.twoConjugations,frobenius_def,Native.native_domain_fixed]
  have h:=Strata.conjugateHankel_error_rank
    (Strata.twoConjugations (frobenius K p)) node (fun i => u 0 i + γ * u 1 i)
    IRSProfile.domain.injective hfix M.decoder k L t M.degree
    (by rw [IRSProfile.card_index]; decide) E (hE.trans (Nat.le_succ t)) hEagree
  rw [Strata.conjugateErrors_two] at h
  rw [twoBlock_atSlope]
  exact h

/-- The roots of the specialized common divisor lie among the errors
for every supplied mark on a normal label. -/
theorem normal_saturation {u:Words} (hfront:FrontRemainder u) (T:TwoActive u)
    (R:Relation T):NormalSaturation R:=by
  classical
  intro γ hγ M
  let U:=atSlope (leftU R) γ
  let V:=atSlope (leftV R) γ
  let E:Finset I:=Finset.univ.filter (fun i => M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i)
  let e:E → K:=fun i => u 0 i.val + γ * u 1 i.val - M.decoder.eval (node i.val)
  let x:E → K:=fun i => node i.val
  have hEagree (i:I) (hi:i ∉ E):u 0 i + γ * u 1 i = M.decoder.eval (node i):=by
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm h⟩)
  have hEcard:E.card ≤ t:=by
    have hsub:E ⊆ Finset.univ \ M.support:=by
      intro i hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hs => ?_⟩
      exact (Finset.mem_filter.mp hi).2 (M.hits i hs)
    have h:=Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      IRSProfile.card_index] at h
    exact h.trans (Nat.sub_le_sub_left M.agreement blockLength)
  have hheight:T.height ≤ heightCap:=relation_height_le hfront T
  have hH:T.height < L:=hheight.trans_lt (by change 33949 < 48561; decide)
  have hfit:k + T.height ≤ M.support.card:=
    have hcap:k + heightCap ≤ agreement:=by
      change 165021 ≤ 179633
      decide
    ((Nat.add_le_add_left hheight k).trans hcap).trans M.agreement
  have hfix (i:I):frobenius K p (node i) = node i:=Native.native_domain_fixed i
  obtain ⟨hpair,hrel⟩:=
    Strata.certificate_specializes p node (u 0) (u 1) k T.height R γ
  have hUle:U.natDegree ≤ T.height:=hrel.degree_U
  have hVle:V.natDegree ≤ T.height:=hrel.degree_V
  have hx:Function.Injective x:=IRSProfile.domain.injective.comp Subtype.val_injective
  have he (i:E):e i ≠ 0:=
    sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp i.property).2)
  have herror (i:E):U.eval (x i) * e i + V.eval (x i) * frobenius K p (e i) = 0:=
    Strata.certificate_error_identity p node (u 0) (u 1) IRSProfile.domain.injective
      Native.native_domain_fixed k T.height R γ M.support hfit M.decoder M.degree M.hits i.val
  have hrank: (Strata.errorTwoMatrix (frobenius K p) x e L).rank = L + T.height:=
    (error_rank M E hEcard hEagree).symm.trans (rank_at_normal T hγ)
  obtain ⟨hU,hV⟩:=Strata.saturated_coefficients_nonzero (frobenius K p) x e hx U V
    T.height L hUle hVle hpair hH he herror hrank
  let G:=GCDMonoid.gcd U V
  let C₀:= (Finset.univ:Finset E).filter (fun i => G.eval (x i) = 0)
  let S:=C₀.image (fun i:E => i.val)
  obtain ⟨hC,hsum,_⟩:=Strata.normal_error_three_rank (frobenius K p) x e hx
    (fun i => hfix i.val) U V T.height L hUle hVle hpair hH he herror hrank
  have hmax:max U.natDegree V.natDegree = T.height:=by
    obtain ⟨hle,hred⟩:=Strata.gcd_reduction_degrees U V hU hV
    change max (U / G).natDegree (V / G).natDegree + G.natDegree = T.height at hsum
    change G.natDegree ≤ max U.natDegree V.natDegree at hle
    change max (U / G).natDegree (V / G).natDegree =
      max U.natDegree V.natDegree - G.natDegree at hred
    omega
  have hS_card:S.card = G.natDegree:=
    (Finset.card_image_of_injective C₀ Subtype.val_injective).trans hC
  have hS_error (i:I) (hi:i ∈ S):M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i:=by
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp j.property).2
  have hG:IsCommonGCD (locator node S) U V:=by
    apply commonGCD_of_roots U V hV S _ hS_card
    intro i hi
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hj).2
  refine ⟨hU,hV,hmax,⟨S,hS_error,hG⟩,?_⟩
  intro i hi
  have hzero:= (Finset.mem_filter.mp hi).2
  have hu0:U.eval (node i) = 0:=by
    change (atSlope (leftU R) γ).eval (node i) = 0
    rw [eval_atSlope,hzero.1,eval_zero]
  have hv0:V.eval (node i) = 0:=by
    change (atSlope (leftV R) γ).eval (node i) = 0
    rw [eval_atSlope,hzero.2,eval_zero]
  have hdiv: (Polynomial.X: (Polynomial K)) - C (node i) ∣ locator node S:=
    hG.2.2.2 _ (dvd_iff_isRoot.mpr hu0) (dvd_iff_isRoot.mpr hv0)
  have hroot: (locator node S).eval (node i) = 0:=
    eval_eq_zero_of_dvd_of_eval_eq_zero hdiv (by rw [eval_sub,eval_X,eval_C,sub_self])
  exact hS_error i ((Principal.locator_eval_zero_iff node IRSProfile.domain.injective S i).mp hroot)
end

/- The fixed divisor comes from the actual common roots. Its size also
controls the output after dividing the certificate. -/
section
open Polynomial
open K1_8 (seedInclusion extendSeed_injective lift_locator_dvd
  coprime_after_factor certificate_output_zero)
open P1 (constantsInFrac extend_liftX)

private theorem mem_fixed_iff {u:Words} {T:TwoActive u} (R:Relation T) (i:I) :
    i ∈ fixedNodes R ↔ (leftU R).eval (C (node i)) = 0 ∧ (leftV R).eval (C (node i)) = 0:=by
  classical
  simp [fixedNodes]

theorem fixed_gcd {u:Words} {T:TwoActive u} (R:Relation T)
    (hu:leftU R ≠ 0) (hm: ¬ MovingGCD R) :
    IsCommonGCD (extendSeed (liftX (locator node (fixedNodes R))))
      (extendSeed (leftU R)) (extendSeed (leftV R)):=by
  classical
  let S:=fixedNodes R
  let Δ:=liftX (locator node S)
  let A:=extendSeed (leftU R)
  let B:=extendSeed (leftV R)
  have hΔ:Δ.Monic:= (locator_monic node S).map Polynomial.C
  have hΔ0:extendSeed Δ ≠ 0:= (hΔ.map seedInclusion).ne_zero
  have hA0:A ≠ 0:=
    fun h => hu (extendSeed_injective (h.trans (Polynomial.map_zero _).symm))
  have hΔA:extendSeed Δ ∣ A:=by
    exact Polynomial.map_dvd seedInclusion
      (lift_locator_dvd S (leftU R) (fun i h => ((mem_fixed_iff R i).mp h).1))
  have hΔB:extendSeed Δ ∣ B:=by
    exact Polynomial.map_dvd seedInclusion
      (lift_locator_dvd S (leftV R) (fun i h => ((mem_fixed_iff R i).mp h).2))
  refine ⟨hΔ0,hΔA,hΔB,?_⟩
  let G:=EuclideanDomain.gcd A B
  have hGA:G ∣ A:=EuclideanDomain.gcd_dvd_left _ _
  have hGB:G ∣ B:=EuclideanDomain.gcd_dvd_right _ _
  have hG:G ≠ 0:=fun hz => hA0 (zero_dvd_iff.mp (hz ▸ hGA))
  have hGd:G.natDegree ≤ S.card:=by
    apply Nat.le_of_not_gt
    exact fun h => hm ⟨G,hG,hGA,hGB,h⟩
  have hΔd: (extendSeed Δ).natDegree = S.card:=by
    rw [extend_liftX,natDegree_map_eq_of_injective constantsInFrac.injective,locator_natDegree]
  have hassoc:=Polynomial.associated_of_dvd_of_natDegree_le
    (show extendSeed Δ ∣ G from EuclideanDomain.dvd_gcd hΔA hΔB) hG
    (hGd.trans_eq hΔd.symm)
  intro H hHA hHB
  exact (EuclideanDomain.dvd_gcd hHA hHB).trans hassoc.dvd'

theorem puncture {u:Words} {T:TwoActive u} (R:Relation T)
    (hs:NormalSaturation R) (hw: ∃ γ,Normal u γ ∧ Nonempty (BadMark u γ))
    (hgcd:IsCommonGCD (extendSeed (liftX (locator node (fixedNodes R))))
      (extendSeed (leftU R)) (extendSeed (leftV R))):Nonempty (Reduction u T R):=by
  classical
  obtain ⟨γ,hγ,⟨M⟩⟩:=hw
  have h:=hs γ hγ M
  let B:=fixedNodes R
  let G:=liftX (locator node B)
  have hG:G.Monic:= (locator_monic node B).map Polynomial.C
  have hGd:G.natDegree = B.card:=by
    change ((locator node B).map Polynomial.C).natDegree = _
    rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective,locator_natDegree]
  obtain ⟨U,hU⟩:=lift_locator_dvd B (leftU R)
    (fun i hi => (mem_fixed_iff R i |>.mp hi).1)
  obtain ⟨V,hV⟩:=lift_locator_dvd B (leftV R)
    (fun i hi => (mem_fixed_iff R i |>.mp hi).2)
  obtain ⟨W,hW⟩:=lift_locator_dvd B R.output (fun i hi => by
    have hroot:= (mem_fixed_iff R i).mp hi
    exact certificate_output_zero R i hroot.1 hroot.2)
  have hu:U ≠ 0:=by
    intro hz
    apply h.U_ne
    rw [hU,hz,mul_zero,atSlope,Polynomial.map_zero]
  have hv:V ≠ 0:=by
    intro hz
    apply h.V_ne
    rw [hV,hz,mul_zero,atSlope,Polynomial.map_zero]
  have hdeg:max (leftU R).natDegree (leftV R).natDegree = T.height:=by
    apply le_antisymm (max_le (R.x_degree 0) (R.x_degree 1))
    have hle:max (atSlope (leftU R) γ).natDegree (atSlope (leftV R) γ).natDegree ≤
        max (leftU R).natDegree (leftV R).natDegree:=
      max_le_max Polynomial.natDegree_map_le Polynomial.natDegree_map_le
    exact h.degree_eq.ge.trans hle
  have hdu:=congrArg Polynomial.natDegree hU
  have hdv:=congrArg Polynomial.natDegree hV
  change (leftU R).natDegree = (G * U).natDegree at hdu
  change (leftV R).natDegree = (G * V).natDegree at hdv
  rw [natDegree_mul hG.ne_zero hu,hGd] at hdu
  rw [natDegree_mul hG.ne_zero hv,hGd] at hdv
  let H:=max U.natDegree V.natDegree
  have hH:H + B.card = T.height:=by
    dsimp [H]
    omega
  have hout:W.degree < (k + H:ℕ):=by
    by_cases hzero:W = 0
    · rw [hzero,degree_zero]
      exact WithBot.bot_lt_coe _
    have hRout:R.output ≠ 0:=by rw [hW]; exact mul_ne_zero hG.ne_zero hzero
    have hd:= (natDegree_lt_iff_degree_lt hRout).mpr R.output_degree
    rw [hW] at hd
    change (G * W).natDegree < _ at hd
    rw [natDegree_mul hG.ne_zero hzero,hGd] at hd
    exact (natDegree_lt_iff_degree_lt hzero).mp (by omega)
  have hcop:IsCoprime (extendSeed U) (extendSeed V):=by
    apply coprime_after_factor (extendSeed G) _ _ hgcd.1
      (fun hz => hu (extendSeed_injective (hz.trans (Polynomial.map_zero _).symm)))
    intro Q hqu hqv
    apply hgcd.2.2.2 Q
    · rw [hU,extendSeed,Polynomial.map_mul]
      exact hqu
    · rw [hV,extendSeed,Polynomial.map_mul]
      exact hqv
  exact ⟨⟨U,V,W,H,hH,rfl,hu,hv,hcop,hU,hV,hW,hout,
    fun γ hn M => (hs γ hn M).fixed_errors⟩⟩

theorem mark_disjoint {u:Words} {T:TwoActive u} {R:Relation T} (D:Reduction u T R)
    {γ:K} (hn:Normal u γ) (M:BadMark u γ) :
    Disjoint M.support (fixedNodes R):=by
  apply Finset.disjoint_left.mpr
  intro i hi hfix
  exact D.deleted_error γ hn M i hfix (M.hits i hi)
end

/- Descend the seed scalar via the primitive coefficient vector. This is
needed for the output relation in the rank-three branch. -/
section
open Polynomial
open K1_8 (seedInclusion seedInclusion_injective extendSeed_injective extendSeedHom AmplitudeDirection)
open K1_8 (transfer_at)
open K1_8 (threeU_height threeV_height common_multiplier multiplier_degree_zero seed_scalar_coeff
  descend_scalar proportional_amplitudes rescale_threeU)
open P0_4 (threeU_eq relationOn_eq columnRank_eq)
open P0_4 (sameDirection_eq threeV_eq)

private theorem reduced_scaled_relation {u:Words} {T:TwoActive u} {R:Relation T}
    (D:Reduction u T R) (e: (Polynomial K)) :
    relationOn u (fixedNodes R) (C e * D.U) (C e * D.V) (C e * D.output):=by
  let G:=liftX (locator node (fixedNodes R))
  have hG: ∀ i ∉ fixedNodes R,G.eval (C (node i)) ≠ 0:=by
    intro i hi
    change (K1.liftX (locator node (fixedNodes R))).eval (C (node i)) ≠ 0
    rw [K1_8.eval_liftX,C_ne_zero]
    exact fun hz => hi ((Principal.locator_eval_zero_iff node
      ProximityPrize.Benchmark.IRSProfile.domain.injective _ i).mp hz)
  rw [relationOn_eq]
  exact @transfer_at u K1.p k T.height R (fixedNodes R) G D.U D.V D.output
    hG D.U_factor D.V_factor D.output_factor e

private theorem seed_multiplier {u:Words} {T:TwoActive u} {R:Relation T}
    (D:Reduction u T R) (P Q:Bivar) (hcross:sameDirection D.U D.V P Q)
    (hp:P.natDegree ≤ D.height) (hq:Q.natDegree ≤ D.height) :
    ∃ e: (Polynomial K),P = C e * D.U ∧ Q = C e * D.V:=by
  have hext (F:Bivar): (extendSeedHom F).natDegree = F.natDegree:=
    natDegree_map_eq_of_injective seedInclusion_injective F
  have hne (F:Bivar) (hF:F ≠ 0):extendSeedHom F ≠ 0:=
    fun hz => hF (extendSeed_injective (hz.trans (Polynomial.map_zero _).symm))
  have hxy:extendSeedHom D.U * extendSeedHom Q = extendSeedHom D.V * extendSeedHom P:=by
    have h:=congrArg extendSeedHom hcross
    simpa only [map_mul] using h
  have hcop:IsCoprime (extendSeedHom D.U) (extendSeedHom D.V):=D.coprime
  obtain ⟨E,heP,heQ⟩:=common_multiplier hcop hxy
  have hEd:=multiplier_degree_zero (hne _ D.U_ne) (hne _ D.V_ne) heP heQ
    (by simpa only [hext] using D.max_degree)
    (by simpa only [hext] using hp) (by simpa only [hext] using hq)
  let s:=E.coeff 0
  have hE:E = C s:=eq_C_of_natDegree_eq_zero hEd
  rw [hE] at heP heQ
  let G:=liftX (locator node (fixedNodes R))
  have hLeftU:extendSeedHom (G * P) = C s * extendSeedHom (leftU R):=by
    rw [D.U_factor]
    change extendSeedHom (G * P) = C s * extendSeedHom (G * D.U)
    rw [map_mul,map_mul,heP]
    exact mul_left_comm _ _ _
  have hLeftV:extendSeedHom (G * Q) = C s * extendSeedHom (leftV R):=by
    rw [D.V_factor]
    change extendSeedHom (G * Q) = C s * extendSeedHom (G * D.V)
    rw [map_mul,map_mul,heQ]
    exact mul_left_comm _ _ _
  let F:Fin 2 → Bivar:= ![G * P,G * Q]
  let A:Fin 2 × Fin (T.height + 1) → (Polynomial K):=
    fun j => (F j.1).coeff j.2.val
  have hA: ∀ j,seedInclusion (A j) = s * seedInclusion (R.coefficients j):=by
    rw [Prod.forall,Fin.forall_fin_two]
    refine ⟨fun j => ?_,fun j => ?_⟩
    · have hc:=seed_scalar_coeff j.val hLeftU
      rw [leftU,Principal.assemble_coeff] at hc
      have e1:A (0,j) = (G * P).coeff j.val:=by simp only [A,F,Matrix.cons_val_zero]
      have h3:seedInclusion (A (0,j)) = s * seedInclusion (R.coefficients (0,j)):=by
        rw [e1,hc]
      exact h3
    · have hc:=seed_scalar_coeff j.val hLeftV
      rw [leftV,Principal.assemble_coeff] at hc
      have e1:A (1,j) = (G * Q).coeff j.val:=by
        simp only [A,F,Matrix.cons_val_one,Matrix.cons_val_zero]
      have h3:seedInclusion (A (1,j)) = s * seedInclusion (R.coefficients (1,j)):=by
        rw [e1,hc]
      exact h3
  obtain ⟨e,he⟩:=descend_scalar R.coefficients A R.primitive s hA
  have hmapC:extendSeedHom (C e) = C s:=by
    change (C e).map seedInclusion = C s
    rw [Polynomial.map_C,he]
  refine ⟨e,extendSeed_injective ?_,extendSeed_injective ?_⟩
  · change extendSeedHom P = extendSeedHom (C e * D.U)
    rw [map_mul,hmapC,heP]
  · change extendSeedHom Q = extendSeedHom (C e * D.V)
    rw [map_mul,hmapC,heQ]

private theorem canonical_output {u:Words} {T:TwoActive u} {R:Relation T}
    (D:Reduction u T R) (P Q:Bivar) (hcross:sameDirection D.U D.V P Q)
    (hp:P.natDegree ≤ D.height) (hq:Q.natDegree ≤ D.height) :
    ∃ W:Bivar,W.degree < (k + D.height:ℕ) ∧ relationOn u (fixedNodes R) P Q W:=by
  obtain ⟨e,rfl,rfl⟩:=seed_multiplier D P Q hcross hp hq
  refine ⟨C e * D.output,?_,?_⟩
  · have hdeg: (C e * D.output).degree ≤ D.output.degree:=by
      simpa only [smul_eq_C_mul] using degree_smul_le e D.output
    exact hdeg.trans_lt D.output_degree
  · exact reduced_scaled_relation D e

theorem rank_three_branch {u:Words} {T:TwoActive u} {R:Relation T}
    (D:Reduction u T R) (hr:columnRank D.U D.V = 3) (S:AmplitudeDirection D.U D.V)
    (ha:S.a.natDegree + amplitudeDegree (S.β 0) (S.β 1) ≤ D.height)
    (hb:S.b.natDegree + amplitudeDegree (S.α 0) (S.α 1) ≤ D.height) :
    ∃ B:RankThree u T R D,Nonparallel B ∨ Parallel B:=by
  have hdir:sameDirection D.U D.V (threeU S.a S.β) (threeV S.b S.α):=by
    rw [threeU_eq,threeV_eq,sameDirection_eq]
    exact S.direction
  have hUdeg: (threeU S.a S.β).natDegree ≤ D.height:=by
    rw [threeU_eq]
    exact (threeU_height _ _).trans ha
  have hVdeg: (threeV S.b S.α).natDegree ≤ D.height:=by
    rw [threeV_eq]
    exact (threeV_height _ _).trans hb
  obtain ⟨W,hW,hnodes⟩:=canonical_output D _ _ hdir hUdeg hVdeg
  by_cases hd:S.α 0 * S.β 1 - S.α 1 * S.β 0 = 0
  · obtain ⟨t,ht,htβ⟩:=proportional_amplitudes S.α_primitive S.β_primitive (sub_eq_zero.mp hd)
    have htσ:twist t ≠ 0:=fun hz => ht (twist.injective (hz.trans (map_zero twist).symm))
    let a:=S.a * C (twist t)
    have heq (i:Fin 2): (S.β i).map twist = C (twist t) * (S.α i).map twist:=by
      rw [htβ i,Polynomial.map_mul,Polynomial.map_C]
    have hU:threeU a S.α = threeU S.a S.β:=
      (threeU_eq _ _).trans ((rescale_threeU S.a S.α S.β (twist t) heq).trans (threeU_eq _ _).symm)
    have hdeg (i:Fin 2): (S.β i).natDegree = (S.α i).natDegree:=by
      rw [htβ i,natDegree_C_mul ht]
    have ha' :a.natDegree + amplitudeDegree (S.α 0) (S.α 1) ≤ D.height:=by
      simpa only [a,natDegree_mul_C htσ,amplitudeDegree,hdeg] using ha
    have hdir' :sameDirection D.U D.V (threeU a S.α) (threeV S.b S.α):=by
      rw [hU]
      exact hdir
    have hn:relationOn u (fixedNodes R) (threeU a S.α) (threeV S.b S.α) W:=by
      rw [hU]
      exact hnodes
    exact ⟨⟨hr,S.α,S.α,a,S.b,mul_ne_zero S.a_ne (C_ne_zero.mpr htσ),S.b_ne,
      S.α_primitive,S.α_primitive,ha',hb,hdir',W,hW,hn⟩,Or.inr rfl⟩
  · exact ⟨⟨hr,S.α,S.β,S.a,S.b,S.a_ne,S.b_ne,
      S.α_primitive,S.β_primitive,ha,hb,hdir,W,hW,hnodes⟩,Or.inl hd⟩

/-- At a normal mark, divide the full fixed locator and classify the
remaining columns. Parallel amplitudes are rescaled to equality. -/
theorem classify_fixed {u:Words} (hfront:FrontRemainder u) (T:TwoActive u)
    (R:Relation T) (hmove: ¬ MovingGCD R)
    (hw: ∃ γ,Normal u γ ∧ Nonempty (BadMark u γ)) :
    ∃ D:Reduction u T R,columnRank D.U D.V = 4 ∨
      ∃ B:RankThree u T R D,Nonparallel B ∨ Parallel B:=by
  have hsat:=normal_saturation hfront T R
  have hu:leftU R ≠ 0:=by
    obtain ⟨γ,hγ,⟨M⟩⟩:=hw
    intro hz
    exact (hsat γ hγ M).U_ne (by rw [atSlope,hz,Polynomial.map_zero])
  obtain ⟨D⟩:=puncture R hsat hw (fixed_gcd R hu hmove)
  refine ⟨D,?_⟩
  rcases K1_8.rank_cases D.U D.V D.U_ne D.V_ne with hfour | hthree
  · exact Or.inl ((columnRank_eq _ _).trans hfour)
  · obtain ⟨S⟩:=K1_8_1.proof D.U D.V D.U_ne D.V_ne hthree
    have hsmall:= (shortened_guards D hfront).2.2
    obtain ⟨ha,hb⟩:=K1_8_2.proof D.U D.V D.height D.U_ne D.V_ne D.coprime D.max_degree hsmall S
    exact Or.inr (rank_three_branch D ((columnRank_eq _ _).trans hthree) S ha hb)
end

/- The nonparallel plane gives a common rational representation on the
retained nodes. Interpolating it at a normal label rules out small
*remaining* height, even when many fixed nodes were removed. -/
section
open Polynomial
open K1_10 (Plane Adjugate)
def leftCoeff {u T R D} (B:RankThree u T R D) (l:Fin 2): (Polynomial K):=
  B.a * (B.β l).map twist
def rightCoeff {u T R D} (B:RankThree u T R D) (j:Fin 2): (Polynomial K):=
  -(B.b * B.α j)
open P0_6 (column column_ne column_bound column_dvd firstColumn_normal threeU_fun
  tight_pair outputs slice_bound nodes_of_columns relationOn_fun)

private theorem left_eq {u T R D} (B:RankThree u T R D) :
    threeU B.a B.β = column p (leftCoeff B):=by
  rw [threeU_fun]
  exact (firstColumn_normal p B.a B.β).trans (congrArg (column p)
    (show (fun j => B.a * (B.β j).map twist) = leftCoeff B by rfl))

private theorem right_eq {u T R D} (B:RankThree u T R D) :
    threeV B.b B.α = column 1 (rightCoeff B):=by
  simp only [threeV,rightCoeff,column,liftX,seed,Polynomial.map_mul,Polynomial.map_neg,pow_one]
  ring

theorem plane_of_rankThree {u:Words} {T:TwoActive u} {R:Relation T}
    {D:Reduction u T R} (B:RankThree u T R D) :
    Nonempty (Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B)):=by
  let U:=leftCoeff B
  let V:=rightCoeff B
  have amp_ne (v:Fin 2 → (Polynomial K)) (hv:IsCoprime (v 0) (v 1)): ∃ j,v j ≠ 0:=by
    by_contra! hz
    obtain ⟨a,b,hab⟩:=hv
    simp [hz] at hab
  obtain ⟨l,hl⟩:=amp_ne B.β B.β_primitive
  obtain ⟨j,hj⟩:=amp_ne B.α B.α_primitive
  have hU: ∃ l,U l ≠ 0:=
    ⟨l,mul_ne_zero B.a_ne ((Polynomial.map_ne_zero_iff twist.injective).mpr hl)⟩
  have hV: ∃ j,V j ≠ 0:= ⟨j,neg_ne_zero.mpr (mul_ne_zero B.b_ne hj)⟩
  have hu:amplitudeDegree (U 0) (U 1) ≤ D.height:=by
    unfold amplitudeDegree
    apply max_le
    all_goals
      apply natDegree_mul_le.trans
      apply le_trans _ B.first_degree
      apply Nat.add_le_add_left
      rw [natDegree_map_eq_of_injective twist.injective]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hv:amplitudeDegree (V 0) (V 1) ≤ D.height:=by
    unfold amplitudeDegree
    apply max_le
    all_goals
      simp only [V,rightCoeff,natDegree_neg]
      apply natDegree_mul_le.trans
      apply le_trans _ B.second_degree
      apply Nat.add_le_add_left
    · exact le_max_left _ _
    · exact le_max_right _ _
  let φ:=algebraMap (Polynomial K) Frac
  have hinj:Function.Injective φ:=IsFractionRing.injective (Polynomial K) Frac
  have hd (P:Bivar): (extendSeed P).natDegree = P.natDegree:=natDegree_map_eq_of_injective hinj _
  have hn {P:Bivar} (hp:P ≠ 0):extendSeed P ≠ 0:= (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hdir:=B.same_direction
  rw [sameDirection,left_eq,right_eq] at hdir
  have he:=congrArg (Polynomial.map φ) hdir
  simp only [Polynomial.map_mul] at he
  have hdom:=max_le_max (column_bound p U) (column_bound 1 V)
  obtain ⟨htight,hcp⟩:=tight_pair (extendSeed D.U) (extendSeed D.V)
    (extendSeed (column p U)) (extendSeed (column 1 V))
    (hn D.U_ne) (hn D.V_ne) (hn (column_ne (by decide:p ≠ 0) hU)) D.coprime he
    (by simp only [hd,D.max_degree]; exact hdom.trans (max_le hu hv))
  simp only [hd,D.max_degree] at htight
  refine ⟨⟨outputs p B.output,hU,hV,?_,?_,?_,?_⟩⟩
  · exact le_antisymm (max_le hu hv) (htight ▸ hdom)
  · intro f hfU hfV
    have hunit:=hcp.isUnit_of_dvd'
      ((mapRingHom φ).map_dvd (column_dvd p U f hfU))
      ((mapRingHom φ).map_dvd (column_dvd 1 V f hfV))
    apply isUnit_iff_degree_eq_zero.mpr
    change IsUnit ((f.map Polynomial.C).map φ) at hunit
    simpa only [degree_map_eq_of_injective hinj,
      degree_map_eq_of_injective Polynomial.C_injective] using isUnit_iff_degree_eq_zero.mp hunit
  · intro j l
    apply degree_le_natDegree.trans_lt
    have ht:B.output.natDegree < P0.k + D.height:=by
      by_cases hz:B.output = 0
      · simp [hz]
      · exact (natDegree_lt_iff_degree_lt hz).mpr B.output_degree
    exact_mod_cast (slice_bound B.output _).trans_lt ht
  · apply nodes_of_columns p (by decide) u (fixedNodes R) U V B.output
    have h:=B.nodes
    rwa [relationOn_fun,left_eq,right_eq] at h

open P0_6 (amp_le primitive_lift contraction_degree)

theorem adjugate_of_plane {u:Words} {T:TwoActive u} {R:Relation T} {D:Reduction u T R}
    (B:RankThree u T R D) (hnp:Nonparallel B)
    (W:Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B))
    (hroom:k + 3 * D.height + (fixedNodes R).card ≤ blockLength) :
    Nonempty (Adjugate u (fixedNodes R) D.height):=by
  change 131072 + 3 * D.height + (fixedNodes R).card ≤ 262144 at hroom
  let A:=B.α
  let V:=fun j => (B.β j).map twist
  let s:=amplitudeDegree (A 0) (A 1)
  let t:=amplitudeDegree (V 0) (V 1)
  have htw (P: (Polynomial K)): (P.map twist).natDegree = P.natDegree:=
    natDegree_map_eq_of_injective twist.injective _
  have ht:t = amplitudeDegree (B.β 0) (B.β 1):=by simp only [t,V,amplitudeDegree,htw]
  have ha:B.a.natDegree + t ≤ D.height:=ht ▸ B.first_degree
  have hb:B.b.natDegree + s ≤ D.height:=B.second_degree
  have hv:IsCoprime (V 0) (V 1):=B.β_primitive.map (mapRingHom twist)
  have hout (j l:Fin 2): (W.output j l).natDegree < 131072 + D.height:=by
    by_cases hz:W.output j l = 0
    · simp [hz]
    · exact (natDegree_lt_iff_degree_lt hz).mpr (W.output_degree j l)
  let L:=fun l => A 0 * W.output 1 l - A 1 * W.output 0 l
  let N:=fun j => V 1 * W.output j 0 - V 0 * W.output j 1
  let w:=fun i => B.a.eval (node i) * ((A 0).eval (node i) * u 1 i - (A 1).eval (node i) * u 0 i)
  let z:=fun i => B.b.eval (node i) * ((V 0).eval (node i) * (u 1 i)^p - (V 1).eval (node i) * (u 0 i)^p)
  have hn (i:I) (hi:i ∉ fixedNodes R) (j l:Fin 2) :
      (W.output j l).eval (node i) =
        B.a.eval (node i) * (V l).eval (node i) * u j i -
        B.b.eval (node i) * (A j).eval (node i) * (u l i)^p:=by
    rw [← W.nodes i hi]
    simp only [leftCoeff,rightCoeff,eval_mul,eval_neg,A,V]
    ring
  obtain ⟨P,hP,heP⟩:=primitive_lift (fixedNodes R) V L w (131072 + D.height + s) hv
    (fun l => contraction_degree (amp_le A 0) (amp_le A 1) (hout 1 l) (hout 0 l))
    (by intro i hi j; simp only [L,w,eval_sub,eval_mul,hn i hi]; ring)
    (by change t < _; omega) (by change _ + t + _ ≤ _; omega)
  obtain ⟨Q,hQ,heQ⟩:=primitive_lift (fixedNodes R) A N z (131072 + D.height + t) B.α_primitive
    (fun j => contraction_degree (amp_le V 1) (amp_le V 0) (hout j 0) (hout j 1))
    (by intro i hi j; simp only [N,z,eval_sub,eval_mul,hn i hi]; ring)
    (by change s < _; omega) (by change _ + s + _ ≤ _; omega)
  change P.natDegree + t < 131072 + D.height + s at hP
  change Q.natDegree + s < 131072 + D.height + t at hQ
  let σ:=RingEquiv.ofBijective twist ⟨twist.injective,Finite.surjective_of_injective twist.injective⟩
  let τ:=σ.symm.toRingHom
  have hundo (x:K):τ (twist x) = x:=σ.symm_apply_apply x
  have hfixed (i:I):τ (node i) = node i:=by
    have hh:twist (node i) = node i:=Native.native_domain_fixed i
    simpa only [hh] using hundo (node i)
  have hmap (F: (Polynomial K)) (i:I): (F.map τ).eval (node i) = τ (F.eval (node i)):=
    Strata.eval_coefficient_map τ _ _ (hfixed i)
  have hβ (l:Fin 2) (i:I): (V l).eval (node i) = twist ((B.β l).eval (node i)):=
    Strata.eval_coefficient_map twist _ _ (Native.native_domain_fixed i)
  let b:=B.b.map τ
  let Q' :=Q.map τ
  have heQ' (i:I) (hi:i ∉ fixedNodes R):Q'.eval (node i) = b.eval (node i) *
      ((B.β 0).eval (node i) * u 1 i - (B.β 1).eval (node i) * u 0 i):=by
    rw [show Q'.eval (node i) = τ (Q.eval (node i)) from hmap Q i,heQ i hi]
    change τ (B.b.eval (node i) * ((V 0).eval (node i) * twist (u 1 i) -
      (V 1).eval (node i) * twist (u 0 i))) = _
    simp only [b,hmap,hβ,map_mul,map_sub,hundo]
  let det:=A 0 * B.β 1 - A 1 * B.β 0
  let denom:=B.a * b * det
  let num:=fun j => b * B.β j * P - B.a * A j * Q'
  have hb' :b.natDegree = B.b.natDegree:=natDegree_map_eq_of_injective τ.injective _
  have hQ' :Q'.natDegree = Q.natDegree:=natDegree_map_eq_of_injective τ.injective _
  have hvdeg (j:Fin 2): (B.β j).natDegree ≤ t:=ht ▸ amp_le B.β j
  have hadeg (j:Fin 2): (A j).natDegree ≤ s:=amp_le A j
  have ddet:det.natDegree ≤ s + t:= (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (hadeg 0) (hvdeg 1)))
    (natDegree_mul_le.trans (Nat.add_le_add (hadeg 1) (hvdeg 0))))
  refine ⟨⟨denom,mul_ne_zero (mul_ne_zero B.a_ne ((Polynomial.map_ne_zero_iff τ.injective).mpr B.b_ne)) hnp,
    ?_,num,?_,?_⟩⟩
  · calc
      denom.natDegree ≤ B.a.natDegree + b.natDegree + det.natDegree:=
        natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
      _ ≤ 2 * D.height:=by omega
  · intro j
    apply degree_le_natDegree.trans_lt
    exact_mod_cast (show (num j).natDegree < 131072 + 2 * D.height from by
      apply (natDegree_sub_le _ _).trans_lt
      apply max_lt
      · have:=hvdeg j
        exact (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans_lt (by omega)
      · have:=hadeg j
        exact (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans_lt (by omega))
  · intro i hi j
    fin_cases j
    · change denom.eval (node i) * u 0 i = (num 0).eval (node i)
      simp only [denom,num,det,eval_mul,eval_sub,heP i hi,heQ' i hi,w]
      ring
    · change denom.eval (node i) * u 1 i = (num 1).eval (node i)
      simp only [denom,num,det,eval_mul,eval_sub,heP i hi,heQ' i hi,w]
      ring
open P0_6 (natDegree_lt_of_degree_lt_pos)

theorem no_small_normal {u:Words} (T:TwoActive u) {R:Relation T}
    (D:Reduction u T R) (J:Adjugate u (fixedNodes R) D.height)
    (hsmall:2 * D.height < L) {γ:K} (hn:Normal u γ) (M:BadMark u γ):False:=by
  classical
  let F:=J.numer 0 + C γ * J.numer 1 - J.denom * M.decoder
  have hfit:k + 2 * D.height < agreement:=by
    have hsum:k + L = agreement:=by decide
    omega
  have hdeg:F.natDegree < agreement:=by
    have hj (j:Fin 2): (J.numer j).natDegree < k + 2 * D.height:=
      natDegree_lt_of_degree_lt_pos (by
        have hk:0 < k:=by decide
        omega) (J.numer_degree j)
    have hP:M.decoder.natDegree < k:=natDegree_lt_of_degree_lt_pos (by decide) M.degree
    have hnum:= (natDegree_add_le (J.numer 0) (C γ * J.numer 1)).trans
      (max_le_max_left _ (natDegree_C_mul_le γ (J.numer 1)))
    have hprod:=natDegree_mul_le (p:=J.denom) (q:=M.decoder)
    have hsub:=natDegree_sub_le (J.numer 0 + C γ * J.numer 1) (J.denom * M.decoder)
    change (J.numer 0 + C γ * J.numer 1 - J.denom * M.decoder).natDegree < agreement
    have:=J.denom_degree
    apply hsub.trans_lt
    apply max_lt
    · exact hnum.trans_lt (max_lt (by have:=hj 0; omega) (by have:=hj 1; omega))
    · exact hprod.trans_lt (by omega)
  have hF:F = 0:=by
    by_contra hf
    have hroot:=Strata.root_nodes_card_le node IRSProfile.domain.injective F hf M.support
      (by
        intro i hi
        have hd:i ∉ fixedNodes R:=fun h => (Finset.disjoint_left.mp (mark_disjoint D hn M)) hi h
        simp only [F,eval_sub,eval_add,eval_mul,eval_C,← J.nodes i hd,M.hits i hi]
        ring)
    have:=M.agreement
    omega
  let zeros:=Finset.univ.filter (fun i:I => J.denom.eval (node i) = 0)
  let E:=fixedNodes R ∪ zeros
  have hZ:zeros.card ≤ J.denom.natDegree:=Strata.root_nodes_card_le node
    IRSProfile.domain.injective _ J.nonzero zeros (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hE:E.card ≤ (fixedNodes R).card + 2 * D.height:= (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (hZ.trans J.denom_degree) _)
  have hoff (i:I) (hi:i ∉ E):u 0 i + γ * u 1 i = M.decoder.eval (node i):=by
    have hd:i ∉ fixedNodes R:=fun h => hi (Finset.mem_union_left _ h)
    have hz:J.denom.eval (node i) ≠ 0:=
      fun h => hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hf:F.eval (node i) = 0:=by rw [hF,eval_zero]
    simp only [F,eval_sub,eval_add,eval_mul,eval_C,← J.nodes i hd] at hf
    apply mul_left_cancel₀ hz
    linear_combination hf
  have hbal:=relation_height_balance T
  have hheight:=D.height_eq
  have hs:=actual_stackRank u
  have hcard:k + L + t ≤ Fintype.card I:=by
    rw [IRSProfile.card_index]
    decide
  have hfix (b:Fin 2) (i:I):iterateFrobenius K p b.val (node i) = node i:=by
    fin_cases b
    · exact iterateFrobenius_zero_apply K p _
    · exact (iterateFrobenius_one_apply K p _).trans (Native.native_domain_fixed i)
  change ((stacked p node (u 0) (u 1) L t).map (evalRingHom γ)).rank = stackRank u at hn
  rw [Strata.stacked_eq_frobeniusStacked,Strata.frobeniusStacked_eval,
    Strata.conjugateHankel_error_rank _ node _ IRSProfile.domain.injective hfix M.decoder
      k L t M.degree hcard E (by omega) hoff] at hn
  have hr:=Matrix.rank_le_card_width (Strata.conjugateErrors
    (fun b:Fin 2 => iterateFrobenius K p b.val) (fun i:E => node i.val)
    (fun i:E => u 0 i.val + γ * u 1 i.val - M.decoder.eval (node i.val)) L)
  rw [Fintype.card_coe,hn] at hr
  have hsize:2 * D.height + (fixedNodes R).card < stackRank u:=by
    omega
  omega

/-- The denominator has degree at most twice the remaining height.
A smaller height would force too few errors for the normal rank. -/
theorem nonparallel_floor {u:Words} (hu:FrontRemainder u) {T:TwoActive u}
    {R:Relation T} {D:Reduction u T R} (B:RankThree u T R D)
    (h:Nonparallel B) {γ:K} (hn:Normal u γ) (M:BadMark u γ) :
    24281 ≤ D.height:=by
  obtain ⟨W⟩:=plane_of_rankThree B
  have hh:T.height ≤ 33949:=relation_height_le hu T
  have he:=D.height_eq
  have room:131072 + 3 * D.height + (fixedNodes R).card ≤ 262144:=by omega
  obtain ⟨J⟩:=adjugate_of_plane B h W room
  by_contra hsmall
  exact no_small_normal T D J (by change 2 * D.height < 48561; omega) hn M
end

/- The two independent seeds. Preserve the physical height and also
bound the original certificate on the graph before puncturing. -/
section
open MvPolynomial
def WedgeBounds (h:ℕ) (U V:MvPolynomial (Fin 5) K):Prop:=
  (L - h) * U.degreeOf 3 ≤ h ∧ (L - h) * U.degreeOf 4 ≤ L ∧
    (L - h) * V.degreeOf 3 ≤ L ∧ (L - h) * V.degreeOf 4 ≤ h

structure IndependentLift {u:Words} {T:TwoActive u} (R:Relation T) where
  U:MvPolynomial (Fin 5) K
  V:MvPolynomial (Fin 5) K
  U_omits:K1_11_2.OmitsMessages U
  V_omits:K1_11_2.OmitsMessages V
  heights:U.degreeOf 0 ≤ T.height ∧ V.degreeOf 0 ≤ T.height
  bounds:WedgeBounds T.height U V
  primitive: ∀ q:MvPolynomial (Fin 2) K,
    rename (![3,4]:Fin 2 → Fin 5) q ∣ U →
    rename (![3,4]:Fin 2 → Fin 5) q ∣ V → IsUnit q
  content:Polynomial K
  content_ne:content ≠ 0
  graphU:K1_11_2.graph p U = Polynomial.C content * leftU R
  graphV:K1_11_2.graph p V = Polynomial.C content * leftV R
  coefficient_bound: ∀ j,(R.coefficients j).natDegree ≤ 6392119301

structure ReducedPair {u:Words} {T:TwoActive u} {R:Relation T}
    (D:Reduction u T R) (A:IndependentLift R) where
  U:MvPolynomial (Fin 5) K
  V:MvPolynomial (Fin 5) K
  U_omits:K1_11_2.OmitsMessages U
  V_omits:K1_11_2.OmitsMessages V
  U_ne:U ≠ 0
  V_ne:V ≠ 0
  U_dvd:U ∣ A.U
  V_dvd:V ∣ A.V
  relPrime:IsRelPrime U V
  height:max (U.degreeOf 0) (V.degreeOf 0) = D.height
  graphU:K1_11_2.graph p U = Polynomial.C A.content * D.U
  graphV:K1_11_2.graph p V = Polynomial.C A.content * D.V
end

private theorem degree_lt_of_product (s d m b:ℕ) (hd:s * d ≤ b) (hm:b < s * m) :
    d < m:=by
  by_contra! h
  exact (not_lt_of_ge ((Nat.mul_le_mul_left s h).trans hd)) hm

section
open Polynomial Matrix
open K1_11_1 (Seeds PlaneField planeSlice planeStack graph rank_graph mulVec_map)
open K1_11_1 (syndrome_degree graph_slice_map graph_stack_map certificate_kernel)

private theorem first_slice_nullity (u:Words) (T:TwoActive u) :
    GenericLayer.genericNullity
      (Strata.parameterRelation p node (u 0) (u 1) k T.height) = 1:=
  Strata.generic_relation_line_of_level p node (u 0) (u 1)
    k T.a T.b T.c T.top T.degreeSum T.ab (T.active.trans_lt T.inactive)
    ((show 1 ≤ t by decide).trans_lt T.inactive) T.level

/-- Graph specialization preserves the rank of the first active slice.
The minor bound uses the seed degree in its first block only. -/
theorem plane_first_slice_nullity (u:Words) (T:TwoActive u)
    (hh:T.height ≤ heightCap) :
    Module.finrank (PlaneField K) (LinearMap.ker
      ((planeSlice p node (u 0) (u 1) k T.height).map
        (algebraMap (Seeds K) (PlaneField K))).mulVecLin) = 1:=by
  let A:=planeSlice p node (u 0) (u 1) k T.height
  have hdeg (j:Fin (k - T.height)) (b:Fin 2 × Fin (T.height + 1)) :
      (A j b).degreeOf 0 ≤ if b.1 = 0 then 1 else 0:=
    syndrome_degree p node (u 0) (u 1) b.1 0 _
  have hsize:T.height + 1 < p:=
    (Nat.add_le_add_right hh 1).trans_lt (by decide)
  have he:=rank_graph p (by decide) hsize A hdeg
  change (A.map (algebraMap (Seeds K) (PlaneField K))).rank =
    ((planeSlice p node (u 0) (u 1) k T.height).map _).rank at he
  rw [graph_slice_map] at he
  have hn:=GenericLayer.rank_add_nullity
    (Strata.parameterRelation p node (u 0) (u 1) k T.height)
  rw [first_slice_nullity u T] at hn
  apply GenericRank.nullity_one_of_rank
  change (A.map (algebraMap (Seeds K) (PlaneField K))).rank + 1 = _
  rw [he]
  exact hn

theorem plane_stack_degree (u:Words) (b:Fin 2 × Fin L) (j:Fin (t + 1))
    (i:Fin 2) :
    (planeStack p node (u 0) (u 1) L t b j).degreeOf i ≤
      if b.1 = i then 1 else 0:=
  syndrome_degree p node (u 0) (u 1) b.1 i _

/-- Transposing puts the block index on the columns used by rank_graph. -/
theorem plane_stack_rank (u:Words) :
    ((planeStack p node (u 0) (u 1) L t).map
      (algebraMap (Seeds K) (PlaneField K))).rank = stackRank u:=by
  let A:=planeStack p node (u 0) (u 1) L t
  have hdeg (j:Fin (t + 1)) (b:Fin 2 × Fin L) :
      (A.transpose j b).degreeOf 0 ≤ if b.1 = 0 then 1 else 0:=
    plane_stack_degree u b j 0
  have he:=rank_graph p (by decide) (by decide) A.transpose hdeg
  rw [Matrix.transpose_map,Matrix.transpose_map,Matrix.rank_transpose,Matrix.rank_transpose] at he
  change ((planeStack p node (u 0) (u 1) L t).map _).rank =
    ((planeStack p node (u 0) (u 1) L t).map _).rank at he
  rw [graph_stack_map] at he
  exact he

theorem graph_content (u:Words) (T:TwoActive u) (R:Relation T)
    (Q:Fin 2 × Fin (T.height + 1) → Seeds K)
    (hQ: (planeSlice p node (u 0) (u 1) k T.height).mulVec Q = 0)
    (hgraph: (fun j => graph p (Q j)) ≠ 0) :
    ∃ c: (Polynomial K),c ≠ 0 ∧ ∀ j,graph p (Q j) = c * R.coefficients j:=by
  classical
  let f:=algebraMap (Polynomial K) Frac
  let M:= (Strata.parameterRelation p node (u 0) (u 1) k T.height).map f
  let E:=fun j => f (R.coefficients j)
  let V:=fun j => f (graph p (Q j))
  obtain ⟨a,ha⟩:= (PrimitiveVector.primitive_iff_bezout R.coefficients).mp R.primitive
  have hinj:=IsFractionRing.injective (Polynomial K) Frac
  have hE:E ≠ 0:=by
    intro he
    have hzero (j:Fin 2 × Fin (T.height + 1)):R.coefficients j = 0:=
      hinj ((congrFun he j).trans (map_zero f).symm)
    simp only [hzero,mul_zero,Finset.sum_const_zero,zero_ne_one] at ha
  have hME:M.mulVec E = 0:=
    certificate_kernel p node (u 0) (u 1) IRSProfile.domain.injective
      Native.native_domain_fixed k k T.height
      (by rw [IRSProfile.card_index]; decide) R
  have hMV:M.mulVec V = 0:=by
    change ((Strata.parameterRelation p node (u 0) (u 1) k T.height).map f).mulVec V = 0
    rw [← graph_slice_map]
    change ((planeSlice p node (u 0) (u 1) k T.height).map
      (f.comp (graph p).toRingHom)).mulVec
      (fun j => (f.comp (graph p).toRingHom) (Q j)) = 0
    rw [mulVec_map,hQ]
    funext j
    rw [Pi.zero_apply,map_zero,Pi.zero_apply]
  obtain ⟨b,hb⟩:=GenericRank.kernel_line_of_finrank M
    (first_slice_nullity u T) E hE hME V hMV
  obtain ⟨c,hc⟩:=K1_8.descend_scalar R.coefficients (fun j => graph p (Q j))
    R.primitive b (fun j => congrFun hb j)
  change f c = b at hc
  have he (j:Fin 2 × Fin (T.height + 1)):graph p (Q j) = c * R.coefficients j:=by
    apply hinj
    rw [map_mul,hc]
    exact congrFun hb j
  refine ⟨c,?_,he⟩
  intro hzero
  apply hgraph
  funext j
  rw [he,hzero,zero_mul,Pi.zero_apply]
end

section
open Polynomial Matrix
open K1_11_1 (Seeds PlaneField planePair planeStack plane_generator shifts_annihilate
  blockDegree degreeOf_coordinate graph graph_ne_zero seedPositions intoFive intoFive_omitted
  intoFive_height intoFive_seed_degree intoFive_primitive graph_intoFive)

private theorem graph_pair {F:Type} [Field F] {h:ℕ} (q:ℕ)
    (Q:Fin 2 × Fin (h + 1) → Seeds F) (a:Fin 2 × Fin (h + 1) → (Polynomial F))
    (c: (Polynomial F)) (hQ: ∀ j,graph q (Q j) = c * a j) (b:Fin 2) :
    (planePair Q b).map (graph q).toRingHom =
      Polynomial.C c * Principal.assemble (fun j => a (b,j)):=by
  rw [planePair,Principal.map_assemble]
  change Principal.assemble (fun j => graph q (Q (b,j))) = _
  simp only [hQ,Principal.assemble,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.C_mul_monomial]

private theorem degree_on_graph (Q:Seeds K) :
    (graph p Q).natDegree ≤ Q.degreeOf 0 + p * Q.degreeOf 1:=by
  classical
  have hex:graph p Q =
      ∑ e ∈ Q.support,Polynomial.monomial (K1_11_1.graphExponent p e) (Q.coeff e):=by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum,K1_11_1.graph_monomial]
  rw [hex]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  apply (Polynomial.natDegree_monomial_le (Q.coeff e)).trans
  change e 0 + p * e 1 ≤ Q.degreeOf 0 + p * Q.degreeOf 1
  exact Nat.add_le_add (MvPolynomial.le_degreeOf_of_mem_support 0 he)
    (Nat.mul_le_mul_left p (MvPolynomial.le_degreeOf_of_mem_support 1 he))

/-- The two-seed kernel generator descends to a nonzero polynomial
multiple of the given primitive relation. The same minor bounds control
the graph coefficients before removing fixed nodes. -/
theorem independent_lift {u:Words} (front:FrontRemainder u) (T:TwoActive u)
    (R:Relation T):Nonempty (IndependentLift R):=by
  classical
  let h:=T.height
  let s:=L - h
  have hbal:L + h + nullity u = t + 1:=relation_height_balance T
  have hhi:h ≤ heightCap:=relation_height_le front T
  have hL:h < L:=hhi.trans_lt (by decide)
  have hsum:h + s = L:=by omega
  have hs:0 < s:=by omega
  have hsL:s ≤ L:=Nat.sub_le _ _
  have hSlice:=plane_first_slice_nullity u T hhi
  obtain ⟨Q,hQne,hQ,hPrim⟩:=plane_generator _ (by rw [hSlice]; decide)
  let M:=planeStack p node (u 0) (u 1) L t
  let W:=K1_6.shifts (planePair Q) L s
  have hRank: (M.map (algebraMap (Seeds K) (PlaneField K))).rank + s = 2 * L:=by
    rw [plane_stack_rank u,actual_stackRank u]
    omega
  have hker:W.transpose * M = 0:=
    shifts_annihilate p node (u 0) (u 1) h L s t hsum Q hQ
  obtain ⟨hMP,hattain⟩:=K1_11_1_1.proof K h L s Q hsum hs hQne hPrim
  have hprod (b i:Fin 2):s * blockDegree Q b i ≤ if b = i then h else L:=by
    by_cases hd:blockDegree Q b i = 0
    · simp only [hd,Nat.mul_zero,Nat.zero_le]
    obtain ⟨rows,hdet⟩:=hattain b i (Nat.pos_of_ne_zero hd)
    have hb:=K1_11_1_2.proof K L (t + 1) s M W hs hsL hRank hker
      (plane_stack_degree u) hMP b i rows
    rw [hdet] at hb
    simpa only [show L - s = h by omega] using hb
  have hcap (b i:Fin 2) (j:Fin (h + 1)) :
      (Q (b,j)).degreeOf i ≤ if b = i then 2 else 3:=by
    apply (degreeOf_coordinate Q b i j).trans
    have hd:=hprod b i
    have hh:h ≤ 33949:=hhi
    have he:s = 48561 - h:=rfl
    by_cases hb:b = i
    · rw [ite_eq_left hb] at hd ⊢
      exact Nat.le_of_lt_succ (degree_lt_of_product _ _ 3 _ hd (by omega))
    · rw [ite_eq_right hb] at hd ⊢
      exact Nat.le_of_lt_succ (degree_lt_of_product _ _ 4 _ hd
        (by change 48561 < s * 4; omega))
  have hgraph: (fun j => graph p (Q j)) ≠ 0:=by
    intro hz
    apply hQne
    funext j
    change Q j = 0
    by_contra hne
    obtain ⟨b,i⟩:=j
    have hsmall: (Q (b,i)).degreeOf 0 < p:=
      (hcap b 0 i).trans_lt (by fin_cases b <;> decide)
    exact graph_ne_zero p (by decide) _ hne hsmall (congrFun hz (b,i))
  obtain ⟨c,hc,hgraphQ⟩:=graph_content u T R Q hQ hgraph
  have hdegree (b i:Fin 2) :
      s * (intoFive (planePair Q b)).degreeOf (seedPositions i) ≤
        if b = i then h else L:=
    (Nat.mul_le_mul_left s (intoFive_seed_degree Q b i)).trans (hprod b i)
  have coefficient_bound (j:Fin 2 × Fin (T.height + 1)) :
      (R.coefficients j).natDegree ≤ 6392119301:=by
    have hd: (graph p (Q j)).natDegree ≤ 6392119301:=by
      obtain ⟨b,i⟩:=j
      exact (degree_on_graph (Q (b,i))).trans
        ((Nat.add_le_add (hcap b 0 i) (Nat.mul_le_mul_left p (hcap b 1 i))).trans
          (by fin_cases b <;> decide))
    by_cases hj:R.coefficients j = 0
    · simp [hj]
    rw [hgraphQ j,natDegree_mul hc hj] at hd
    omega
  refine ⟨{
    U:=intoFive (planePair Q 0)
    V:=intoFive (planePair Q 1)
    U_omits:= ⟨intoFive_omitted Q 0 1 (Or.inl rfl),intoFive_omitted Q 0 2 (Or.inr rfl)⟩
    V_omits:= ⟨intoFive_omitted Q 1 1 (Or.inl rfl),intoFive_omitted Q 1 2 (Or.inr rfl)⟩
    heights:= ⟨intoFive_height Q 0,intoFive_height Q 1⟩
    bounds:= ?_
    primitive:=intoFive_primitive Q hPrim
    content:=c
    content_ne:=hc
    graphU:= (graph_intoFive p (planePair Q 0)).trans (graph_pair p Q R.coefficients c hgraphQ 0)
    graphV:= (graph_intoFive p (planePair Q 1)).trans (graph_pair p Q R.coefficients c hgraphQ 1)
    coefficient_bound:=coefficient_bound
  }⟩
  have hseedS:seedPositions 0 = 3:=rfl
  have hseedT:seedPositions 1 = 4:=rfl
  exact ⟨by simpa only [hseedS,ite_true] using hdegree 0 0,
    by simpa only [hseedT,ite_eq_right (show (0:Fin 2) ≠ 1 by decide)] using hdegree 0 1,
    by simpa only [hseedS,ite_eq_right (show (1:Fin 2) ≠ 0 by decide)] using hdegree 1 0,
    by simpa only [hseedT,ite_true] using hdegree 1 1⟩
end

section
open Polynomial
open K1_6 (lift_common_divisor specialize_factor eval_atSlope root_outside_of_dvd_locator
  common_node_count)

private theorem moving_has_new_node {u:Words} {T:TwoActive u} (R:Relation T)
    (hMoving:MovingGCD R) {γ:K} {M:BadMark u γ} (hSat:SaturatedAt R M) :
    ∃ i ∉ fixedNodes R,
      (atSlope (leftU R) γ).eval (node i) = 0 ∧ (atSlope (leftV R) γ).eval (node i) = 0:=by
  classical
  obtain ⟨G,hG,hGU,hGV,hg⟩:=hMoving
  obtain ⟨D,hD,hd,hDU,hDV⟩:=lift_common_divisor hG hGU hGV
  obtain ⟨A,hA⟩:=hDU
  obtain ⟨B,hB⟩:=hDV
  obtain ⟨hAU,hAUdeg⟩:=specialize_factor hD hA hSat.U_ne
  obtain ⟨hBV,hBVdeg⟩:=specialize_factor hD hB hSat.V_ne
  change atSlope (leftU R) γ = atSlope D γ * atSlope A γ at hAU
  change atSlope (leftV R) γ = atSlope D γ * atSlope B γ at hBV
  change (atSlope (leftU R) γ).natDegree + D.natDegree ≤
    (leftU R).natDegree + (atSlope D γ).natDegree at hAUdeg
  change (atSlope (leftV R) γ).natDegree + D.natDegree ≤
    (leftV R).natDegree + (atSlope D γ).natDegree at hBVdeg
  have hdeg:D.natDegree ≤ (atSlope D γ).natDegree:=by
    have hU:=R.x_degree 0
    have hV:=R.x_degree 1
    change (leftU R).natDegree ≤ T.height at hU
    change (leftV R).natDegree ≤ T.height at hV
    have hMax:=hSat.degree_eq
    rcases le_total (atSlope (leftU R) γ).natDegree (atSlope (leftV R) γ).natDegree with h | h
    · rw [max_eq_right h] at hMax
      omega
    · rw [max_eq_left h] at hMax
      omega
  obtain ⟨errors,_,hGCD⟩:=hSat.gcd_errors
  have hDvd:=hGCD.2.2.2 (atSlope D γ) ⟨atSlope A γ,hAU⟩ ⟨atSlope B γ,hBV⟩
  have hCard: (fixedNodes R).card < (atSlope D γ).natDegree:=by omega
  obtain ⟨i,hiFixed,hi⟩:=root_outside_of_dvd_locator (F:=K) (ι:=I)
    node IRSProfile.domain.injective errors (fixedNodes R) (atSlope D γ) hDvd hCard
  exact ⟨i,hiFixed,by rw [hAU,eval_mul,hi,zero_mul],by rw [hBV,eval_mul,hi,zero_mul]⟩
open P1 (count_bound)

theorem moving_count {u:Words} {T:TwoActive u} {R:Relation T}
    (A:IndependentLift R)
    (hMoving:MovingGCD R) (hSat:NormalSaturation R) (Γ:Finset K)
    (hBad:BadFamily u Γ) (hNormal: ∀ γ ∈ Γ,Normal u γ) :
    Γ.card ≤ 1675655722041344:=by
  have hHeight:=A.coefficient_bound
  classical
  let U (i:I):= (leftU R).eval (C (node i))
  let V (i:I):= (leftV R).eval (C (node i))
  have hU (i): (U i).natDegree ≤ 6392119301:=by
    dsimp only [U,leftU]
    rw [Strata.assemble_nodePolynomial]
    exact Principal.nodePolynomial_natDegree_le _ (fun j => hHeight (0,j)) _
  have hV (i): (V i).natDegree ≤ 6392119301:=by
    dsimp only [V,leftV]
    rw [Strata.assemble_nodePolynomial]
    exact Principal.nodePolynomial_natDegree_le _ (fun j => hHeight (1,j)) _
  have hNew (γ:K) (hγ:γ ∈ Γ) :
      ∃ i,¬ (U i = 0 ∧ V i = 0) ∧ (U i).eval γ = 0 ∧ (V i).eval γ = 0:=by
    refine (bad_mark u Γ hBad γ hγ).elim (fun M => ?_)
    obtain ⟨i,hi,hu,hv⟩:=moving_has_new_node R hMoving (hSat γ (hNormal γ hγ) M)
    have hNZ: ¬ (U i = 0 ∧ V i = 0):=by
      simpa only [fixedNodes,Finset.mem_filter,Finset.mem_univ,true_and] using hi
    exact ⟨i,hNZ,(eval_atSlope (leftU R) γ (node i)).symm.trans hu,
      (eval_atSlope (leftV R) γ (node i)).symm.trans hv⟩
  exact count_bound (c:=Γ.card) (n:=Fintype.card I) (n' :=262144)
    (H:=6392119301) (b:=1675655722041344) IRSProfile.card_index
    (common_node_count U V 6392119301 Γ hU hV hNew) rfl
end

section
open MvPolynomial
open FrobeniusLocator (locator locator_monic)
open K1_11_2 (graph OmitsMessages)
open K1_11_2_1 (graph_natDegree)
open K1_11_2_1 (divide_plane planeLocator degreeOf_le_of_dvd omits_of_dvd native_p_pos seedRelPrime parameter_only)

private theorem seed_degree_lt {h d:ℕ} (hmax:h ≤ heightCap)
    (hd: (L - h) * d ≤ L):d < p:=by
  have hh:h ≤ 33949:=hmax
  have hd' :d < 4:=degree_lt_of_product _ _ 4 _ hd (by
    change 48561 < (48561 - h) * 4
    omega)
  exact hd'.trans_le (by change 4 ≤ 2130706433; decide)

private theorem reduced_relPrime {u:Words} {T:TwoActive u} {R:Relation T}
    (D:Reduction u T R) (A:IndependentLift R)
    {U V:MvPolynomial (Fin 5) K} (hU:U ≠ 0) (hUo:OmitsMessages U)
    (hS:U.degreeOf 3 < p) (hAdU:U ∣ A.U) (hAdV:V ∣ A.V)
    (hgU:graph p U = Polynomial.C A.content * D.U)
    (hgV:graph p V = Polynomial.C A.content * D.V) :
    IsRelPrime U V:=by
  intro d hdU hdV
  let f:= (Polynomial.mapRingHom K1_8.seedInclusion).comp (graph (F:=K) p).toRingHom
  have hfdU:f d ∣ extendSeed (Polynomial.C A.content * D.U):=by
    rw [← hgU]
    exact _root_.map_dvd f hdU
  have hfdV:f d ∣ extendSeed (Polynomial.C A.content * D.V):=by
    rw [← hgV]
    exact _root_.map_dvd f hdV
  have hu:=seedRelPrime D.coprime A.content_ne hfdU hfdV
  have hx:=Polynomial.natDegree_eq_zero_of_isUnit hu
  change ((graph p d).map K1_8.seedInclusion).natDegree = 0 at hx
  have hdo:=omits_of_dvd hU hUo hdU
  rw [Polynomial.natDegree_map_eq_of_injective K1_8.seedInclusion_injective,
    graph_natDegree p native_p_pos d hdo
      ((degreeOf_le_of_dvd hU hdU 3).trans_lt hS)] at hx
  obtain ⟨q,rfl⟩:=parameter_only hdo hx
  exact (A.primitive q (hdU.trans hAdU) (hdV.trans hAdV)).map
    (rename (![3,4]:Fin 2 → Fin 5))

theorem reduce_pair {u:Words} {T:TwoActive u} {R:Relation T}
    (D:Reduction u T R) (hmax:T.height ≤ heightCap) (A:IndependentLift R) :
    Nonempty (ReducedPair D A):=by
  have hhcap:T.height ≤ 33949:=hmax
  have hh:T.height ≤ L:=hhcap.trans (by decide:33949 ≤ 48561)
  have hASU:=seed_degree_lt hmax (A.bounds.1.trans hh)
  have hASV:=seed_degree_lt hmax A.bounds.2.2.1
  obtain ⟨U,hfU,hU,hgU⟩:=divide_plane (fixedNodes R) A.U D.U A.content D.U_ne
    A.content_ne A.U_omits hASU (A.graphU.trans (by simp only [D.U_factor,P0.liftX,K1.liftX]))
  obtain ⟨V,hfV,hV,hgV⟩:=divide_plane (fixedNodes R) A.V D.V A.content D.V_ne
    A.content_ne A.V_omits hASV (A.graphV.trans (by simp only [D.V_factor,P0.liftX,K1.liftX]))
  have hAdU:U ∣ A.U:=hfU.symm ▸ dvd_mul_left U (planeLocator (fixedNodes R))
  have hAdV:V ∣ A.V:=hfV.symm ▸ dvd_mul_left V (planeLocator (fixedNodes R))
  have hl:planeLocator (fixedNodes R) ≠ 0:=by
    simpa only [planeLocator,EmbeddingLike.map_ne_zero_iff] using
      ((locator_monic node (fixedNodes R)).map
        (MvPolynomial.C:K →+* MvPolynomial (Fin 4) K)).ne_zero
  have hAu:A.U ≠ 0:=hfU.symm ▸ mul_ne_zero hl hU
  have hAv:A.V ≠ 0:=hfV.symm ▸ mul_ne_zero hl hV
  have hUo:=omits_of_dvd hAu A.U_omits hAdU
  have hVo:=omits_of_dvd hAv A.V_omits hAdV
  have hUS:= (degreeOf_le_of_dvd hAu hAdU 3).trans_lt hASU
  have hVS:= (degreeOf_le_of_dvd hAv hAdV 3).trans_lt hASV
  refine ⟨⟨U,V,hUo,hVo,hU,hV,hAdU,hAdV,
    reduced_relPrime D A hU hUo hUS hAdU hAdV hgU hgV,?_,hgU,hgV⟩⟩
  rw [← graph_natDegree p native_p_pos U hUo hUS,
    ← graph_natDegree p native_p_pos V hVo hVS,hgU,hgV,
    Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr A.content_ne) D.U_ne,
    Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr A.content_ne) D.V_ne,
    Polynomial.natDegree_C,zero_add,zero_add,D.max_degree]

open K1_11_2 (sWeight tWeight no_pair_one_one_of_graph native_column_rank)

private theorem reduced_bounds {u:Words} {T:TwoActive u} {R:Relation T}
    {D:Reduction u T R} {A:IndependentLift R} (B:ReducedPair D A) :
    WedgeBounds T.height B.U B.V:=by
  have loc_ne:liftX (FrobeniusLocator.locator node (fixedNodes R)) ≠ 0:=
    fun hz => (FrobeniusLocator.locator_monic node (fixedNodes R)).ne_zero
      ((Polynomial.map_injective _ Polynomial.C_injective) (hz.trans (Polynomial.map_zero _).symm))
  have hU:A.U ≠ 0:=by
    intro h
    have hg:=A.graphU
    rw [h,map_zero,D.U_factor] at hg
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr A.content_ne) (mul_ne_zero loc_ne D.U_ne) hg.symm
  have hV:A.V ≠ 0:=by
    intro h
    have hg:=A.graphV
    rw [h,map_zero,D.V_factor] at hg
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr A.content_ne) (mul_ne_zero loc_ne D.V_ne) hg.symm
  exact ⟨(Nat.mul_le_mul_left _ (degreeOf_le_of_dvd hU B.U_dvd 3)).trans A.bounds.1,
    (Nat.mul_le_mul_left _ (degreeOf_le_of_dvd hU B.U_dvd 4)).trans A.bounds.2.1,
    (Nat.mul_le_mul_left _ (degreeOf_le_of_dvd hV B.V_dvd 3)).trans A.bounds.2.2.1,
    (Nat.mul_le_mul_left _ (degreeOf_le_of_dvd hV B.V_dvd 4)).trans A.bounds.2.2.2⟩

theorem reduced_boxes {u:Words} {T:TwoActive u} {R:Relation T}
    {D:Reduction u T R} {A:IndependentLift R} (B:ReducedPair D A)
    (hH:T.height ≤ heightCap) :
    B.U.degreeOf 3 ≤ 2 ∧ B.U.degreeOf 4 ≤ 3 ∧
      B.V.degreeOf 3 ≤ 3 ∧ B.V.degreeOf 4 ≤ 2:=by
  obtain ⟨hUS,hUT,hVS,hVT⟩:=reduced_bounds B
  have hh:T.height ≤ 33949:=hH
  exact ⟨Nat.le_of_lt_succ (degree_lt_of_product _ _ 3 _ hUS (by change _ < (48561 - _) * 3; omega)),
    Nat.le_of_lt_succ (degree_lt_of_product _ _ 4 _ hUT (by change 48561 < (48561 - _) * 4; omega)),
    Nat.le_of_lt_succ (degree_lt_of_product _ _ 4 _ hVS (by change 48561 < (48561 - _) * 4; omega)),
    Nat.le_of_lt_succ (degree_lt_of_product _ _ 3 _ hVT (by change _ < (48561 - _) * 3; omega))⟩

private theorem no_pair_one_one {u:Words} {T:TwoActive u} {R:Relation T}
    {D:Reduction u T R} {A:IndependentLift R} (B:ReducedPair D A)
    (hr:columnRank D.U D.V = 4) (hs:sWeight B.U B.V = 1) (ht:tWeight B.U B.V = 1) :
    False:=by
  let f:Polynomial K →ₐ[K] Frac:=IsScalarTower.toAlgHom K (Polynomial K) Frac
  have hf:Function.Injective f:=IsFractionRing.injective (Polynomial K) Frac
  have hold:K1.columnRank D.U D.V = 4:= (P0_4.columnRank_eq D.U D.V).symm.trans hr
  have hr' :K1_8.columnRankAt K1.p D.U D.V = 4:=hold
  rw [native_column_rank] at hr'
  exact no_pair_one_one_of_graph p f hf A.content B.U B.V D.U D.V A.content_ne D.U_ne
    B.U_omits B.V_omits B.graphU B.graphV hr' hs ht
end

/- One interpolation bank per ordered pair of exact seed degrees.
Only the (1,1) bank needs the reduced-height estimate. -/
inductive Bank where
  | w11 | w12 | w13 | w21 | w22 | w23 | w31 | w32 | w33

def Bank.dS:Bank → ℕ
  | .w11 | .w12 | .w13 => 1
  | .w21 | .w22 | .w23 => 2
  | .w31 | .w32 | .w33 => 3

def Bank.dT:Bank → ℕ
  | .w11 | .w21 | .w31 => 1
  | .w12 | .w22 | .w32 => 2
  | .w13 | .w23 | .w33 => 3

def Bank.s:Bank → ℕ
  | .w11 => 19
  | .w12 => 16
  | .w13 => 8
  | .w21 | .w22 => 11
  | .w23 => 9
  | .w31 => 7
  | .w32 | .w33 => 6

def Bank.t:Bank → ℕ
  | .w11 => 19
  | .w12 | .w22 => 11
  | .w13 => 7
  | .w21 => 16
  | .w23 => 6
  | .w31 | .w33 => 8
  | .w32 => 9

def Bank.eligible (b:Bank) (original reduced:ℕ):Prop:=
  match b with
  | .w11 => 24281 ≤ reduced
  | .w12 | .w21 | .w22 => 24281 ≤ original
  | _ => 32374 ≤ original

def Bank.a (b:Bank):ℕ:=b.s + 5 * b.dS

def Bank.b (b:Bank):ℕ:=b.t + 5 * (b.dT - 1)

def Bank.E (b:Bank):ℕ:=b.a + b.b

/-- Y has weight one. Chart j uses the j-th derivative of the eliminant. -/
def Bank.chartDegree (b:Bank) (j:Fin 5):ℕ:=b.E - j.val

def Bank.M (b:Bank) (j:Fin 5):ℕ:=
  (2 * 131071 - 1) * (b.chartDegree j - 1) + 1

def Bank.zeroFee (b:Bank):ℕ:=b.a + p * b.b
abbrev nodeCut:=K1_11.nodeCut

def Bank.relationBounds (b:Bank) (H:ℕ):Fin 4 → ℕ:= ![131071 + H,1,b.dS,b.dT]
abbrev weightedCutoff:ℕ:=4 * agreement - 1
/-- The ceiling of the (1,1) fee, with surface degrees 43, 42, 41, 40, 39. -/
abbrev normalCap:ℕ:=164807306575920622

theorem rank_budget:normalCap + rankFee = tariff ∧ tariff ≤ 250000000000000000:=by
  decide

section
open K1_11 (V J)
open P0_7 (count grade V_affine)

/-- Affine count in the two heights. The loss from a deletion at fixed
original height is absorbed precisely when the local quotient has at
least as many coordinates as the multiplier seed count. -/
private theorem surplus_of_stats (h H e N lo s t ds dt c g c' g' j:ℕ)
    (hlo:lo ≤ H ∨ (lo ≤ h ∧ c' ≤ j)) (hmax:h ≤ 33949) (hH:H + e = h) (hN:N + e = 262144)
    (hc:count 5 s t = c) (hg:grade 5 s t = g)
    (hc' :count 4 (s-ds) (t-dt) = c') (hg' :grade 4 (s-ds) (t-dt) = g')
    (hj:J 4 s t - J 3 (s-ds) (t-dt) = j)
    (hmargin:262144 * j + (587461 - lo) * c' + 131071 * g + 550 ≤
      718532 * c + 131071 * g') :
    N * (J 4 s t - J 3 (s-ds) (t-dt)) + V (718531 - 131071 - H) 131071 4 (s-ds) (t-dt) +
      550 ≤ V 718531 131071 5 s t:=by
  have hv:=V_affine 718531 131071 5 s t (by decide)
  have hv' :=V_affine (718531 - 131071 - H) 131071 4 (s-ds) (t-dt) (by omega)
  rw [hc,hg] at hv
  rw [hc',hg'] at hv'
  have hm:N * j + (718531 - 131071 - H + 1) * c' ≤
      262144 * j + (587461 - lo) * c' :=by
    rcases hlo with hred | ⟨horig,hgain⟩
    · exact Nat.add_le_add (Nat.mul_le_mul_right j (by omega:N ≤ 262144))
        (Nat.mul_le_mul_right c' (by omega:718531 - 131071 - H + 1 ≤ 587461 - lo))
    have hw:718531 - 131071 - H + 1 ≤ (587461 - lo) + e:=by omega
    calc
      _ ≤ N * j + ((587461 - lo) + e) * c' :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _
      _ = N * j + e * c' + (587461 - lo) * c' :=by ring
      _ ≤ N * j + e * j + (587461 - lo) * c' :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hgain) _) _
      _ = _:=by rw [← Nat.add_mul,hN]
  rw [hj]
  omega

/-- All nine quotient spaces have at least 550 dimensions left.
At (1,1) the cost per deleted node at fixed original height is
4670 - 3985 = 685, so this row uses the adjugate bound on H. -/
theorem bank_surplus_550 (b:Bank) (h H e N:ℕ) (hlo:b.eligible h H)
    (hmax:h ≤ heightCap) (hH:H + e = h) (hN:N + e = blockLength) :
    N * (J 4 b.s b.t - J 3 (b.s - b.dS) (b.t - b.dT)) +
      V (weightedCutoff - 131071 - H) 131071 4 (b.s - b.dS) (b.t - b.dT) + 550 ≤
      V weightedCutoff 131071 5 b.s b.t:=by
  cases b with
  | w11 =>
    exact surplus_of_stats h H e N 24281 19 19 1 1 7035 22554 4670 12024 3985
      (Or.inl hlo) hmax hH hN
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  | w12 =>
    exact surplus_of_stats h H e N 24281 16 11 1 2 3304 10374 1895 4764 2180
      (Or.inr ⟨hlo,by decide⟩) hmax hH hN
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  | w13 =>
    exact surplus_of_stats h H e N 32374 8 7 1 3 952 2814 355 809 855
      (Or.inr ⟨hlo,by decide⟩) hmax hH hN
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  | w21 =>
    exact surplus_of_stats h H e N 24281 11 16 2 1 3304 10374 1895 4764 2180
      (Or.inr ⟨hlo,by decide⟩) hmax hH hN
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  | w22 =>
    exact surplus_of_stats h H e N 24281 11 11 2 2 2219 6874 1115 2754 1625
      (Or.inr ⟨hlo,by decide⟩) hmax hH hN
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  | w23 =>
    exact surplus_of_stats h H e N 32374 9 6 2 3 910 2674 255 554 890
      (Or.inr ⟨hlo,by decide⟩) hmax hH hN
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  | w31 =>
    exact surplus_of_stats h H e N 32374 7 8 3 1 952 2814 355 809 855
      (Or.inr ⟨hlo,by decide⟩) hmax hH hN
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  | w32 =>
    exact surplus_of_stats h H e N 32374 6 9 3 2 910 2674 255 554 890
      (Or.inr ⟨hlo,by decide⟩) hmax hH hN
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
  | w33 =>
    exact surplus_of_stats h H e N 32374 6 8 3 3 798 2324 175 364 835
      (Or.inr ⟨hlo,by decide⟩) hmax hH hN
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)

theorem bank_surplus (b:Bank) (h H e N:ℕ) (hlo:b.eligible h H)
    (hmax:h ≤ heightCap) (hH:H + e = h) (hN:N + e = blockLength) :
    N * (J 4 b.s b.t - J 3 (b.s - b.dS) (b.t - b.dT)) +
      V (weightedCutoff - 131071 - H) 131071 4 (b.s - b.dS) (b.t - b.dT) <
      V weightedCutoff 131071 5 b.s b.t:=
  (Nat.lt_add_of_pos_right (by decide:0 < 550)).trans_le
    (bank_surplus_550 b h H e N hlo hmax hH hN)

def chartRate (b:Bank) (j:Fin 5):ℚ:= (131073 / 48562:ℚ) * b.M j
def chartFee (b:Bank) (j:Fin 5):ℚ:=b.chartDegree j * chartRate b j ^ 2

theorem chart_degree_ge (b:Bank) (j:Fin 5):3 ≤ b.chartDegree j:=by
  have h:7 ≤ b.E:=by cases b <;> decide
  have hj:j.val < 5:=j.isLt
  unfold Bank.chartDegree
  omega

/-- Clear the common ratio denominator before adding the five fees.
Only the coefficient exceptions are independent of the chart index. -/
theorem bank_fee (b:Bank) :
    (b.zeroFee:ℚ) + (∑ j:Fin 5,chartFee b j) ≤ normalCap:=by
  have h:b.zeroFee * 48562^2 +
      (∑ j:Fin 5,b.chartDegree j * (131073 * b.M j)^2) ≤ normalCap * 48562^2:=by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    cases b <;> decide +kernel
  have hs: (∑ j:Fin 5,chartFee b j) * (48562:ℚ)^2 =
      ((∑ j:Fin 5,b.chartDegree j * (131073 * b.M j)^2:ℕ):ℚ):=by
    rw [Finset.sum_mul,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [chartFee,chartRate,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  refine le_of_mul_le_mul_right ?_ (by positivity: (0:ℚ) < 48562^2)
  rw [add_mul,hs]
  exact_mod_cast h

theorem bank_rate_ge (b:Bank) (j:Fin 5): (262144:ℚ) ≤ chartRate b j:=by
  have hm: (262144:ℕ) ≤ b.M j:=by
    have hd:=chart_degree_ge b j
    change 262144 ≤ 262141 * (b.chartDegree j - 1) + 1
    omega
  have hr: (1:ℚ) ≤ 131073 / 48562:=by
    apply (le_div_iff₀ (by positivity: (0:ℚ) < 48562)).mpr
    rw [one_mul]
    exact_mod_cast (show (48562:ℕ) ≤ 131073 by decide)
  exact (by exact_mod_cast hm: (262144:ℚ) ≤ b.M j).trans
    (by simpa only [one_mul,chartRate] using
      mul_le_mul_of_nonneg_right hr (by positivity: (0:ℚ) ≤ b.M j))
end

section
open K1_11_2 (sWeight tWeight)

/-- The second disjunct is supplied by the rank-three adjugate argument.
A rank-four pair never needs the (1,1) bank. -/
theorem actual_bank {u:Words} {T:TwoActive u} {R:Relation T}
    {D:Reduction u T R} {A:IndependentLift R} (B:ReducedPair D A)
    (hr:columnRank D.U D.V = 4 ∨ 24281 ≤ D.height) (hH:T.height ≤ heightCap) :
    ∃ bank:Bank,sWeight B.U B.V = bank.dS ∧ tWeight B.U B.V = bank.dT ∧
      bank.eligible T.height D.height:=by
  obtain ⟨pUS,pUT,pVS,pVT⟩:=reduced_bounds B
  obtain ⟨bUS,bUT,bVS,bVT⟩:=reduced_boxes B hH
  have hlo:24281 ≤ T.height:=by
    rcases hr with hfour | hred
    · by_contra! h
      have hs₁:B.U.degreeOf 3 < 1:=
        degree_lt_of_product _ _ 1 _ pUS (by change _ < (48561 - _) * 1; omega)
      have hs₂:B.V.degreeOf 3 < 2:=
        degree_lt_of_product _ _ 2 _ pVS (by change 48561 < (48561 - _) * 2; omega)
      have ht₁:B.U.degreeOf 4 < 2:=
        degree_lt_of_product _ _ 2 _ pUT (by change 48561 < (48561 - _) * 2; omega)
      have ht₂:B.V.degreeOf 4 < 1:=
        degree_lt_of_product _ _ 1 _ pVT (by change _ < (48561 - _) * 1; omega)
      exact no_pair_one_one B hfour (by unfold sWeight; omega) (by unfold tWeight; omega)
    · have he:=D.height_eq
      omega
  have hhi (hw:sWeight B.U B.V = 3 ∨ tWeight B.U B.V = 3):32374 ≤ T.height:=by
    by_contra! h
    have hs₁:B.U.degreeOf 3 < 2:=
      degree_lt_of_product _ _ 2 _ pUS (by change _ < (48561 - _) * 2; omega)
    have hs₂:B.V.degreeOf 3 < 3:=
      degree_lt_of_product _ _ 3 _ pVS (by change 48561 < (48561 - _) * 3; omega)
    have ht₁:B.U.degreeOf 4 < 3:=
      degree_lt_of_product _ _ 3 _ pUT (by change 48561 < (48561 - _) * 3; omega)
    have ht₂:B.V.degreeOf 4 < 2:=
      degree_lt_of_product _ _ 2 _ pVT (by change _ < (48561 - _) * 2; omega)
    unfold sWeight tWeight at hw
    omega
  have hs:sWeight B.U B.V = 1 ∨ sWeight B.U B.V = 2 ∨ sWeight B.U B.V = 3:=by
    unfold sWeight
    omega
  have ht:tWeight B.U B.V = 1 ∨ tWeight B.U B.V = 2 ∨ tWeight B.U B.V = 3:=by
    unfold tWeight
    omega
  rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht
  · refine ⟨.w11,hs,ht,?_⟩
    exact hr.elim (fun hfour => (no_pair_one_one B hfour hs ht).elim) (fun hred => hred)
  · exact ⟨.w12,hs,ht,hlo⟩
  · exact ⟨.w13,hs,ht,hhi (Or.inr ht)⟩
  · exact ⟨.w21,hs,ht,hlo⟩
  · exact ⟨.w22,hs,ht,hlo⟩
  · exact ⟨.w23,hs,ht,hhi (Or.inr ht)⟩
  · exact ⟨.w31,hs,ht,hhi (Or.inl hs)⟩
  · exact ⟨.w32,hs,ht,hhi (Or.inl hs)⟩
  · exact ⟨.w33,hs,ht,hhi (Or.inl hs)⟩
end

abbrev Puncture:=K1_11.Puncture

section
open MvPolynomial
open K1_11 (sourceWeights scalarWeightY scalarWeightYS scalarWeightT scalarWeightTotal
  contactLift contactWeight contactShift polynomialView scalarImages)

structure ContactInput (u:Words) {deleted:Finset I} (P:Puncture deleted)
    (b:Bank) (H:ℕ) where
  L:MvPolynomial (Fin 5) K
  L_ne:L ≠ 0
  degrees: ∀ j,L.weightedTotalDegree (sourceWeights 131071 j) = b.relationBounds H j
  order_one: ∀ i:Fin P.N,
    (contactLift contactWeight
      (contactShift (P.nodes i) (u 0 (P.index i)) (u 1 (P.index i))
        (u 0 (P.index i) ^ p) (u 1 (P.index i) ^ p) L)).natTrailingDegree = 1
  numerator:MvPolynomial (Fin 4) K
  denominator:MvPolynomial (Fin 4) K
  denominator_ne:denominator ≠ 0
  linear:polynomialView L =
    Polynomial.C denominator * Polynomial.X - Polynomial.C numerator
  primitive: (Polynomial.C denominator * Polynomial.X - Polynomial.C numerator).IsPrimitive
  numerator_Y:numerator.weightedTotalDegree scalarWeightY ≤ 1
  denominator_Y:denominator.weightedTotalDegree scalarWeightY ≤ 0
  numerator_S:numerator.weightedTotalDegree scalarWeightYS ≤ b.dS
  denominator_S:denominator.weightedTotalDegree scalarWeightYS ≤ b.dS
  numerator_T:numerator.weightedTotalDegree scalarWeightT ≤ b.dT
  denominator_T:denominator.weightedTotalDegree scalarWeightT ≤ b.dT - 1

structure Marks (u:Words) (deleted:Finset I) (Γ:Finset K) where
  mark: ∀ γ ∈ Γ,BadMark u γ
  survives: ∀ γ (hγ:γ ∈ Γ) i,i ∈ (mark γ hγ).support → i ∉ deleted

structure Annihilator {u:Words} {deleted:Finset I} {Γ:Finset K}
    (F:Marks u deleted Γ) (b:Bank) where
  Q:MvPolynomial (Fin 4) K
  nonzero:Q ≠ 0
  degreeY:Q.weightedTotalDegree scalarWeightY ≤ 5
  degreeS:Q.weightedTotalDegree scalarWeightYS ≤ b.a
  degreeT:Q.weightedTotalDegree scalarWeightT ≤ b.b
  degreeTotal:Q.weightedTotalDegree scalarWeightTotal ≤ b.E
  vanishes: ∀ γ (hγ:γ ∈ Γ),
    aeval (scalarImages (F.mark γ hγ).decoder γ (γ ^ p)) Q = 0

structure TaylorChart (u:Words) {deleted:Finset I} (P:Puncture deleted)
    {Γ:Finset K} (F:Marks u deleted Γ) (b:Bank) (j:Fin 5) (Λ:Finset K) where
  subset:Λ ⊆ Γ
  equation:MvPolynomial (Fin 3) Frac
  equation_ne:equation ≠ 0
  equation_degree:equation.totalDegree ≤ b.chartDegree j
  numerator:Polynomial (MvPolynomial (Fin 3) Frac)
  numerator_degree:numerator.natDegree ≤ 131071
  denominator:MvPolynomial (Fin 3) Frac
  cut_degree: ∀ i,(nodeCut u P numerator denominator i).totalDegree ≤ b.M j
  point:K → Fin 3 → Frac
  slope: ∀ γ ∈ Λ,point γ 1 = algebraMap K Frac γ
  on_equation: ∀ γ ∈ Λ,MvPolynomial.eval (point γ) equation = 0
  regular: ∀ γ ∈ Λ,MvPolynomial.eval (point γ) denominator ≠ 0
  reconstruction: ∀ γ (hγ:γ ∈ Λ),
    numerator.map (MvPolynomial.eval (point γ)) =
      Polynomial.C (MvPolynomial.eval (point γ) denominator) *
        (F.mark γ (subset hγ)).decoder.map (algebraMap K Frac)
end

/- Recover the output in five variables by interpolation. Its graph has
the certified small physical degree, so the output itself does too. -/
section
open MvPolynomial
open K1_11 (sourceWeights sourceBounds filtered mem_filtered)
open K1_11_2 (OmitsMessages sWeight tWeight graph PlaneOutput equation equation_degrees
  nodeWordMap decoder_bounds decoderNumerator decoderDenominator decoderDenominator_ne equation_linear
  equation_primitive linear_relation_contact_order_one)
open K1_11_2_2 (interpolant parameterNode nodeValue parameterNode_interpolant
  parameterNode_nodeValue degreeOf_interpolant_le degreeOf_nodeValue_le seedEval
  seedEval_nodeValue eval_graph nodeWord_combination nodeWord_omits)

private theorem nodeValue_of_relation (q:ℕ) {u:Words} {deleted:Finset I}
    {P:Puncture deleted} {U V:MvPolynomial (Fin 5) K} {G:Bivar}
    (hrel:K1_8.relationOnAt q u deleted (graph q U) (graph q V) G) (i:Fin P.N) :
    seedEval q (nodeValue (P.nodes i) (u 0 (P.index i)) (u 1 (P.index i))
      (u 0 (P.index i) ^ q) (u 1 (P.index i) ^ q) U V) = G.eval (Polynomial.C (P.nodes i)):=by
  have hkeep:P.index i ∉ deleted:= (P.retained _).mp ⟨i,rfl⟩
  rw [seedEval_nodeValue]
  exact hrel (P.index i) hkeep

private theorem plane_output {u:Words} {T:TwoActive u} {R:Relation T}
    {D:Reduction u T R} {A:IndependentLift R} (B:ReducedPair D A)
    (hH:T.height ≤ heightCap) (P:Puncture (fixedNodes R)) :
    Nonempty (PlaneOutput u P D.height B.U B.V):=by
  let x:Fin P.N → K:=P.nodes
  let a (i:Fin P.N):K:=u 0 (P.index i)
  let b (i:Fin P.N):K:=u 1 (P.index i)
  let v (i:Fin P.N):=nodeValue (x i) (a i) (b i) (a i ^ p) (b i ^ p) B.U B.V
  let W:=interpolant x v
  have hx:Function.Injective x:=
    ProximityPrize.Benchmark.IRSProfile.domain.injective.comp P.index.injective
  have hnodes (i:Fin P.N):parameterNode (x i) W = v i:=
    parameterNode_interpolant x hx v (fun _ => parameterNode_nodeValue ..) i
  have hdeg (j:Fin 5):W.degreeOf j ≤
      (P.N - 1) * (MvPolynomial.X 0:MvPolynomial (Fin 5) K).degreeOf j +
      (if j = 3 then sWeight B.U B.V else if j = 4 then tWeight B.U B.V else 0):=
    degreeOf_interpolant_le x hx v j _ (fun i => degreeOf_nodeValue_le j
      (x i) (a i) (b i) (a i ^ p) (b i ^ p) B.U B.V)
  have hm:OmitsMessages W:= ⟨Nat.eq_zero_of_le_zero (by simpa [degreeOf_X] using hdeg 1),
    Nat.eq_zero_of_le_zero (by simpa [degreeOf_X] using hdeg 2)⟩
  have hs:W.degreeOf 3 ≤ sWeight B.U B.V:=by simpa [degreeOf_X] using hdeg 3
  have ht:W.degreeOf 4 ≤ tWeight B.U B.V:=by simpa [degreeOf_X] using hdeg 4
  have hbound:131072 + D.height ≤ P.N:=by
    have hh:T.height ≤ 33949:=hH
    have hD:=D.height_eq
    have hP:=P.size
    omega
  have hsmall:W.degreeOf 3 < p:=by
    obtain ⟨huS,_,hvS,_⟩:=reduced_boxes B hH
    unfold sWeight at hs
    change W.degreeOf 3 < 2130706433
    omega
  have hdegree:=K1_11_2_1.graph_natDegree p (by decide) W hm hsmall
  have hWdeg: (graph p W).natDegree < P.N:=by
    rw [hdegree]
    have hh:W.degreeOf 0 ≤ P.N - 1:=by simpa [degreeOf_X] using hdeg 0
    omega
  let G:=Polynomial.C A.content * D.output
  have hDdeg:D.output.natDegree ≤ 131071 + D.height:=by
    by_cases hz:D.output = 0
    · simp [hz]
    have hd:= (Polynomial.natDegree_lt_iff_degree_lt hz).mpr D.output_degree
    change D.output.natDegree < 131072 + D.height at hd
    omega
  have hGdeg:G.natDegree ≤ 131071 + D.height:=
    (Polynomial.natDegree_C_mul_le A.content D.output).trans hDdeg
  have hrel:K1_8.relationOnAt p u (fixedNodes R) (graph p B.U) (graph p B.V) G:=by
    rw [B.graphU,B.graphV]
    have h:=reduced_scaled_relation D A.content
    rw [P0_4.relationOn_eq] at h
    exact h
  have heval (i:Fin P.N): (graph p W).eval (Polynomial.C (x i)) = G.eval (Polynomial.C (x i)):=by
    rw [eval_graph,hnodes]
    exact nodeValue_of_relation p (P:=P) hrel i
  have hgraph:graph p W = G:=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (Polynomial.C_injective.comp hx) heval
    rw [Fintype.card_fin]
    exact max_lt hWdeg (by omega)
  have hheight:W.degreeOf 0 ≤ 131071 + D.height:=by
    rw [← hdegree,hgraph]
    exact hGdeg
  refine ⟨⟨W,hm,hheight,hs,ht,?_⟩⟩
  intro i
  change nodeWordMap (x i) (a i) (b i) (a i ^ p) (b i ^ p) (B.U * MvPolynomial.X 1 + B.V * MvPolynomial.X 2 - W) = 0
  rw [map_sub,nodeWord_combination _ _ _ _ _ _ _ B.U_omits B.V_omits,
    nodeWord_omits _ _ _ _ _ W hm,hnodes]
  exact sub_self _

theorem contact_input {u:Words} {T:TwoActive u} {R:Relation T}
    {D:Reduction u T R} {A:IndependentLift R} (B:ReducedPair D A)
    (hr:columnRank D.U D.V = 4 ∨ 24281 ≤ D.height) (hH:T.height ≤ heightCap) (P:Puncture (fixedNodes R)) :
    ∃ b:Bank,b.eligible T.height D.height ∧ Nonempty (ContactInput u P b D.height):=by
  obtain ⟨W⟩:=plane_output B hH P
  obtain ⟨bank,hs,ht,hfloor⟩:=actual_bank B hr hH
  let L:=equation B.U B.V W.W
  have hdeg: ∀ j,L.weightedTotalDegree (sourceWeights 131071 j) =
      sourceBounds (131071 + D.height) 1 bank.dS bank.dT j:=by
    simpa only [L,equation,hs,ht] using equation_degrees 131071 D.height B.U B.V W.W
      B.U_ne B.V_ne B.U_omits B.V_omits W.omits B.height W.height W.degreeS W.degreeT
  have hL:L ≠ 0:=by
    intro hz
    have he:=hdeg 1
    simp [hz,sourceBounds,weightedTotalDegree] at he
  have hf:L ∈ filtered (sourceWeights 131071)
      (sourceBounds (131071 + D.height) 1 bank.dS bank.dT):=
    (mem_filtered _ _ _).mpr fun j => (hdeg j).le
  obtain ⟨hy,hdy,hns,hds,hnt,hdt⟩:=decoder_bounds 131071 D.height bank.dS bank.dT
    B.U B.V W.W B.U_omits B.V_omits W.omits B.V_ne hf
  refine ⟨bank,hfloor,⟨{
    L:=L
    L_ne:=hL
    degrees:=hdeg
    order_one:= ?_
    numerator:=decoderNumerator B.U W.W
    denominator:=decoderDenominator B.V
    denominator_ne:=decoderDenominator_ne B.V B.V_omits B.V_ne
    linear:=equation_linear B.U B.V W.W B.U_omits B.V_omits W.omits
    primitive:=equation_primitive B.U B.V W.W B.U_omits B.V_omits W.omits B.V_ne B.relPrime
    numerator_Y:=hy
    denominator_Y:=hdy
    numerator_S:=hns
    denominator_S:=hds
    numerator_T:=hnt
    denominator_T:=hdt
  }⟩⟩
  intro i
  exact linear_relation_contact_order_one _ _ _ _ _ B.U B.V W.W B.relPrime
    B.U_omits B.V_omits W.omits (W.node i)
end

/- The local maps only need the order-one equation and the two exact
seed degrees. Multiplication by the initial form is injective. -/
section
open MvPolynomial
open K1_11 (V J filtered filteredMul filteredMul_injective mem_filteredMul_range_iff
  sourceWeights sourceBounds source_filtered_finrank JetSpace jetSpace_finrank sourceToJet
  contactShift contactLift contactWeight contactShift_parameter_weights
  truncated_mul_mem_jet contact_product_not_high_order
  jetSpace_support_bound)
open K1_11 (exists_kernel_outside)
abbrev Multipliers (F:Type*) [Field F] (b:Bank):=JetSpace F 2 (b.s - b.dS) (b.t - b.dT)
abbrev Source (F:Type*) [Field F] (b:Bank):=
  filtered (F:=F) (sourceWeights 131071) (sourceBounds weightedCutoff 5 b.s b.t)
variable {F:Type*} [Field F]

structure ContactData (N:ℕ) (L:MvPolynomial (Fin 5) F) (b:Bank) where
  x:Fin N → F
  first:Fin N → F
  firstSlope:Fin N → F
  second:Fin N → F
  secondSlope:Fin N → F
  nonzero:L ≠ 0
  degreeS:L.weightedTotalDegree (sourceWeights 1 2) ≤ b.dS
  degreeT:L.weightedTotalDegree (sourceWeights 1 3) ≤ b.dT
  order_one: ∀ i,(contactLift contactWeight
    (contactShift (x i) (first i) (firstSlope i) (second i) (secondSlope i) L)).natTrailingDegree = 1
variable {N:ℕ} {L:MvPolynomial (Fin 5) F} {b:Bank} {H:ℕ} (D:ContactData N L b)

def ContactData.shifted (i:Fin N) (Q:MvPolynomial (Fin 5) F):=
  contactShift (D.x i) (D.first i) (D.firstSlope i) (D.second i) (D.secondSlope i) Q

private theorem shifted_S (i:Fin N) :
    (D.shifted i L).weightedTotalDegree (sourceWeights 1 2) ≤ b.dS:=by
  apply (contactShift_parameter_weights _ _ _ _ _ L).1.trans
  exact D.degreeS

private theorem shifted_T (i:Fin N) :
    (D.shifted i L).weightedTotalDegree (sourceWeights 1 3) ≤ b.dT:=by
  apply (contactShift_parameter_weights _ _ _ _ _ L).2.trans
  exact D.degreeT

private theorem shifted_ne (i:Fin N):D.shifted i L ≠ 0:=by
  intro hz
  have hh:=D.order_one i
  change (contactLift contactWeight (D.shifted i L)).natTrailingDegree = 1 at hh
  simp [hz] at hh

private theorem bank_s (b:Bank):b.s - b.dS + b.dS = b.s:=by cases b <;> rfl

private theorem bank_t (b:Bank):b.t - b.dT + b.dT = b.t:=by cases b <;> rfl
def localMultiply (i:Fin N):Multipliers F b →ₗ[F] JetSpace F 3 b.s b.t where
  toFun Q:= ⟨weightedTruncation contactWeight 4 (D.shifted i L * Q.val),by
    simpa only [bank_s,bank_t] using
      truncated_mul_mem_jet 2 (b.s-b.dS) (b.t-b.dT) b.dS b.dT (D.shifted i L)
        (shifted_S D i) (shifted_T D i) Q⟩
  map_add' Q R:=by apply Subtype.ext; simp [mul_add]
  map_smul' a Q:=by apply Subtype.ext; simp

private theorem localMultiply_injective (i:Fin N) :
    Function.Injective (localMultiply D i):=by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro Q hQ
  by_contra hn
  have hprod:weightedTruncation contactWeight 4 (D.shifted i L * Q.val) = 0:=
    congrArg (fun x:JetSpace F 3 b.s b.t => x.val) hQ
  have hhigh:= (weightedTruncation_eq_zero_iff _ _ _).mp hprod
  have hQn:Q.val ≠ 0:=fun hz => hn (Subtype.ext hz)
  exact contact_product_not_high_order contactWeight 4 (D.shifted i L) Q.val
    (D.order_one i) (shifted_ne D i) hQn (jetSpace_support_bound _ _ _ Q) hhigh
abbrev LocalSpace (i:Fin N):=
  (JetSpace F 3 b.s b.t) ⧸ LinearMap.range (localMultiply D i)

theorem local_finrank (i:Fin N) :
    Module.finrank F (LocalSpace D i) = J 4 b.s b.t - J 3 (b.s-b.dS) (b.t-b.dT):=by
  have hq:=Submodule.finrank_quotient_add_finrank (LinearMap.range (localMultiply D i))
  rw [LinearMap.finrank_range_of_inj (localMultiply_injective D i),jetSpace_finrank,
    jetSpace_finrank] at hq
  change Module.finrank F (LocalSpace D i) + J 3 (b.s-b.dS) (b.t-b.dT) = J 4 b.s b.t at hq
  omega

private def nodeMap (i:Fin N):Source F b →ₗ[F] LocalSpace D i:=
  (LinearMap.range (localMultiply D i)).mkQ.comp
    (sourceToJet weightedCutoff 131071 5 b.s b.t 3 (D.x i) (D.first i) (D.firstSlope i) (D.second i) (D.secondSlope i))

private theorem localContact (Q:Source F b) (i:Fin N) (hi:nodeMap D i Q = 0) :
    ∃ R:Multipliers F b,D.shifted i Q.val - D.shifted i L * R.val ∈
      restrictWeightedOrder contactWeight 4:=by
  have hmem:sourceToJet weightedCutoff 131071 5 b.s b.t 3 (D.x i)
      (D.first i) (D.firstSlope i) (D.second i) (D.secondSlope i) Q ∈
      LinearMap.range (localMultiply D i):=
    (Submodule.Quotient.mk_eq_zero _).mp hi
  obtain ⟨R,hR⟩:=hmem
  refine ⟨R,(weightedTruncation_eq_zero_iff _ _ _).mp ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val hR).symm

theorem exists_quotient_source (h e:ℕ) (hmin:b.eligible h H) (hmax:h ≤ heightCap)
    (hH:H + e = h) (hN:N + e = 262144)
    (hdeg: ∀ j,L.weightedTotalDegree (sourceWeights 131071 j) = b.relationBounds H j) :
    ∃ Q:Source F b,¬ L ∣ Q.val ∧ ∀ i,∃ R:Multipliers F b,
      D.shifted i Q.val - D.shifted i L * R.val ∈ restrictWeightedOrder contactWeight 4:=by
  have hupper:H ≤ 33949:=by
    have hh:h ≤ 33949:=hmax
    omega
  have hD:weightedCutoff = 718531:=rfl
  have hfit: ∀ i,b.relationBounds H i ≤ sourceBounds weightedCutoff 5 b.s b.t i:=by
    intro i
    cases b <;> fin_cases i <;>
      simp [Bank.relationBounds,Bank.s,Bank.t,Bank.dS,Bank.dT,sourceBounds,hD] <;> omega
  have hshift: (fun i => sourceBounds weightedCutoff 5 b.s b.t i - b.relationBounds H i) =
      sourceBounds (weightedCutoff - 131071 - H) 4 (b.s-b.dS) (b.t-b.dT):=by
    funext i
    fin_cases i <;> simp [sourceBounds,Bank.relationBounds,hD]
    omega
  let mult:=filteredMul (sourceWeights 131071) (sourceBounds weightedCutoff 5 b.s b.t)
    (b.relationBounds H) L D.nonzero hdeg hfit
  have hdimMult:Module.finrank F (LinearMap.range mult) =
      V (weightedCutoff - 131071 - H) 131071 4 (b.s-b.dS) (b.t-b.dT):=by
    rw [LinearMap.finrank_range_of_inj
      (filteredMul_injective _ _ _ L D.nonzero hdeg hfit),hshift,source_filtered_finrank]
  have hdimLocal:Module.finrank F (∀ i:Fin N,LocalSpace D i) =
      N * (J 4 b.s b.t - J 3 (b.s-b.dS) (b.t-b.dT)):=by
    let (i:Fin N):Module.Free F (LocalSpace D i):=Module.Free.of_divisionRing F _
    rw [Module.finrank_pi_fintype]
    simp only [local_finrank D,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have hdim:Module.finrank F (∀ i:Fin N,LocalSpace D i) +
      Module.finrank F (LinearMap.range mult) < Module.finrank F (Source F b):=by
    rw [hdimLocal,hdimMult,source_filtered_finrank]
    exact bank_surplus b h H e N hmin hmax hH hN
  let:Module F (∀ i:Fin N,LocalSpace D i):=Pi.module _ _ _
  have hk:=exists_kernel_outside (G:= ∀ i:Fin N,LocalSpace D i)
    (LinearMap.pi (nodeMap D)) (LinearMap.range mult) hdim
  obtain ⟨Q,hQ,hnot⟩:=hk
  exact ⟨Q,(mem_filteredMul_range_iff _ _ _ L D.nonzero hdeg hfit Q).not.mp hnot,
    fun i => localContact D Q i (congrFun hQ i)⟩
end

/- Fourfold vanishing and elimination. All choices use the actual marks,
so the same section works for the two ranks and for arbitrary hits. -/
section
open MvPolynomial
open K1_11 (contactShift contactLift contactLift_X_pow_dvd_iff mem_indexedSupport)
open K1_11 (contactWeight contactDecoderImages decoder_contact_composition contactDecoderImages_vanish
  decoder_eval_degree eq_zero_of_many_contacts decoder_contact_multiplicity decoderImages
  sourceWeights mem_filtered nodes_injective indexedSupport indexedSupport_card
  scalarWeightY scalarWeightYS scalarWeightT scalarEliminant
  scalarEliminant_ne_zero polynomialView_source_coefficients clearedEval_weight_bound
  polynomialView scalarEliminant_annihilates)
open K1_11 (scalar_total_weight_le)

/-- The two contact equalities of Fast065 at 26c6d07, lines 4899–4902,
as in ContactSupport6979. Kept local to the new rank namespace. -/
def correctOn (u:Words) {deleted:Finset I} (P:Puncture deleted)
    (Q Q' :Polynomial K) (s t:K) (S:Finset (Fin P.N)):Prop:=
  ∀ i ∈ S,Q.eval (P.nodes i) = u 0 (P.index i) + s * u 1 (P.index i) ∧
    Q'.eval (P.nodes i) = u 0 (P.index i) ^ p + t * u 1 (P.index i) ^ p

variable {u:Words} {deleted:Finset I} {P:Puncture deleted} {b:Bank} {H:ℕ}
    (D:ContactInput u P b H)

def ContactInput.shifted (_D:ContactInput u P b H) (i:Fin P.N) (Q:MvPolynomial (Fin 5) K):=
  contactShift (P.nodes i) (u 0 (P.index i)) (u 1 (P.index i))
    (u 0 (P.index i) ^ p) (u 1 (P.index i) ^ p) Q
def asContactData:ContactData P.N D.L b where
  x:=P.nodes
  first:=fun i => u 0 (P.index i)
  firstSlope:=fun i => u 1 (P.index i)
  second:=fun i => u 0 (P.index i) ^ p
  secondSlope:=fun i => u 1 (P.index i) ^ p
  nonzero:=D.L_ne
  degreeS:=le_of_eq (D.degrees 2)
  degreeT:=le_of_eq (D.degrees 3)
  order_one:=D.order_one

theorem contact_order_one_mem {σ:Type*} (v:σ → ℕ) (L:MvPolynomial σ K)
    (hL: (contactLift v L).natTrailingDegree = 1):L ∈ restrictWeightedOrder v 1:=by
  apply (contactLift_X_pow_dvd_iff v 1 L).mp
  apply Polynomial.X_pow_dvd_iff.mpr
  intro d hd
  apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
  omega

theorem mark_degree {u:Words} {γ:K} (M:BadMark u γ) :
    M.decoder.natDegree ≤ 131071:=by
  apply Polynomial.natDegree_le_of_degree_le
  exact Order.le_of_lt_succ (show M.decoder.degree < (131072:ℕ) from M.degree)

theorem correctOn_mark {u:Words} {deleted:Finset I} (P:Puncture deleted)
    {γ:K} (M:BadMark u γ) :
    correctOn u P M.decoder (M.decoder.map twist) γ (γ ^ p) (indexedSupport P M.support):=by
  intro i hi
  have h:=M.hits (P.index i) ((mem_indexedSupport P M.support i).mp hi)
  refine ⟨h,?_⟩
  change (M.decoder.map twist).eval (node (P.index i)) =
    u 0 (P.index i) ^ p + γ ^ p * u 1 (P.index i) ^ p
  rw [Strata.eval_coefficient_map twist M.decoder _ (Native.native_domain_fixed (P.index i)),h]
  simp only [map_add,map_mul,P0.twist,frobenius_def]

theorem bank_cancel (b:Bank):1 + (b.dT - 1) = b.dT:=by cases b <;> rfl

private theorem relation_on_support (hH:H ≤ 33949) (Q Q' :Polynomial K)
    (hQ:Q.natDegree ≤ 131071) (hQ' :Q'.natDegree ≤ 131071)
    (s t:K) (S:Finset (Fin P.N)) (hS:agreement ≤ S.card) (hc:correctOn u P Q Q' s t S) :
    aeval (decoderImages Q Q' s t) D.L = 0:=by
  apply eq_zero_of_many_contacts S P.nodes nodes_injective 1
  · intro i hi
    have ho:=contact_order_one_mem contactWeight (D.shifted i D.L) (D.order_one i)
    have hd:=pow_dvd_eval₂Hom_of_mem_restrictWeightedOrder Polynomial.C ho
      (contactDecoderImages_vanish _ _ _ _ _ s t Q Q' (hc i hi).1 (hc i hi).2)
    change (Polynomial.X-Polynomial.C (P.nodes i))^1 ∣
      aeval (contactDecoderImages (P.nodes i) (u 0 (P.index i)) (u 1 (P.index i))
        (u 0 (P.index i)^p) (u 1 (P.index i)^p) s t Q Q') (D.shifted i D.L) at hd
    rwa [ContactInput.shifted,decoder_contact_composition] at hd
  · have hdeg:D.L.weightedTotalDegree (sourceWeights 131071 0) ≤ 131071+H:=
      le_of_eq (D.degrees 0)
    have hd:=decoder_eval_degree 131071 (131071+H) D.L hdeg Q Q' hQ hQ' s t
    change 179633 ≤ S.card at hS
    omega

theorem exists_two_decoder_source (h:ℕ) (hmin:b.eligible h H) (hmax:h ≤ heightCap)
    (hH:H + deleted.card = h) :
    ∃ G:Source K b,¬ D.L ∣ G.val ∧
      ∀ (Q Q' :Polynomial K),Q.natDegree ≤ 131071 → Q'.natDegree ≤ 131071 →
        ∀ (s t:K) (S:Finset (Fin P.N)),agreement ≤ S.card → correctOn u P Q Q' s t S →
          aeval (decoderImages Q Q' s t) G.val = 0:=by
  obtain ⟨G,hnot,hnode⟩:=exists_quotient_source (asContactData D) h deleted.card hmin hmax hH P.size D.degrees
  refine ⟨G,hnot,?_⟩
  intro Q Q' hQ hQ' s t S hS hc
  have hmax' :h ≤ 33949:=hmax
  have hrel:=relation_on_support D (by omega) Q Q' hQ hQ' s t S hS hc
  apply eq_zero_of_many_contacts S P.nodes nodes_injective 4
  · intro i hi
    obtain ⟨R,hR⟩:=hnode i
    exact decoder_contact_multiplicity 4 _ _ _ _ _ s t Q Q' G.val D.L R.val
      (hc i hi).1 (hc i hi).2 hrel hR
  · have hd:=decoder_eval_degree 131071 weightedCutoff G.val
      ((mem_filtered _ _ _).mp G.property 0) Q Q' hQ hQ' s t
    change _ ≤ 718531 at hd
    change 179633 ≤ S.card at hS
    omega

def selectMarks {u:Words} {T:TwoActive u} {R:Relation T} (D:Reduction u T R)
    {Γ:Finset K} (hΓ:BadFamily u Γ) (hn: ∀ γ ∈ Γ,Normal u γ) :
    Marks u (fixedNodes R) Γ:=by
  let M:=fun γ hγ => Classical.choice (bad_mark u Γ hΓ γ hγ)
  exact ⟨M,fun γ hγ i hi => (Finset.disjoint_left.mp
    (mark_disjoint D (hn γ hγ) (M γ hγ))) hi⟩

theorem exists_annihilator {u:Words} {deleted:Finset I} {P:Puncture deleted}
    {b:Bank} {H:ℕ} (C:ContactInput u P b H) (h:ℕ)
    (hmin:b.eligible h H) (hmax:h ≤ heightCap) (hH:H + deleted.card = h)
    {Γ:Finset K} (F:Marks u deleted Γ):Nonempty (Annihilator F b):=by
  obtain ⟨G,hG,hgAnn⟩:=exists_two_decoder_source C h hmin hmax hH
  let Q:=scalarEliminant 5 G.val C.numerator C.denominator
  have hne:Q ≠ 0:=scalarEliminant_ne_zero weightedCutoff 131071 5 b.s b.t
    G.val C.L G.property hG C.numerator C.denominator C.denominator_ne C.linear C.primitive
  obtain ⟨hY,hS,hT⟩:=polynomialView_source_coefficients weightedCutoff 131071 5 b.s b.t G.val G.property
  have hy:Q.weightedTotalDegree scalarWeightY ≤ 5:=by
    simpa [Q,scalarEliminant] using
      clearedEval_weight_bound scalarWeightY 5 5 1 1 0 (polynomialView G.val)
        C.numerator C.denominator (by simpa using hY) C.numerator_Y C.denominator_Y (by omega)
  have hs:Q.weightedTotalDegree scalarWeightYS ≤ b.a:=by
    simpa [Q,scalarEliminant,Bank.a] using
      clearedEval_weight_bound scalarWeightYS 5 b.s 0 b.dS b.dS (polynomialView G.val)
        C.numerator C.denominator (by simpa using hS) C.numerator_S C.denominator_S (by omega)
  have ht:Q.weightedTotalDegree scalarWeightT ≤ b.b:=by
    simpa [Q,scalarEliminant,Bank.b] using
      clearedEval_weight_bound scalarWeightT 5 b.t 1 b.dT (b.dT-1) (polynomialView G.val)
        C.numerator C.denominator (by simpa using hT) C.numerator_T C.denominator_T (bank_cancel b).ge
  refine ⟨⟨Q,hne,hy,hs,ht,scalar_total_weight_le Q b.a b.b hs ht,?_⟩⟩
  intro γ hγ
  let M:=F.mark γ hγ
  let S:=indexedSupport P M.support
  have hS:agreement ≤ S.card:=by
    rw [indexedSupport_card P M.support (F.survives γ hγ)]
    exact M.agreement
  have hd:=mark_degree M
  have hd' : (M.decoder.map twist).natDegree ≤ 131071:=
    Polynomial.natDegree_map_le.trans hd
  have hcorrect:=correctOn_mark P M
  have hmax' :h ≤ 33949:=hmax
  have hrel:=relation_on_support C (by omega) _ _ hd hd' γ (γ ^ p) S hS hcorrect
  exact scalarEliminant_annihilates weightedCutoff 131071 5 b.s b.t G.val C.L G.property
    C.numerator C.denominator C.linear _ _ γ (γ^p) hrel
    (hgAnn _ _ hd hd' γ (γ^p) S hS hcorrect)
end

/- Cover by regular derivative charts. Every point remembers its original
label, including when the elimination denominator vanishes. -/
section
open MvPolynomial
open K1_11 (scalarWeightTotal)
open K1_11_3 (SimpleRoot derivativeChart exists_simple_derivative_at_root)
open K1_11_3 (exceptions specializeY yView_degree specializeY_eval specializeY_iterate specializeY_derivative)
open K1_11_3 (centerPoint atCenter atCenter_degree numerator numerator_degree denominator eval_atCenter
  pderiv_atCenter numerator_eval_degree denominator_degree reconstruct
  natDegree_le_of_degree_lt_succ)

/-- Before specialization, each differentiation in the decoder variable
lowers the weighted degree bound by one. -/
theorem derivative_degree (G:MvPolynomial (Fin 4) K) (E:ℕ)
    (hG:G.weightedTotalDegree scalarWeightTotal ≤ E) (j:ℕ) :
    (derivativeChart G j).weightedTotalDegree scalarWeightTotal ≤ E - j:=by
  induction j with
  | zero => exact hG
  | succ j ih =>
      unfold derivativeChart
      rw [Function.iterate_succ_apply']
      exact (weightedTotalDegree_pderiv_le_sub scalarWeightTotal 1 (derivativeChart G j)).trans
        ((Nat.sub_le_sub_right ih 1).trans_eq (by omega:E - j - 1 = E - j.succ))

theorem assign {u:Words} {deleted:Finset I} {Γ:Finset K}
    {F:Marks u deleted Γ} {b:Bank} (A:Annihilator F b) :
    ∃ (exceptional:Finset K) (charts:Fin 5 → Finset K),
      exceptional.card ≤ b.zeroFee ∧
      (∀ γ ∈ Γ,γ ∈ exceptional ∨ ∃ j,γ ∈ charts j) ∧
      ∀ j,∃ hsub:charts j ⊆ Γ,∀ γ (hγ:γ ∈ charts j),
        SimpleRoot (derivativeChart A.Q j) (F.mark γ (hsub hγ)).decoder γ (γ ^ p):=by
  classical
  obtain ⟨exceptional,hfee,hex⟩:=exceptions A.Q A.nonzero p b.a b.b (by decide)
    (by cases b <;> decide) A.degreeS A.degreeT Γ
  have hassign (γ:K) (hγ:γ ∈ Γ) (hn:γ ∉ exceptional) :
      ∃ j:Fin 5,SimpleRoot (derivativeChart A.Q j) (F.mark γ hγ).decoder γ (γ ^ p):=by
    let f:=specializeY A.Q γ (γ ^ p)
    have hdeg:f.natDegree ≤ 5:=
      (Polynomial.natDegree_map_le).trans ((yView_degree A.Q).le.trans A.degreeY)
    have hroot:f.IsRoot (F.mark γ hγ).decoder:=
      (specializeY_eval A.Q _ γ (γ ^ p)).trans (A.vanishes γ hγ)
    obtain ⟨j,hj,hz,hnz⟩:=exists_simple_derivative_at_root p 5 f
      (hex γ hγ hn) hdeg (by decide) _ hroot
    refine ⟨⟨j,hj⟩,?_,?_⟩
    · rw [← specializeY_eval,specializeY_iterate]
      exact hz
    · rw [← specializeY_eval,specializeY_derivative,specializeY_iterate]
      exact hnz
  let charts (j:Fin 5):=Γ.filter fun γ =>
    ∃ hγ:γ ∈ Γ,SimpleRoot (derivativeChart A.Q j) (F.mark γ hγ).decoder γ (γ ^ p)
  refine ⟨exceptional,charts,hfee,?_,?_⟩
  · intro γ hγ
    by_cases he:γ ∈ exceptional
    · exact Or.inl he
    · obtain ⟨j,hj⟩:=hassign γ hγ he
      exact Or.inr ⟨j,Finset.mem_filter.mpr ⟨hγ,hγ,hj⟩⟩
  · intro j
    refine ⟨fun _ hγ => (Finset.mem_filter.mp hγ).1,?_⟩
    intro γ hγ
    obtain ⟨_,h⟩:= (Finset.mem_filter.mp hγ).2
    exact h

private theorem build_chart
    {u:Words} {deleted:Finset I} (P:Puncture deleted)
    {Γ:Finset K} (F:Marks u deleted Γ) (b:Bank) (j:Fin 5)
    (Λ:Finset K) (hsub:Λ ⊆ Γ) (hne:Λ.Nonempty)
    (G:MvPolynomial (Fin 4) K) (hG:G.weightedTotalDegree scalarWeightTotal ≤ b.chartDegree j)
    (hroot: ∀ γ (hγ:γ ∈ Λ),
      SimpleRoot G (F.mark γ (hsub hγ)).decoder γ (γ ^ p)) :
    Nonempty (TaylorChart u P F b j Λ):=by
  classical
  let point (γ:K):Fin 3 → Frac:=if h:γ ∈ Λ then
    centerPoint (F.mark γ (hsub h)).decoder γ (γ ^ p) else fun _ => 0
  have hpnt (γ:K) (hγ:γ ∈ Λ) :
      point γ = centerPoint (F.mark γ (hsub hγ)).decoder γ (γ ^ p):=by
    simp [point,hγ]
  refine ⟨{
    subset:=hsub
    equation:=atCenter G
    equation_ne:= ?_
    equation_degree:= (atCenter_degree G).trans hG
    numerator:=K1_11_3.numerator G 131071
    numerator_degree:=numerator_degree _ _
    denominator:=K1_11_3.denominator G 131071
    cut_degree:= ?_
    point:=point
    slope:=fun γ hγ => by rw [hpnt γ hγ]; rfl
    on_equation:=fun γ hγ => by rw [hpnt γ hγ,eval_atCenter,(hroot γ hγ).1,map_zero]
    regular:= ?_
    reconstruction:= ?_ }⟩
  · obtain ⟨γ,hγ⟩:=hne
    have hn:= (hroot γ hγ).2
    intro hz
    apply hn
    apply (IsFractionRing.injective (Polynomial K) Frac)
    rw [map_zero,← eval_atCenter,← pderiv_atCenter,hz,map_zero,map_zero]
  · intro i
    unfold nodeCut
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact numerator_eval_degree K1_11_3_1.proof G 131071 (b.chartDegree j)
        ((by decide:2 ≤ 3).trans (chart_degree_ge b j)) hG _
    · apply (totalDegree_mul _ _).trans
      have ha: (C (σ:=Fin 3) (algebraMap K Frac (u 0 (P.index i))) +
          MvPolynomial.X 1 * C (algebraMap K Frac (u 1 (P.index i)))).totalDegree ≤ 1:=by
        exact (totalDegree_add _ _).trans (max_le (by simp)
          ((totalDegree_mul _ _).trans (by simp)))
      exact Nat.add_le_add (denominator_degree G 131071 (b.chartDegree j) hG) ha
  · intro γ hγ
    rw [hpnt γ hγ,K1_11_3.denominator,map_pow,eval_atCenter]
    exact pow_ne_zero _ (fun h => (hroot γ hγ).2
      ((IsFractionRing.injective (Polynomial K) Frac) (h.trans (map_zero _).symm)))
  · intro γ hγ
    rw [hpnt γ hγ]
    apply reconstruct K1_11_3_2.proof
    · exact natDegree_le_of_degree_lt_succ (F.mark γ (hsub hγ)).degree
    · exact (hroot γ hγ).1
    · intro n hn
      have pp:=CharP.char_is_prime_of_two_le K p (by decide)
      intro hz
      have hn' :=pp.dvd_factorial.mp ((CharP.cast_eq_zero_iff K p _).mp hz)
      exact (not_lt_of_ge (hn'.trans hn)) (by decide)

theorem chart_cover {u:Words} {deleted:Finset I} (P:Puncture deleted)
    {Γ:Finset K} {F:Marks u deleted Γ} {b:Bank} (A:Annihilator F b) :
    ∃ (exceptional:Finset K) (charts:Fin 5 → Finset K),
      exceptional.card ≤ b.zeroFee ∧
      (∀ γ ∈ Γ,γ ∈ exceptional ∨ ∃ j,γ ∈ charts j) ∧
      ∀ j,charts j = ∅ ∨ Nonempty (TaylorChart u P F b j (charts j)):=by
  obtain ⟨exceptional,charts,hfee,hcover,hcharts⟩:=assign A
  refine ⟨exceptional,charts,hfee,hcover,fun j => ?_⟩
  rcases (charts j).eq_empty_or_nonempty with he | hn
  · exact Or.inl he
  · obtain ⟨hsub,hroot⟩:=hcharts j
    exact Or.inr (build_chart P F b j (charts j) hsub hn (derivativeChart A.Q j)
      (derivative_degree A.Q b.E A.degreeTotal j.val) hroot)
end

/- Any pencil of decoders costs at most the complement of one
support plus its own label. This also handles persistent chart cuts. -/
section
open Polynomial
open K1_9 (pencil)

theorem pencil_count {u:Words} (Γ:Finset K)
    (M: ∀ z ∈ Γ,BadMark u z) {P Q: (Polynomial K)} (hP:P.degree < k)
    (hQ:Q.degree < k) (h: ∀ z (hz:z ∈ Γ),(M z hz).decoder = pencil P Q z) :
    Γ.card ≤ t + 1:=by
  classical
  by_cases hΓ:Γ.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hΓ]
  obtain ⟨r,hr⟩:=hΓ
  let S:= (M r hr).support
  let nonjoint (i:I):=P.eval (node i) ≠ u 0 i ∨ Q.eval (node i) ≠ u 1 i
  have hits {z:K} (hz:z ∈ Γ) {i:I} (hi:i ∈ (M z hz).support) :
      P.eval (node i) + z * Q.eval (node i) = u 0 i + z * u 1 i:=by
    simpa only [h z hz,pencil,eval_add,eval_mul,eval_C] using (M z hz).hits i hi
  have unique {z t:K} (hz:z ∈ Γ) (ht:t ∈ Γ) {i:I}
      (hi:i ∈ (M z hz).support) (hj:i ∈ (M t ht).support) (hn:nonjoint i):z = t:=by
    exact K1_11.seed_eq_of_mismatch (F:=K) (hits hz hi) (hits ht hj) hn
  have witness (z: ↥(Γ.erase r)) :
      ∃ i ∈ (M z.val (Finset.mem_erase.mp z.property).2).support,nonjoint i:=by
    let W:=M z.val (Finset.mem_erase.mp z.property).2
    by_contra hw
    apply W.nonjoint
    refine ⟨⟨P,hP,?_⟩,⟨Q,hQ,?_⟩⟩
    · intro i hi
      by_contra hn
      exact hw ⟨i,hi,Or.inl hn⟩
    · intro i hi
      by_contra hn
      exact hw ⟨i,hi,Or.inr hn⟩
  choose f hf hn using witness
  let g: ↥(Γ.erase r) → ↥((Finset.univ:Finset I) \ S):=fun z =>
    ⟨f z,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hi =>
      (Finset.mem_erase.mp z.property).1 (unique (Finset.mem_erase.mp z.property).2 hr (hf z) hi (hn z))⟩⟩
  have hg:Function.Injective g:=by
    intro z t hzt
    have he:f z = f t:=congrArg Subtype.val hzt
    apply Subtype.ext
    have ht:=hf t
    rw [← he] at ht
    exact unique (Finset.mem_erase.mp z.property).2 (Finset.mem_erase.mp t.property).2 (hf z) ht (hn z)
  have hcard:=Finset.card_le_card_of_injective hg
  have he:=Finset.card_erase_add_one hr
  have hS:agreement ≤ S.card:= (M r hr).agreement
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,IRSProfile.card_index] at hcard
  change 179633 ≤ S.card at hS
  change Γ.card ≤ 82512
  omega
end

section
open MvPolynomial
open K1_11 (indexedSupport mem_indexedSupport indexedSupport_card nodes_injective)
open K1_11 (ncard_inter_filter surface_count_with_terminal)
variable {u:Words} {deleted:Finset I} {P:Puncture deleted}
  {Γ Λ:Finset K} {F:Marks u deleted Γ} {b:Bank}

private theorem pencil_bad_count (hsub:Λ ⊆ Γ) (P₀ P₁:Polynomial K)
    (h₀:P₀.degree < (131072:ℕ)) (h₁:P₁.degree < (131072:ℕ))
    (pencil: ∀ γ (hγ:γ ∈ Λ),
      (F.mark γ (hsub hγ)).decoder = P₀ + Polynomial.C γ * P₁) :
    Λ.card ≤ P.N:=by
  rcases Λ.eq_empty_or_nonempty with he | ⟨γ,hγ⟩
  · rw [he,Finset.card_empty]
    exact Nat.zero_le _
  have hbound:=pencil_count (u:=u) (P:=P₀) (Q:=P₁) Λ
    (fun z hz => F.mark z (hsub hz)) h₀ h₁ pencil
  let M:=F.mark γ (hsub hγ)
  have hsize:agreement ≤ P.N:=by
    have h:=Finset.card_le_univ (indexedSupport P M.support)
    rw [Fintype.card_fin,indexedSupport_card P M.support (F.survives γ (hsub hγ))] at h
    exact M.agreement.trans h
  exact hbound.trans ((by decide:t + 1 ≤ agreement).trans hsize)
variable {j:Fin 5} (chart:TaylorChart u P F b j Λ)

theorem chart_cut_iff (γ:K) (hγ:γ ∈ Λ) (i:Fin P.N) :
    MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0 ↔
      (F.mark γ (chart.subset hγ)).decoder.eval (P.nodes i) =
        u 0 (P.index i) + γ * u 1 (P.index i):=by
  let val:=MvPolynomial.eval (chart.point γ)
  let x:=algebraMap K Frac (P.nodes i)
  change val (nodeCut u P chart.numerator chart.denominator i) = 0 ↔ _
  have heval:=Polynomial.eval_map_apply val (C x) (p:=chart.numerator)
  unfold nodeCut
  change val (chart.numerator.eval (C x) - _) = 0 ↔ _
  rw [map_sub,← heval]
  change (chart.numerator.map val).eval (val (C x)) - _ = 0 ↔ _
  rw [show val (C x) = x by simp [val],show chart.numerator.map val = _ from chart.reconstruction γ hγ]
  rw [Polynomial.eval_mul,Polynomial.eval_C,show x = algebraMap K Frac (P.nodes i) from rfl,
    Polynomial.eval_map_apply,map_mul,map_add,map_mul]
  simp only [val,eval_C,eval_X,chart.slope γ hγ]
  rw [← map_mul,← map_add,sub_eq_zero]
  constructor
  · intro h
    exact (algebraMap K Frac).injective (mul_left_cancel₀ (chart.regular γ hγ) h)
  · intro h
    rw [h]

theorem chart_persistent (J:Ideal (MvPolynomial (Fin 3) Frac)) (W:Finset K) (hW:W ⊆ Λ)
    (hzero: ∀ γ ∈ W,chart.point γ ∈ zeroLocus Frac J)
    (hpersist:131072 ≤ {i | nodeCut u P chart.numerator chart.denominator i ∈ J}.ncard) :
    W.card ≤ P.N:=by
  classical
  let keep:=Finset.univ.filter fun i => nodeCut u P chart.numerator chart.denominator i ∈ J
  have hk:131072 ≤ keep.card:=by
    rw [← Set.ncard_coe_finset]
    exact hpersist.trans_eq (congrArg Set.ncard (by ext i; simp [keep]))
  obtain ⟨S,hS,hcard⟩:=Finset.exists_subset_card_eq hk
  let P₀:=Lagrange.interpolate S P.nodes (fun i => u 0 (P.index i))
  let P₁:=Lagrange.interpolate S P.nodes (fun i => u 1 (P.index i))
  have hinj:Set.InjOn P.nodes (S:Set (Fin P.N)):=nodes_injective.injOn
  have hd₀:P₀.degree < (131072:ℕ):=by
    simpa only [P₀,hcard] using Lagrange.degree_interpolate_lt (fun i => u 0 (P.index i)) hinj
  have hd₁:P₁.degree < (131072:ℕ):=by
    simpa only [P₁,hcard] using Lagrange.degree_interpolate_lt (fun i => u 1 (P.index i)) hinj
  apply pencil_bad_count (P:=P) (F:=F) (fun _ hg => chart.subset (hW hg)) P₀ P₁ hd₀ hd₁
  intro γ hγ
  let M:=F.mark γ (chart.subset (hW hγ))
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S hinj
  · rw [hcard]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (mark_degree M)))
  · rw [hcard]
    have hm: (Polynomial.C γ * P₁).degree ≤ P₁.degree:=by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      simpa only [zero_add] using add_le_add_left (Polynomial.degree_C_le (a:=γ)) P₁.degree
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hd₀ (hm.trans_lt hd₁))
  · intro i hi
    have hcut:nodeCut u P chart.numerator chart.denominator i ∈ J:= (Finset.mem_filter.mp (hS hi)).2
    have hz:MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0:=
      hzero γ hγ _ hcut
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    exact (chart_cut_iff chart γ (hW hγ) i).mp hz |>.trans (by
      rw [Lagrange.eval_interpolate_at_node _ hinj hi,Lagrange.eval_interpolate_at_node _ hinj hi])
end

section
open MvPolynomial
open K1_11 (indexedSupport mem_indexedSupport indexedSupport_card)
open K1_11 (ncard_inter_filter surface_count_with_terminal)
variable {u:Words} {deleted:Finset I} {P:Puncture deleted}
  {Γ Λ:Finset K} {F:Marks u deleted Γ} {b:Bank}

private theorem chart_agreements {j:Fin 5} (chart:TaylorChart u P F b j Λ) (γ:K) (hγ:γ ∈ Λ) :
    179633 ≤ {i | MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0}.ncard:=by
  let M:=F.mark γ (chart.subset hγ)
  have hsub: (indexedSupport P M.support:Set (Fin P.N)) ⊆
      {i | MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0}:=by
    intro i hi
    exact (chart_cut_iff chart γ hγ i).mpr (M.hits _ ((mem_indexedSupport P M.support i).mp hi))
  have h:=Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset,indexedSupport_card P M.support (F.survives γ (chart.subset hγ))] at h
  exact M.agreement.trans h

theorem chart_count {u:Words} {deleted:Finset I} {P:Puncture deleted}
    {Γ Λ:Finset K} {F:Marks u deleted Γ} {b:Bank} {j:Fin 5}
    (chart:TaylorChart u P F b j Λ): (Λ.card:ℚ) ≤ chartFee b j:=by
  classical
  let S:=Λ.image chart.point
  let R:ℚ:=chartRate b j
  have hRbig: (262144:ℚ) ≤ R:=bank_rate_ge b j
  have hone: (1:ℚ) ≤ 262144:=by
    exact_mod_cast (show (1:ℕ) ≤ 262144 by decide)
  have hR:1 ≤ R:=hone.trans hRbig
  have hN:P.N ≤ 262144:=by have:=P.size; omega
  have hinj:Set.InjOn chart.point (Λ:Set K):=by
    intro γ hγ δ hδ he
    apply (algebraMap K Frac).injective
    exact (chart.slope γ hγ).symm.trans ((congrFun he 1).trans (chart.slope δ hδ))
  have hcard:S.card = Λ.card:=Finset.card_image_of_injOn hinj
  let cuts:=nodeCut u P chart.numerator chart.denominator
  have hratio (m:ℕ) (hm:m < 131072) :
      (((Fintype.card (Fin P.N) - m) * b.M j:ℕ):ℚ) ≤ R * ((179633 - m:ℕ):ℚ):=by
    have hnat: (P.N - m) * 48562 ≤ 131073 * (179633 - m):=by omega
    have hrat: ((P.N - m:ℕ):ℚ) * 48562 ≤ 131073 * ((179633 - m:ℕ):ℚ):=by
      exact_mod_cast hnat
    have hh: ((P.N - m:ℕ):ℚ) ≤ (131073/48562:ℚ) * ((179633 - m:ℕ):ℚ):=by
      linarith
    rw [Fintype.card_fin,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hh (by positivity:0 ≤ (b.M j:ℚ))).trans_eq
      (by dsimp [R,chartRate]; ring)
  rw [← hcard]
  refine surface_count_with_terminal chart.equation chart.denominator chart.equation_ne cuts
    (L:=131072) (A:=179633) (by decide) chart.equation_degree chart.cut_degree hR hratio S
    (fun x hx => ?_) (fun x hx => ?_) (fun J hJ => ?_)
  · obtain ⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hx
    exact ⟨chart.on_equation γ hγ,chart.regular γ hγ⟩
  · obtain ⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hx
    exact chart_agreements chart γ hγ
  · let W:=Λ.filter fun γ => chart.point γ ∈ zeroLocus Frac J
    have hW:W ⊆ Λ:=Finset.filter_subset _ _
    have hWimage:W.image chart.point = S.filter (· ∈ zeroLocus Frac J):=by
      ext x
      simp only [W,S,Finset.mem_image,Finset.mem_filter]
      constructor
      · rintro ⟨γ,⟨hγ,hJγ⟩,rfl⟩
        exact ⟨⟨γ,hγ,rfl⟩,hJγ⟩
      · rintro ⟨⟨γ,hγ,rfl⟩,hJγ⟩
        exact ⟨γ,⟨hγ,hJγ⟩,rfl⟩
    have hbound:=chart_persistent chart J W hW (fun γ hγ => (Finset.mem_filter.mp hγ).2) hJ
    rw [ncard_inter_filter,← hWimage,Finset.card_image_of_injOn (hinj.mono hW)]
    exact (by exact_mod_cast hbound.trans hN: (W.card:ℚ) ≤ 262144).trans hRbig
end

private theorem card_from_cover (b:Bank) (Γ exceptional:Finset K)
    (charts:Fin 5 → Finset K) (hfee:exceptional.card ≤ b.zeroFee)
    (hcover: ∀ γ ∈ Γ,γ ∈ exceptional ∨ ∃ j,γ ∈ charts j)
    (hcharts: ∀ j,((charts j).card:ℚ) ≤ chartFee b j) :
    Γ.card ≤ normalCap:=by
  classical
  have hsub:Γ ⊆ exceptional ∪ Finset.univ.biUnion charts:=by
    intro γ hγ
    exact Finset.mem_union.mpr ((hcover γ hγ).imp id (fun ⟨j,hj⟩ =>
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hj⟩))
  have hcount:= (Finset.card_le_card hsub).trans
    (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hbound: (Γ.card:ℚ) ≤ b.zeroFee + ∑ j:Fin 5,chartFee b j:=by
    calc
      (Γ.card:ℚ) ≤ (exceptional.card:ℚ) + ∑ j:Fin 5,((charts j).card:ℚ):=by
        exact_mod_cast hcount
      _ ≤ (b.zeroFee:ℚ) + ∑ j:Fin 5,chartFee b j:=by
        exact add_le_add (by exact_mod_cast hfee) (Finset.sum_le_sum fun j _ => hcharts j)
  have hcap:=hbound.trans (bank_fee b)
  exact_mod_cast hcap

/-- Joint count at full column-direction rank or with a proved
post-deletion lower bound. It uses a single pair of independent seeds. -/
theorem bank_count {u:Words} (hu:FrontRemainder u) {T:TwoActive u}
    {R:Relation T} (D:Reduction u T R) (A:IndependentLift R)
    (hr:columnRank D.U D.V = 4 ∨ 24281 ≤ D.height)
    (Γ:Finset K) (hΓ:BadFamily u Γ) (hn: ∀ γ ∈ Γ,Normal u γ) :
    Γ.card ≤ normalCap:=by
  classical
  have hmax:=relation_height_le hu T
  obtain ⟨B⟩:=reduce_pair D hmax A
  let P:=K1_11.nativePuncture (fixedNodes R)
  let F:=selectMarks D hΓ hn
  obtain ⟨b,hfloor,⟨C⟩⟩:=contact_input B hr hmax P
  obtain ⟨Q⟩:=exists_annihilator C T.height hfloor hmax D.height_eq F
  obtain ⟨exceptional,charts,hfee,hcover,hcharts⟩:=chart_cover P Q
  refine card_from_cover b Γ exceptional charts hfee hcover fun j => ?_
  rcases hcharts j with he | hchart
  · simp only [he,Finset.card_empty,Nat.cast_zero]
    unfold chartFee
    positivity
  · cases hchart with
    | intro chart => exact chart_count chart

theorem rank_four_count {u:Words} (hu:FrontRemainder u) {T:TwoActive u}
    {R:Relation T} (D:Reduction u T R) (hr:columnRank D.U D.V = 4)
    (Γ:Finset K) (hΓ:BadFamily u Γ) (hn: ∀ γ ∈ Γ,Normal u γ) :
    Γ.card ≤ normalCap:=by
  obtain ⟨A⟩:=independent_lift hu T R
  exact bank_count hu D A (Or.inl hr) Γ hΓ hn

/-- This count uses a nonparallel witness. The parallel case is handled
by the norm argument below. -/
theorem rank_three_count {u:Words} (hu:FrontRemainder u) {T:TwoActive u}
    {R:Relation T} {D:Reduction u T R} (B:RankThree u T R D) (h:Nonparallel B)
    (Γ:Finset K) (hΓ:BadFamily u Γ) (hn: ∀ γ ∈ Γ,Normal u γ) :
    Γ.card ≤ normalCap:=by
  rcases Γ.eq_empty_or_nonempty with he | ⟨γ,hγ⟩
  · rw [he,Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨M⟩:=hΓ γ hγ
  obtain ⟨A⟩:=independent_lift hu T R
  exact bank_count hu D A (Or.inr (nonparallel_floor hu B h (hn γ hγ) M)) Γ hΓ hn

/- Parallel directions. Reinsert the deleted locator in the two
contents and in the four outputs before using the norm obstruction.
The degree budget for this operation is the original height. -/
def UnitNorm {u T R D} (B:RankThree u T R D):Prop:=
  sixNorm B.a = sixNorm B.b

namespace Polar
open Polynomial
open K1_9 (pencil fold pencil_degree seedCoeff crossValue CoefficientIdentities
  sixNorm_mul sixNorm_ne_zero seedCoeff_degree map_eval_node pencil_natDegree
  degree_sub_lt eq_on_nodes sixNorm_twist all_card affine_zero residual fold_residual)
open P0_5 (coefficientsAt pow_eq_twist threeUAt_native relationOnAt_native)
abbrev heightBound:ℕ:=heightCap

structure PolarData (u:Words) where
  a: (Polynomial K)
  b: (Polynomial K)
  A:Fin 2 → (Polynomial K)
  Q:K → K → (Polynomial K)
  a_ne:a ≠ 0
  norms_ne:K1.sixNorm a ≠ K1.sixNorm b
  primitive:IsCoprime (A 0) (A 1)
  a_bound:a.natDegree + amplitudeDegree (A 0) (A 1) ≤ heightBound
  b_bound:b.natDegree + amplitudeDegree (A 0) (A 1) ≤ heightBound
  Q_degree: ∀ r s,(Q r s).degree < (k + heightBound:ℕ)
  nodes: ∀ r s i,
    (Q r s).eval (K1_9.node i) =
      a.eval (K1_9.node i) * K1_9.twist ((pencil (A 0) (A 1) r).eval (K1_9.node i)) * fold u s i -
      b.eval (K1_9.node i) * (pencil (A 0) (A 1) s).eval (K1_9.node i) * K1_9.twist (fold u r i)
abbrev PolarData.amp {u:Words} (D:PolarData u):=pencil (D.A 0) (D.A 1)

private theorem polarData_of_set {u:Words} (S:Finset I) (height:ℕ)
    (a b: (Polynomial K)) (A:Fin 2 → (Polynomial K)) (output:P0.Bivar)
    (hh:height + S.card ≤ heightBound)
    (hout:output.degree < (k + height:ℕ))
    (hfirst:a.natDegree + amplitudeDegree (A 0) (A 1) ≤ height)
    (hsecond:b.natDegree + amplitudeDegree (A 0) (A 1) ≤ height)
    (hane:a ≠ 0) (hn:K1.sixNorm a ≠ K1.sixNorm b) (hA:IsCoprime (A 0) (A 1))
    (hc: ∀ i ∉ S,CoefficientIdentities u a b A output i):Nonempty (PolarData u):=by
  classical
  let g:=locator K1_9.node S
  let v (j:ℕ):=g * seedCoeff output j
  have hg:g.natDegree = S.card:=locator_natDegree _ _
  have hd (j:ℕ): (v j).degree < (k + heightBound:ℕ):=by
    have h:=Strata.degree_mul_lt_add g (seedCoeff output j) g.natDegree
      (k + height) le_rfl (seedCoeff_degree _ _ _ hout)
    exact h.trans_le (by exact_mod_cast (show k + height + g.natDegree ≤ k + heightBound by omega))
  have ha: (g * a).natDegree + amplitudeDegree (A 0) (A 1) ≤ heightBound:=by
    have h:=natDegree_mul_le (p:=g) (q:=a)
    omega
  have hb: (g * b).natDegree + amplitudeDegree (A 0) (A 1) ≤ heightBound:=by
    have h:=natDegree_mul_le (p:=g) (q:=b)
    omega
  have hgn:g ≠ 0:= (locator_monic K1_9.node S).ne_zero
  refine ⟨⟨g * a,g * b,A,
    fun r s => pencil (pencil (v 0) (v 1) s) (pencil (v K1.p) (v (K1.p + 1)) s) (K1_9.twist r),
    mul_ne_zero hgn hane,?_,hA,ha,hb,?_,?_⟩⟩
  · intro h
    rw [sixNorm_mul,sixNorm_mul] at h
    exact hn (mul_left_cancel₀ (sixNorm_ne_zero hgn) h)
  · intro r s
    exact pencil_degree (pencil_degree (hd 0) (hd 1) s)
      (pencil_degree (hd K1.p) (hd (K1.p + 1)) s) _
  · intro r s i
    by_cases hi:i ∈ S
    · have hz:g.eval (K1_9.node i) = 0:=locator_eval_zero K1_9.node _ i hi
      simp only [pencil,v,eval_mul,eval_add,eval_C,hz,zero_mul,mul_zero,add_zero,sub_zero]
    obtain ⟨h0,h1,h2,h3⟩:=hc i hi
    simp only [pencil,fold,v,eval_add,eval_mul,eval_C,h0,h1,h2,h3,
      crossValue,map_add,map_mul]
    ring

private theorem amp_natDegree_le {u:Words} (D:PolarData u) (z:K) :
    (D.amp z).natDegree ≤ amplitudeDegree (D.A 0) (D.A 1):=
  pencil_natDegree ..

private theorem PolarData.amp_nonzero_at {u} (D:PolarData u) {r s:K}
    (hrs:r ≠ s) (i:I): (D.amp r).eval (K1_9.node i) ≠ 0 ∨ (D.amp s).eval (K1_9.node i) ≠ 0:=by
  by_contra! hz
  obtain ⟨hr,hs⟩:=hz
  simp only [PolarData.amp,pencil,eval_add,eval_mul,eval_C] at hr hs
  have hb: (r-s) * (D.A 1).eval (K1_9.node i) = 0:=by linear_combination hr - hs
  have h1:= (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hrs)
  have h0: (D.A 0).eval (K1_9.node i) = 0:=by simpa [h1] using hr
  obtain ⟨P,Q,hPQ⟩:=D.primitive
  have h:=congrArg (Polynomial.eval (K1_9.node i)) hPQ
  simp only [eval_add,eval_mul,h0,h1,mul_zero,add_zero,eval_one,zero_ne_one] at h

private def PolarData.cross {u} (D:PolarData u) (r s:K) (P Q: (Polynomial K)): (Polynomial K):=
  D.a * (D.amp r).map K1_9.twist * Q - D.b * D.amp s * P.map K1_9.twist

private theorem PolarData.cross_degree {u} (D:PolarData u) (r s:K)
    {P Q: (Polynomial K)} (hP:P.degree < k) (hQ:Q.degree < k) :
    (D.cross r s P Q).degree < (k + heightBound:ℕ):=by
  have hl: (D.a * (D.amp r).map K1_9.twist).natDegree ≤ heightBound:=
    natDegree_mul_le.trans <|
      (Nat.add_le_add_left (natDegree_map_le.trans (amp_natDegree_le D r)) _).trans D.a_bound
  have hr: (D.b * D.amp s).natDegree ≤ heightBound:=
    natDegree_mul_le.trans <|
      (Nat.add_le_add_left (amp_natDegree_le D s) _).trans D.b_bound
  exact degree_sub_lt
    (Strata.degree_mul_lt_add _ _ heightBound k hl hQ)
    (Strata.degree_mul_lt_add _ _ heightBound k hr (degree_map_le.trans_lt hP))

private theorem PolarData.decoder_identity {u} (D:PolarData u) (z:K)
    (S:Finset I) (P: (Polynomial K)) (hS:agreement ≤ S.card) (hP:P.degree < k)
    (hits: ∀ i ∈ S,P.eval (K1_9.node i) = fold u z i):D.cross z z P P = D.Q z z:=by
  have hcard:= (show k + heightBound ≤ agreement by decide).trans hS
  have hb: ((k + heightBound:ℕ):WithBot ℕ) ≤ S.card:=by exact_mod_cast hcard
  apply eq_on_nodes S _ _ ((D.cross_degree z z hP hP).trans_le hb) ((D.Q_degree z z).trans_le hb)
  intro i hi
  simp only [PolarData.cross,eval_sub,eval_mul,map_eval_node,hits i hi,D.nodes]

private def PolarData.subtract {u} (D:PolarData u) (P Q: (Polynomial K))
    (hP:P.degree < k) (hQ:Q.degree < k):PolarData (residual u P Q) where
  a:=D.a
  b:=D.b
  A:=D.A
  Q r s:=D.Q r s - D.cross r s (pencil P Q r) (pencil P Q s)
  a_ne:=D.a_ne
  norms_ne:=D.norms_ne
  primitive:=D.primitive
  a_bound:=D.a_bound
  b_bound:=D.b_bound
  Q_degree r s:=degree_sub_lt (D.Q_degree r s)
    (D.cross_degree r s (pencil_degree hP hQ r) (pencil_degree hP hQ s))
  nodes r s i:=by
    simp only [eval_sub,D.nodes,PolarData.cross,eval_mul,map_eval_node,fold_residual,map_sub]
    ring

private theorem PolarData.offdiag_zero {u} (D:PolarData u) {r s:K}
    (hr:D.amp r ≠ 0) (hs:D.amp s ≠ 0) (hrr:D.Q r r = 0) (hss:D.Q s s = 0) :
    D.Q r s = 0:=by
  let E:=D.amp s * (D.amp r).map K1_9.twist
  let d:=amplitudeDegree (D.A 0) (D.A 1)
  have hd:d ≤ heightBound:= (Nat.le_add_left _ _).trans D.a_bound
  have hE:E.natDegree ≤ d + d:=natDegree_mul_le.trans
    (Nat.add_le_add (amp_natDegree_le D s) (natDegree_map_le.trans (amp_natDegree_le D r)))
  have hl: (D.b * E).natDegree ≤ heightBound + heightBound:=by
    have hb:D.b.natDegree + d ≤ heightBound:=D.b_bound
    exact natDegree_mul_le.trans (by omega)
  have ht: (D.a.map K1_9.twist * E.map K1_9.twist).natDegree ≤ heightBound + heightBound:=by
    have ha:D.a.natDegree + d ≤ heightBound:=D.a_bound
    exact natDegree_mul_le.trans
      ((Nat.add_le_add natDegree_map_le natDegree_map_le).trans (by omega))
  have hcut: ((k + heightBound + (heightBound + heightBound):ℕ):WithBot ℕ) ≤
      (Finset.univ:Finset I).card:=by
    rw [all_card]
    exact_mod_cast (show k + heightBound + (heightBound + heightBound) ≤ 262144 by decide)
  have heq:D.b * E * (D.Q r s).map K1_9.twist = D.a.map K1_9.twist * E.map K1_9.twist * D.Q r s:=by
    apply eq_on_nodes Finset.univ _ _
      ((Strata.degree_mul_lt_add _ _ _ _ hl (degree_map_le.trans_lt (D.Q_degree r s))).trans_le hcut)
      ((Strata.degree_mul_lt_add _ _ _ _ ht (D.Q_degree r s)).trans_le hcut)
    intro i _
    have h₁:= (D.nodes r r i).symm
    have h₂:= (D.nodes s s i).symm
    rw [hrr,eval_zero] at h₁
    rw [hss,eval_zero] at h₂
    have hσ:=congrArg (fun x => K1_9.twist x) h₁
    simp only [map_sub,map_mul,map_zero] at hσ
    simp only [E,eval_mul,map_eval_node,D.nodes,map_sub,map_mul]
    linear_combination
      -(K1_9.twist (D.a.eval (K1_9.node i))) * K1_9.twist (K1_9.twist ((D.amp r).eval (K1_9.node i))) *
        K1_9.twist ((D.amp r).eval (K1_9.node i)) * h₂ +
      D.b.eval (K1_9.node i) * (D.amp s).eval (K1_9.node i) * K1_9.twist ((D.amp s).eval (K1_9.node i)) * hσ
  by_contra hne
  have hn:E ≠ 0:=mul_ne_zero hs ((Polynomial.map_ne_zero_iff K1_9.twist.injective).mpr hr)
  have hN:=congrArg K1.sixNorm heq
  simp only [sixNorm_mul,sixNorm_twist] at hN
  exact D.norms_ne (mul_right_cancel₀ (sixNorm_ne_zero hn)
    (mul_right_cancel₀ (sixNorm_ne_zero hne) hN.symm))

private theorem PolarData.zero_of_diagonal_zeros {u} (D:PolarData u) {r s:K}
    (hrs:r ≠ s) (hr:D.amp r ≠ 0) (hs:D.amp s ≠ 0)
    (hrr:D.Q r r = 0) (hss:D.Q s s = 0) (y z:K):D.Q y z = 0:=by
  have hrs' :=D.offdiag_zero hr hs hrr hss
  have hsr' :=D.offdiag_zero hs hr hss hrr
  apply eq_on_nodes Finset.univ _ _
    (by
      rw [all_card]
      exact (D.Q_degree y z).trans_le (by exact_mod_cast (show k + heightBound ≤ 262144 by decide)))
    (by rw [all_card,degree_zero]; exact WithBot.bot_lt_coe 262144)
  intro i _
  let f (r s:K):= (D.Q r s).eval (K1_9.node i)
  have right (x γ:K):f x γ = f x 0 + id γ * (f x 1 - f x 0):=by
    simp only [f,D.nodes,pencil,fold,eval_add,eval_mul,eval_C,id_eq]
    ring
  have left (x γ:K):f γ x = f 0 x + K1_9.twist γ * (f 1 x - f 0 x):=by
    simp only [f,D.nodes,pencil,fold,eval_add,eval_mul,eval_C,map_add,map_mul,
      map_zero,map_one]
    ring
  have h₁:f r z = 0:=affine_zero (f r) id Function.injective_id hrs (right r)
    (by simp [f,hrr]) (by simp [f,hrs']) z
  have h₂:f s z = 0:=affine_zero (f s) id Function.injective_id hrs (right s)
    (by simp [f,hsr']) (by simp [f,hss]) z
  simpa only [eval_zero] using affine_zero (fun γ => f γ z) K1_9.twist K1_9.twist.injective hrs (left z) h₁ h₂ y

private theorem PolarData.decoder_zero {u} (D:PolarData u) (hQ: ∀ r s,D.Q r s = 0) (z:K)
    (S:Finset I) (P: (Polynomial K)) (hS:agreement ≤ S.card) (hP:P.degree < k)
    (hits: ∀ i ∈ S,P.eval (K1_9.node i) = fold u z i):P = 0:=by
  classical
  by_cases hz:D.amp z = 0
  · let S' :=S.filter (fun i => D.a.eval (K1_9.node i) ≠ 0)
    let roots:=S.filter (fun i => D.a.eval (K1_9.node i) = 0)
    have hroots:roots.card ≤ D.a.natDegree:=by
      rw [← Finset.card_image_of_injective roots K1_9.node.injective]
      apply Polynomial.card_le_degree_of_subset_roots
      intro x hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      exact (Polynomial.mem_roots D.a_ne).mpr (Finset.mem_filter.mp hi).2
    have hsum:roots.card + S'.card = S.card:=Finset.card_filter_add_card_filter_not ..
    have ha:D.a.natDegree ≤ heightBound:= (Nat.le_add_right _ _).trans D.a_bound
    have hmargin:k + heightBound ≤ agreement:=by decide
    have hcard:k ≤ S'.card:=by omega
    apply eq_on_nodes S' _ _ (hP.trans_le (by exact_mod_cast hcard))
      (by rw [degree_zero]; exact WithBot.bot_lt_coe _)
    intro i hi
    have hi' :i ∈ S ∧ D.a.eval (K1_9.node i) ≠ 0:=Finset.mem_filter.mp hi
    obtain ⟨hiS,hia⟩:=hi'
    rw [hits i hiS,eval_zero]
    obtain ⟨r,hr⟩: ∃ r,(D.amp r).eval (K1_9.node i) ≠ 0:=by
      rcases D.amp_nonzero_at zero_ne_one i with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    have he:= (D.nodes r z i).symm
    simp only [hQ,hz,eval_zero,mul_zero,zero_mul,sub_zero] at he
    have ht:K1_9.twist ((D.amp r).eval (K1_9.node i)) ≠ 0:=by
      intro h
      exact hr (K1_9.twist.injective (h.trans (map_zero K1_9.twist).symm))
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hia ht)
  · have he:=D.decoder_identity z S P hS hP hits
    rw [hQ,PolarData.cross] at he
    by_contra hne
    have hN:=congrArg K1.sixNorm (sub_eq_zero.mp he)
    simp only [sixNorm_mul,sixNorm_twist] at hN
    exact D.norms_ne (mul_right_cancel₀ (sixNorm_ne_zero hz)
      (mul_right_cancel₀ (sixNorm_ne_zero hne) hN))

theorem pencil_of_marks {u:Words} (D:PolarData u) (Γ:Finset K)
    (M: ∀ z ∈ Γ,BadMark u z) :
    Γ.card ≤ 2 ∨ ∃ P Q: (Polynomial K),P.degree < k ∧ Q.degree < k ∧
      ∀ z (hz:z ∈ Γ),(M z hz).decoder = pencil P Q z:=by
  classical
  let G:=Γ.filter (fun z => D.amp z ≠ 0)
  by_cases hsmall:G.card ≤ 1
  · let zeros:=Γ.filter (fun z => D.amp z = 0)
    have hZ:zeros.card ≤ 1:=by
      apply Finset.card_le_one_iff.mpr
      intro r s hr hs
      by_contra hrs
      have hr' := (Finset.mem_filter.mp hr).2
      have hs' := (Finset.mem_filter.mp hs).2
      simpa [hr',hs'] using D.amp_nonzero_at hrs (0:I)
    have hsum:zeros.card + G.card = Γ.card:=Finset.card_filter_add_card_filter_not ..
    exact Or.inl (by omega)
  right
  obtain ⟨r,hr,s,hs,hrs⟩:=Finset.one_lt_card.mp (by omega:1 < G.card)
  obtain ⟨hrΓ,hrA⟩:=Finset.mem_filter.mp hr
  obtain ⟨hsΓ,hsA⟩:=Finset.mem_filter.mp hs
  let Wr:= (M r hrΓ).decoder
  let Ws:= (M s hsΓ).decoder
  let Q:=C ((s-r)⁻¹) * (Ws-Wr)
  let P:=Wr - C r * Q
  have hWr:Wr.degree < k:= (M r hrΓ).degree
  have hWs:Ws.degree < k:= (M s hsΓ).degree
  have scale (c:K) (V: (Polynomial K)) (hV:V.degree < k): (C c * V).degree < k:=by
    by_cases hc:c = 0
    · rw [hc,map_zero,zero_mul,degree_zero]
      exact WithBot.bot_lt_coe k
    · simpa only [degree_C_mul hc] using hV
  have hQ:Q.degree < k:=scale _ _ (degree_sub_lt hWs hWr)
  have hP:P.degree < k:=degree_sub_lt hWr (scale _ _ hQ)
  have hpr:pencil P Q r = Wr:=by simp [pencil,P]
  have hps:pencil P Q s = Ws:=by
    have hc: (C s - C r: (Polynomial K)) * C ((s-r)⁻¹) = 1:=by
      rw [← map_sub,← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr hrs.symm),map_one]
    calc
      pencil P Q s = Wr + ((C s - C r) * C ((s-r)⁻¹)) * (Ws-Wr):=by
        simp only [pencil,P,Q]
        ring
      _ = Ws:=by rw [hc,one_mul,add_comm,sub_add_cancel]
  let D' :=D.subtract P Q hP hQ
  have hd (z:K) (hz:z ∈ Γ) (h:pencil P Q z = (M z hz).decoder):D'.Q z z = 0:=by
    change D.Q z z - D.cross z z (pencil P Q z) (pencil P Q z) = 0
    rw [h,D.decoder_identity z _ _ (M z hz).agreement (M z hz).degree (M z hz).hits,sub_self]
  have hzero:=D'.zero_of_diagonal_zeros hrs hrA hsA (hd r hrΓ hpr) (hd s hsΓ hps)
  refine ⟨P,Q,hP,hQ,fun z hz => sub_eq_zero.mp ?_⟩
  let W:=M z hz
  change W.decoder - pencil P Q z = 0
  apply D'.decoder_zero hzero z W.support _ W.agreement (degree_sub_lt W.degree (pencil_degree hP hQ z))
  intro i hi
  rw [fold_residual,eval_sub,W.hits i hi]
  rfl

private theorem coefficients {u:Words} {T:TwoActive u} {R:Relation T}
    {D:Reduction u T R} (B:RankThree u T R D) (hp:Parallel B)
    (i:I) (hi:i ∉ fixedNodes R) :
    CoefficientIdentities u B.a B.b B.α B.output i:=by
  have hnodes:P0_5.relationOnAt P0.p u (fixedNodes R) (P0_5.threeUAt P0.p B.a B.β)
      (P0.threeV B.b B.α) B.output:=by
    rw [threeUAt_native,relationOnAt_native]
    exact B.nodes
  exact coefficientsAt P0.p (by decide) pow_eq_twist u (fixedNodes R)
    B.a B.b B.α B.β B.output hp hnodes i hi

private theorem polarData_of_parallel {u:Words} {T:TwoActive u} {R:Relation T}
    {D:Reduction u T R} (B:RankThree u T R D)
    (hu:FrontRemainder u) (hp:Parallel B) (hn: ¬ UnitNorm B) :
    Nonempty (PolarData u):=by
  have hh:D.height + (fixedNodes R).card ≤ heightBound:=by
    rw [D.height_eq]
    exact (relation_height_le hu T).trans (by decide)
  have hfirst:= (congrArg (fun A:Fin 2 → (Polynomial K) =>
    B.a.natDegree + amplitudeDegree (A 0) (A 1) ≤ D.height) hp).mpr B.first_degree
  exact polarData_of_set (fixedNodes R) D.height B.a B.b B.α B.output hh
    B.output_degree hfirst B.second_degree B.a_ne hn B.α_primitive (coefficients B hp)

theorem unequal_norm_count {u:Words} (hu:FrontRemainder u)
    {T:TwoActive u} {R:Relation T} {D:Reduction u T R}
    (B:RankThree u T R D) (hp:Parallel B) (hn: ¬ UnitNorm B)
    (Γ:Finset K) (hΓ:BadFamily u Γ):Γ.card ≤ t + 1:=by
  classical
  obtain ⟨data⟩:=polarData_of_parallel B hu hp hn
  let M (z:K) (hz:z ∈ Γ):=Classical.choice (bad_mark u Γ hΓ z hz)
  rcases pencil_of_marks data Γ M with
    hsmall | ⟨P,Q,hP,hQ,h⟩
  · exact hsmall.trans (by decide)
  · exact pencil_count Γ M hP hQ h
end Polar

/- Direction data with the exact 6980 cap. The denominator is a
polynomial unit at every node, including the deleted ones. -/
section
open Polynomial

structure Direction (u:Words) (deleted:Finset I) where
  den:Polynomial K
  U:Polynomial K
  V:Polynomial K
  A:Fin 2 → Polynomial K
  out:Fin 2 → Fin 2 → Polynomial K
  den_nodes: ∀ i,den.eval (node i) ≠ 0
  U_ne:U ≠ 0
  V_ne:V ≠ 0
  U_dvd:U ∣ den
  coprime:IsCoprime U V
  phase:U * den.map twist = V * den
  degrees_eq:V.natDegree = U.natDegree
  primitive:IsCoprime (A 0) (A 1)
  height:U.natDegree + amplitudeDegree (A 0) (A 1) + deleted.card ≤ heightCap
  out_degree: ∀ i j,(out i j).degree <
    (k + U.natDegree + amplitudeDegree (A 0) (A 1):ℕ)
  nodes: ∀ x ∉ deleted,∀ i j,(out i j).eval (node x) =
    U.eval (node x) * ((A i).map twist).eval (node x) * u j x -
    V.eval (node x) * (A j).eval (node x) * twist (u i x)

def Direction.s {u:Words} {deleted:Finset I} (F:Direction u deleted):=
  amplitudeDegree (F.A 0) (F.A 1)

private theorem coprime_contents {u T R D} (B:RankThree u T R D)
    (P:K1_10.Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B)) :
    IsCoprime B.a B.b:=by
  apply (gcd_isUnit_iff _ _).mp
  apply P.primitive
  · intro i
    exact (gcd_dvd_left B.a B.b).trans (dvd_mul_right _ _)
  · intro j
    rw [rightCoeff,dvd_neg]
    exact (gcd_dvd_right B.a B.b).trans (dvd_mul_right _ _)

private theorem plane_height {u T R D} (B:RankThree u T R D)
    (P:K1_10.Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B))
    (par:Parallel B) (hdeg:B.b.natDegree = B.a.natDegree) :
    D.height = B.a.natDegree + amplitudeDegree (B.α 0) (B.α 1):=by
  let s:=amplitudeDegree (B.α 0) (B.α 1)
  have hA (i:Fin 2): (B.α i).natDegree ≤ s:=by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hL (i:Fin 2): (leftCoeff B i).natDegree ≤ B.a.natDegree + s:=by
    change B.α = B.β at par
    unfold leftCoeff
    rw [← par]
    exact natDegree_mul_le_of_le le_rfl (natDegree_map_le.trans (hA i))
  have hR (j:Fin 2): (rightCoeff B j).natDegree ≤ B.a.natDegree + s:=by
    rw [rightCoeff,natDegree_neg,← hdeg]
    exact natDegree_mul_le_of_le le_rfl (hA j)
  have hmax:=max_le (max_le (hL 0) (hL 1)) (max_le (hR 0) (hR 1))
  exact le_antisymm (P.height_eq ▸ hmax) (hdeg ▸ B.second_degree)

private theorem plane_nodes {u T R D} (B:RankThree u T R D)
    (P:K1_10.Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B))
    (par:Parallel B) (x:I) (hx:x ∉ fixedNodes R) (i j:Fin 2) :
    (P.output j i).eval (node x) =
      B.a.eval (node x) * ((B.α i).map twist).eval (node x) * u j x -
      B.b.eval (node x) * (B.α j).eval (node x) * twist (u i x):=by
  change B.α = B.β at par
  simpa only [leftCoeff,rightCoeff,eval_mul,eval_neg,neg_mul,
    ← sub_eq_add_neg,← par,twist,frobenius_def] using (P.nodes x hx j i).symm

theorem direction_of_rankThree {u T R D} (hu:FrontRemainder u)
    (B:RankThree u T R D) (par:Parallel B) (hnorm:UnitNorm B) :
    ∃ F:Direction u (fixedNodes R),
      F.U.natDegree + F.s + (fixedNodes R).card ≤ heightCap:=by
  obtain ⟨P⟩:=plane_of_rankThree B
  change K1.sixNorm B.a = K1.sixNorm B.b at hnorm
  obtain ⟨den,hden,hphase,hnodes⟩:=K1_12_1.denominator B.b_ne hnorm
  have hden' :den.map twist ≠ 0:= (Polynomial.map_ne_zero_iff twist.injective).mpr hden
  have hdeg:=congrArg (fun Q: (Polynomial K) => Q.natDegree) hphase
  change (B.a * den.map twist).natDegree = (B.b * den).natDegree at hdeg
  rw [natDegree_mul B.a_ne hden',natDegree_mul B.b_ne hden,
    natDegree_map_eq_of_injective twist.injective] at hdeg
  have hdeg' :B.b.natDegree = B.a.natDegree:=by omega
  have hcop:=coprime_contents B P
  have hheight:=plane_height B P par hdeg'
  have hdvd:B.a ∣ den:=hcop.dvd_of_dvd_mul_left
    (hphase ▸ dvd_mul_right B.a (den.map twist))
  have hheight' :B.a.natDegree + amplitudeDegree (B.α 0) (B.α 1) +
      (fixedNodes R).card ≤ heightCap:=by
    rw [← hheight,D.height_eq]
    exact relation_height_le hu T
  refine ⟨{
    den:=den
    U:=B.a
    V:=B.b
    A:=B.α
    out:=fun i j => P.output j i
    den_nodes:=hnodes
    U_ne:=B.a_ne
    V_ne:=B.b_ne
    U_dvd:=hdvd
    coprime:=hcop
    phase:=hphase
    degrees_eq:=hdeg'
    primitive:=B.α_primitive
    height:=hheight'
    out_degree:=by
      intro i j
      simpa only [hheight,← Nat.add_assoc] using P.output_degree j i
    nodes:=plane_nodes B P par
  },hheight'⟩
end

/-- On a normal family either the count is already small or one
parallel direction works for every witness of every label. -/
theorem normal_direction_step {u:Words} (hu:FrontRemainder u)
    (T:TwoActive u) (R:Relation T) (Γ:Finset K) (bad:BadFamily u Γ)
    (normal: ∀ γ ∈ Γ,Normal u γ) :
    Γ.card ≤ normalCap ∨
      ∃ _F:Direction u (fixedNodes R),
        ∀ γ ∈ Γ,∀ m:BadMark u γ,Disjoint m.support (fixedNodes R):=by
  classical
  rcases Γ.eq_empty_or_nonempty with he | ⟨γ,hγ⟩
  · left
    rw [he,Finset.card_empty]
    exact Nat.zero_le _
  by_cases hm:MovingGCD R
  · obtain ⟨A⟩:=independent_lift hu T R
    exact Or.inl ((moving_count A hm (normal_saturation hu T R) Γ bad normal).trans (by decide))
  obtain ⟨D,hfour | ⟨B,hnp | hpar⟩⟩:=
    classify_fixed hu T R hm ⟨γ,normal γ hγ,bad γ hγ⟩
  · exact Or.inl (rank_four_count hu D hfour Γ bad normal)
  · exact Or.inl (rank_three_count hu B hnp Γ bad normal)
  · by_cases hnorm:UnitNorm B
    · obtain ⟨F,_⟩:=direction_of_rankThree hu B hpar hnorm
      exact Or.inr ⟨F,fun z hz m => mark_disjoint D (normal z hz) m⟩
    · exact Or.inl ((Polar.unequal_norm_count hu B hpar hnorm Γ bad).trans (by decide))

/-- Unconditional rank step, keeping the actual set of normal labels.
The full-column exception applies to the entire family before this split. -/
theorem rank_step (u:Words) (Γ:Finset K) (bad:BadFamily u Γ) :
    Γ.card ≤ tariff ∨
      ∃ (deleted:Finset I) (_F:Direction u deleted),
        normalSlopes u Γ ⊆ Γ ∧ Γ.card ≤ (normalSlopes u Γ).card + rankFee ∧
        ∀ γ ∈ normalSlopes u Γ,∀ m:BadMark u γ,Disjoint m.support deleted:=by
  classical
  by_cases hdef:firstRank u < L
  · exact Or.inl ((deficient_count u Γ hdef bad).trans (by decide))
  have hfirst:=Nat.le_antisymm (firstRank_le u) (Nat.le_of_not_gt hdef)
  by_cases hz:nullity u = 0
  · exact Or.inl ((full_column_count u Γ hfirst hz bad).trans (by decide))
  by_cases ht:TypeAtMostOne u
  · exact Or.inl ((type_one_count u ht Γ bad).trans (by decide))
  by_cases hp:HomogeneousPrincipal u
  · exact Or.inl ((principal_count u Γ hp bad).trans (by decide))
  obtain ⟨T⟩:=two_active_of_positive u (Nat.pos_of_ne_zero hz) ht hp
  have hu:FrontRemainder u:= ⟨two_active_nullity T,hfirst⟩
  let R:=relation_of_two_active hu T
  rcases normal_direction_step hu T R (normalSlopes u Γ)
      (normal_badFamily bad) (@normal_on_normalSlopes u Γ) with h | ⟨F,hF⟩
  · exact Or.inl ((add_rank_exceptions u hu Γ normalCap h).trans_eq rank_budget.1)
  · exact Or.inr ⟨fixedNodes R,F,Finset.filter_subset _ _,
      add_rank_exceptions u hu Γ _ le_rfl,hF⟩

/-- Interface with the allocated mark ceiling and public witness type. -/
theorem rank_direction_step (u:P1.Words) (Γ:Finset P1.K)
    (bad: ∀ γ ∈ Γ,Nonempty (P1.BadMarkAt 179633 u γ)) :
    Γ.card ≤ 274878345084460474 ∨
      ∃ (deleted:Finset P1.I) (_F:Direction u deleted) (N:Finset P1.K),
        N ⊆ Γ ∧ Γ.card ≤ N.card + 72335352742478 ∧
        ∀ γ ∈ N,∃ m:P1.BadMarkAt 179633 u γ,Disjoint m.support deleted:=by
  rcases rank_step u Γ bad with small | ⟨deleted,F,hsub,hcard,hall⟩
  · exact Or.inl (small.trans (by decide:tariff ≤ scalarCap))
  · refine Or.inr ⟨deleted,F,normalSlopes u Γ,hsub,hcard,?_⟩
    intro γ hγ
    obtain ⟨m⟩:=bad γ (hsub hγ)
    exact ⟨m,hall γ hγ m⟩

/-- The alternative allocation with list price 56975027576757 uses the
same surviving marks, puncture and rank fee. -/
theorem rank_direction_step_repriced (u:P1.Words) (Γ:Finset P1.K)
    (bad: ∀ γ ∈ Γ,Nonempty (P1.BadMarkAt 179633 u γ)) :
    Γ.card ≤ 274923753083818330 ∨
      ∃ (deleted:Finset P1.I) (_F:Direction u deleted) (N:Finset P1.K),
        N ⊆ Γ ∧ Γ.card ≤ N.card + 72335352742478 ∧
        ∀ γ ∈ N,∃ m:P1.BadMarkAt 179633 u γ,Disjoint m.support deleted:=by
  rcases rank_direction_step u Γ bad with small | hd
  · exact Or.inl (small.trans (by decide))
  · exact Or.inr hd


end
end Koala6980.Part15
