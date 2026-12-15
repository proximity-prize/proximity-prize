import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof
import ProximityPrize.SubmissionLower.LocalFrobenius6978

/-!
Koala lower at 305/969. Based on our Port79_03, with coefficient extraction
from our Port79_17. The witness and Frobenius foundations are due to
SinatrasC and the earlier Lower contributors (public 26c6d07). The four
window bounds and list allocation are from r2wholek01, sections 6 and 7.

The usual interface normalizes the surviving rank set on its own puncture.
The additional flat_normalize theorem starts with all the original marks.
At a deleted site the diagonal identity constrains the label by a polynomial
of degree at most p+1. A zero polynomial restores the entire site, and a
nonzero polynomial pays only for its roots. The site and amplitude charges
then share the same height bound. No rank exceptions need to be added to
this second count. In both routes a surviving mark keeps its whole support.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Part03
noncomputable section
open scoped BigOperators
open Polynomial FrobeniusLocator ProximityPrize.Benchmark
open P0 (K I Words node p blockLength k twist amplitudeDegree)
open Koala6978LocalFrobenius (eval_unit_of_dvd invariant_multiple
  eq_on_puncture natDegree_lt_of_degree_lt_pos coprime_factor_of_label)

abbrev agreement:ℕ:=179633
abbrev heightCap:ℕ:=33949
abbrev t:ℕ:=82511
abbrev ell:ℕ:=48561
abbrev listCap:ℕ:=56975027576757
abbrev markCap:ℕ:=274923753083818330
abbrev rankFee:ℕ:=72335352742478
abbrev fullAnchorFee:ℕ:=72335352990011
abbrev BadMark:=P1.BadMarkAt agreement
abbrev Model:=P1.ModelAt heightCap

theorem profile :
    k + ell = agreement ∧ agreement + t = blockLength ∧
    ell + heightCap + 2 = t + 1 ∧ ell + p * heightCap = rankFee ∧
    p * heightCap + heightCap + blockLength + 1 = fullAnchorFee:=by decide

theorem budget_split:markCap + listCap = 274980728111395087:=by decide

/-- Send each label to its actual scalar polynomial, including the zero
polynomial. Nonpositive signed overhead suffices for strict degree below k. -/
theorem anchored_list_count {A H cap:ℕ} (hlist:CJ0.ScalarList A cap)
    {u:Words} {D:Finset I} (M:P1.ModelAt H u D) (Γ:Finset K)
    (F:P1.FamilyAt A M Γ) (hw:M.overhead ≤ 0):Γ.card ≤ cap:=by
  classical
  obtain ⟨hfin,hcap⟩:=hlist M.word
  have hsub: (↑(Γ.image F.scalar):Set (Polynomial K)) ⊆ CJ0.close A M.word:=by
    intro P hP
    obtain ⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hP
    let m:=F.mark γ hγ
    constructor
    · have hdeg: (F.scalar γ).natDegree < k:=by
        rcases m.scalar_degree with hz | hd
        · rw [hz,natDegree_zero]
          decide
        · omega
      exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
    · refine m.bad.agreement.trans (Finset.card_le_card ?_)
      intro i hi
      exact (ReedSolomon.mem_polynomialAgreementSet node M.word (F.scalar γ) i).mpr
        (m.scalar_hits i hi)
  have hc:= (Set.ncard_le_ncard hsub hfin).trans hcap
  rwa [Set.ncard_coe_finset,Finset.card_image_of_injOn F.distinct] at hc

def ordinary (u:Words):=hankel node (u 0) (u 1) ell t
def twoBlock (u:Words):=stacked p node (u 0) (u 1) ell t

-- Keep the dimensions symbolic when identifying the evaluated matrix product
-- with the linear map. Only the resulting rank inequality is specialized.
private theorem locator_rank_obstruction {F ι:Type} [Field F] [Fintype ι] [DecidableEq ι]
    (q:ℕ) [ExpChar F q] (x:ι → F) (hx:Function.Injective x)
    (hfix: ∀ i,x i ^ q = x i) (v w:ι → F) (γ:F) (d rows bound:ℕ)
    (hsize:d + rows + bound ≤ Fintype.card ι)
    (P:Polynomial F) (hP:P.degree < d) (E:Finset ι) (hE:E.card ≤ bound)
    (hits: ∀ i ∉ E,v i + γ * w i = P.eval (x i)) :
    ((stacked q x v w rows bound).map (evalRingHom γ)).rank ≠ bound + 1:=by
  classical
  let B:= (stacked q x v w rows bound).map (evalRingHom γ)
  let z:Fin (bound + 1) → F:=fun j => (locator x E).coeff j.val
  have hz:B.mulVecLin z = 0:=
    locator_annihilates_stacked q x hx hfix v w γ d rows bound hsize P hP E hE hits
  intro hr
  have hinj:=Strata.matrix_injective_of_full_column_rank B (hr.trans (Fintype.card_fin _).symm)
  have hzero:z = 0:=hinj (hz.trans (map_zero B.mulVecLin).symm)
  have hd: (locator x E).natDegree ≤ bound:= (locator_natDegree x E).trans_le hE
  have hc:=congrFun hzero (⟨(locator x E).natDegree,Nat.lt_succ_of_le hd⟩:Fin (bound + 1))
  change (locator x E).coeff (locator x E).natDegree = 0 at hc
  exact one_ne_zero ((locator_monic x E).coeff_natDegree.symm.trans hc)

/-- A locator of the complement of the given support supplies a nonzero
kernel vector. The support need not include every actual hit. -/
theorem bad_excludes_full_rank {u:Words} {γ:K} (m:BadMark u γ) :
    ((twoBlock u).map (evalRingHom γ)).rank ≠ t + 1:=by
  classical
  let E:=Finset.univ \ m.support
  have hE:E.card ≤ t:=by
    dsimp only [E]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      IRSProfile.card_index]
    have ha:179633 ≤ m.support.card:=m.agreement
    change 262144 - m.support.card ≤ 82511
    omega
  have hsize:k + ell + t ≤ Fintype.card I:=by rw [IRSProfile.card_index]; decide
  have hits (i:I) (hi:i ∉ E):u 0 i + γ * u 1 i = m.decoder.eval (node i):=by
    have hi' :i ∈ m.support:=by
      simpa only [E,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] using hi
    exact (m.hits i hi').symm
  exact locator_rank_obstruction p node node.injective Native.native_domain_fixed
    (u 0) (u 1) γ k ell t hsize m.decoder m.degree E hE hits

/-- The minor using all ordinary rows has two more twisted rows than
the worst minor used to charge the normal-rank exceptions. -/
theorem full_column_count {u:Words} {Γ:Finset K}
    (hfirst:GenericLayer.genericRank (ordinary u) = ell)
    (hz:GenericLayer.genericNullity (twoBlock u) = 0)
    (bad: ∀ γ ∈ Γ,Nonempty (BadMark u γ)):Γ.card ≤ 72339614155344:=by
  have hr:=GenericLayer.rank_add_nullity (twoBlock u)
  rw [hz,Nat.add_zero,Fintype.card_fin] at hr
  refine (Strata.two_block_rank_exception_count p node (u 0) (u 1) ell t 0
    hr hfirst Γ ?_).trans_eq (by decide)
  intro γ hγ
  obtain ⟨m⟩:=bad γ hγ
  exact bad_excludes_full_rank m

/-- Even without ordinary row independence, any full column minor
already gives a sufficient bound on the whole set. -/
theorem full_rank_exit {u:Words} {Γ:Finset K}
    (hfull:GenericLayer.genericRank (twoBlock u) = t + 1)
    (bad: ∀ γ ∈ Γ,Nonempty (BadMark u γ)):Γ.card ≤ markCap:=by
  classical
  obtain ⟨B⟩:=GenericLayer.exists_generic_basis (twoBlock u)
  have hd:=NormalFiber.minor_degree_le _ _ _ B (fun _ => p) (by
    intro i j
    refine (stacked_entry_natDegree p node (u 0) (u 1) ell t i j).trans ?_
    split <;> decide)
  have hbound: (NormalFiber.pivot B).det.natDegree ≤ markCap:=by
    refine hd.trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,hfull]
    decide
  apply (Polynomial.card_le_degree_of_subset_roots ?_).trans hbound
  intro γ hγ
  obtain ⟨m⟩:=bad γ hγ
  apply (Polynomial.mem_roots B.minor_ne).mpr
  by_contra hn
  exact bad_excludes_full_rank m ((NormalFiber.rank_specializes _
    (IsFractionRing.injective (Polynomial K) (GenericLayer.GenericField K))
    _ _ B γ hn).trans hfull)

/-- The direction fields of the parallel, equal-norm branch, with the
height constraint at this profile. No condition on the ranks of supports. -/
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

variable {u:Words} {D:Finset I}

private theorem eval_twist (P:Polynomial K) (i:I) :
    (P.map twist).eval (node i) = twist (P.eval (node i)):=
  Strata.eval_coefficient_map twist P (node i) (Native.native_domain_fixed i)

def Direction.s (F:Direction u D):=amplitudeDegree (F.A 0) (F.A 1)
def Direction.amp (F:Direction u D) (γ:K):=F.A 0 + C γ * F.A 1

structure Regular (F:Direction u D) (γ:K):Prop where
  amp_ne:F.amp γ ≠ 0
  degree_eq: (F.amp γ).natDegree = F.s
  adjacent:IsCoprime (F.amp γ) ((F.amp γ).map twist)
  content_unit:IsCoprime (F.amp γ) F.U

/-- At a fixed node the amplitude and its twist vanish together. -/
theorem Regular.node_unit {F:Direction u D} {γ:K} (r:Regular F γ) (i:I) :
    (F.amp γ).eval (node i) ≠ 0:=by
  intro hz
  obtain ⟨x,y,h⟩:=r.adjacent
  have he:=congrArg (eval (node i)) h
  simp only [eval_add,eval_mul,eval_twist,hz,map_zero,mul_zero,add_zero,eval_one] at he
  exact zero_ne_one he

private theorem pair_coprime (F:Direction u D) {γ δ:K} (hd:γ ≠ δ) :
    IsCoprime (F.amp γ) (F.amp δ):=by
  have h:F.amp δ - F.amp γ * 1 = C (δ - γ) * F.A 1:=by
    simp only [Direction.amp,map_sub]
    ring
  have hu:IsUnit (C (δ - γ)):=isUnit_C.mpr (sub_ne_zero.mpr hd.symm).isUnit
  apply (IsCoprime.sub_mul_left_right_iff (x:=F.amp γ) (y:=F.amp δ) (z:=1)).mp
  rw [h,isCoprime_mul_unit_left_right hu]
  exact F.primitive.add_mul_right_left _

/-- Charge all failures against one polynomial by multiplying pairwise
coprime nonunit divisors. -/
private theorem count_bad_divisors (F:Direction u D) (T:Finset K)
    {P:Polynomial K} (hne:P ≠ 0)
    (hT: ∀ γ ∈ T,¬ IsCoprime (F.amp γ) P):T.card ≤ P.natDegree:=by
  classical
  let g (γ:K):=GCDMonoid.gcd (F.amp γ) P
  have hdiv (γ:K) (_:γ ∈ T):g γ ∣ P:=gcd_dvd_right _ _
  have hg (γ:K) (hγ:γ ∈ T):g γ ≠ 0:=by
    intro hz
    have hd:=hdiv γ hγ
    rw [hz,zero_dvd_iff] at hd
    exact hne hd
  have hpos (γ:K) (hγ:γ ∈ T):1 ≤ (g γ).natDegree:=by
    by_contra! hd
    have hz: (g γ).natDegree = 0:=by omega
    apply hT γ hγ
    apply (gcd_isUnit_iff _ _).mp
    change IsUnit (g γ)
    apply isUnit_iff_degree_eq_zero.mpr
    rw [degree_eq_natDegree (hg γ hγ),hz]
    rfl
  have hp: (T:Set K).Pairwise (fun γ δ => IsCoprime (g γ) (g δ)):=by
    intro γ _ δ _ hd
    exact (pair_coprime F hd).mono (gcd_dvd_left _ _) (gcd_dvd_left _ _)
  calc
    T.card = ∑ _γ ∈ T,(1:ℕ):=by simp
    _ ≤ ∑ γ ∈ T,(g γ).natDegree:=Finset.sum_le_sum hpos
    _ = (∏ γ ∈ T,g γ).natDegree:= (natDegree_prod T g hg).symm
    _ ≤ P.natDegree:=natDegree_le_of_dvd (Finset.prod_dvd_of_coprime hp hdiv) hne

private theorem power_dvd_twist {q:ℕ} (hq:2 ≤ q) {σ:K →+* K}
    {P:Polynomial K} (hd:P ^ q ∣ P.map σ):P.natDegree = 0:=by
  by_cases hz:P = 0
  · simp [hz]
  have hb:=natDegree_le_of_dvd hd (Polynomial.map_ne_zero hz)
  rw [natDegree_pow,natDegree_map_eq_of_injective σ.injective] at hb
  have:= (Nat.mul_le_mul_right P.natDegree hq).trans hb
  omega

/-- One eliminant controls the twist gcd for every label. Keep the
characteristic symbolic through the polynomial identities. -/
private theorem twist_obstruction (F:Direction u D) (q:ℕ) [ExpChar K q]
    (hq:2 ≤ q) (σ:K →+* K) (hσ: ∀ x,σ x = x ^ q) :
    ∃ B:Polynomial K,B ≠ 0 ∧ B.natDegree ≤ (q+1)*F.s ∧
      ∀ γ,F.amp γ ≠ 0 → IsCoprime (F.amp γ) B →
        IsCoprime (F.amp γ) ((F.amp γ).map σ):=by
  have h0: (F.A 0).natDegree ≤ F.s:=le_max_left _ _
  have h1: (F.A 1).natDegree ≤ F.s:=le_max_right _ _
  by_cases hs:F.s = 0
  · refine ⟨1,one_ne_zero,by simp,?_⟩
    intro γ hγ _
    have hd: (F.amp γ).natDegree ≤ F.s:=
      natDegree_add_le_of_degree_le h0 ((natDegree_C_mul_le _ _).trans h1)
    have hu:IsUnit (F.amp γ):=isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree hγ,show (F.amp γ).natDegree = 0 by omega]
      rfl)
    simpa only [mul_one] using (isCoprime_mul_unit_left_left hu 1
      ((F.amp γ).map σ)).mpr isCoprime_one_left
  let B:= (F.A 0).map σ * F.A 1 ^ q - F.A 0 ^ q * (F.A 1).map σ
  refine ⟨B,?_,?_,?_⟩
  · intro hz
    have hc: (F.A 0).map σ * F.A 1 ^ q = F.A 0 ^ q * (F.A 1).map σ:=sub_eq_zero.mp hz
    have hp:IsCoprime (F.A 0 ^ q) (F.A 1 ^ q):=F.primitive.pow
    have da:F.A 0 ^ q ∣ (F.A 0).map σ:=
      hp.dvd_of_dvd_mul_right (by rw [hc]; exact dvd_mul_right _ _)
    have db:F.A 1 ^ q ∣ (F.A 1).map σ:=
      hp.symm.dvd_of_dvd_mul_left (by rw [← hc]; exact dvd_mul_left _ _)
    exact hs (by simp [Direction.s,amplitudeDegree,power_dvd_twist hq da,power_dvd_twist hq db])
  · rw [Nat.add_mul,one_mul]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [add_comm]
      exact natDegree_mul_le_of_le (natDegree_map_le.trans h0) (natDegree_pow_le_of_le q h1)
    · exact natDegree_mul_le_of_le (natDegree_pow_le_of_le q h0) (natDegree_map_le.trans h1)
  · intro γ _ hc
    have hpow: (F.amp γ)^q = F.A 0 ^ q + C (σ γ) * F.A 1 ^ q:=by
      rw [Direction.amp,add_pow_expChar _ _ q,mul_pow,← C_pow,← hσ γ]
    have he:B = (F.amp γ).map σ * F.A 1 ^ q - (F.amp γ)^q * (F.A 1).map σ:=by
      rw [hpow]
      simp only [B,Direction.amp,Polynomial.map_add,Polynomial.map_mul,map_C]
      ring
    apply (gcd_isUnit_iff _ _).mp
    apply hc.isUnit_of_dvd' (gcd_dvd_left _ _)
    rw [he]
    exact dvd_sub ((gcd_dvd_right _ _).mul_right _)
      (((gcd_dvd_left _ _).trans (dvd_pow_self _ (by omega:q ≠ 0))).mul_right _)

private theorem top_nonzero (F:Direction u D) :
    (F.A 0).coeff F.s ≠ 0 ∨ (F.A 1).coeff F.s ≠ 0:=by
  have top (P:Polynomial K) (hp:P ≠ 0) (hd:P.natDegree = F.s):P.coeff F.s ≠ 0:=by
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  by_cases ha:F.A 0 = 0
  · exact Or.inr (top _ (F.primitive.ne_zero_or_ne_zero.resolve_left (not_not.mpr ha))
      (by simp [Direction.s,amplitudeDegree,ha]))
  by_cases hb:F.A 1 = 0
  · exact Or.inl (top _ ha (by simp [Direction.s,amplitudeDegree,hb]))
  rcases le_total (F.A 0).natDegree (F.A 1).natDegree with h | h
  · exact Or.inr (top _ hb (max_eq_right h).symm)
  · exact Or.inl (top _ ha (max_eq_left h).symm)

/-- The book depends on the direction and input set alone. Its bound
does not need a separate allowance for the nodes. -/
theorem regular_book (F:Direction u D) (Γ:Finset K) :
    ∃ book:Finset K,book ⊆ Γ ∧ book.card ≤ (p+1)*F.s + F.U.natDegree + 1 ∧
      ∀ γ ∈ Γ \ book,Regular F γ:=by
  classical
  obtain ⟨B,hB,hd,hgood⟩:=twist_obstruction F p (by decide) twist (fun _ => rfl)
  let T:=Γ.filter (fun γ => ¬ IsCoprime (F.amp γ) (B * F.U))
  let L:=Γ.filter (fun γ => (F.amp γ).coeff F.s = 0)
  have ht:T.card ≤ (p+1)*F.s + F.U.natDegree:=by
    have hc:=count_bad_divisors F T (mul_ne_zero hB F.U_ne)
      (fun _ h => (Finset.mem_filter.mp h).2)
    exact hc.trans (natDegree_mul_le.trans (Nat.add_le_add_right hd _))
  have hl:L.card ≤ 1:=by
    apply Finset.card_le_one.mpr
    intro γ hγ δ hδ
    have eqn (x:K) (hx:x ∈ L) :
        (F.A 0).coeff F.s + x * (F.A 1).coeff F.s = 0:=by
      simpa only [Direction.amp,coeff_add,coeff_C_mul] using (Finset.mem_filter.mp hx).2
    have hn: (F.A 1).coeff F.s ≠ 0:=by
      intro hz
      exact (top_nonzero F).resolve_right (not_not.mpr hz) (by simpa [hz] using eqn γ hγ)
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (γ - δ) * (F.A 1).coeff F.s = 0 from ?_)).resolve_right hn
    linear_combination eqn γ hγ - eqn δ hδ
  refine ⟨T ∪ L,Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _),
    (Finset.card_union_le _ _).trans (Nat.add_le_add ht hl),?_⟩
  intro γ hγ
  obtain ⟨hin,hout⟩:=Finset.mem_sdiff.mp hγ
  have hc:IsCoprime (F.amp γ) (B * F.U):=by
    by_contra h
    exact hout (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hin,h⟩)))
  have hlc: (F.amp γ).coeff F.s ≠ 0:=fun h =>
    hout (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hin,h⟩)))
  have hn:F.amp γ ≠ 0:=fun h => hlc (by simp [h])
  have hu: (F.amp γ).natDegree ≤ F.s:=
    natDegree_add_le_of_degree_le (le_max_left _ _)
      ((natDegree_C_mul_le _ _).trans (le_max_right _ _))
  exact ⟨hn,natDegree_eq_of_le_of_coeff_ne_zero hu hlc,
    hgood γ hn (hc.of_isCoprime_of_dvd_right (dvd_mul_right _ _)),
    hc.of_isCoprime_of_dvd_right (dvd_mul_left _ _)⟩

section Anchor

variable {η γ:K} {F:Direction u D}

private theorem short_eq {m:BadMark u γ} {P Q:Polynomial K}
    (hp:P.natDegree < agreement) (hq:Q.natDegree < agreement)
    (hh: ∀ i ∈ m.support,P.eval (node i) = Q.eval (node i)):P = Q:=by
  apply sub_eq_zero.mp
  by_contra hn
  have hc:=Strata.root_nodes_card_le node node.injective (P-Q) hn m.support
    (fun i hi => by rw [eval_sub,hh i hi,sub_self])
  exact (not_lt_of_ge (m.agreement.trans hc)) ((natDegree_sub_le _ _).trans_lt (max_lt hp hq))

private theorem height_room (F:Direction u D) :
    k + F.U.natDegree + F.s ≤ agreement ∧
    k + F.U.natDegree + 3 * F.s + D.card ≤ blockLength ∧
    k + 2 * F.U.natDegree + D.card ≤ blockLength:=by
  have h:F.U.natDegree + F.s + D.card ≤ heightCap:=F.height
  have ha:k + heightCap ≤ agreement:=by decide
  have hb:k + 3 * heightCap ≤ blockLength:=by decide
  omega

private theorem short_product {U a f:Polynomial K} {m s:ℕ}
    (hu:U.natDegree ≤ m) (ha:a.natDegree ≤ s) (hf:f.natDegree < k) :
    (U * a * f).natDegree < k + m + s:=by
  have h:= (natDegree_mul_le (p:=U) (q:=a)).trans (Nat.add_le_add hu ha)
  exact natDegree_mul_le.trans_lt (by omega)

def Direction.diagonal (F:Direction u D) (η:K):Polynomial K:=
  (F.out 0 0 + C (twist η) * F.out 1 0) + C η * (F.out 0 1 + C (twist η) * F.out 1 1)

private theorem Direction.diagonal_nodes (F:Direction u D) (η:K) (i:I) (hi:i ∉ D) :
    (F.diagonal η).eval (node i) =
      F.U.eval (node i) * twist ((F.amp η).eval (node i)) * (u 0 i + η * u 1 i) -
      F.V.eval (node i) * (F.amp η).eval (node i) * twist (u 0 i + η * u 1 i):=by
  simp only [Direction.diagonal,Direction.amp,eval_add,eval_mul,eval_C,F.nodes i hi,
    eval_twist,map_add,map_mul]
  ring

/-- Interpolate on the part of the support off D. Only this polynomial
identity uses the smaller set. The input mark remains unchanged. -/
theorem Direction.diagonal_identity (F:Direction u D) (m:BadMark u η) :
    F.U * (F.amp η).map twist * m.decoder - F.V * F.amp η * m.decoder.map twist =
      F.diagonal η:=by
  classical
  let a:=F.amp η
  let d:=k + F.U.natDegree + F.s
  let R (j:Fin 2):=F.out 0 j + C (twist η) * F.out 1 j
  let out:=R 0 + C η * R 1
  let diag:=F.U * a.map twist * m.decoder - F.V * a * m.decoder.map twist
  have hk:0 < k:=by decide
  have hpos:0 < d:=by dsimp only [d]; omega
  have hR (j:Fin 2): (R j).natDegree < d:=
    (natDegree_add_le _ _).trans_lt (max_lt
      (natDegree_lt_of_degree_lt_pos hpos (F.out_degree 0 j))
      ((natDegree_C_mul_le _ _).trans_lt (natDegree_lt_of_degree_lt_pos hpos (F.out_degree 1 j))))
  have hout:out.natDegree < d:= (natDegree_add_le _ _).trans_lt
    (max_lt (hR 0) ((natDegree_C_mul_le _ _).trans_lt (hR 1)))
  have hp:=natDegree_lt_of_degree_lt_pos hk m.degree
  have ha:a.natDegree ≤ F.s:=
    natDegree_add_le_of_degree_le (le_max_left _ _)
      ((natDegree_C_mul_le _ _).trans (le_max_right _ _))
  have hat: (a.map twist).natDegree ≤ F.s:=natDegree_map_le.trans ha
  have hpt: (m.decoder.map twist).natDegree < k:=natDegree_map_le.trans_lt hp
  have hd:diag.natDegree < d:= (natDegree_sub_le _ _).trans_lt (max_lt
    (short_product (U:=F.U) le_rfl hat hp)
    (short_product F.degrees_eq.le ha hpt))
  have hfit:d ≤ (m.support \ D).card:=by
    have cover:m.support.card ≤ (m.support \ D).card + D.card:=
      Finset.card_le_card_sdiff_add_card
    have ht:F.U.natDegree + F.s + D.card ≤ heightCap:=F.height
    have hh:k + heightCap ≤ agreement:=by decide
    have hm:=m.agreement
    dsimp only [d]
    omega
  change diag = out
  apply sub_eq_zero.mp
  by_contra hn
  have hc:=Strata.root_nodes_card_le node node.injective (diag - out) hn (m.support \ D)
    (fun i hi => by
      obtain ⟨hm,hD⟩:=Finset.mem_sdiff.mp hi
      change (diag - F.diagonal η).eval (node i) = 0
      rw [eval_sub,F.diagonal_nodes η i hD]
      simp only [diag,a,eval_sub,eval_mul,eval_twist,m.hits i hm,sub_self])
  exact (not_lt_of_ge (hfit.trans hc)) ((natDegree_sub_le _ _).trans_lt (max_lt hd hout))

/-- Substituting the anchor decoder in the diagonal output gives the
residual relation on the entire punctured domain. -/
private theorem anchor_residual (F:Direction u D) (m:BadMark u η)
    (reg:Regular F η) :
    ∃ r:I → K,∀ i ∉ D,
      u 0 i + η * u 1 i = m.decoder.eval (node i) + (F.amp η).eval (node i) * r i ∧
      F.U.eval (node i) * r i = F.V.eval (node i) * twist (r i):=by
  let a:=F.amp η
  let w (i:I):=u 0 i + η * u 1 i
  let diag:=F.U * a.map twist * m.decoder - F.V * a * m.decoder.map twist
  have ident:diag = F.diagonal η:=F.diagonal_identity m
  have hn (i:I) (hi:i ∉ D): (F.diagonal η).eval (node i) =
      F.U.eval (node i) * twist (a.eval (node i)) * w i -
      F.V.eval (node i) * a.eval (node i) * twist (w i):=F.diagonal_nodes η i hi
  let r (i:I):= (w i - m.decoder.eval (node i)) / a.eval (node i)
  refine ⟨r,?_⟩
  intro i hi
  have hu:a.eval (node i) ≠ 0:=reg.node_unit i
  have he:w i = m.decoder.eval (node i) + a.eval (node i) * r i:=by
    dsimp only [r]
    rw [mul_div_cancel₀ _ hu,add_comm (m.decoder.eval (node i)),sub_add_cancel]
  refine ⟨he,?_⟩
  have heval:=congrArg (eval (node i)) ident
  rw [hn i hi,he] at heval
  simp only [diag,eval_sub,eval_mul,eval_twist,map_add,map_mul] at heval
  apply mul_left_cancel₀ (mul_ne_zero hu ((map_ne_zero twist).mpr hu))
  linear_combination -heval

private theorem quotient_short {P a liftPoly:Polynomial K} {n:ℕ} (hn:0 < n)
    (ha:a ≠ 0) (he:P = a * liftPoly) (hd:P.natDegree < n + a.natDegree) :
    liftPoly.natDegree < n:=by
  by_cases hy:liftPoly = 0
  · simpa [hy] using hn
  rw [he,natDegree_mul ha hy] at hd
  omega

/-- The two mixed outputs have a common interpolation identity. Dividing
them gives lifts of U v and V σ(v), both of degree below k + deg U. -/
private theorem mixed_lifts (F:Direction u D) (m:BadMark u η) (reg:Regular F η)
    (r:I → K) (hr: ∀ i ∉ D,
      u 0 i + η * u 1 i = m.decoder.eval (node i) + (F.amp η).eval (node i) * r i ∧
      F.U.eval (node i) * r i = F.V.eval (node i) * twist (r i)) :
    ∃ leftLift rightLift:Polynomial K,leftLift.natDegree < k + F.U.natDegree ∧
      rightLift.natDegree < k + F.U.natDegree ∧ ∀ i ∉ D,
      leftLift.eval (node i) = F.U.eval (node i) * (u 1 i - (F.A 1).eval (node i) * r i) ∧
      rightLift.eval (node i) = F.V.eval (node i) * twist (u 1 i - (F.A 1).eval (node i) * r i):=by
  let a:=F.amp η
  let b:=F.A 1
  let v (i:I):=u 1 i - b.eval (node i) * r i
  let d:=k + F.U.natDegree + F.s
  let R:=F.out 0 1 + C (twist η) * F.out 1 1 + F.V * b * m.decoder.map twist
  let T:=F.U * b.map twist * m.decoder - (F.out 1 0 + C η * F.out 1 1)
  have hk:0 < k:=by decide
  have hd:0 < d:=by dsimp only [d]; omega
  have hf:=natDegree_lt_of_degree_lt_pos hk m.degree
  have ha:a.natDegree = F.s:=reg.degree_eq
  have hat: (a.map twist).natDegree = F.s:=
    (natDegree_map_eq_of_injective twist.injective a).trans ha
  have hb:b.natDegree ≤ F.s:=le_max_right _ _
  have hbt: (b.map twist).natDegree ≤ F.s:=natDegree_map_le.trans hb
  have hft: (m.decoder.map twist).natDegree < k:=natDegree_map_le.trans_lt hf
  have ho (i j:Fin 2): (F.out i j).natDegree < d:=
    natDegree_lt_of_degree_lt_pos hd (F.out_degree i j)
  have hR:R.natDegree < d:= (natDegree_add_le _ _).trans_lt (max_lt
    ((natDegree_add_le _ _).trans_lt (max_lt (ho 0 1) ((natDegree_C_mul_le _ _).trans_lt (ho 1 1))))
    (short_product F.degrees_eq.le hb hft))
  have hT:T.natDegree < d:= (natDegree_sub_le _ _).trans_lt (max_lt
    (short_product (U:=F.U) le_rfl hbt hf)
    ((natDegree_add_le _ _).trans_lt (max_lt (ho 1 0) ((natDegree_C_mul_le _ _).trans_lt (ho 1 1)))))
  have hfold (i:I) (hi:i ∉ D):u 0 i + η * u 1 i =
      m.decoder.eval (node i) + a.eval (node i) * r i:= (hr i hi).1
  have hRn (i:I) (hi:i ∉ D):R.eval (node i) =
      F.U.eval (node i) * twist (a.eval (node i)) * v i:=by
    have h:=congrArg twist (hfold i hi)
    simp only [map_add,map_mul] at h
    have he:R.eval (node i) =
        F.U.eval (node i) * twist (a.eval (node i)) * u 1 i -
        F.V.eval (node i) * b.eval (node i) * (twist (u 0 i) + twist η * twist (u 1 i)) +
        F.V.eval (node i) * b.eval (node i) * twist (m.decoder.eval (node i)):=by
      simp only [R,b,a,Direction.amp,eval_add,eval_mul,eval_C,F.nodes i hi,
        eval_twist,map_add,map_mul]
      ring
    rw [he,h]
    dsimp only [v]
    linear_combination b.eval (node i) * twist (a.eval (node i)) * (hr i hi).2
  have hTn (i:I) (hi:i ∉ D):T.eval (node i) =
      F.V.eval (node i) * a.eval (node i) * twist (v i):=by
    have he:T.eval (node i) =
        F.U.eval (node i) * twist (b.eval (node i)) * m.decoder.eval (node i) -
        (F.U.eval (node i) * twist (b.eval (node i)) * (u 0 i + η * u 1 i) -
        F.V.eval (node i) * a.eval (node i) * twist (u 1 i)):=by
      simp only [T,b,a,Direction.amp,eval_sub,eval_add,eval_mul,eval_C,F.nodes i hi,
        eval_twist]
      ring
    rw [he,hfold i hi]
    simp only [v,map_sub,map_mul]
    linear_combination -a.eval (node i) * twist (b.eval (node i)) * (hr i hi).2
  have cross:a * b.map twist * R - a.map twist * b * T = a * a.map twist * F.out 1 1:=by
    have hprod {x y z:Polynomial K} (hx:x.natDegree ≤ F.s)
        (hy:y.natDegree ≤ F.s) (hz:z.natDegree < d) :
        (x * y * z).natDegree < d + 2 * F.s:=by
      have hxy: (x * y).natDegree ≤ F.s + F.s:=natDegree_mul_le_of_le hx hy
      exact natDegree_mul_le.trans_lt (by omega)
    apply eq_on_puncture (deleted:=D) (d:=d + 2 * F.s)
    · have:= (height_room F).2.1
      change d + 2 * F.s + D.card ≤ blockLength
      dsimp only [d]
      omega
    · exact (natDegree_sub_le _ _).trans_lt (max_lt
        (hprod ha.le hbt hR) (hprod hat.le hb hT))
    · exact hprod ha.le hat.le (ho 1 1)
    · intro i hi
      rw [eval_sub]
      simp only [eval_mul,eval_twist,hRn i hi,hTn i hi,F.nodes i hi,v,
        map_sub,map_mul,b]
      linear_combination -a.eval (node i) * twist (a.eval (node i)) *
        (F.A 1).eval (node i) * twist ((F.A 1).eval (node i)) * (hr i hi).2
  have hadj:IsCoprime a (a.map twist):=reg.adjacent
  have hab:IsCoprime a b:=F.primitive.add_mul_right_left _
  have hatb:IsCoprime (a.map twist) (b.map twist):=hab.map (Polynomial.mapRingHom twist)
  have dr:a.map twist ∣ R:=by
    apply (hadj.symm.mul_right hatb).dvd_of_dvd_mul_left
    exact ⟨b * T + a * F.out 1 1,by linear_combination cross⟩
  have dt:a ∣ T:=by
    apply (hadj.mul_right hab).dvd_of_dvd_mul_left
    exact ⟨b.map twist * R - a.map twist * F.out 1 1,by linear_combination -cross⟩
  obtain ⟨leftLift,hY⟩:=dr
  obtain ⟨rightLift,hZ⟩:=dt
  have hpos:0 < k + F.U.natDegree:=by omega
  have ha0:a ≠ 0:=reg.amp_ne
  have hane:a.map twist ≠ 0:=Polynomial.map_ne_zero ha0
  refine ⟨leftLift,rightLift,quotient_short hpos hane hY (by rw [hat]; exact hR),
    quotient_short hpos ha0 hZ (by rw [ha]; exact hT),?_⟩
  intro i hi
  have h1:=hRn i hi
  have h2:=hTn i hi
  rw [hY,eval_mul,eval_twist] at h1
  rw [hZ,eval_mul] at h2
  have hu:a.eval (node i) ≠ 0:=reg.node_unit i
  constructor
  · apply mul_left_cancel₀ ((map_ne_zero twist).mpr hu)
    exact h1.trans ((mul_assoc _ _ _).trans (mul_left_comm _ _ _))
  · apply mul_left_cancel₀ hu
    exact h2.trans ((mul_assoc _ _ _).trans (mul_left_comm _ _ _))

/-- Cleared identities keep the same residual for all the surviving marks. -/
structure Offset (F:Direction u D) {η:K} (m:BadMark u η) where
  avoiding:Disjoint m.support D
  b:Polynomial K
  b_degree:b.degree < k
  E:Polynomial K
  Q:Polynomial K
  W:Polynomial K
  den_eq:F.den = E * W
  monic:E.Monic
  left:E ∣ F.U
  right:E.map twist ∣ F.V
  proper:Q.degree < E.degree
  reduced:IsCoprime Q E
  raw:I → K
  fixed: ∀ i ∉ D,twist (raw i) = raw i
  first: ∀ i ∉ D,W.eval (node i) *
      (E.eval (node i) * (u 0 i + η * u 1 i - m.decoder.eval (node i))) =
    (F.amp η).eval (node i) * raw i
  second: ∀ i ∉ D,W.eval (node i) *
      (E.eval (node i) * (u 1 i - b.eval (node i)) - Q.eval (node i)) =
    (F.A 1).eval (node i) * raw i

/-- The reduced denominator is a divisor of the first content. Its twist
divides the second content because the other lift has the same values
after clearing that denominator. -/
theorem offset_of_anchor (F:Direction u D) (m:BadMark u η)
    (avoid:Disjoint m.support D) (reg:Regular F η):Nonempty (Offset F m):=by
  classical
  obtain ⟨r,hr⟩:=anchor_residual F m reg
  obtain ⟨leftLift,rightLift,hY,hZ,hnode⟩:=mixed_lifts F m reg r hr
  let f:RatFunc K:=
    algebraMap (Polynomial K) (RatFunc K) leftLift / algebraMap (Polynomial K) (RatFunc K) F.U
  have hfrac:f.num * F.U = leftLift * f.denom:= (RatFunc.num_mul_eq_mul_denom_iff F.U_ne).mpr rfl
  have hE:f.denom ∣ F.U:=RatFunc.denom_div_dvd _ _
  have hEd:=natDegree_le_of_dvd hE F.U_ne
  have hn:f.num.natDegree < k + f.denom.natDegree:=by
    by_cases hz:f.num = 0
    · rw [hz,natDegree_zero]
      have hk:0 < k:=by decide
      omega
    have hy:leftLift ≠ 0:=by
      intro he
      rw [he,zero_mul] at hfrac
      exact mul_ne_zero hz F.U_ne hfrac
    have hd:=congrArg natDegree hfrac
    rw [natDegree_mul hz F.U_ne,natDegree_mul hy f.denom_ne_zero] at hd
    omega
  have hU (i:I):=eval_unit_of_dvd F.U_dvd (F.den_nodes i)
  have hval (i:I) (hi:i ∉ D):f.num.eval (node i) =
      f.denom.eval (node i) * (u 1 i - (F.A 1).eval (node i) * r i):=by
    have he:=congrArg (eval (node i)) hfrac
    simp only [eval_mul,(hnode i hi).1] at he
    apply mul_left_cancel₀ (hU i)
    linear_combination he
  have heq:f.denom.map twist * rightLift = f.num.map twist * F.V:=by
    apply eq_on_puncture (deleted:=D) (d:=k + 2 * F.U.natDegree) (height_room F).2.2
    · have hd: (f.denom.map twist).natDegree ≤ f.denom.natDegree:=natDegree_map_le
      exact natDegree_mul_le.trans_lt (by omega)
    · have hd: (f.num.map twist).natDegree ≤ f.num.natDegree:=natDegree_map_le
      have:=F.degrees_eq
      exact natDegree_mul_le.trans_lt (by omega)
    · intro i hi
      simp only [eval_mul,eval_twist,(hnode i hi).2,hval i hi,map_mul]
      ring
  have ht:IsCoprime (f.denom.map twist) (f.num.map twist):=
    f.isCoprime_num_denom.symm.map (Polynomial.mapRingHom twist)
  have htdiv:f.denom.map twist ∣ F.V:=
    ht.dvd_of_dvd_mul_left (by rw [← heq]; exact dvd_mul_right _ _)
  let Q:=f.num %ₘ f.denom
  let b:=f.num /ₘ f.denom
  have hsplit:Q + f.denom * b = f.num:=modByMonic_add_div _ _
  have hb:b.natDegree < k:=by
    rw [show b.natDegree = f.num.natDegree - f.denom.natDegree from
      natDegree_divByMonic _ f.monic_denom]
    have hk:0 < k:=by decide
    omega
  obtain ⟨W,hW⟩:=hE.trans F.U_dvd
  let raw (i:I):=F.den.eval (node i) * r i
  refine ⟨{
    avoiding:=avoid
    b:=b
    b_degree:=degree_le_natDegree.trans_lt (by exact_mod_cast hb)
    E:=f.denom
    Q:=Q
    W:=W
    den_eq:=hW
    monic:=f.monic_denom
    left:=hE
    right:=htdiv
    proper:=degree_modByMonic_lt _ f.monic_denom
    reduced:= ?_
    raw:=raw
    fixed:= ?_
    first:= ?_
    second:= ?_ }⟩
  · obtain ⟨x,y,hxy⟩:=f.isCoprime_num_denom
    rw [← hsplit] at hxy
    exact ⟨x,x * b + y,by linear_combination hxy⟩
  · intro i hi
    have hphase:=congrArg (eval (node i)) F.phase
    simp only [eval_mul,eval_twist] at hphase
    simp only [raw,map_mul]
    apply mul_left_cancel₀ (hU i)
    linear_combination twist (r i) * hphase - F.den.eval (node i) * (hr i hi).2
  · intro i hi
    dsimp only [raw]
    rw [(hr i hi).1,hW,eval_mul]
    ring
  · intro i hi
    have he:=hval i hi
    rw [← hsplit,eval_add,eval_mul] at he
    dsimp only [raw]
    rw [hW,eval_mul]
    linear_combination -W.eval (node i) * he

variable {anchor:BadMark u η}

theorem Offset.E_nodes (O:Offset F anchor) (i:I):O.E.eval (node i) ≠ 0:=
  eval_unit_of_dvd (O.left.trans F.U_dvd) (F.den_nodes i)

theorem Offset.W_nodes (O:Offset F anchor) (i:I):O.W.eval (node i) ≠ 0:=by
  have h:=F.den_nodes i
  rw [O.den_eq,eval_mul] at h
  exact right_ne_zero_of_mul h

/-- With a zero offset the pencil would extend both words on the full
anchor support. In particular the monic denominator has positive degree. -/
theorem Offset.pole_pos (O:Offset F anchor) (reg:Regular F η):0 < O.E.natDegree:=by
  have hn:O.Q ≠ 0:=by
    intro hz
    have hit (i:I) (hi:i ∈ anchor.support):O.b.eval (node i) = u 1 i:=by
      have hd:=Finset.disjoint_left.mp O.avoiding hi
      have h₀:=O.first i hd
      rw [anchor.hits i hi,sub_self,mul_zero,mul_zero] at h₀
      have hraw:O.raw i = 0:= (mul_eq_zero.mp h₀.symm).resolve_left (reg.node_unit i)
      have h₁:=O.second i hd
      rw [hz,eval_zero,sub_zero,hraw,mul_zero] at h₁
      have h:= (mul_eq_zero.mp h₁).resolve_left (O.W_nodes i)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (O.E_nodes i))).symm
    apply anchor.nonjoint
    refine ⟨⟨anchor.decoder - η • O.b,Principal.degree_sub_lt anchor.degree
      (Principal.degree_smul_lt _ O.b_degree),?_⟩,⟨O.b,O.b_degree,hit⟩⟩
    intro i hi
    rw [eval_sub,eval_smul,smul_eq_mul,hit i hi,anchor.hits i hi]
    ring
  have hd:=O.proper.trans_le (degree_le_natDegree (p:=O.E))
  exact lt_of_le_of_lt (Nat.zero_le _) ((natDegree_lt_iff_degree_lt hn).mpr hd)

def Offset.numerator (O:Offset F anchor) (m:BadMark u γ):Polynomial K:=
  O.E * (m.decoder - anchor.decoder - C (γ - η) * O.b) - C (γ - η) * O.Q

theorem Offset.numerator_degree (O:Offset F anchor) (m:BadMark u γ) :
    (O.numerator m).natDegree < k + O.E.natDegree:=by
  have hk:0 < k:=by decide
  have hf: (m.decoder - anchor.decoder - C (γ - η) * O.b).degree < k:=by
    rw [C_mul']
    exact Principal.degree_sub_lt (Principal.degree_sub_lt m.degree anchor.degree)
      (Principal.degree_smul_lt _ O.b_degree)
  refine natDegree_lt_of_degree_lt_pos (n:=k + O.E.natDegree) (by omega) ?_
  apply Principal.degree_sub_lt (Strata.degree_mul_lt_add O.E _ O.E.natDegree k le_rfl hf)
  rw [C_mul']
  exact Principal.degree_smul_lt _ ((O.proper.trans_le (degree_le_natDegree (p:=O.E))).trans_le
    (by exact_mod_cast Nat.le_add_left _ _))

theorem Offset.hits (O:Offset F anchor) (m:BadMark u γ) (avoid:Disjoint m.support D)
    (i:I) (hi:i ∈ m.support) :
    O.W.eval (node i) * (O.numerator m).eval (node i) = (F.amp γ).eval (node i) * O.raw i:=by
  have hd:=Finset.disjoint_left.mp avoid hi
  have h0:=O.first i hd
  simp only [Offset.numerator,Direction.amp,eval_sub,eval_add,eval_mul,eval_C,
    m.hits i hi] at h0 ⊢
  linear_combination h0 + (γ - η) * O.second i hd

/-- Once one regular anchor is available no avoiding mark can have zero
amplitude. Such a mark would force the positive-degree pole to divide the
reduced offset, by interpolation on the given support. -/
theorem Offset.amp_ne (O:Offset F anchor) (reg:Regular F η)
    (m:BadMark u γ) (avoid:Disjoint m.support D):F.amp γ ≠ 0:=by
  intro hz
  have hd:γ - η ≠ 0:=sub_ne_zero.mpr (by
    intro h
    exact reg.amp_ne (h ▸ hz))
  have hzero:O.numerator m = 0:=by
    have he:=natDegree_le_of_dvd O.left F.U_ne
    have hk:= (height_room F).1
    refine short_eq (m:=m) ((O.numerator_degree m).trans_le (by omega))
      (by rw [natDegree_zero]; decide) ?_
    intro i hi
    have hit:=O.hits m avoid i hi
    rw [hz,eval_zero,zero_mul] at hit
    rw [eval_zero]
    exact (mul_eq_zero.mp hit).resolve_left (O.W_nodes i)
  have hcop:IsCoprime O.E O.E:=coprime_factor_of_label hd O.reduced
    (show O.numerator m = O.E * 1 * 0 by rw [hzero,mul_zero])
  have hu:IsUnit O.E:=hcop.isUnit_of_dvd' (dvd_refl _) (dvd_refl _)
  exact (O.pole_pos reg).ne' (Polynomial.natDegree_eq_zero_of_isUnit hu)

theorem Offset.constant_regular (O:Offset F anchor) (reg:Regular F η)
    (hs:F.s = 0) (m:BadMark u γ) (avoid:Disjoint m.support D):Regular F γ:=by
  have hn:=O.amp_ne reg m avoid
  have hl: (F.amp γ).natDegree ≤ F.s:=
    natDegree_add_le_of_degree_le (le_max_left _ _)
      ((natDegree_C_mul_le _ _).trans (le_max_right _ _))
  have h0: (F.amp γ).natDegree = 0:=by omega
  have hu:IsUnit (F.amp γ):=isUnit_iff_degree_eq_zero.mpr (by
    rw [degree_eq_natDegree hn,h0]
    rfl)
  have hc (P:Polynomial K):IsCoprime (F.amp γ) P:=by
    simpa only [mul_one] using (isCoprime_mul_unit_left_left hu 1 P).mpr isCoprime_one_left
  exact ⟨hn,h0.trans hs.symm,hc _,hc _⟩

/-- Cancel the amplitude only after interpolating the twisted identity.
No upper bound on the degree of W is needed. -/
theorem Offset.fixed_quotient (O:Offset F anchor) (m:BadMark u γ)
    (avoid:Disjoint m.support D) (reg:Regular F γ) :
    ∃ N:Polynomial K,O.numerator m = F.amp γ * N ∧ (O.W * N).map twist = O.W * N:=by
  obtain ⟨l,hl⟩:=O.left
  obtain ⟨q,hq⟩:=O.right
  have hl0:l ≠ 0:=fun h => F.U_ne (by rw [hl,h,mul_zero])
  have hq0:q ≠ 0:=fun h => F.V_ne (by rw [hq,h,mul_zero])
  have he0:= (O.monic.map twist).ne_zero
  have phase:l * O.W.map twist = q * O.W:=by
    have h:=F.phase
    rw [hl,hq,O.den_eq,Polynomial.map_mul] at h
    apply mul_left_cancel₀ (mul_ne_zero O.monic.ne_zero he0)
    linear_combination h
  let a:=F.amp γ
  let P:=O.numerator m
  have hp:P.natDegree < k + O.E.natDegree:=O.numerator_degree m
  have ha:a.natDegree = F.s:=reg.degree_eq
  have hl' :O.E.natDegree + l.natDegree = F.U.natDegree:=by
    rw [hl,natDegree_mul O.monic.ne_zero hl0]
  have hq' :O.E.natDegree + q.natDegree = F.U.natDegree:=by
    rw [← F.degrees_eq,hq,natDegree_mul he0 hq0,natDegree_map_eq_of_injective twist.injective]
  have bound {x y z:Polynomial K} (hx:O.E.natDegree + x.natDegree = F.U.natDegree)
      (hy:y.natDegree ≤ F.s) (hz:z.natDegree ≤ P.natDegree) :
      (x * y * z).natDegree < agreement:=by
    have hxy: (x * y).natDegree ≤ x.natDegree + F.s:=natDegree_mul_le_of_le le_rfl hy
    have:= (height_room F).1
    exact natDegree_mul_le.trans_lt (by omega)
  have cross:l * a.map twist * P = q * a * P.map twist:=by
    have hat: (a.map twist).natDegree ≤ F.s:=natDegree_map_le.trans ha.le
    have hpt: (P.map twist).natDegree ≤ P.natDegree:=natDegree_map_le
    refine short_eq (m:=m) (bound (z:=P) hl' hat le_rfl) (bound hq' ha.le hpt) ?_
    intro i hi
    have hv:O.W.eval (node i) * P.eval (node i) = a.eval (node i) * O.raw i:=
      O.hits m avoid i hi
    have hv' :=congrArg twist hv
    simp only [map_mul,O.fixed i (Finset.disjoint_left.mp avoid hi)] at hv'
    have hph:=congrArg (eval (node i)) phase
    simp only [eval_mul,eval_twist] at hph ⊢
    apply mul_left_cancel₀ (O.W_nodes i)
    linear_combination l.eval (node i) * twist (a.eval (node i)) * hv -
      l.eval (node i) * a.eval (node i) * hv' +
      a.eval (node i) * twist (P.eval (node i)) * hph
  have dl:l ∣ F.U:= ⟨O.E,hl.trans (mul_comm _ _)⟩
  have hc:IsCoprime a (l * a.map twist):=
    (reg.content_unit.of_isCoprime_of_dvd_right dl).mul_right reg.adjacent
  have hdiv:a ∣ P:=hc.dvd_of_dvd_mul_left (by
    rw [cross]
    exact (dvd_mul_left a q).mul_right _)
  obtain ⟨N,hN⟩:=hdiv
  have he:l * N = q * N.map twist:=by
    rw [hN,Polynomial.map_mul] at cross
    apply mul_left_cancel₀ (mul_ne_zero reg.amp_ne
      ((Polynomial.map_ne_zero_iff twist.injective).mpr reg.amp_ne))
    linear_combination cross
  refine ⟨N,hN,?_⟩
  rw [Polynomial.map_mul]
  apply mul_left_cancel₀ hl0
  linear_combination N.map twist * phase - O.W * he

end Anchor

section Sites

/- A site tests all four entries. Keep the exponent variable through both
the coefficient read and the evaluation to avoid expanding the field size. -/
private def fourTerms (q:ℕ) (r:Fin 2 → Fin 2 → K):Polynomial K:=
  C (r 0 0) + C (r 0 1) * Polynomial.X +
    C (r 1 0) * Polynomial.X ^ q + C (r 1 1) * Polynomial.X ^ (q + 1)

private theorem fourTerms_degree (q:ℕ) (r:Fin 2 → Fin 2 → K) :
    (fourTerms q r).natDegree ≤ q + 1:=by
  unfold fourTerms
  refine natDegree_add_le_of_degree_le ?_ (natDegree_C_mul_X_pow_le _ _)
  refine natDegree_add_le_of_degree_le ?_ ((natDegree_C_mul_X_pow_le _ _).trans (Nat.le_succ q))
  refine natDegree_add_le_of_degree_le (by simp) ?_
  have h: (C (r 0 1) * Polynomial.X).natDegree ≤ 1:=by
    simpa only [pow_one] using natDegree_C_mul_X_pow_le (r 0 1) 1
  exact h.trans (by omega)

private theorem fourTerms_coeff (q:ℕ) (hq:1 < q) (r:Fin 2 → Fin 2 → K)
    (j t:Fin 2) :
    (fourTerms q r).coeff (q * j.val + t.val) = r j t:=by
  have h0:q ≠ 0:=by omega
  have h1:q ≠ 1:=by omega
  have hs0:q + 1 ≠ 0:=by omega
  have hs1:q + 1 ≠ 1:=by omega
  have hs:q + 1 ≠ q:=by omega
  fin_cases j <;> fin_cases t <;>
    simp only [fourTerms,Nat.mul_zero,Nat.mul_one,coeff_add,coeff_C_mul_X,
      coeff_C_mul_X_pow,coeff_C,Nat.zero_ne_one,Nat.one_ne_zero,h0,h0.symm,h1,h1.symm,
      hs0,hs0.symm,hs1,hs1.symm,hs,hs.symm,
      ite_true,ite_false,zero_add,add_zero] <;> rfl

private theorem fourTerms_eval (q:ℕ) (r:Fin 2 → Fin 2 → K) (γ:K) :
    (fourTerms q r).eval γ =
      r 0 0 + γ ^ q * r 1 0 + γ * (r 0 1 + γ ^ q * r 1 1):=by
  simp only [fourTerms,eval_add,eval_mul,eval_C,eval_pow,eval_X,pow_succ γ q]
  ring

def Direction.discrepancy (F:Direction u D) (x:I) (i j:Fin 2):K:=
  (F.out i j).eval (node x) -
    (F.U.eval (node x) * ((F.A i).map twist).eval (node x) * u j x -
     F.V.eval (node x) * (F.A j).eval (node x) * twist (u i x))

def Direction.siteTest (F:Direction u D) (x:I):Polynomial K:=
  fourTerms p (F.discrepancy x)

/-- The identity was established off D but the evaluation here can use
any point in the original support, including points in D. -/
theorem Direction.siteTest_hit (F:Direction u D) {γ:K} (m:BadMark u γ)
    (x:I) (hx:x ∈ m.support): (F.siteTest x).eval γ = 0:=by
  have he:=congrArg (eval (node x)) (F.diagonal_identity m)
  simp only [Direction.diagonal,Direction.amp,eval_add,eval_sub,eval_mul,eval_C,
    eval_twist,m.hits x hx,map_add,map_mul] at he
  rw [Direction.siteTest,fourTerms_eval,show γ ^ p = twist γ from rfl]
  simp only [Direction.discrepancy,eval_twist]
  linear_combination -he

private theorem Direction.siteTest_zero (F:Direction u D) (x:I)
    (hz:F.siteTest x = 0) (i j:Fin 2) :
    (F.out i j).eval (node x) =
      F.U.eval (node x) * ((F.A i).map twist).eval (node x) * u j x -
      F.V.eval (node x) * (F.A j).eval (node x) * twist (u i x):=by
  apply sub_eq_zero.mp
  change F.discrepancy x i j = 0
  have h: (F.siteTest x).coeff (p * i.val + j.val) = F.discrepancy x i j:=
    fourTerms_coeff p (by decide) (F.discrepancy x) i j
  rw [← h,hz,coeff_zero]

/-- Restore every site whose four entries are correct. For the remaining
sites discard the union of the root sets. This works for every choice of
marked support at every retained label. -/
theorem repair_sites (F:Direction u D) (Γ:Finset K) :
    ∃ R:Finset I,R ⊆ D ∧ ∃ G:Direction u R,
      G.U = F.U ∧ G.V = F.V ∧ G.s = F.s ∧ (∀ γ,G.amp γ = F.amp γ) ∧
      ∃ T:Finset K,T ⊆ Γ ∧ T.card ≤ (p+1) * R.card ∧
        ∀ γ ∈ Γ \ T,∀ m:BadMark u γ,Disjoint m.support R:=by
  classical
  let R:=D.filter (fun x => F.siteTest x ≠ 0)
  have hR:R ⊆ D:=Finset.filter_subset _ _
  let G:Direction u R:= {
    den:=F.den
    U:=F.U
    V:=F.V
    A:=F.A
    out:=F.out
    den_nodes:=F.den_nodes
    U_ne:=F.U_ne
    V_ne:=F.V_ne
    U_dvd:=F.U_dvd
    coprime:=F.coprime
    phase:=F.phase
    degrees_eq:=F.degrees_eq
    primitive:=F.primitive
    height:= (Nat.add_le_add_left (Finset.card_le_card hR) _).trans F.height
    out_degree:=F.out_degree
    nodes:=by
      intro x hx
      by_cases hd:x ∈ D
      · exact F.siteTest_zero x (by
          by_contra hn
          exact hx (Finset.mem_filter.mpr ⟨hd,hn⟩))
      · exact F.nodes x hd }
  let rootsAt (x:I):=Γ.filter (fun γ => (F.siteTest x).eval γ = 0)
  have cap (x:I) (hx:x ∈ R): (rootsAt x).card ≤ p+1:=by
    have hn:F.siteTest x ≠ 0:= (Finset.mem_filter.mp hx).2
    have deg: (F.siteTest x).natDegree ≤ p+1:=fourTerms_degree p _
    apply (Polynomial.card_le_degree_of_subset_roots ?_).trans deg
    intro γ hγ
    exact (Polynomial.mem_roots hn).mpr (Finset.mem_filter.mp hγ).2
  refine ⟨R,hR,G,rfl,rfl,rfl,fun _ => rfl,R.biUnion rootsAt,?_,?_,?_⟩
  · intro γ hγ
    obtain ⟨x,_,hx⟩:=Finset.mem_biUnion.mp hγ
    exact (Finset.mem_filter.mp hx).1
  · exact (Finset.card_biUnion_le_card_mul R rootsAt (p+1) cap).trans_eq (Nat.mul_comm _ _)
  · intro γ hγ m
    obtain ⟨hin,hout⟩:=Finset.mem_sdiff.mp hγ
    apply Finset.disjoint_left.mpr
    intro x hx hxr
    exact hout (Finset.mem_biUnion.mpr ⟨x,hxr,
      Finset.mem_filter.mpr ⟨hin,F.siteTest_hit m x hx⟩⟩)

end Sites

/-- Neither the shift nor the scalar word may lose the original mark.
If two marks use the same scalar, the second decoder also agrees on
the first support, hence the two words would have a joint extension. -/
theorem same_scalar_label {H A:ℕ} {M:P1.ModelAt H u D} {γ δ:K}
    {S:Polynomial K} (m:P1.MarkAt (A:=A) M γ S) (n:P1.MarkAt (A:=A) M δ S) :
    γ = δ:=by
  have hits (i:I) (hi:i ∈ m.bad.support) :
      n.bad.decoder.eval (node i) = u 0 i + δ * u 1 i:=by
    have hd:=Finset.disjoint_left.mp m.avoids_deleted hi
    have he:=congrArg (eval (node i)) n.identity
    simp only [P1.ModelAt.decoder,P1.ModelAt.amplitude,P1.ModelAt.label,eval_sub,
      eval_mul,eval_C,eval_add,m.scalar_hits i hi] at he
    apply mul_left_cancel₀ (M.E_nodes i)
    linear_combination he - M.first_word i hd - (δ - M.shift) * M.second_word i hd
  by_contra hne
  have hdiff:δ - γ ≠ 0:=sub_ne_zero.mpr (Ne.symm hne)
  let V:= (δ - γ)⁻¹ • (n.bad.decoder - m.bad.decoder)
  have hv:V.degree < k:=Principal.degree_smul_lt _
    (Principal.degree_sub_lt n.bad.degree m.bad.degree)
  have hvn (i:I) (hi:i ∈ m.bad.support):V.eval (node i) = u 1 i:=by
    simp only [V,eval_smul,eval_sub,smul_eq_mul,hits i hi,m.bad.hits i hi]
    rw [add_sub_add_left_eq_sub,← sub_mul,← mul_assoc,inv_mul_cancel₀ hdiff,one_mul]
  apply m.bad.nonjoint
  refine ⟨⟨m.bad.decoder - γ • V,Principal.degree_sub_lt m.bad.degree
    (Principal.degree_smul_lt _ hv),?_⟩,⟨V,hv,hvn⟩⟩
  intro i hi
  simp only [eval_sub,eval_smul,smul_eq_mul,m.bad.hits i hi,hvn i hi]
  ring

/-- Extend a scalar assignment on a finite subtype to all field elements.
The resulting family remembers the chosen bad mark at each label. -/
private theorem pack_family {M:Model u D} {Γ:Finset K} (S:Γ → Polynomial K)
    (marks: ∀ g:Γ,P1.MarkAt (A:=agreement) M g.val (S g)) :
    ∃ fam:P1.FamilyAt agreement M Γ,∀ g:Γ,
      (fam.mark g.val g.property).bad = (marks g).bad:=by
  classical
  let scalar (γ:K):=if hg:γ ∈ Γ then S ⟨γ,hg⟩ else 0
  have he (γ:K) (hg:γ ∈ Γ):S ⟨γ,hg⟩ = scalar γ:=by simp [scalar,hg]
  let mk (γ:K) (hg:γ ∈ Γ):P1.MarkAt (A:=agreement) M γ (scalar γ):= {
    bad:= (marks ⟨γ,hg⟩).bad
    avoids_deleted:= (marks ⟨γ,hg⟩).avoids_deleted
    scalar_fixed:=by rw [← he γ hg]; exact (marks ⟨γ,hg⟩).scalar_fixed
    scalar_degree:=by rw [← he γ hg]; exact (marks ⟨γ,hg⟩).scalar_degree
    scalar_hits:=by rw [← he γ hg]; exact (marks ⟨γ,hg⟩).scalar_hits
    pole_unit:= (marks ⟨γ,hg⟩).pole_unit
    identity:=by rw [← he γ hg]; exact (marks ⟨γ,hg⟩).identity }
  have hinj:Set.InjOn scalar (Γ:Set K):=by
    intro γ hγ δ hδ h
    exact same_scalar_label (mk γ hγ) (h ▸ mk δ hδ)
  exact ⟨⟨scalar,mk,hinj⟩,fun _ => rfl⟩

/-- Normalize on the chosen surviving set. The second distinct label is
used to prove coprimality of the invariant factor with the pole. -/
theorem normalize_exact (F:Direction u D) (Γ:Finset K)
    (reg: ∀ γ ∈ Γ,Regular F γ) (m: ∀ g:Γ,BadMark u g.val)
    (avoid: ∀ g,Disjoint (m g).support D) (hsize:1 < Γ.card) :
    ∃ M:Model u D,∃ fam:P1.FamilyAt agreement M Γ,
      (∀ g:Γ,(fam.mark g.val g.property).bad = m g) ∧
      M.shift ∈ Γ ∧ fam.scalar M.shift = 0 ∧
      (∀ γ,M.amplitude γ = F.amp γ) ∧ amplitudeDegree M.A₀ M.A₁ = F.s ∧
      0 < M.E.natDegree ∧ M.E ∣ F.U ∧ M.E.map twist ∣ F.V ∧
      M.E.natDegree + F.s + D.card ≤ heightCap ∧
      M.overhead = (M.E.natDegree:ℤ) - M.factor.natDegree - F.s:=by
  classical
  obtain ⟨η,hη,ζ,hζ,hne⟩:=Finset.one_lt_card.mp hsize
  let a:Γ:= ⟨η,hη⟩
  let b:Γ:= ⟨ζ,hζ⟩
  obtain ⟨O⟩:=offset_of_anchor F (m a) (avoid a) (reg η hη)
  obtain ⟨L,c,hL,hfix,hLn,hsplit⟩:=invariant_multiple O.W O.W_nodes
  change L.map twist = L at hfix
  have hc (i:I):c.eval (node i) ≠ 0:=by
    have hn:=hLn i
    rw [hL,eval_mul] at hn
    exact right_ne_zero_of_mul hn
  have split (g:Γ): ∃ S:Polynomial K,S.map twist = S ∧
      O.numerator (m g) = c * F.amp g.val * S:=by
    obtain ⟨N,hN,hf⟩:=O.fixed_quotient (m g) (avoid g) (reg g.val g.property)
    obtain ⟨S,hS,he⟩:=hsplit N hf
    exact ⟨S,hS,by rw [hN,he]; ring⟩
  choose S hS ident using split
  have hcop:IsCoprime O.E c:=coprime_factor_of_label
    (show b.val - a.val ≠ 0 from sub_ne_zero.mpr hne.symm) O.reduced (ident b)
  let word (i:I):=if i ∈ D then 0 else O.raw i / L.eval (node i)
  have hw (i:I) (hi:i ∉ D):O.W.eval (node i) * c.eval (node i) * word i = O.raw i:=by
    have hval:L.eval (node i) = O.W.eval (node i) * c.eval (node i):=by rw [hL,eval_mul]
    rw [← hval,show word i = O.raw i / L.eval (node i) by simp [word,hi]]
    exact mul_div_cancel₀ _ (hLn i)
  have hs:amplitudeDegree (F.amp a.val) (F.A 1) = F.s:=by
    unfold amplitudeDegree
    rw [(reg a.val a.property).degree_eq]
    exact max_eq_left (le_max_right _ _)
  let M:Model u D:= {
    shift:=a.val
    pencil₀:= (m a).decoder
    pencil₁:=O.b
    pencil₀_degree:= (m a).degree
    pencil₁_degree:=O.b_degree
    E:=O.E
    factor:=c
    Q:=O.Q
    A₀:=F.amp a.val
    A₁:=F.A 1
    word:=word
    word_fixed:=by
      intro i
      by_cases hi:i ∈ D
      · simp [word,hi]
      · simp only [word,ite_eq_right hi,map_div₀,O.fixed i hi]
        rw [← eval_twist L i,hfix]
    word_deleted:=fun i hi => by simp [word,hi]
    E_monic:=O.monic
    E_nodes:=O.E_nodes
    factor_nodes:=fun i _ => hc i
    coprime_factor:=hcop
    offset_proper:=O.proper
    offset_reduced:=O.reduced
    adjacent_coprime:=F.coprime.mono O.left O.right
    amplitudes_primitive:=F.primitive.add_mul_right_left _
    first_amplitude_unit:= (reg a.val a.property).content_unit.of_isCoprime_of_dvd_right O.left
    height_bound:=by
      rw [hs]
      have:=natDegree_le_of_dvd O.left F.U_ne
      have hh:F.U.natDegree + F.s + D.card ≤ heightCap:=F.height
      omega
    first_word:=by
      intro i hi
      apply mul_left_cancel₀ (O.W_nodes i)
      linear_combination O.first i hi - (F.amp a.val).eval (node i) * hw i hi
    second_word:=by
      intro i hi
      apply mul_left_cancel₀ (O.W_nodes i)
      linear_combination O.second i hi - (F.A 1).eval (node i) * hw i hi }
  have amp_eq (γ:K):M.amplitude γ = F.amp γ:=by
    change F.amp a.val + C (γ - a.val) * F.A 1 = F.amp γ
    simp only [Direction.amp,map_sub]
    ring
  let marks (g:Γ):P1.MarkAt (A:=agreement) M g.val (S g):=by
    have hreg:=reg g.val g.property
    refine {
      bad:=m g
      avoids_deleted:=avoid g
      scalar_fixed:=hS g
      scalar_degree:= ?_
      scalar_hits:= ?_
      pole_unit:= ?_
      identity:= ?_ }
    · by_cases hz:S g = 0
      · exact Or.inl hz
      right
      have hc0:c ≠ 0:=fun h => hc 0 (by rw [h,eval_zero])
      have hd:=O.numerator_degree (m g)
      rw [ident g,natDegree_mul (mul_ne_zero hc0 hreg.amp_ne) hz,
        natDegree_mul hc0 hreg.amp_ne,hreg.degree_eq] at hd
      change ((S g).natDegree:ℤ) ≤ (k:ℤ) - 1 +
        ((O.E.natDegree:ℤ) - c.natDegree - amplitudeDegree (F.amp a.val) (F.A 1))
      rw [hs]
      omega
    · intro i hi
      have hh:=O.hits (m g) (avoid g) i hi
      rw [ident g,eval_mul,eval_mul] at hh
      have hd:=Finset.disjoint_left.mp (avoid g) hi
      change (S g).eval (node i) = word i
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (O.W_nodes i) (hc i)) (hreg.node_unit i))
      linear_combination hh - (F.amp g.val).eval (node i) * hw i hd
    · rw [amp_eq]
      exact hreg.content_unit.of_isCoprime_of_dvd_right O.left
    · rw [amp_eq]
      exact ident g
  obtain ⟨fam,hpres⟩:=pack_family S marks
  have keep (g:Γ): (fam.mark g.val g.property).bad = m g:=hpres g
  have zero:fam.scalar a.val = 0:=by
    have he:= (fam.mark a.val a.property).identity
    rw [keep a,amp_eq] at he
    change O.numerator (m a) = c * F.amp a.val * fam.scalar a.val at he
    have hz:O.numerator (m a) = 0:=by simp [Offset.numerator]
    rw [hz] at he
    have hc0:c ≠ 0:=fun h => hc 0 (by rw [h,eval_zero])
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hc0 (reg a.val a.property).amp_ne)
  have hm:O.E.natDegree + F.s + D.card ≤ heightCap:=
    (Nat.add_le_add_right (Nat.add_le_add_right (natDegree_le_of_dvd O.left F.U_ne) _) _).trans
      F.height
  refine ⟨M,fam,keep,a.property,zero,amp_eq,hs,O.pole_pos (reg a.val a.property),
    O.left,O.right,hm,?_⟩
  unfold P1.ModelAt.overhead
  rw [show amplitudeDegree M.A₀ M.A₁ = F.s from hs]

/-- The original normalization interface on the same deleted set. -/
theorem normalize (F:Direction u D) (Γ:Finset K)
    (reg: ∀ γ ∈ Γ,Regular F γ) (m: ∀ g:Γ,BadMark u g.val)
    (avoid: ∀ g,Disjoint (m g).support D) (hsize:1 < Γ.card) :
    ∃ M:Model u D,∃ fam:P1.FamilyAt agreement M Γ,
      amplitudeDegree M.A₀ M.A₁ = F.s ∧ M.E ∣ F.U ∧
      ∀ g:Γ,(fam.mark g.val g.property).bad = m g:=by
  obtain ⟨M,fam,keep,_,_,_,hs,_,hdiv,_⟩:=normalize_exact F Γ reg m avoid hsize
  exact ⟨M,fam,hs,hdiv,keep⟩

section Flat

/-- Combined site and amplitude charge for a lower bound on the content degree. -/
def degreeReserve (m:ℕ):ℕ:=p * (heightCap - m) + heightCap + 1

theorem degreeReserve_antitone:Antitone degreeReserve:=by
  intro a b hab
  unfold degreeReserve
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hab heightCap)) _) _

/-- A positive amplitude degree leaves one more unit of room in the
content bound. A constant amplitude needs only the site charge. -/
def flatReserve (w:ℕ):ℕ:= (p + 1) * (heightCap - w)

theorem flatReserve_antitone:Antitone flatReserve:=by
  intro a b hab
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hab heightCap)

private theorem flat_price {n m s e:ℕ} (room:m + s + e ≤ heightCap)
    (hn:n ≤ (p + 1) * (s + e) + m + 1):n ≤ degreeReserve m:=by
  have he:s + e ≤ heightCap - m:=by omega
  have hp:=Nat.mul_le_mul_left p he
  rw [Nat.add_mul,one_mul] at hn
  unfold degreeReserve
  omega

private theorem joint_book (F:Direction u D) (Γ:Finset K) (orig: ∀ γ ∈ Γ,BadMark u γ)
    (T:Finset K) (ht:T ⊆ Γ) (tc:T.card ≤ (p+1) * D.card)
    (avoid: ∀ γ ∈ Γ \ T,∀ m:BadMark u γ,Disjoint m.support D) :
    ∃ B:Finset K,B ⊆ Γ ∧ B.card ≤ (p+1) * (F.s + D.card) + F.U.natDegree + 1 ∧
      (1 < (Γ \ B).card → F.s = 0 → B.card ≤ (p+1) * D.card) ∧
      (∀ γ ∈ Γ \ B,Regular F γ) ∧
      ∀ γ ∈ Γ \ B,∀ m:BadMark u γ,Disjoint m.support D:=by
  classical
  obtain ⟨L,hl,lc,reg⟩:=regular_book F Γ
  let B:=T ∪ L
  have hb:B ⊆ Γ:=Finset.union_subset ht hl
  have charge:B.card ≤ (p+1) * (F.s + D.card) + F.U.natDegree + 1:=by
    have hc:B.card ≤ T.card + L.card:=Finset.card_union_le _ _
    rw [Nat.mul_add]
    omega
  have hr (γ:K) (hγ:γ ∈ Γ \ B):Regular F γ:=by
    obtain ⟨hin,hout⟩:=Finset.mem_sdiff.mp hγ
    exact reg γ (Finset.mem_sdiff.mpr ⟨hin,fun h => hout (Finset.mem_union.mpr (.inr h))⟩)
  have ha (γ:K) (hγ:γ ∈ Γ \ B) (m:BadMark u γ):Disjoint m.support D:=by
    obtain ⟨hin,hout⟩:=Finset.mem_sdiff.mp hγ
    exact avoid γ (Finset.mem_sdiff.mpr
      ⟨hin,fun h => hout (Finset.mem_union.mpr (.inl h))⟩) m
  by_cases h:1 < (Γ \ B).card ∧ F.s = 0
  · obtain ⟨η,hη,_,_,_⟩:=Finset.one_lt_card.mp h.1
    let a:=orig η (Finset.mem_sdiff.mp hη).1
    obtain ⟨O⟩:=offset_of_anchor F a (ha η hη a) (hr η hη)
    have sub:T ⊆ B:=fun _ hx => Finset.mem_union.mpr (.inl hx)
    refine ⟨T,ht,(Finset.card_le_card sub).trans charge,fun _ _ => tc,?_,avoid⟩
    intro γ hγ
    let m:=orig γ (Finset.mem_sdiff.mp hγ).1
    exact O.constant_regular (hr η hη) h.2 m (avoid γ hγ m)
  · exact ⟨B,hb,charge,fun big hs => (h ⟨big,hs⟩).elim,hr,ha⟩

/-- The identity of witnesses includes the decoder, agreement set and
nonjointness on that very set. A repaired site only shrinks the puncture. -/
structure FlatFamily (F:Direction u D) (Γ:Finset K)
    (orig: ∀ γ ∈ Γ,BadMark u γ) where
  deleted:Finset I
  sub:deleted ⊆ D
  book:Finset K
  included:book ⊆ Γ
  model:Model u deleted
  family:P1.FamilyAt agreement model (Γ \ book)
  keep: ∀ γ (hγ:γ ∈ Γ \ book),
    (family.mark γ hγ).bad = orig γ (Finset.mem_sdiff.mp hγ).1
  shift_mem:model.shift ∈ Γ \ book
  anchor_zero:family.scalar model.shift = 0
  amp_eq: ∀ γ,model.amplitude γ = F.amp γ
  amp_degree:amplitudeDegree model.A₀ model.A₁ = F.s
  pole_pos:0 < model.E.natDegree
  pole_left:model.E ∣ F.U
  pole_right:model.E.map twist ∣ F.V
  height:model.E.natDegree + F.s + deleted.card ≤ heightCap
  signed_height:model.overhead = (model.E.natDegree:ℤ) - model.factor.natDegree - F.s
  charge:book.card ≤ (p + 1) * (F.s + deleted.card) + F.U.natDegree + 1
  constant_charge:F.s = 0 → book.card ≤ (p+1) * deleted.card

/-- A direction suffices on its own. Start over with every input label,
even when the direction was originally obtained from a smaller rank set. -/
theorem flat_normalize (F:Direction u D) (Γ:Finset K)
    (orig: ∀ γ ∈ Γ,BadMark u γ) :
    Γ.card ≤ 72335352727868 ∨ Nonempty (FlatFamily F Γ orig):=by
  classical
  obtain ⟨R,hR,G,gu,gv,gs,ga,T,ht,tc,avoid⟩:=repair_sites F Γ
  obtain ⟨B,hb,charge,hconst,hr,avoidB⟩:=joint_book G Γ orig T ht tc avoid
  rw [gu,gs] at charge
  rw [gs] at hconst
  by_cases hsize:1 < (Γ \ B).card
  · let m (g: ↥(Γ \ B)):=orig g.val (Finset.mem_sdiff.mp g.property).1
    have ha (g: ↥(Γ \ B)):Disjoint (m g).support R:=avoidB g.val g.property (m g)
    obtain ⟨M,fam,keep,mem,zero,amp,deg,pos,left,right,height,signed⟩:=
      normalize_exact G (Γ \ B) hr m ha hsize
    rw [gu] at left
    rw [gv] at right
    rw [gs] at deg height signed
    exact Or.inr ⟨{
      deleted:=R
      sub:=hR
      book:=B
      included:=hb
      model:=M
      family:=fam
      keep:=fun γ hγ => keep ⟨γ,hγ⟩
      shift_mem:=mem
      anchor_zero:=zero
      amp_eq:=fun γ => (amp γ).trans (ga γ)
      amp_degree:=deg
      pole_pos:=pos
      pole_left:=left
      pole_right:=right
      height:=height
      signed_height:=signed
      charge:=charge
      constant_charge:=hconst hsize }⟩
  · have room:F.U.natDegree + F.s + R.card ≤ heightCap:=
      (Nat.add_le_add_left (Finset.card_le_card hR) _).trans F.height
    have fee:B.card ≤ 72335352727867:=
      (flat_price room charge).trans ((degreeReserve_antitone (Nat.zero_le _)).trans_eq (by decide))
    have part:=Finset.card_sdiff_add_card_eq_card hb
    exact Or.inl (by omega)

namespace FlatFamily

variable {F:Direction u D} {Γ:Finset K} {orig: ∀ γ ∈ Γ,BadMark u γ}

theorem price_degree (N:FlatFamily F Γ orig) :
    N.book.card ≤ degreeReserve F.U.natDegree:=by
  have room:F.U.natDegree + F.s + N.deleted.card ≤ heightCap:=
    (Nat.add_le_add_left (Finset.card_le_card N.sub) _).trans F.height
  exact flat_price room N.charge

/-- In the paid family the factor and amplitude both improve the price
at any nonnegative lower endpoint of the signed height. -/
theorem price_exact (N:FlatFamily F Γ orig) (w:ℕ) (hw: (w:ℤ) ≤ N.model.overhead) :
    N.book.card ≤ degreeReserve (w + N.model.factor.natDegree + F.s):=by
  have he:=natDegree_le_of_dvd N.pole_left F.U_ne
  rw [N.signed_height] at hw
  exact N.price_degree.trans (degreeReserve_antitone (by omega))

theorem price_factor (N:FlatFamily F Γ orig) (w:ℕ) (hw: (w:ℤ) ≤ N.model.overhead) :
    N.book.card ≤ flatReserve (w + N.model.factor.natDegree):=by
  have hm:F.U.natDegree + F.s + N.deleted.card ≤ 33949:=
    (Nat.add_le_add_left (Finset.card_le_card N.sub) _).trans F.height
  have he:=natDegree_le_of_dvd N.pole_left F.U_ne
  rw [N.signed_height] at hw
  by_cases hs:F.s = 0
  · have room:N.deleted.card ≤ 33949 - (w + N.model.factor.natDegree):=by omega
    exact (N.constant_charge hs).trans (Nat.mul_le_mul_left (p+1) room)
  · have room:F.s + N.deleted.card + 1 ≤ 33949 - (w + N.model.factor.natDegree):=by omega
    have small:F.U.natDegree + 1 ≤ p+1:=by
      change F.U.natDegree + 1 ≤ 2130706433 + 1
      omega
    calc
      N.book.card ≤ (p+1) * (F.s + N.deleted.card) + F.U.natDegree + 1:=N.charge
      _ = (p+1) * (F.s + N.deleted.card) + (F.U.natDegree + 1):=Nat.add_assoc _ _ _
      _ ≤ (p+1) * (F.s + N.deleted.card) + (p+1):=Nat.add_le_add_left small _
      _ = (p+1) * (F.s + N.deleted.card + 1):= (Nat.mul_succ _ _).symm
      _ ≤ flatReserve (w + N.model.factor.natDegree):=Nat.mul_le_mul_left (p+1) room

theorem price (N:FlatFamily F Γ orig) (w:ℕ) (hw: (w:ℤ) ≤ N.model.overhead) :
    N.book.card ≤ flatReserve w:=
  (N.price_factor w hw).trans (flatReserve_antitone (Nat.le_add_right _ _))

theorem pay (N:FlatFamily F Γ orig) {cap fee:ℕ}
    (count: (Γ \ N.book).card ≤ cap) (cost:N.book.card ≤ fee) :
    Γ.card ≤ cap + fee:=
  (Finset.card_sdiff_add_card_eq_card N.included).symm.trans_le (Nat.add_le_add count cost)

theorem price_nonpositive (N:FlatFamily F Γ orig) {L:ℕ} (hlist:CJ0.ScalarList agreement L)
    (hn:N.model.overhead ≤ 0):Γ.card ≤ L + degreeReserve 1:=by
  have count:=anchored_list_count hlist N.model _ N.family hn
  have hu:1 ≤ F.U.natDegree:=N.pole_pos.trans_le (natDegree_le_of_dvd N.pole_left F.U_ne)
  exact N.pay count (N.price_degree.trans (degreeReserve_antitone hu))

end FlatFamily

theorem flat_direction_exit (hlist:CJ0.ScalarList agreement listCap)
    (F:Direction u D) (Γ:Finset K) (orig: ∀ γ ∈ Γ,BadMark u γ) :
    Γ.card ≤ 129308249598191 ∨
      ∃ N:FlatFamily F Γ orig,1 ≤ N.model.overhead ∧ N.model.overhead ≤ 33949:=by
  rcases flat_normalize F Γ orig with small | hne
  · exact Or.inl (small.trans (by decide))
  obtain ⟨N⟩:=hne
  by_cases hn:N.model.overhead ≤ 0
  · exact Or.inl ((N.price_nonpositive hlist hn).trans_eq (by decide))
  have h:=N.signed_height
  have hd:N.model.E.natDegree + F.s + N.deleted.card ≤ 33949:=N.height
  exact Or.inr ⟨N,by omega,by omega⟩

end Flat

/-- Price the same book at any lower endpoint for the overhead. -/
def anchorReserve (w:ℕ):ℕ:=
  p * ((heightCap - w) / 2) + heightCap + blockLength + 1

theorem from_direction (F:Direction u D) (N:Finset K)
    (bad: ∀ γ ∈ N,∃ m:BadMark u γ,Disjoint m.support D) :
    N.card ≤ fullAnchorFee ∨
      ∃ book:Finset K,book ⊆ N ∧ book.card ≤ fullAnchorFee ∧
      ∃ M:Model u D,Nonempty (P1.FamilyAt agreement M (N \ book)) ∧
        M.overhead ≤ (F.U.natDegree:ℤ) - F.s ∧
        ∀ w:ℕ,(w:ℤ) ≤ M.overhead → book.card ≤ anchorReserve w:=by
  classical
  obtain ⟨book,hsub,hc,reg⟩:=regular_book F N
  have ht:F.U.natDegree + F.s + D.card ≤ 33949:=F.height
  change book.card ≤ (2130706433+1) * F.s + F.U.natDegree + 1 at hc
  rw [Nat.add_mul,one_mul] at hc
  have hfull:book.card + 1 ≤ fullAnchorFee:=by
    change book.card + 1 ≤ 72335352990011
    omega
  by_cases hsize:1 < (N \ book).card
  · have hex (g: ↥(N \ book)): ∃ m:BadMark u g.val,Disjoint m.support D:=
      bad g.val (Finset.mem_sdiff.mp g.property).1
    choose m avoid using hex
    obtain ⟨M,fam,hs,hdiv,_⟩:=normalize F (N \ book) reg m avoid hsize
    have hu:M.overhead ≤ (F.U.natDegree:ℤ) - F.s:=by
      have:=natDegree_le_of_dvd hdiv F.U_ne
      unfold P1.ModelAt.overhead
      rw [hs]
      omega
    refine Or.inr ⟨book,hsub,by omega,M,⟨fam⟩,hu,?_⟩
    intro w hw
    have hm:M.E.natDegree + amplitudeDegree M.A₀ M.A₁ ≤ 33949:=M.height_bound
    change (w:ℤ) ≤ (M.E.natDegree:ℤ) - M.factor.natDegree - amplitudeDegree M.A₀ M.A₁ at hw
    rw [hs] at hw hm
    have hs' :F.s ≤ (33949 - w) / 2:=by omega
    have hp:=Nat.mul_le_mul_left 2130706433 hs'
    change book.card ≤ 2130706433 * ((33949 - w) / 2) + 33949 + 262144 + 1
    omega
  · have he:=Finset.card_sdiff_add_card_eq_card hsub
    exact Or.inl (by omega)

/-- The paid nonpositive case, including both losses. The equality for
the disjoint partition only uses inclusion of the chosen book. -/
theorem nonpositive_exit (hlist:CJ0.ScalarList agreement listCap)
    {Γ N book:Finset K} (hrank:Γ.card ≤ N.card + rankFee)
    (hsub:book ⊆ N) (hb:book.card ≤ fullAnchorFee)
    (M:Model u D) (fam:P1.FamilyAt agreement M (N \ book))
    (hw:M.overhead ≤ 0):Γ.card ≤ 201645733309246:=by
  have hc:=anchored_list_count hlist M (N \ book) fam hw
  have he:=Finset.card_sdiff_add_card_eq_card hsub
  have hN:=he.symm.trans_le (Nat.add_le_add hc hb)
  exact (hrank.trans (Nat.add_le_add_right hN rankFee)).trans_eq (by decide)

/-- A check on the original direction alone forces the nonpositive case
when the content degree does not exceed the amplitude degree. -/
theorem nonpositive_from_direction (hlist:CJ0.ScalarList agreement listCap)
    (F:Direction u D) {Γ N:Finset K} (hrank:Γ.card ≤ N.card + rankFee)
    (bad: ∀ γ ∈ N,∃ m:BadMark u γ,Disjoint m.support D)
    (hdeg:F.U.natDegree ≤ F.s):Γ.card ≤ 201645733309246:=by
  rcases from_direction F N bad with hs | ⟨book,hsub,hb,M,⟨fam⟩,hu,_⟩
  · exact (hrank.trans (Nat.add_le_add_right hs _)).trans (by decide)
  exact nonpositive_exit hlist hrank hsub hb M fam (by omega)

/-- Starting before normalization leaves only a strictly positive
family on this same puncture, or the small whole-set exit. -/
theorem direction_exit (hlist:CJ0.ScalarList agreement listCap)
    (F:Direction u D) {Γ N:Finset K} (hrank:Γ.card ≤ N.card + rankFee)
    (bad: ∀ γ ∈ N,∃ m:BadMark u γ,Disjoint m.support D) :
    Γ.card ≤ 201645733309246 ∨
      ∃ book:Finset K,book ⊆ N ∧ ∃ M:Model u D,
        Nonempty (P1.FamilyAt agreement M (N \ book)) ∧
        1 ≤ M.overhead ∧ M.overhead ≤ 33949 ∧
        ∀ w:ℕ,(w:ℤ) ≤ M.overhead → book.card ≤ anchorReserve w:=by
  rcases from_direction F N bad with hsmall | ⟨book,hs,hb,M,⟨fam⟩,_,hp⟩
  · have:fullAnchorFee + rankFee ≤ 201645733309246:=by decide
    exact .inl ((hrank.trans (Nat.add_le_add_right hsmall _)).trans this)
  by_cases hz:M.overhead ≤ 0
  · exact .inl (nonpositive_exit hlist hrank hs hb M fam hz)
  have hm:M.E.natDegree + amplitudeDegree M.A₀ M.A₁ ≤ 33949:=M.height_bound
  have hmax:M.overhead ≤ 33949:=by
    unfold P1.ModelAt.overhead
    omega
  exact .inr ⟨book,hs,M,⟨fam⟩,by omega,hmax,hp⟩

def Normal (u:Words) (γ:K):Prop:=
  ((twoBlock u).map (evalRingHom γ)).rank = GenericLayer.genericRank (twoBlock u)

/-- Obtain the normal subset together with its exact loss allowance.
The assumption of at least two kernel dimensions belongs to this branch. -/
theorem normal_subset (u:Words) (Γ:Finset K)
    (hfirst:GenericLayer.genericRank (ordinary u) = ell)
    (hnull:2 ≤ GenericLayer.genericNullity (twoBlock u)) :
    ∃ N:Finset K,N ⊆ Γ ∧ Γ.card ≤ N.card + rankFee ∧ ∀ γ ∈ N,Normal u γ:=by
  classical
  let r:=GenericLayer.genericNullity (twoBlock u)
  have hr:GenericLayer.genericRank (twoBlock u) = t + 1 - r:=by
    have h:=GenericLayer.rank_add_nullity (twoBlock u)
    rw [Fintype.card_fin] at h
    exact Nat.eq_sub_of_add_eq h
  let N:=Γ.filter (Normal u)
  let E:=Γ.filter (fun γ => ¬ Normal u γ)
  have he:E.card ≤ ell + p * (t + 1 - r - ell):=by
    apply Strata.two_block_rank_exception_count p node (u 0) (u 1) ell t r hr hfirst
    intro γ hγ
    rw [← hr]
    exact (Finset.mem_filter.mp hγ).2
  have hw:t + 1 - r - ell ≤ heightCap:=by
    change 2 ≤ r at hnull
    change 82511 + 1 - r - 48561 ≤ 33949
    omega
  have hc:E.card ≤ rankFee:=
    he.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left p hw) ell).trans_eq (by decide))
  have hpart:N.card + E.card = Γ.card:=
    Finset.card_filter_add_card_filter_not (s:=Γ) (p:=Normal u)
  exact ⟨N,Finset.filter_subset _ _,hpart.symm.trans_le (Nat.add_le_add_left hc _),
    fun _ hγ => (Finset.mem_filter.mp hγ).2⟩

/-- The four analytic ceilings are inputs. No rank condition on the
family is needed in any of them. -/
def WindowBound (lo hi:ℤ) (cap:ℕ):Prop:=
  ∀ (u:Words) (D:Finset I) (M:Model u D) (Δ:Finset K),
    P1.FamilyAt agreement M Δ → lo ≤ M.overhead → M.overhead ≤ hi → Δ.card ≤ cap

/-- A cover can price each window separately or use the exact physical
height. Its inputs are ordinary families with arbitrary deleted sets. -/
def FlatPaid (lo hi:ℤ) (cap:ℕ):Prop:=
  ∀ (v:Words) (R:Finset I) (M:Model v R) (Δ:Finset K),
    P1.FamilyAt agreement M Δ → lo ≤ M.overhead → M.overhead ≤ hi →
      ∃ w:ℕ,(w:ℤ) ≤ M.overhead ∧ Δ.card + flatReserve w ≤ cap

theorem flat_paid_of_window {lo:ℕ} {hi:ℤ} {c cap:ℕ}
    (win:WindowBound lo hi c) (budget:c + flatReserve lo ≤ cap) :
    FlatPaid lo hi cap:=by
  intro v R M Δ fam hl hh
  exact ⟨lo,hl,(Nat.add_le_add_right (win v R M Δ fam hl hh) _).trans budget⟩

theorem FlatPaid.join {a b c:ℤ} {cap:ℕ}
    (left:FlatPaid a b cap) (right:FlatPaid (b+1) c cap):FlatPaid a c cap:=by
  intro v R M Δ fam hl hh
  by_cases cut:M.overhead ≤ b
  · exact left v R M Δ fam hl cut
  · exact right v R M Δ fam (by omega) hh

/-- The small-set alternative includes the possible sole survivor. The
nonpositive case uses the positive degree of the pole even at negative height. -/
theorem flat_count {L cap:ℕ} (hlist:CJ0.ScalarList agreement L)
    (small:72335352727868 ≤ cap) (nonpos:L + degreeReserve 1 ≤ cap)
    (cover:FlatPaid 1 33949 cap) (F:Direction u D) {Γ:Finset K}
    (bad: ∀ γ ∈ Γ,Nonempty (BadMark u γ)):Γ.card ≤ cap:=by
  let orig (γ:K) (hγ:γ ∈ Γ):=Classical.choice (bad γ hγ)
  rcases flat_normalize F Γ orig with hs | hne
  · exact hs.trans small
  obtain ⟨N⟩:=hne
  by_cases hn:N.model.overhead ≤ 0
  · exact (N.price_nonpositive hlist hn).trans nonpos
  have he:=N.signed_height
  have hd:N.model.E.natDegree + F.s + N.deleted.card ≤ 33949:=N.height
  obtain ⟨w,hw,pay⟩:=cover u N.deleted N.model _ N.family (by omega) (by omega)
  exact (N.pay le_rfl (N.price w hw)).trans pay

/-- Uniform family allowance when the cuts are still adjustable. -/
theorem flat_uniform_count (hlist:CJ0.ScalarList agreement listCap)
    (cover:WindowBound 1 33949 274851419861796898)
    (F:Direction u D) {Γ:Finset K} (bad: ∀ γ ∈ Γ,Nonempty (BadMark u γ)) :
    Γ.card ≤ markCap:=
  flat_count (cap:=markCap) hlist (by decide) (by decide)
    (flat_paid_of_window (lo:=1) (cap:=markCap) cover (by decide)) F bad

abbrev flatMarkCap:ℕ:=263148234123990752

theorem flat_charges :
    degreeReserve 0 + 14611 = rankFee ∧
    256030841261640056 + flatReserve 1 = 256103174483661488 ∧
    263081042296594562 + flatReserve 2414 = flatMarkCap ∧
    233309551063208219 + flatReserve 2734 = 233376061064545529 ∧
    340913036209 + flatReserve 33600 = 1084529581675 ∧
    flatReserve 33949 = 0 ∧
    flatReserve 2414 + 5143525346288 = rankFee ∧
    flatMarkCap + listCap = 263205209151567509 ∧
    flatMarkCap + 11775518959827578 = markCap:=by decide

theorem flat_four_windows
    (low:WindowBound 1 2413 256030841261640056)
    (middle:WindowBound 2414 2733 263081042296594562)
    (high:WindowBound 2734 33599 233309551063208219)
    (last:WindowBound 33600 33949 340913036209) :
    FlatPaid 1 33949 flatMarkCap:=by
  refine FlatPaid.join (b:=2413) (flat_paid_of_window (lo:=1) (cap:=flatMarkCap) low (by decide)) ?_
  refine FlatPaid.join (b:=2733) (flat_paid_of_window (lo:=2414) (cap:=flatMarkCap) middle (by decide)) ?_
  refine FlatPaid.join (b:=33599) (flat_paid_of_window (lo:=2734) (cap:=flatMarkCap) high (by decide)) ?_
  exact flat_paid_of_window (lo:=33600) (cap:=flatMarkCap) last (by decide)

theorem count_of_flat_direction (hlist:CJ0.ScalarList agreement listCap)
    (low:WindowBound 1 2413 256030841261640056)
    (middle:WindowBound 2414 2733 263081042296594562)
    (high:WindowBound 2734 33599 233309551063208219)
    (last:WindowBound 33600 33949 340913036209)
    (F:Direction u D) {Γ:Finset K} (bad: ∀ γ ∈ Γ,Nonempty (BadMark u γ)) :
    Γ.card ≤ flatMarkCap:=
  flat_count (cap:=flatMarkCap) hlist (by decide) (by decide)
    (flat_four_windows low middle high last) F bad

/-- A rank theorem may discard its auxiliary normal set once it supplies
the direction. The mark argument here restarts on the full input Γ. -/
theorem flat_mark_bound (hlist:CJ0.ScalarList agreement listCap)
    (cover:FlatPaid 1 33949 flatMarkCap)
    (rank: ∀ (v:Words) (Γ:Finset K),(∀ γ ∈ Γ,Nonempty (BadMark v γ)) →
      Γ.card ≤ 250000000000000000 ∨ ∃ del:Finset I,Nonempty (Direction v del)) :
    ∀ (v:Words) (Γ:Finset K),(∀ γ ∈ Γ,Nonempty (BadMark v γ)) →
      Γ.card ≤ flatMarkCap:=by
  intro v Γ bad
  rcases rank v Γ bad with hs | ⟨del,⟨F⟩⟩
  · exact hs.trans (by decide)
  · exact flat_count hlist (by decide) (by decide) cover F bad

theorem count_of_direction (hlist:CJ0.ScalarList agreement listCap)
    (low:WindowBound 1 2413 256030841261640056)
    (middle:WindowBound 2414 2733 263081042296594562)
    (high:WindowBound 2734 33599 233309551063208219)
    (last:WindowBound 33600 33949 340913036209)
    (F:Direction u D) {Γ N:Finset K} (hrank:Γ.card ≤ N.card + rankFee)
    (bad: ∀ γ ∈ N,∃ m:BadMark u γ,Disjoint m.support D):Γ.card ≤ markCap:=by
  rcases direction_exit hlist F hrank bad with hs | ⟨book,hsub,M,⟨fam⟩,hpos,hmax,fee⟩
  · exact hs.trans (by decide)
  have pay (w cap:ℕ) (hw: (w:ℤ) ≤ M.overhead) (hc: (N \ book).card ≤ cap)
      (hprice:cap + anchorReserve w + rankFee ≤ markCap):Γ.card ≤ markCap:=by
    have he:=Finset.card_sdiff_add_card_eq_card hsub
    have hN:=he.symm.trans_le (Nat.add_le_add hc (fee w hw))
    exact (hrank.trans (Nat.add_le_add_right hN rankFee)).trans hprice
  by_cases h1:M.overhead ≤ 2413
  · exact pay 1 _ hpos (low u D M _ fam hpos h1) (by decide)
  by_cases h2:M.overhead ≤ 2733
  · exact pay 2414 _ (by omega) (middle u D M _ fam (by omega) h2) (by decide)
  by_cases h3:M.overhead ≤ 33599
  · exact pay 2734 _ (by omega) (high u D M _ fam (by omega) h3) (by decide)
  exact pay 33600 _ (by omega) (last u D M _ fam (by omega) hmax) (by decide)

/-- Splice at the original mark type. The rank input is needed only
after excluding the other whole-set exits and the full column case.
It supplies a direction on the normal labels, with no normalized-family
or exceptional-count premise. -/
theorem mark_bound (hlist:CJ0.ScalarList agreement listCap)
    (low:WindowBound 1 2413 256030841261640056)
    (middle:WindowBound 2414 2733 263081042296594562)
    (high:WindowBound 2734 33599 233309551063208219)
    (last:WindowBound 33600 33949 340913036209)
    (rank: ∀ (v:Words) (Γ:Finset K),(∀ γ ∈ Γ,Nonempty (BadMark v γ)) →
      250000000000000000 < Γ.card → GenericLayer.genericRank (twoBlock v) ≠ t + 1 →
      GenericLayer.genericRank (ordinary v) = ell ∧
      2 ≤ GenericLayer.genericNullity (twoBlock v) ∧
      ∃ (del:Finset I) (_F:Direction v del),∀ γ ∈ Γ,Normal v γ →
        ∃ m:BadMark v γ,Disjoint m.support del) :
    ∀ (v:Words) (Γ:Finset K),(∀ γ ∈ Γ,Nonempty (BadMark v γ)) → Γ.card ≤ markCap:=by
  intro v Γ bad
  by_cases hs:Γ.card ≤ 250000000000000000
  · exact hs.trans (by decide)
  by_cases hf:GenericLayer.genericRank (twoBlock v) = t + 1
  · exact full_rank_exit hf bad
  obtain ⟨hfirst,hnull,del,F,avoid⟩:=rank v Γ bad (lt_of_not_ge hs) hf
  obtain ⟨N,hsub,hcard,hnormal⟩:=normal_subset v Γ hfirst hnull
  exact count_of_direction hlist low middle high last F hcard
    (fun γ hγ => avoid γ (hsub hγ) (hnormal γ hγ))


end
end Koala6980.Part03
