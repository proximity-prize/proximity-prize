import ProximityPrize.SubmissionLower.Solve13Mass

/-! Lower growth at a native point on a surface. A deficient layer would
give a principal reduction of the local maximal ideal. The private
reduction lemmas below are the general commutative algebra part of
Join14, reproduced locally because the originals are private. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Solve13
noncomputable section

open IsLocalRing
open Finset
open K1_13 (Geom)
open K1_13_6 (GenericField)
open Part26 (NativeJets nativeMark nativePoint)
open Proof06 (Surface)
open Koala6978.Jet4.AlgGeo (cycleLength cycleLength_step cycleLength_pos cycleLength_self)
open scoped Classical BigOperators ENat

section Reduction
variable {A:Type*} [CommRing A] [IsLocalRing A]

/-- A relation between q+1 elements of an ideal with at most q generators,
modulo the maximal ideal times the ideal. -/
private theorem relation {ι:Type*} [Fintype ι] {q:ℕ} (hcard:Fintype.card ι ≤ q)
    (I:Ideal A) (a:ι → A) (hgen:Ideal.span (Set.range a) = I)
    (v:Fin (q+1) → A) (hv: ∀ i,v i ∈ I) :
    ∃ c:Fin (q+1) → A,(∃ i,residue A (c i) ≠ 0) ∧
      (∑ i,c i * v i) ∈ maximalIdeal A * I:=by
  classical
  let k:=ResidueField A
  have hrep (i): ∃ b:ι → A,∑ j,b j * a j = v i:=by
    apply Ideal.mem_span_range_iff_exists_fun.mp
    rw [hgen]
    exact hv i
  choose b hb using hrep
  let B:Fin (q+1) → ι → k:=fun i j => residue A (b i j)
  have hlin: ¬ LinearIndependent k B:=by
    intro h
    have hc:q + 1 ≤ Fintype.card ι:=by
      simpa only [Fintype.card_fin,Module.finrank_pi] using h.fintype_card_le_finrank
    omega
  rw [Fintype.linearIndependent_iff] at hlin
  push Not at hlin
  obtain ⟨r,hr,i,hi⟩:=hlin
  choose c hc using fun j => residue_surjective (R:=A) (r j)
  refine ⟨c,⟨i,by rw [hc]; exact hi⟩,?_⟩
  have he: ∑ i,c i * v i = ∑ j,(∑ i,c i * b i j) * a j:=by
    simp_rw [← hb,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  rw [he]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ ?_
  · rw [← residue_eq_zero_iff,map_sum]
    have h:=congrFun hr j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
    simp only [map_mul,hc]
    exact h
  · rw [← hgen]
    exact Ideal.subset_span (Set.mem_range_self j)

private theorem unit_value [Infinite (ResidueField A)] {q:ℕ}
    (c:Fin (q+1) → A) (hc: ∃ i,residue A (c i) ≠ 0) :
    ∃ t:A,IsUnit (∑ i,c i * t ^ i.val):=by
  classical
  let P:=FrobeniusLocator.Principal.assemble (fun i => residue A (c i))
  obtain ⟨i,hi⟩:=hc
  have hP:P ≠ 0:=by
    intro he
    have h:P.coeff i.val = residue A (c i):=
      FrobeniusLocator.Principal.assemble_coeff _ i
    rw [he,Polynomial.coeff_zero] at h
    exact hi h.symm
  obtain ⟨u,hu⟩:=Infinite.exists_notMem_finset P.roots.toFinset
  obtain ⟨t,ht⟩:=residue_surjective (R:=A) u
  refine ⟨t,?_⟩
  by_contra hnu
  have hz:= (residue_eq_zero_iff _).mpr
    (show (∑ j,c j * t ^ j.val) ∈ maximalIdeal A from hnu)
  apply hu
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hP,Polynomial.IsRoot.def]
  simp only [map_sum,map_mul,map_pow,ht] at hz
  simpa only [P,FrobeniusLocator.Principal.assemble,Polynomial.eval_finsetSum,
    Polynomial.eval_monomial,mul_comm] using hz

/-- A homogeneous substitution modulo the line x - t y keeps the other
q-1 factors inside I. -/
private theorem line_error {I:Ideal A} {x y:A} (hx:x ∈ I) (hy:y ∈ I)
    (t:A) (n:ℕ) :
    ∃ a ∈ I ^ n,x ^ (n+1) - (t*y) ^ (n+1) = (x-t*y)*a:=by
  induction n with
  | zero => exact ⟨1,by simp [Ideal.one_eq_top],by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,he⟩:=ih
    refine ⟨x ^ (n+1) + a * (t*y),Ideal.add_mem _ (Ideal.pow_mem_pow hx _) ?_,?_⟩
    · rw [pow_succ]
      exact Ideal.mul_mem_mul ha (I.mul_mem_left _ hy)
    · rw [pow_succ x (n+1),pow_succ (t*y) (n+1),mul_add,← mul_assoc _ a,← he]
      ring

private theorem line_relation [Infinite (ResidueField A)]
    {ι:Type*} [Fintype ι] {q:ℕ} (hcard:Fintype.card ι ≤ q) (I:Ideal A)
    (a:ι → A) (hgen:Ideal.span (Set.range a) = I ^ q)
    (x y:A) (hx:x ∈ I) (hy:y ∈ I) :
    ∃ t:A,y ^ q ∈ Ideal.span {x-t*y} * I ^ (q-1) ⊔ maximalIdeal A * I ^ q:=by
  let v:Fin (q+1) → A:=fun i => x ^ i.val * y ^ (q-i.val)
  have hv (i):v i ∈ I ^ q:=by
    have h:=Ideal.mul_mem_mul (Ideal.pow_mem_pow hx i.val)
      (Ideal.pow_mem_pow hy (q-i.val))
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at h
    exact h
  obtain ⟨c,hc,hs⟩:=relation hcard (I ^ q) a hgen v hv
  obtain ⟨t,ht⟩:=unit_value c hc
  let J:=Ideal.span {x-t*y} * I ^ (q-1)
  have hdiff (i:Fin (q+1)):v i - t ^ i.val * y ^ q ∈ J:=by
    have hi:i.val ≤ q:=Nat.le_of_lt_succ i.isLt
    have eq:v i - t ^ i.val * y ^ q =
        (x ^ i.val - (t*y) ^ i.val) * y ^ (q-i.val):=by
      dsimp only [v]
      rw [sub_mul,mul_pow,mul_assoc (t ^ i.val),← pow_add,Nat.add_sub_of_le hi]
    rw [eq]
    cases h:i.val with
    | zero => simp
    | succ n =>
      obtain ⟨b,hb,he⟩:=line_error hx hy t n
      rw [he,mul_assoc]
      apply Ideal.mem_span_singleton_mul.mpr
      refine ⟨_,?_,rfl⟩
      have hmul:=Ideal.mul_mem_mul hb (Ideal.pow_mem_pow hy (q-(n+1)))
      rw [← pow_add,show n + (q-(n+1)) = q-1 by omega] at hmul
      exact hmul
  have herr: (∑ i,c i * v i) - (∑ i,c i * t ^ i.val) * y ^ q ∈ J:=by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply J.sum_mem
    intro i _
    rw [mul_assoc,← mul_sub]
    exact J.mul_mem_left _ (hdiff i)
  refine ⟨t,(Ideal.unit_mul_mem_iff_mem _ ht).mp ?_⟩
  exact (Submodule.sub_mem_iff_right _ (Ideal.mem_sup_right hs)).mp (Ideal.mem_sup_left herr)

private theorem spread {I J auxY:Ideal A} {n:ℕ}
    (hr:I ^ (n+1) ≤ (J ⊔ auxY) * I ^ n) (hy:auxY ≤ I) (k:ℕ) :
    I ^ (n+k+1) ≤ J * I ^ (n+k) ⊔ auxY ^ (k+1) * I ^ n:=by
  induction k with
  | zero =>
    change I ^ (n+1) ≤ J * I ^ n ⊔ auxY ^ 1 * I ^ n
    rw [pow_one,← Ideal.sup_mul]
    exact hr
  | succ k ih =>
    have hnext:I ^ (n+(k+1)+1) ≤ (J ⊔ auxY) * I ^ (n+(k+1)):=by
      rw [show n+(k+1)+1 = (n+1)+(k+1) by omega,pow_add,pow_add I n (k+1),
        ← mul_assoc]
      exact Ideal.mul_mono hr le_rfl
    refine hnext.trans ?_
    rw [Ideal.sup_mul]
    refine sup_le le_sup_left ((Ideal.mul_mono le_rfl ih).trans ?_)
    rw [Ideal.mul_sup,mul_left_comm auxY J,← mul_assoc auxY (auxY ^ (k+1)),← pow_succ']
    refine sup_le_sup (Ideal.mul_mono le_rfl ?_) le_rfl
    rw [← Nat.add_assoc,pow_succ']
    exact Ideal.mul_mono hy le_rfl

private theorem drop_generator [IsNoetherianRing A] {I J:Ideal A} {n k:ℕ} {y:A}
    (hy:y ∈ I) (hr:I ^ (n+1) ≤ (J ⊔ Ideal.span {y}) * I ^ n)
    (h:y ^ (k+1) ∈ J * I ^ k ⊔ maximalIdeal A * I ^ (k+1)) :
    I ^ (n+k+1) ≤ J * I ^ (n+k):=by
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I:=maximalIdeal A)
    (IsNoetherian.noetherian _)
  · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  change I ^ (n+k+1) ≤ J * I ^ (n+k) ⊔ maximalIdeal A • I ^ (n+k+1)
  rw [smul_eq_mul]
  have hle:Ideal.span {y} ^ (k+1) ≤ J * I ^ k ⊔ maximalIdeal A * I ^ (k+1):=by
    rw [Ideal.span_singleton_pow]
    exact (Ideal.span_singleton_le_iff_mem _).mpr h
  refine (spread hr ((Ideal.span_singleton_le_iff_mem _).mpr hy) k).trans ?_
  refine sup_le le_sup_left ((Ideal.mul_mono hle le_rfl).trans ?_)
  rw [Ideal.sup_mul,mul_assoc J,mul_assoc (maximalIdeal A),← pow_add,← pow_add,
    Nat.add_comm k n,show k + 1 + n = n + k + 1 by omega]

/-- Repeatedly replace two members of a reduction by one. The relation
modulo the maximal ideal suffices by Nakayama. -/
private theorem one_generator [IsNoetherianRing A] (I:Ideal A) (k:ℕ)
    (h: ∀ x ∈ I,∀ y ∈ I,
      ∃ t:A,y ^ (k+1) ∈ Ideal.span {x-t*y} * I ^ k ⊔ maximalIdeal A * I ^ (k+1)) :
    ∃ a ∈ I,∃ n:ℕ,I ^ (n+1) ≤ Ideal.span {a} * I ^ n:=by
  classical
  suffices aux: ∀ (s:Finset A) (x:A) (n:ℕ),x ∈ I → (∀ y ∈ s,y ∈ I) →
      I ^ (n+1) ≤ (Ideal.span {x} ⊔ Ideal.span (s:Set A)) * I ^ n →
      ∃ a ∈ I,∃ d:ℕ,I ^ (d+1) ≤ Ideal.span {a} * I ^ d by
    obtain ⟨s,hs⟩:= (IsNoetherian.noetherian I: (I:Submodule A A).FG)
    have he:Ideal.span (s:Set A) = I:=hs
    apply aux s 0 0 I.zero_mem
    · intro a ha
      rw [← he]
      exact Ideal.subset_span ha
    · simp [he]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x n hx _ hr
    exact ⟨x,hx,n,by simpa using hr⟩
  | @insert y s _ ih =>
    intro x n hx hs hr
    have hy:=hs y (Finset.mem_insert_self _ _)
    obtain ⟨t,ht⟩:=h x hx y hy
    let J:=Ideal.span {x-t*y} ⊔ Ideal.span (s:Set A)
    have hj:Ideal.span {x} ⊔ Ideal.span (↑(insert y s):Set A) ≤ J ⊔ Ideal.span {y}:=by
      rw [Finset.coe_insert,Ideal.span_insert]
      have hy' :y ∈ J ⊔ Ideal.span {y}:=Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      have hz:x - t*y ∈ J ⊔ Ideal.span {y}:=
        Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
        (sup_le le_sup_right (le_sup_right.trans le_sup_left))
      exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ t hy')).mp hz
    have hnext:I ^ (n+k+1) ≤ J * I ^ (n+k):=
      drop_generator hy (hr.trans (Ideal.mul_mono hj le_rfl))
        ((sup_le_sup (Ideal.mul_mono (show Ideal.span {x-t*y} ≤ J from le_sup_left)
          le_rfl) le_rfl) ht)
    exact ih (x-t*y) (n+k) (I.sub_mem hx (I.mul_mem_left t hy))
      (fun a ha => hs a (Finset.mem_insert_of_mem ha)) hnext

private theorem reduce_power [Infinite (ResidueField A)] [IsNoetherianRing A]
    {I:Ideal A} (hi:I ≤ maximalIdeal A) {k:ℕ}
    {ι:Type*} [Fintype ι] (a:ι → A) (small:Fintype.card ι ≤ k+1)
    (gen:Ideal.span (Set.range a) = I^(k+1)) :
    ∃ z ∈ I,∃ n:ℕ,I^(n+1) ≤ Ideal.span {z}:=by
  have h (x:A) (hx:x ∈ I) (y:A) (hy:y ∈ I):=
    line_relation small I a gen x y hx hy
  obtain ⟨z,hz,n,hn⟩:=one_generator I k h
  exact ⟨z,hz,n,hn.trans Ideal.mul_le_left⟩

end Reduction

variable {P M:Surface} [hm:M.IsPrime]

/-- Select new generators in the native ring and charge one unit of
localized length per generator. This avoids any assumption that the
surface is smooth at the point. -/
private theorem layer {A:Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Infinite (ResidueField A)] (φ:NativeJets →+* A)
    (hu: ∀ d ∉ M,IsUnit (φ d)) (hz:P.map φ = ⊥)
    (hi:M.map φ ≤ maximalIdeal A)
    (no: ∀ z ∈ M.map φ,∀ n:ℕ,¬ (M.map φ)^(n+1) ≤ Ideal.span {z})
    {q:ℕ} (hq:0 < q) :
    (↑(q+1):ℕ∞) + cycleLength (P ⊔ M^q) M ≤ cycleLength (P ⊔ M^(q+1)) M:=by
  let I:=M.map φ
  let J:=P ⊔ M^(q+1)
  have next_elem (S:Finset NativeJets) (sub: ∀ x ∈ S,x ∈ M^q) (bs:S.card ≤ q) :
      ∃ x ∈ M^q,(J ⊔ Ideal.span (S:Set NativeJets)).colon {x} ≤ M:=by
    by_contra bad
    let V:=Ideal.span (S:Set NativeJets)
    have hV:V.map φ ≤ I^q:=by
      rw [show I = M.map φ from rfl,← Ideal.map_pow]
      exact Ideal.map_mono (Ideal.span_le.mpr (fun x h => sub x h))
    have bound:I^q ≤ V.map φ ⊔ maximalIdeal A • I^q:=by
      change (M.map φ)^q ≤ _
      conv_lhs => rw [← Ideal.map_pow]
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      have notle: ¬ (J ⊔ V).colon {x} ≤ M:=fun e => bad ⟨x,hx,e⟩
      obtain ⟨d,hd,out⟩:=Set.not_subset.mp
        (show ¬ ((J ⊔ V).colon {x}:Set NativeJets) ⊆ (M:Set NativeJets) from notle)
      change d ∈ (J ⊔ V).colon ({x}:Set NativeJets) at hd
      rw [Submodule.mem_colon_singleton,smul_eq_mul] at hd
      have he:=Ideal.mem_map_of_mem φ hd
      change φ (d*x) ∈ ((P ⊔ M^(q+1)) ⊔ V).map φ at he
      rw [map_mul,Ideal.map_sup,Ideal.map_sup,hz,bot_sup_eq,
        Ideal.map_pow,pow_succ'] at he
      change φ x ∈ V.map φ ⊔ maximalIdeal A • I^q
      rw [smul_eq_mul]
      apply (Ideal.unit_mul_mem_iff_mem _ (hu d out)).mp
      exact (sup_le (le_trans (Ideal.mul_mono hi le_rfl) le_sup_right) le_sup_left) he
    have eq:V.map φ = I^q:=by
      refine le_antisymm hV ?_
      apply Submodule.le_of_le_smul_of_le_jacobson_bot (I:=maximalIdeal A)
        (IsNoetherian.noetherian _)
      · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
      exact bound
    let a:S → A:=fun z => φ z.val
    have gen:Ideal.span (Set.range a) = I^q:=by
      have he:Set.range a = φ '' (S:Set NativeJets):=by
        ext z
        exact ⟨fun ⟨v,hv⟩ => ⟨v.val,v.property,hv⟩,fun ⟨v,hv,e⟩ => ⟨⟨v,hv⟩,e⟩⟩
      rw [he,← Ideal.map_span]
      exact eq
    have card:Fintype.card S ≤ q:=by simpa using bs
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [hk] at card gen
    obtain ⟨z,hz',n,hn⟩:=reduce_power hi a card gen
    exact no z hz' n hn
  have grow (r:ℕ) (S:Finset NativeJets) (sub: ∀ x ∈ S,x ∈ M^q)
      (bs:S.card+r ≤ q+1) :
      (r:ℕ∞) + cycleLength (P ⊔ M^q) M ≤ cycleLength (J ⊔ Ideal.span (S:Set NativeJets)) M:=by
    induction r generalizing S with
    | zero =>
      rw [Nat.cast_zero,zero_add]
      exact len_mono (sup_le (sup_le_sup le_rfl (Ideal.pow_le_pow_right (Nat.le_succ q)))
        ((Ideal.span_le.mpr (fun x h => sub x h)).trans le_sup_right))
    | succ r ih =>
      obtain ⟨x,hx,hcol⟩:=next_elem S sub (by omega)
      have hs (y) (hy:y ∈ insert x S):y ∈ M^q:=
        (mem_insert.mp hy).elim (fun e => e.symm ▸ hx) (sub y)
      have rec' :=ih (insert x S) hs (by have ht:=card_insert_le x S; omega)
      rw [Finset.coe_insert,Ideal.span_insert,sup_comm (Ideal.span {x}),← sup_assoc] at rec'
      rw [cycleLength_step (J ⊔ Ideal.span (S:Set NativeJets)) M x,
        Nat.cast_succ,add_comm (r:ℕ∞),add_assoc]
      exact add_le_add (cycleLength_pos hcol) rec'
  simpa only [Finset.coe_empty,Ideal.span_empty,sup_bot_eq] using
    grow (q+1) ∅ (by simp) (by simp)

private theorem local_surj {R B:Type*} [CommRing R] [CommRing B] [IsLocalRing R]
    [Nontrivial B] (π:R →+* B) (hπ:Function.Surjective π):IsLocalRing B:=
  IsLocalRing.of_surjective' π hπ

private abbrev growthQuotient {R:Type*} [CommRing R] (I:Ideal R):=R ⧸ I

/-- The localization of the coordinate ring cannot have a principal
reduction at a closed point of a two-dimensional prime. -/
theorem point_growth (hp:P.IsPrime) (hpM:P ≤ M) (dP:dim P = 2) (dM:dim M = 0) :
    Growth P M:=by
  letI:=hp
  let L:=Localization.AtPrime M
  let j:=algebraMap NativeJets L
  let A:=growthQuotient (P.map j)
  let π:L →+* A:=Ideal.Quotient.mk (P.map j)
  let φ:=π.comp j
  have back (T:Surface) (ht:T.IsPrime) (h:P ≤ T) (le:T ≤ M) :
      (T.map φ).IsPrime ∧ (T.map φ).comap φ = T:=by
    have dis:Disjoint (M.primeCompl:Set NativeJets) (T:Set NativeJets):=
      Set.disjoint_compl_left_iff_subset.mpr le
    letI: (T.map j).IsPrime:=
      IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl L T ht dis
    have hc: (T.map j).comap j = T:=
      IsLocalization.under_map_of_isPrime_disjoint M.primeCompl L ht dis
    have hk:RingHom.ker π ≤ T.map j:=by
      rw [show RingHom.ker π = P.map j from Ideal.mk_ker]
      exact Ideal.map_mono h
    unfold φ
    rw [← Ideal.map_map]
    refine ⟨Ideal.map_isPrime_of_surjective (f:=π) Ideal.Quotient.mk_surjective hk,?_⟩
    rw [← Ideal.comap_comap,Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot,sup_eq_left.mpr hk,hc]
  have hM:=back M hm hpM le_rfl
  letI:Nontrivial A:=by
    refine ⟨⟨1,0,fun h => hM.1.ne_top ?_⟩⟩
    have h1: (1:A) ∈ M.map φ:=by rw [h]; exact Ideal.zero_mem _
    exact (M.map φ).eq_top_of_isUnit_mem h1 isUnit_one
  have hπ_surj:Function.Surjective π:=Ideal.Quotient.mk_surjective
  letI:IsLocalRing A:=local_surj (R:=L) (B:=A) π hπ_surj
  letI:Infinite GenericField:=
    Infinite.of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
  let kmap:GenericField →+* ResidueField A:= (residue A).comp (φ.comp MvPolynomial.C)
  letI:Infinite (ResidueField A):=Infinite.of_injective kmap kmap.injective
  have hi:M.map φ ≤ maximalIdeal A:=
    fun _ h u => hM.1.ne_top ((M.map φ).eq_top_of_isUnit_mem h u)
  have hu (d:NativeJets) (hd:d ∉ M):IsUnit (φ d):=
    ((IsLocalization.AtPrime.isUnit_to_map_iff L M d).mpr hd).map π
  have hz:P.map φ = ⊥ :=by
    apply bot_unique
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem j hx))
  have no (z:A) (hz:z ∈ M.map φ) (n:ℕ) :
      ¬ (M.map φ)^(n+1) ≤ Ideal.span {z}:=by
    intro h
    obtain ⟨u,hu'⟩:= (show Function.Surjective π from Ideal.Quotient.mk_surjective) z
    obtain ⟨⟨x,b⟩,he⟩:=IsLocalization.surj M.primeCompl u
    have eq:z * φ b.val = φ x:=by
      change u * j b.val = j x at he
      change z * π (j b.val) = π (j x)
      rw [← hu',← map_mul,he]
    have hx:x ∈ M:=hM.2.le (show φ x ∈ M.map φ by
      rw [← eq]; exact Ideal.mul_mem_right _ _ hz)
    have minimal: (P ⊔ Ideal.span {x}).IsMinimalPrime M:=by
      refine ⟨⟨hm,sup_le hpM ((Ideal.span_singleton_le_iff_mem _).mpr hx)⟩,?_⟩
      intro T ht le
      obtain ⟨ht',backT⟩:=back T ht.1 (le_sup_left.trans ht.2) le
      have mem:z ∈ T.map φ:=by
        apply (Ideal.mul_unit_mem_iff_mem _ (hu _ b.property)).mp
        rw [eq]
        exact Ideal.mem_map_of_mem _ (ht.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      intro y hy
      have ypow:=h (Ideal.pow_mem_pow (Ideal.mem_map_of_mem φ hy) (n+1))
      exact backT.le (show φ y ∈ T.map φ from ht'.mem_of_pow_mem (n+1)
        (((Ideal.span_singleton_le_iff_mem _).mpr mem) ypow))
    have out:x ∉ P:=by
      intro h'
      have e:=le_antisymm (minimal.2 ⟨hp,sup_le le_rfl
        ((Ideal.span_singleton_le_iff_mem _).mpr h')⟩ hpM) hpM
      have de:=congrArg dim e
      omega
    have drop:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one out minimal
    unfold dim at dP dM
    omega
  have base:1 ≤ cycleLength (P ⊔ M^1) M:=
    cycleLength_pos (sup_le hpM (by rw [pow_one]))
  have lower (n:ℕ) :
      ((n*(n+1):ℕ):ℕ∞) ≤ 2 * cycleLength (P ⊔ M^n) M:=by
    induction n with
    | zero => simp
    | succ n ih =>
      have step: (↑(n+1):ℕ∞) + cycleLength (P ⊔ M^n) M ≤ cycleLength (P ⊔ M^(n+1)) M:=by
        rcases n with _|n
        · rw [pow_zero,Ideal.one_eq_top,sup_top_eq,
            Koala6978.Jet4.AlgGeo.cycleLength_eq_zero_of_not_le
              (by simpa using hm.ne_top: ¬ (⊤ :Surface) ≤ M),add_zero]
          exact base
        exact layer φ hu hz hi no (Nat.succ_pos _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left step zero_le)
      rw [mul_add (2:ℕ∞)]
      refine le_trans ?_ (add_le_add le_rfl ih)
      exact le_of_eq (by push_cast; ring)
  exact fun n => le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.le_succ _))) (lower n)

theorem mark_dim (S:Polynomial Geom):dim (nativeMark S) = 0:=by
  let φ:NativeJets →ₐ[GenericField] GenericField:=MvPolynomial.aeval (nativePoint S)
  have onto:Function.Surjective φ:=fun c => ⟨MvPolynomial.C c,by simp [φ]⟩
  let e:=Ideal.quotientKerAlgEquivOfSurjective (f:=φ) onto
  have eq:nativeMark S = RingHom.ker φ:=by
    ext x
    simp only [nativeMark,RingHom.mem_ker,φ,MvPolynomial.aeval_eq_eval]
  rw [eq]
  letI:Module.Finite GenericField (NativeJets ⧸ RingHom.ker φ):=
    Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.surjective
  exact MvPolynomial.natDegree_affineHilbertPolynomial_eq_zero_iff.mpr inferInstance


end
end Koala6979.Solve13
