import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

/-!
# Scalar incidence and regular prices at 179633 agreements

The common, plane, and singular arguments transfer our independent lean79
Port79_11. The subnamespace Mixed uses the quotient filtration from our
Port79_12. The proper factors now use its mixed difference on actual
geometric degrees, with padding only after taking that difference.
The passage from prefix tests on messages to adaptive cuts on jet images
is proved below. The five common rows and the proper direction are those
of r2wholek01, PROOF §3, with the capacities counted by fixed top exponent.

The generic foundation is SinatrasC's public 69.78 lower directory
(26c6d07) and its imported ArkLib affine geometry. Here we use its
CJ0 field, nodes, close set and scalar list predicate.
-/

namespace Koala6980.Part11.Mixed

noncomputable section
open MvPolynomial Finset
open scoped BigOperators Classical
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

variable {σ F:Type} [Field F]

/-- Multiplicative, exhaustive finite slices, with affine tests at level two.
The index weight of the last coordinate can be two even when the direction
has index one. -/
structure Windows (σ F:Type) [Field F] where
  part:ℕ → Submodule F (MvPolynomial σ F)
  finite: ∀ n,Module.Finite F (part n)
  mono:Monotone part
  mul: ∀ {a b:ℕ} {f g:MvPolynomial σ F},f ∈ part a → g ∈ part b → f * g ∈ part (a+b)
  cover: ∀ f:MvPolynomial σ F,∃ n,f ∈ part n
  linear: ∀ f:MvPolynomial σ F,f.totalDegree ≤ 1 → f ∈ part 2

namespace Windows

variable (B:Windows σ F)

def imageAt (I:Ideal (MvPolynomial σ F)) (n:ℕ):=
  (B.part n).map (Ideal.Quotient.mkₐ F I).toLinearMap

instance finiteImage (I:Ideal (MvPolynomial σ F)) (n:ℕ) :
    Module.Finite F (B.imageAt I n):=by
  let:=B.finite n
  unfold imageAt
  infer_instance

def dim (I:Ideal (MvPolynomial σ F)) (n:ℕ):ℕ:=
  Module.finrank F (B.imageAt I n)

theorem mem_image {I:Ideal (MvPolynomial σ F)} {n:ℕ}
    {x:MvPolynomial σ F ⧸ I} :
    x ∈ B.imageAt I n ↔ ∃ p ∈ B.part n,Ideal.Quotient.mk I p = x:=
  Submodule.mem_map

def piece (I:Ideal (MvPolynomial σ F)) (U:Submodule F (MvPolynomial σ F)):=
  U.map (Ideal.Quotient.mkₐ F I).toLinearMap

instance finite_piece (I:Ideal (MvPolynomial σ F)) (U:Submodule F (MvPolynomial σ F))
    [Module.Finite F U]:Module.Finite F (piece I U):=by
  unfold piece
  infer_instance

theorem mem_piece {I:Ideal (MvPolynomial σ F)} {U:Submodule F (MvPolynomial σ F)}
    {x:MvPolynomial σ F ⧸ I} :
    x ∈ piece I U ↔ ∃ p ∈ U,Ideal.Quotient.mk I p = x:=
  Submodule.mem_map

theorem cut_step {I:Ideal (MvPolynomial σ F)} [I.IsPrime]
    {q:MvPolynomial σ F} (hq:q ∉ I) (U V:Submodule F (MvPolynomial σ F))
    [Module.Finite F U] [Module.Finite F V] (hmul: ∀ p ∈ U,p*q ∈ V) :
    Module.finrank F (piece (I ⊔ Ideal.span {q}) V) + Module.finrank F (piece I U) ≤
      Module.finrank F (piece I V):=by
  let J:=I ⊔ Ideal.span {q}
  have hIJ:I ≤ J:=le_sup_left
  let π:= ((Ideal.Quotient.factorₐ F hIJ).toLinearMap.domRestrict
    (piece I V)).codRestrict (piece J V) fun x => by
      obtain ⟨p,hp,he⟩:=mem_piece.mp x.property
      exact mem_piece.mpr ⟨p,hp,by
        change Ideal.Quotient.mk J p = Ideal.Quotient.factor hIJ x.val
        rw [← he,Ideal.Quotient.factor_mk]⟩
  have onto:Function.Surjective π:=by
    intro y
    obtain ⟨p,hp,he⟩:=mem_piece.mp y.property
    exact ⟨⟨Ideal.Quotient.mk I p,mem_piece.mpr ⟨p,hp,rfl⟩⟩,Subtype.ext he⟩
  let a:=Ideal.Quotient.mk I q
  have ha:a ≠ 0:=mt Ideal.Quotient.eq_zero_iff_mem.mp hq
  let μ:= ((LinearMap.mulLeft F a).domRestrict (piece I U)).codRestrict
    (piece I V) fun x => by
      obtain ⟨p,hp,he⟩:=mem_piece.mp x.property
      refine mem_piece.mpr ⟨p*q,hmul p hp,?_⟩
      change Ideal.Quotient.mk I (p*q) = a * x.val
      rw [map_mul,he,mul_comm]
  have inj:Function.Injective μ:=by
    intro x y h
    exact Subtype.ext (mul_left_cancel₀ ha (congrArg Subtype.val h))
  have sub:LinearMap.range μ ≤ LinearMap.ker π:=by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I q * x.val) = 0
    have hqJ:q ∈ J:= (show Ideal.span {q} ≤ J from le_sup_right)
      (Ideal.subset_span (Set.mem_singleton q))
    rw [map_mul,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem.mpr hqJ,zero_mul]
  have h:=π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at h
  exact (Nat.add_le_add le_rfl ((LinearMap.finrank_range_of_inj inj).symm.trans_le
    (Submodule.finrank_mono sub))).trans_eq h

/-- Multiplication by one proper cutter injects the old slice in the
kernel of restriction to the new quotient. -/
theorem step {I:Ideal (MvPolynomial σ F)} [I.IsPrime]
    {q:MvPolynomial σ F} (hq:q ∉ I) {d:ℕ} (hd:q ∈ B.part d) (n:ℕ) :
    B.dim (I ⊔ Ideal.span {q}) (n+d) + B.dim I n ≤ B.dim I (n+d):=by
  let finiteU:=B.finite n
  let finiteV:=B.finite (n+d)
  exact cut_step hq (B.part n) (B.part (n+d)) (fun _ hp => B.mul hp hd)

/-- One uniform shift suffices for a finite family of incomparable primes.
This uses only distinct components, even for a nonreduced cut. -/
theorem separate {ι:Type} [Fintype ι] (I:Ideal (MvPolynomial σ F))
    (P:ι → Ideal (MvPolynomial σ F)) (hp: ∀ i,(P i).IsPrime)
    (hle: ∀ i,I ≤ P i) (apart: ∀ i j,i ≠ j → ¬ P i ≤ P j) :
    ∃ s:ℕ,∀ n,(∑ i,B.dim (P i) n) ≤ B.dim I (n+s):=by
  obtain ⟨a,ha⟩:=Ideal.exists_separators_of_pairwise_not_le hp apart
  choose c hc using fun i => B.cover (a i)
  let s:= ∑ i,c i
  have ha' (i:ι):a i ∈ B.part s:=
    B.mono (show c i ≤ s from single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)) (hc i)
  refine ⟨s,fun n => ?_⟩
  let U (i:ι):=B.imageAt (P i) n
  let V:=B.imageAt I (n+s)
  let proj:=LinearMap.pi fun i => (Ideal.Quotient.factorₐ F (hle i)).toLinearMap
  let f: ((i:ι) → U i) →ₗ[F] ((i:ι) → MvPolynomial σ F ⧸ P i):=
    LinearMap.pi fun i => (LinearMap.mulLeft F (Ideal.Quotient.mk (P i) (a i))).comp
      ((U i).subtype.comp (LinearMap.proj i))
  have inj:Function.Injective f:=by
    intro x y e
    funext i
    let:=hp i
    have hi:Ideal.Quotient.mk (P i) (a i) ≠ 0:=
      mt Ideal.Quotient.eq_zero_iff_mem.mp (fun h => (ha i i).mp h rfl)
    exact Subtype.ext (mul_left_cancel₀ hi (congrFun e i))
  have inside (x: (i:ι) → U i):f x ∈ V.map proj:=by
    choose p hpart he using fun i => (B.mem_image).mp (x i).property
    refine Submodule.mem_map.mpr ⟨Ideal.Quotient.mk I (∑ j,p j * a j),
      (B.mem_image).mpr ⟨_,Submodule.sum_mem _ fun j _ => B.mul (hpart j) (ha' j),rfl⟩,?_⟩
    funext i
    change Ideal.Quotient.mk (P i) (∑ j,p j * a j) =
      Ideal.Quotient.mk (P i) (a i) * (x i).val
    rw [map_sum,sum_eq_single i]
    · rw [map_mul,he,mul_comm]
    · intro j _ hji
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((P i).mul_mem_left _ ((ha j i).mpr hji))
    · simp
  let freeU (i:ι):Module.Free F (U i):=Module.Free.of_divisionRing F _
  change (∑ i,Module.finrank F (U i)) ≤ Module.finrank F V
  rw [← Module.finrank_pi_fintype]
  exact (LinearMap.finrank_le_finrank_of_injective (f:=f.codRestrict _ inside)
    (fun _ _ e => inj (congrArg Subtype.val e))).trans (Submodule.finrank_map_le proj V)

theorem points (I:Ideal (MvPolynomial σ F)) (T:Finset (σ → F))
    (on: ∀ x ∈ T,x ∈ zeroLocus F I) :
    ∃ m:ℕ,∀ n ≥ m,T.card ≤ B.dim I n:=by
  let P (x:T):=RingHom.ker (aeval (R:=F) x.val).toRingHom
  have hp (x:T): (P x).IsPrime:=RingHom.ker_isPrime _
  have hle (x:T):I ≤ P x:=mem_zeroLocus_iff_le_ker_aeval.mp (on _ x.property)
  have apart (x y:T) (h:x ≠ y): ¬ P x ≤ P y:=by
    intro sub
    apply h
    apply Subtype.ext
    funext i
    have hx:MvPolynomial.X i - C (x.val i) ∈ P x:=by
      simp [P,RingHom.mem_ker]
    have he:aeval (R:=F) y.val (MvPolynomial.X i - C (x.val i)) = 0:=
      RingHom.mem_ker.mp (sub hx)
    symm
    simpa [sub_eq_zero] using he
  obtain ⟨s,hs⟩:=B.separate I P hp hle apart
  refine ⟨2+s,fun n hn => ?_⟩
  have h1 (x:T):1 ≤ B.dim (P x) (n-s):=by
    let:=hp x
    have hmem: (1:MvPolynomial σ F ⧸ P x) ∈ B.imageAt (P x) (n-s):=
      (B.mem_image).mpr ⟨1,B.mono (show 2 ≤ n-s by omega)
        (B.linear 1 (totalDegree_one.le.trans (Nat.zero_le 1))),map_one _⟩
    have hnz: (1:MvPolynomial σ F ⧸ P x) ≠ 0:=one_ne_zero
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨1,hmem⟩,fun h => hnz (congrArg Subtype.val h)⟩
  have hh:= (sum_le_sum (s:=univ) (fun x _ => h1 x)).trans (hs (n-s))
  simpa [Nat.sub_add_cancel (show s ≤ n by omega)] using hh

end Windows

/-- A test is chosen anew on each subset. A single miss certifies
properness on every component containing that subset. -/
def Tests (B:Windows σ F) (S:Finset (σ → F)) (R:ℚ):Prop:=
  ∀ T ⊆ S,1 < T.card →
    ∃ (d:ℕ) (q:MvPolynomial σ F) (U:Finset (σ → F)),
      0 < d ∧ q ∈ B.part d ∧ U ⊆ T ∧
      (∀ x ∈ U,aeval x q = 0) ∧ (∃ y ∈ T,aeval y q ≠ 0) ∧
      (T.card:ℚ) * d ≤ R * U.card

variable {B:Windows σ F} {S:Finset (σ → F)} {R:ℚ}

theorem Tests.restrict (h:Tests B S R) {T:Finset (σ → F)} (ht:T ⊆ S) :
    Tests B T R:=fun U hu => h U (hu.trans ht)

variable [Finite σ]

private theorem variable_cut (I:Ideal (MvPolynomial σ F))
    (hd: (affineHilbertPolynomial I).natDegree ≠ 0) (x:σ → F) :
    ∃ j,MvPolynomial.X j - C (x j) ∉ I:=by
  by_contra! h
  let π:=Ideal.Quotient.mk I
  have he:π = π.comp (C.comp (MvPolynomial.eval x)):=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [π]
    · intro i
      simp only [RingHom.comp_apply,eval_X]
      exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i))
  have onto:Function.Surjective (algebraMap F (MvPolynomial σ F ⧸ I)):=by
    intro y
    obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
    exact ⟨MvPolynomial.eval x p,(RingHom.congr_fun he p).symm⟩
  let:Module.Finite F (MvPolynomial σ F ⧸ I):=
    Module.Finite.of_surjective (Algebra.linearMap F _) onto
  exact hd (natDegree_affineHilbertPolynomial_eq_zero_iff.mpr inferInstance)

private theorem proper_test {I:Ideal (MvPolynomial σ F)}
    (hd: (affineHilbertPolynomial I).natDegree ≠ 0)
    (on: ∀ x ∈ S,x ∈ zeroLocus F I)
    (ne:S.Nonempty) (hr:2 ≤ R) (tests:Tests B S R) :
    ∃ (d:ℕ) (q:MvPolynomial σ F) (U:Finset (σ → F)),
      0 < d ∧ q ∈ B.part d ∧ q ∉ I ∧ U ⊆ S ∧
      (∀ x ∈ U,x ∈ zeroLocus F (I ⊔ Ideal.span {q})) ∧
      (S.card:ℚ) * d ≤ R * U.card:=by
  by_cases h:1 < S.card
  · obtain ⟨d,q,U,hd',hq,hu,hz,⟨y,hy,hm⟩,hcost⟩:=tests S (by rfl) h
    exact ⟨d,q,U,hd',hq,fun e => hm (on y hy _ e),hu,
      fun x hx => mem_zeroLocus_sup_span_singleton_iff.mpr ⟨on x (hu hx),hz x hx⟩,hcost⟩
  obtain ⟨x,hx⟩:=ne
  obtain ⟨j,hj⟩:=variable_cut I hd x
  let q:MvPolynomial σ F:=MvPolynomial.X j - C (x j)
  have hdeg:q.totalDegree ≤ 1:= (totalDegree_sub _ _).trans (by simp)
  refine ⟨2,q,S,by decide,B.linear q hdeg,hj,by rfl,?_,?_⟩
  · intro y hy
    have e:y = x:=card_le_one.mp (le_of_not_gt h) y hy x hx
    subst y
    exact mem_zeroLocus_sup_span_singleton_iff.mpr ⟨on x hx,by simp [q]⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using hr) (Nat.cast_nonneg _)

/-- An error constant absorbs the starting level and the residue modulo d. -/
private theorem telescope {H:ℕ → ℕ} {m d u:ℕ} {a:ℚ}
    (hd:0 < d) (ha:0 ≤ a) (hr:0 ≤ R) (ratio:a*d ≤ R*u)
    (step: ∀ n ≥ m,u + H n ≤ H (n+d)) :
    ∃ c:ℚ,∀ n:ℕ,a*n ≤ R*H n + c:=by
  refine ⟨a * (↑(m+d):ℚ),?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h:n < m+d
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) ha).trans
        (le_add_of_nonneg_left (mul_nonneg hr (Nat.cast_nonneg _)))
    have ht:=ih (n-d) (by omega)
    have hs:=step (n-d) (by omega)
    have e:n-d+d = n:=by omega
    rw [e] at hs
    have hs' : (u:ℚ) + H (n-d) ≤ H n:=by exact_mod_cast hs
    have he: ((n-d:ℕ):ℚ) + d = n:=by exact_mod_cast e
    calc
      a*n = a*((n-d:ℕ):ℚ) + a*d:=by rw [← mul_add,he]
      _ ≤ _:=add_le_add ht ratio
      _ = R*((u:ℚ) + H (n-d)) + a * (↑(m+d):ℚ):=by ring
      _ ≤ _:=add_le_add (mul_le_mul_of_nonneg_left hs' hr) le_rfl

theorem prime_growth {I:Ideal (MvPolynomial σ F)} [I.IsPrime]
    (hd: (affineHilbertPolynomial I).natDegree ≠ 0)
    (on: ∀ x ∈ S,x ∈ zeroLocus F I)
    (hr:2 ≤ R) (tests:Tests B S R) :
    ∃ c:ℚ,∀ n:ℕ,(S.card:ℚ)*n ≤ R*B.dim I n + c:=by
  have hr' :0 ≤ R:=by linarith
  rcases S.eq_empty_or_nonempty with rfl | ne
  · refine ⟨0,fun n => ?_⟩
    simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
    exact mul_nonneg hr' (Nat.cast_nonneg _)
  obtain ⟨d,q,U,hd',hq,hp,_,hz,hcost⟩:=proper_test hd on ne hr tests
  obtain ⟨m,hm⟩:=B.points _ U hz
  exact telescope (H:=B.dim I) (m:=m) hd' (Nat.cast_nonneg _) hr' hcost
    (fun n hn => (Nat.add_le_add (hm (n+d) (by omega)) le_rfl).trans (B.step hp hq n))

/-- The first cut can be reducible. Each child chooses its own site test. -/
theorem cut_growth {J:Ideal (MvPolynomial σ F)}
    (positive: ∀ P ∈ J.minimalPrimes,(affineHilbertPolynomial P).natDegree ≠ 0)
    (on: ∀ x ∈ S,x ∈ zeroLocus F J) (hr:2 ≤ R) (tests:Tests B S R) :
    ∃ (s:ℕ) (c:ℚ),∀ n:ℕ,(S.card:ℚ)*n ≤ R*B.dim J (n+s) + c:=by
  let D:=J.minimalPrimesFinset
  let T (P:D):=S.filter fun x => x ∈ zeroLocus F P.val
  have hm (P:D):P.val ∈ J.minimalPrimes:=Ideal.mem_minimalPrimesFinset.mp P.property
  have hT: (S.card:ℚ) ≤ ∑ P:D,((T P).card:ℚ):=by
    have h:S ⊆ univ.biUnion T:=by
      intro x hx
      obtain ⟨P,hp,hPx⟩:=exists_retainedMinimalPrime_of_mem_zeroLocus
        J 1 x (on x hx) (by simp)
      exact mem_biUnion.mpr ⟨⟨P,Ideal.mem_minimalPrimesFinset.mpr
        (Ideal.mem_retainedMinimalPrimes.mp hp).1⟩,mem_univ _,mem_filter.mpr ⟨hx,hPx⟩⟩
    exact_mod_cast ((card_le_card h).trans card_biUnion_le :
      S.card ≤ ∑ P:D,(T P).card)
  have localGrowth (P:D): ∃ c:ℚ,∀ n:ℕ,
      ((T P).card:ℚ)*n ≤ R*B.dim P.val n + c:=by
    let:= (hm P).isPrime
    exact prime_growth (positive _ (hm P)) (fun _ hx => (mem_filter.mp hx).2)
      hr (tests.restrict (filter_subset _ _))
  choose c hc using localGrowth
  obtain ⟨s,hs⟩:=B.separate J (fun P:D => P.val) (fun P => (hm P).isPrime)
    (fun P => (hm P).le) (fun P Q h => Ideal.not_le_of_mem_minimalPrimes
      (hm P) (hm Q) (fun e => h (Subtype.ext e)))
  refine ⟨s,∑ P,c P,fun n => ?_⟩
  have hdim: (∑ P:D,(B.dim P.val n:ℚ)) ≤ (B.dim J (n+s):ℚ):=by
    exact_mod_cast hs n
  calc
    _ ≤ (∑ P:D,((T P).card:ℚ))*n:=mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)
    _ = ∑ P:D,((T P).card:ℚ)*n:=sum_mul ..
    _ ≤ ∑ P:D,(R*B.dim P.val n + c P):=sum_le_sum (fun P _ => hc P n)
    _ ≤ _:=by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hdim (by linarith)) le_rfl

private theorem slope {a b c:ℚ} {N:ℕ}
    (h: ∀ n:ℕ,N ≤ n → a*n ≤ b*n + c):a ≤ b:=by
  by_contra! e
  obtain ⟨m,hm⟩:=exists_nat_gt (c/(a-b))
  have hm' := (div_lt_iff₀ (sub_pos.mpr e)).mp hm
  have hs:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) N) (sub_pos.mpr e).le
  have t:=h (N+m) (Nat.le_add_right ..)
  push_cast at t
  linarith only [hm',hs,t]

/-- Linear upper growth can be checked solely on the quotient by the
pair, independently of the point set or the irreducible decomposition. -/
def LinearBound (B:Windows σ F) (J:Ideal (MvPolynomial σ F)) (p:ℚ):Prop:=
  ∃ (N:ℕ) (c:ℚ),∀ n:ℕ,N ≤ n → (B.dim J n:ℚ) ≤ p*n + c

theorem pair_count {I:Ideal (MvPolynomial σ F)} [I.IsPrime]
    (hd: (affineHilbertPolynomial I).natDegree = 2)
    {q:MvPolynomial σ F} (hp:q ∉ I)
    (on: ∀ x ∈ S,x ∈ zeroLocus F (I ⊔ Ideal.span {q}))
    (hr:2 ≤ R) (tests:Tests B S R)
    {p:ℚ} (upper:LinearBound B (I ⊔ Ideal.span {q}) p) :
    (S.card:ℚ) ≤ R*p:=by
  obtain ⟨s,c,h⟩:=cut_growth (fun P hP => by
    have:=principalCut_natDegree_affineHilbertPolynomial_add_one hp hP
    omega) on hr tests
  obtain ⟨N,b,hu⟩:=upper
  refine slope (N:=N) (c:=R*(p*s+b)+c) fun n hn => ?_
  have hb:=mul_le_mul_of_nonneg_left (hu (n+s) (by omega)) (show 0 ≤ R by linarith only [hr])
  push_cast at hb
  linarith only [h n,hb]

theorem surface_dimension {g:MvPolynomial (Fin 3) F} (hg:Prime g) :
    (affineHilbertPolynomial (Ideal.span {g})).natDegree = 2:=by
  have hp:= (Ideal.span_singleton_prime hg.ne_zero).mpr hg
  have h:=natDegree_affineHilbertPolynomial_span_singleton_add_one hg.ne_zero hp.ne_top
  rw [Nat.card_fin] at h
  omega

namespace Box

abbrev Jet (F:Type) [Field F]:=MvPolynomial (Fin 3) F

def exps (x y:ℕ):Set (Fin 3 →₀ ℕ):=
  {e | e.degree ≤ x ∧ e.weight Fin.val ≤ y}

def space (F:Type) [Field F] (x y:ℕ):Submodule F (Jet F):=
  restrictSupport F (exps x y)

theorem mem {x y:ℕ} {f:Jet F}:f ∈ space F x y ↔
    f.totalDegree ≤ x ∧ f.weightedTotalDegree Fin.val ≤ y:=by
  rw [space,mem_restrictSupport_iff,totalDegree,weightedTotalDegree,
    Finset.sup_le_iff,Finset.sup_le_iff]
  exact ⟨fun h => ⟨fun _ he => (h he).1,fun _ he => (h he).2⟩,
    fun h _ he => ⟨h.1 _ he,h.2 _ he⟩⟩

instance space_finite (x y:ℕ):Module.Finite F (space F x y):=
  Module.Finite.of_injective (Submodule.inclusion (show space F x y ≤
    restrictTotalDegree (Fin 3) F x from fun _ hf =>
      (mem_restrictTotalDegree _ _ _).mpr (mem.mp hf).1)) (Submodule.inclusion_injective _)

theorem coords (e:Fin 3 →₀ ℕ) :
    e.degree = e 0 + e 1 + e 2 ∧ e.weight Fin.val = e 1 + 2*e 2:=by
  constructor
  · rw [Finsupp.degree_eq_sum,Fin.sum_univ_three,add_assoc]
  · simp [Finsupp.weight_eq_sum,Fin.sum_univ_three,Nat.mul_comm]

theorem index_le (f:Jet F):f.weightedTotalDegree Fin.val ≤ 2*f.totalDegree:=by
  rw [weightedTotalDegree,Finset.sup_le_iff]
  intro m hm
  have h:m.degree ≤ f.totalDegree:=le_totalDegree hm
  rw [(coords m).1] at h
  rw [(coords m).2]
  omega

def windows (F:Type) [Field F] (v w:ℕ) (hv:w < v) (hw:0 < w) :
    Windows (Fin 3) F where
  part n:=space F (n*v) (n*w)
  finite _:=inferInstance
  mono:=by
    intro m n h f hf
    exact mem.mpr ⟨(mem.mp hf).1.trans (Nat.mul_le_mul_right _ h),
      (mem.mp hf).2.trans (Nat.mul_le_mul_right _ h)⟩
  mul:=by
    intro a b f g hf hg
    rw [Nat.add_mul,Nat.add_mul]
    exact mem.mpr ⟨(totalDegree_mul _ _).trans (Nat.add_le_add (mem.mp hf).1 (mem.mp hg).1),
      (weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add (mem.mp hf).2 (mem.mp hg).2)⟩
  cover:=by
    intro f
    exact ⟨f.totalDegree+f.weightedTotalDegree Fin.val,mem.mpr
      ⟨(Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (hw.trans hv)),
       (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ hw)⟩⟩
  linear:=by
    intro f hf
    exact mem.mpr ⟨by omega,(index_le f).trans (Nat.mul_le_mul_left 2 (hf.trans hw))⟩

private def enumerate {x y:ℕ} (h:y ≤ x) :
    exps x y ≃ Σ z:Fin (y/2+1),Σ t:Fin (y-2*z.val+1),Fin (x-(z.val+t.val)+1) where
  toFun e:=by
    have ht:=e.property.1
    have hw:=e.property.2
    rw [(coords e.val).1] at ht
    rw [(coords e.val).2] at hw
    -- Work with the exponents before packaging them in dependent Fin types.
    have hz:e.val 2 < y/2+1:=by omega
    have hrow:e.val 1 < y-2*e.val 2+1:=by omega
    have hcol:e.val 0 < x-(e.val 2+e.val 1)+1:=by omega
    exact ⟨⟨e.val 2,hz⟩,⟨e.val 1,hrow⟩,⟨e.val 0,hcol⟩⟩
  invFun a:=by
    rcases a with ⟨z,t,u⟩
    refine ⟨Finsupp.equivFunOnFinite.symm ![u.val,t.val,z.val],?_⟩
    change (Finsupp.equivFunOnFinite.symm ![u.val,t.val,z.val]).degree ≤ x ∧
      (Finsupp.equivFunOnFinite.symm ![u.val,t.val,z.val]).weight Fin.val ≤ y
    rw [(coords _).1,(coords _).2]
    change u.val+t.val+z.val ≤ x ∧ t.val + 2*z.val ≤ y
    have hz:=z.isLt
    have ht:=t.isLt
    have hu:=u.isLt
    omega
  left_inv e:=by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv a:=by
    rcases a with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
    rfl

private theorem progression (a d:ℚ) (n:ℕ) :
    (∑ i ∈ range n,(a-d*i)) = (n:ℚ)*(a-d*((n:ℚ)-1)/2):=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

/-- The parity term is retained. The argument below needs only that it
lies between zero and one. -/
def volume (x y t:ℚ):ℚ:= ((y+2)^2-t)*(2*x+2-y)/8

theorem dimension {x y:ℕ} (h:y ≤ x) :
    (Module.finrank F (space F x y):ℚ) = volume x y ((y%2:ℕ):ℚ):=by
  have row (z:ℕ) (hz:z < y/2+1) :
      (∑ t:Fin (y-2*z+1),((x-(z+t.val)+1:ℕ):ℚ)) =
        ((y:ℚ)+1-2*z)*((x:ℚ)+1-(y:ℚ)/2):=by
    rw [Fin.sum_univ_eq_sum_range (fun t => ((x-(z+t)+1:ℕ):ℚ))]
    calc
      _ = ∑ t ∈ range (y-2*z+1),(((x:ℚ)+1-z)-1*(t:ℚ)):=by
        refine sum_congr rfl fun t ht => ?_
        have ht' :=mem_range.mp ht
        push_cast [Nat.cast_sub (show z+t ≤ x by omega)]
        ring
      _ = _:=by
        rw [progression]
        push_cast [Nat.cast_sub (show 2*z ≤ y by omega)]
        ring
  unfold space
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport F (exps x y)),
    Nat.card_congr (enumerate h),Nat.card_eq_fintype_card]
  simp only [Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun z =>
    ∑ t:Fin (y-2*z+1),((x-(z+t.val)+1:ℕ):ℚ))]
  refine (sum_congr rfl (fun z hz => row z (mem_range.mp hz))).trans ?_
  rw [← sum_mul,progression]
  unfold volume
  push_cast
  rcases (show y%2 = 0 ∨ y%2 = 1 by omega) with he | he
  · have hy: (y:ℚ) = 2*((y/2:ℕ):ℚ):=by exact_mod_cast (show y=2*(y/2) by omega)
    rw [he,hy,Nat.cast_zero]
    ring
  · have hy: (y:ℚ) = 2*((y/2:ℕ):ℚ)+1:=by exact_mod_cast (show y=2*(y/2)+1 by omega)
    rw [he,hy,Nat.cast_one]
    ring

open Windows

def rankAt (I:Ideal (Jet F)) (x y:ℕ):ℚ:=
  Module.finrank F (piece I (space F x y))

variable {v w b j u r x y:ℕ} {g q:Jet F}

private theorem times {a d:ℕ} (hx:a ≤ x) (hy:d ≤ y)
    (hq:q ∈ space F a d) (p:Jet F) (hp:p ∈ space F (x-a) (y-d)) :
    p*q ∈ space F x y:=by
  obtain ⟨hp₁,hp₂⟩:=mem.mp hp
  obtain ⟨hq₁,hq₂⟩:=mem.mp hq
  exact mem.mpr ⟨(totalDegree_mul _ _).trans (by omega),
    (weightedTotalDegree_mul_le _ _ _).trans (by omega)⟩

private theorem principal_exact (hg:g ≠ 0) (hb:g.totalDegree = b)
    (hj:g.weightedTotalDegree Fin.val = j) (hx:b ≤ x) (hy:j ≤ y) :
    rankAt (Ideal.span {g}) x y + (Module.finrank F (space F (x-b) (y-j)):ℚ) =
      (Module.finrank F (space F x y):ℚ):=by
  let I:=Ideal.span {g}
  let U:=space F (x-b) (y-j)
  let V:=space F x y
  let π:= (Ideal.Quotient.mkₐ F I).toLinearMap.domRestrict V
  let μ:U →ₗ[F] V:=
    ((LinearMap.mulLeft F g).domRestrict U).codRestrict V fun p => by
      change g * p.val ∈ space F x y
      rw [mul_comm]
      exact times hx hy (mem.mpr ⟨hb.le,hj.le⟩) _ p.property
  have hinj:Function.Injective μ:=
    fun _ _ e => Subtype.ext (mul_left_cancel₀ hg (congrArg Subtype.val e))
  have hker:LinearMap.ker π = LinearMap.range μ:=by
    apply le_antisymm
    · intro z hz
      have hzI:z.val ∈ Ideal.span {g}:=
        Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hz)
      obtain ⟨p,he⟩:=Ideal.mem_span_singleton.mp hzI
      have hp:p ∈ U:=by
        by_cases hn:p = 0
        · rw [hn]
          exact U.zero_mem
        obtain ⟨h₁,h₂⟩:=mem.mp (show z.val ∈ space F x y from z.property)
        rw [he,totalDegree_mul_of_isDomain hg hn,hb] at h₁
        rw [he,weightedTotalDegree_mul _ _ _ hg hn,hj] at h₂
        exact mem.mpr ⟨by omega,by omega⟩
      exact ⟨⟨p,hp⟩,Subtype.ext he.symm⟩
    · rintro _ ⟨p,rfl⟩
      apply LinearMap.mem_ker.mpr
      change Ideal.Quotient.mk I (g * p.val) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_,rfl⟩)
  have h:=π.finrank_range_add_finrank_ker
  rw [hker,LinearMap.finrank_range_of_inj hinj] at h
  have he:LinearMap.range π = piece I V:=LinearMap.range_domRestrict ..
  rw [he] at h
  unfold rankAt
  exact_mod_cast h

def diff (b j x y t s:ℚ):ℚ:=volume x y t - volume (x-b) (y-j) s

private theorem principal (hg:g ≠ 0) (hb:g.totalDegree = b)
    (hj:g.weightedTotalDegree Fin.val = j)
    (h:y+b ≤ x) (hy:j ≤ y) :
    rankAt (Ideal.span {g}) x y =
      diff b j x y ((y%2:ℕ):ℚ) (((y-j)%2:ℕ):ℚ):=by
  have e:=principal_exact hg hb hj (show b ≤ x by omega) hy
  rw [dimension (show y-j ≤ x-b by omega),dimension (show y ≤ x by omega),
    Nat.cast_sub (show b ≤ x by omega),Nat.cast_sub hy] at e
  exact eq_sub_of_add_eq e

def mixed (b j u r v w:ℚ):ℚ:=
  (2*(b*r*w+u*j*w+j*r*v)-3*j*r*w)/4

private theorem gap (hv:w < v) (n:ℕ):n*w+n ≤ n*v:=by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hv

/-- The mixed difference has bounded parity error when the padded
index of the second cutter is even. -/
private theorem mixed_identity (b j u r v w n t s:ℚ) :
    diff b j (n*v) (n*w) t s - diff b j (n*v-u) (n*w-r) t s =
      mixed b j u r v w * n + (diff b j 0 0 t s - diff b j (-u) (-r) t s):=by
  unfold diff volume mixed
  ring

theorem linear (hv:w < v) (hw:0 < w) (hg:Prime g)
    (hb:g.totalDegree = b) (hj:g.weightedTotalDegree Fin.val = j)
    (proper:q ∉ Ideal.span {g}) (hq:q ∈ space F u r) (even:r%2 = 0) :
    LinearBound (windows F v w hv hw) (Ideal.span {g} ⊔ Ideal.span {q}) (mixed b j u r v w):=by
  let: (Ideal.span {g}).IsPrime:= (Ideal.span_singleton_prime hg.ne_zero).mpr hg
  let K (t s:ℚ):=diff b j 0 0 t s - diff b j (-(u:ℚ)) (-(r:ℚ)) t s
  let M:=max (max (K 0 0) (K 0 1)) (max (K 1 0) (K 1 1))
  have bound (t s:ℕ) (ht:t < 2) (hs:s < 2):K t s ≤ M:=by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;>
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;>
      simp only [M,Nat.cast_zero,Nat.cast_one]
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b+j+u+r,M,fun n hn => ?_⟩
  have hx:=gap hv n
  have hy:=Nat.le_mul_of_pos_right n hw
  have hu:u ≤ n*v:=by omega
  have hr:r ≤ n*w:=by omega
  have h:=Windows.cut_step proper (space F (n*v-u) (n*w-r)) (space F (n*v) (n*w))
    (times hu hr hq)
  have h' :rankAt (Ideal.span {g} ⊔ Ideal.span {q}) (n*v) (n*w) +
      rankAt (Ideal.span {g}) (n*v-u) (n*w-r) ≤ rankAt (Ideal.span {g}) (n*v) (n*w):=by
    unfold rankAt
    exact_mod_cast h
  have a:=principal (x:=n*v) (y:=n*w) hg.ne_zero hb hj (show n*w+b ≤ n*v by omega) (show j ≤ n*w by omega)
  have a' :=principal (x:=n*v-u) (y:=n*w-r) hg.ne_zero hb hj (show n*w-r+b ≤ n*v-u by omega) (show j ≤ n*w-r by omega)
  rw [a',a] at h'
  have e: (n*w-r)%2 = (n*w)%2:=by omega
  have e' : (n*w-r-j)%2 = (n*w-j)%2:=by omega
  rw [e,e',Nat.cast_sub hu,Nat.cast_sub hr,Nat.cast_mul,Nat.cast_mul] at h'
  have hh:=le_sub_iff_add_le.mpr h'
  rw [mixed_identity] at hh
  exact hh.trans (add_le_add le_rfl (bound ((n*w)%2) ((n*w-j)%2) (by omega) (by omega)))

variable {W:Finset (Fin 3 → F)}

theorem companion (hr:2 ≤ R) (hg:Prime g)
    (hb:g.totalDegree = b) (hj:g.weightedTotalDegree Fin.val = j)
    (proper:q ∉ Ideal.span {g}) (hq:q ∈ space F 6251 1960)
    (on: ∀ x ∈ W,x ∈ zeroLocus F (Ideal.span {g} ⊔ Ideal.span {q}))
    (tests:Tests (windows F 292 89 (by decide) (by decide)) W R) :
    (W.card:ℚ) ≤ R * mixed b j 6251 1960 292 89:=by
  let: (Ideal.span {g}).IsPrime:= (Ideal.span_singleton_prime hg.ne_zero).mpr hg
  exact pair_count (surface_dimension hg) proper on hr tests
    (linear (v:=292) (w:=89) (by decide) (by decide) hg hb hj proper hq (by decide))

end Box

end
end Koala6980.Part11.Mixed

namespace Koala6980.Part11
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section

open CJ0 Finset MvPolynomial
open scoped BigOperators Classical

abbrev Msg:=Polynomial CJ0.K
abbrev Word:=CJ0.Node → CJ0.K
abbrev A:ℕ:=179633
def rate:ℚ:=34359738368 / 179633

def common (w:Word) (S:Finset Msg):Finset CJ0.Node:=
  univ.filter fun i => ∀ f ∈ S,f.eval (node i) = w i

def hits (w:Word) (S:Finset Msg) (i:CJ0.Node):Finset Msg:=
  S.filter fun f => f.eval (node i) = w i

theorem common_lt {w:Word} {S:Finset Msg} (hs: (S:Set Msg) ⊆ close A w)
    (hm:1 < S.card): (common w S).card < k:=by
  obtain ⟨f,hf,g,hg,hne⟩:=Finset.one_lt_card.mp hm
  have hdeg (q:Msg) (hq:q ∈ S):q.natDegree < k:=by
    by_cases hq0:q = 0
    · rw [hq0,Polynomial.natDegree_zero]
      decide
    · exact (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (hs hq).1
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (Polynomial.natDegree_sub_le f g)
    (max_lt (hdeg f hf) (hdeg g hg)))
  apply FrobeniusLocator.Strata.root_nodes_card_le node node.injective (f-g)
    (sub_ne_zero.mpr hne)
  intro i hi
  have hc:= (mem_filter.mp hi).2
  rw [Polynomial.eval_sub,hc f hf,hc g hg,sub_self]

/-- Count only the incidences outside the actual common sites. The denominator
N already gives the required rate. -/
theorem noncommon_incidence {w:Word} {S:Finset Msg}
    (hs: (S:Set Msg) ⊆ close A w) :
    S.card * (A - (common w S).card) ≤
      ∑ i ∈ (univ \ common w S),(hits w S i).card:=by
  let U:Finset CJ0.Node:=univ \ common w S
  let B (f:Msg):=univ.filter fun i => f.eval (node i) = w i
  have hlow (f:Msg) (hf:f ∈ S) :
      A - (common w S).card ≤ (U.filter fun i => f.eval (node i) = w i).card:=by
    have hsub:common w S ⊆ B f:=
      fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2 f hf⟩
    have heq: (U.filter fun i => f.eval (node i) = w i) = B f \ common w S:=by
      ext i
      simp [B,U,and_comm]
    rw [heq,card_sdiff_of_subset hsub]
    exact Nat.sub_le_sub_right (show A ≤ (B f).card from (hs hf).2) _
  calc
    _ = ∑ _f ∈ S,(A - (common w S).card):=by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ f ∈ S,(U.filter fun i => f.eval (node i) = w i).card:=
      sum_le_sum hlow
    _ = ∑ i ∈ U,(hits w S i).card:=by
      simp only [hits,Finset.card_filter]
      rw [sum_comm]

/-- Affine lifts at double slope use one slot for a short prefix and floor(l/2)
slots thereafter. The constant term of the rate leaves room even at l=1. -/
def doubleSlots (z:ℕ):ℕ:=max 1 ((k-z)/2)

theorem doubleSlots_bound {z:ℕ} (hz:z < k) :
    2 * doubleSlots z * A ≤ k * (A-z):=by
  unfold doubleSlots
  unfold A k at *
  omega

theorem scalarSlots_bound {z:ℕ} (hz:z < k) :
    (k-z) * A ≤ k * (A-z):=by
  unfold A k at *
  omega

def Fits (cost:ℕ → ℕ) (R:ℚ):Prop:=
  ∀ z < k,(262144:ℚ) * cost z ≤ R * ((A-z:ℕ):ℚ)

theorem fits_double:Fits doubleSlots (rate / 2):=by
  intro z hz
  have h: (2:ℚ) * doubleSlots z * 179633 ≤ 131072 * ((A-z:ℕ):ℚ):=by
    exact_mod_cast doubleSlots_bound hz
  unfold rate
  linarith only [h]

theorem fits_ordinary (b:ℕ):Fits (fun z => 2*b*(k-z)) (2*(b:ℚ)*rate):=by
  intro z hz
  have h: ((k-z:ℕ):ℚ) * 179633 ≤ 131072 * ((A-z:ℕ):ℚ):=by
    exact_mod_cast scalarSlots_bound hz
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) b)]

theorem incidence_bound {w:Word} {S:Finset Msg}
    (hs: (S:Set Msg) ⊆ close A w) (hm:1 < S.card)
    {cost:ℕ → ℕ} {R D:ℚ} (hfit:Fits cost R) (hD:0 ≤ D)
    (hsec: ∀ i ∉ common w S,((hits w S i).card:ℚ) ≤ cost (common w S).card * D) :
    (S.card:ℚ) ≤ R * D:=by
  let U:= (univ:Finset CJ0.Node) \ common w S
  let z:= (common w S).card
  have hz:z < k:=common_lt hs hm
  have ha:0 < ((A-z:ℕ):ℚ):=by
    exact_mod_cast Nat.sub_pos_of_lt (hz.trans (show k < A by decide))
  have hn:U.card ≤ 262144:=by
    have h:=card_le_card (subset_univ U)
    rw [card_univ,ProximityPrize.Benchmark.IRSProfile.card_index] at h
    exact h
  refine le_of_mul_le_mul_right ?_ ha
  calc
    (S.card:ℚ) * ((A-z:ℕ):ℚ) ≤ ∑ i ∈ U,((hits w S i).card:ℚ):=by
      exact_mod_cast noncommon_incidence hs
    _ ≤ ∑ _i ∈ U,(cost z:ℚ) * D:=
      sum_le_sum fun i hi => hsec i (mem_sdiff.mp hi).2
    _ = (U.card:ℚ) * (cost z * D):=by rw [sum_const,nsmul_eq_mul]
    _ ≤ (262144:ℚ) * (cost z * D):=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ ≤ R * D * ((A-z:ℕ):ℚ):=by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hfit z hz) hD).trans_eq (by ring)

section Geometry
variable {F σ:Type*} [Field F] [Finite σ]

/-- Tests can be rebuilt after restriction. No fixed pencil of site tests,
and no injectivity of the tests themselves, is required. -/
def Tests (w:Word) (T:Finset Msg) (x:Msg → σ → F) (cost:ℕ → ℕ):Prop:=
  ∀ S ⊆ T,1 < S.card → ∀ i ∉ common w S,
    ∃ q:MvPolynomial σ F,q.totalDegree ≤ cost (common w S).card ∧
      ∀ f ∈ S,aeval (x f) q = 0 ↔ f.eval (node i) = w i

/-- The finite-set form of the proper cut inequality. The local bound is
only needed on the primes of the cut, including in positive characteristic. -/
theorem cut_bound {P:Ideal (MvPolynomial σ F)} (hp:P.IsPrime)
    {q:MvPolynomial σ F} (hproper:q ∉ P) {m:ℕ} (hq:q.totalDegree ≤ m)
    {S:Finset Msg} {x:Msg → σ → F}
    (hon: ∀ f ∈ S,x f ∈ zeroLocus F P) (hz: ∀ f ∈ S,aeval (x f) q = 0)
    {D:ℚ} (hD:0 ≤ D)
    (localBound: ∀ Q:Ideal (MvPolynomial σ F),
      (P ⊔ Ideal.span {q}).IsMinimalPrime Q →
      (affineHilbertPolynomial Q).natDegree + 1 = (affineHilbertPolynomial P).natDegree →
      ∀ U ⊆ S,(∀ f ∈ U,x f ∈ zeroLocus F Q) → (U.card:ℚ) ≤ affineDegree Q * D) :
    (S.card:ℚ) ≤ m * affineDegree P * D:=by
  let:P.IsPrime:=hp
  let J:=P ⊔ Ideal.span {q}
  let part (Q:Ideal (MvPolynomial σ F)):=S.filter fun f => x f ∈ zeroLocus F Q
  have hcover:S ⊆ J.minimalPrimesFinset.biUnion part:=by
    intro f hf
    have hj:x f ∈ zeroLocus F J:=
      mem_zeroLocus_sup_span_singleton_iff.mpr ⟨hon f hf,hz f hf⟩
    obtain ⟨Q,hQ,hfQ⟩:=exists_retainedMinimalPrime_of_mem_zeroLocus
      J (1:MvPolynomial σ F) (x f) hj (by simp)
    exact mem_biUnion.mpr ⟨Q,Ideal.mem_minimalPrimesFinset.mpr
      (Ideal.mem_retainedMinimalPrimes.mp hQ).1,mem_filter.mpr ⟨hf,hfQ⟩⟩
  have hcard:S.card ≤ ∑ Q ∈ J.minimalPrimesFinset,(part Q).card:=
    (card_le_card hcover).trans card_biUnion_le
  calc
    (S.card:ℚ) ≤ ∑ Q ∈ J.minimalPrimesFinset,((part Q).card:ℚ):=by
      exact_mod_cast hcard
    _ ≤ ∑ Q ∈ J.minimalPrimesFinset,affineDegree Q * D:=by
      refine sum_le_sum fun Q hQ => ?_
      have ht:=Ideal.mem_minimalPrimesFinset.mp hQ
      exact localBound Q ht (principalCut_natDegree_affineHilbertPolynomial_add_one hproper ht)
        _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    _ ≤ m * affineDegree P * D:=by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (principalCut_sum_affineDegree_minimalPrimes_le hproper hq) hD

private theorem linear_cut (P:Ideal (MvPolynomial σ F))
    (hd:0 < (affineHilbertPolynomial P).natDegree) (y:σ → F) :
    ∃ q:MvPolynomial σ F,q ∉ P ∧ q.totalDegree ≤ 1 ∧ aeval y q = 0:=by
  by_contra h
  have hmem (i:σ):MvPolynomial.X i - C (y i) ∈ P:=by
    by_contra hi
    exact h ⟨_,hi,(totalDegree_sub _ _).trans (by simp),by simp⟩
  let φ:=Ideal.Quotient.mk P
  have hconst:φ = φ.comp (C.comp (MvPolynomial.eval y)):=by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ]
    · intro i
      simp only [RingHom.comp_apply,eval_X]
      exact sub_eq_zero.mp (by
        rw [← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i))
  have hsur:Function.Surjective (algebraMap F (MvPolynomial σ F ⧸ P)):=by
    intro u
    obtain ⟨g,rfl⟩:=Ideal.Quotient.mk_surjective u
    exact ⟨MvPolynomial.eval y g,(RingHom.congr_fun hconst g).symm⟩
  let:Module.Finite F (MvPolynomial σ F ⧸ P):=
    Module.Finite.of_surjective (Algebra.linearMap F (MvPolynomial σ F ⧸ P)) hsur
  rw [affineHilbertPolynomial_eq_C_finrank,Polynomial.natDegree_C] at hd
  exact (lt_irrefl _) hd

/-- Adaptive incidence on any prime in the chosen affine presentation.
Singletons use an actual linear cut, without any assumption of smoothness. -/
theorem prime_count {w:Word} {T:Finset Msg} (ht: (T:Set Msg) ⊆ close A w)
    {x:Msg → σ → F} (hi:Set.InjOn x (T:Set Msg))
    {cost:ℕ → ℕ} {R:ℚ} (hR:1 ≤ R) (hfit:Fits cost R)
    (tests:Tests w T x cost)
    (d:ℕ) (P:Ideal (MvPolynomial σ F)) (hp:P.IsPrime)
    (hd: (affineHilbertPolynomial P).natDegree = d)
    (S:Finset Msg) (hs:S ⊆ T) (hon: ∀ f ∈ S,x f ∈ zeroLocus F P) :
    (S.card:ℚ) ≤ affineDegree P * R^d:=by
  induction d generalizing P S with
  | zero =>
    obtain ⟨hfin,hbound⟩:=finite_zeroLocus_and_ncard_le_affineDegree (K:=F) P hd
    have hsub: (S.image x:Set _) ⊆ zeroLocus F P:=by
      intro y hy
      obtain ⟨f,hf,rfl⟩:=mem_image.mp hy
      exact hon f hf
    have hc:=Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset,card_image_of_injOn (hi.mono hs)] at hc
    rw [pow_zero,mul_one]
    exact (Nat.cast_le.mpr hc).trans hbound
  | succ d ih =>
    have hr:0 ≤ R:=zero_le_one.trans hR
    have hcut (q:MvPolynomial σ F) (hproper:q ∉ P)
        (m:ℕ) (hdeg:q.totalDegree ≤ m) (U:Finset Msg) (hu:U ⊆ S)
        (hz: ∀ f ∈ U,aeval (x f) q = 0) :
        (U.card:ℚ) ≤ m * (affineDegree P * R^d):=by
      rw [← mul_assoc]
      refine cut_bound hp hproper hdeg (fun f hf => hon f (hu hf)) hz
        (pow_nonneg hr d) ?_
      intro Q hm hdim V hv hvq
      exact ih Q hm.isPrime (by omega) V ((hv.trans hu).trans hs) hvq
    have hD:=mul_nonneg (affineDegree_nonneg P) (pow_nonneg hr d)
    rw [pow_succ,← mul_assoc,mul_comm _ R]
    by_cases hm:1 < S.card
    · refine incidence_bound (w:=w) (fun _ hf => ht (hs hf)) hm hfit hD ?_
      intro i hi'
      obtain ⟨q,hq,heval⟩:=tests S hs hm i hi'
      have hproper:q ∉ P:=by
        intro hqP
        exact hi' (mem_filter.mpr ⟨mem_univ _,fun f hf =>
          (heval f hf).mp (hon f hf _ hqP)⟩)
      exact hcut q hproper _ hq _ (filter_subset _ _) (fun f hf =>
        (heval f (mem_filter.mp hf).1).mpr (mem_filter.mp hf).2)
    · rcases S.eq_empty_or_nonempty with h0 | ⟨f,hf⟩
      · rw [h0,card_empty,Nat.cast_zero]
        exact mul_nonneg hr hD
      obtain ⟨q,hq,hdeg,hz⟩:=linear_cut P (by omega) (x f)
      have hsmall:S.card ≤ 1:=le_of_not_gt hm
      have hall (g:Msg) (hg:g ∈ S):aeval (x g) q = 0:=by
        rw [Finset.card_le_one.mp hsmall g hg f hf]
        exact hz
      refine (hcut q hq 1 hdeg S (Subset.refl S) hall).trans ?_
      rw [Nat.cast_one]
      exact mul_le_mul_of_nonneg_right hR hD

/-- Cutting a prime curve by one proper equation counts the entire boundary. -/
theorem curve_boundary {x:Msg → σ → F} {S:Finset Msg}
    (hi:Set.InjOn x (S:Set Msg)) {P:Ideal (MvPolynomial σ F)} (hp:P.IsPrime)
    (hd: (affineHilbertPolynomial P).natDegree = 1)
    (hon: ∀ f ∈ S,x f ∈ zeroLocus F P)
    {q:MvPolynomial σ F} (hprop:q ∉ P) {b:ℕ} (hq:q.totalDegree ≤ b)
    (hz: ∀ f ∈ S,aeval (x f) q = 0) :
    (S.card:ℚ) ≤ b * affineDegree P:=by
  rw [← mul_one ((b:ℚ) * affineDegree P)]
  refine cut_bound hp hprop hq hon hz zero_le_one ?_
  intro Q _ hd' U hu huq
  obtain ⟨hfin,hbound⟩:=finite_zeroLocus_and_ncard_le_affineDegree (K:=F) Q
    (show (affineHilbertPolynomial Q).natDegree = 0 by omega)
  have hsub: (U.image x:Set _) ⊆ zeroLocus F Q:=by
    intro y hy
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hy
    exact huq f hf
  have hc:=Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset,card_image_of_injOn (hi.mono hu)] at hc
  rw [mul_one]
  exact (Nat.cast_le.mpr hc).trans hbound

/-- The coefficients of a primitive univariate polynomial over the affine
plane cannot all belong to a prime of positive dimension. -/
theorem primitive_plane_finite {g:Polynomial (MvPolynomial (Fin 2) F)}
    (hg:g ≠ 0) (hprim:g.IsPrimitive)
    (J:Ideal (MvPolynomial (Fin 2) F)) (hj:J.IsPrime)
    (hcoeff: ∀ i,g.coeff i ∈ J) :
    Module.Finite F (MvPolynomial (Fin 2) F ⧸ J):=by
  have hne:J ≠ ⊥ :=by
    intro he
    apply hg
    rw [Polynomial.ext_iff]
    intro i
    rw [Polynomial.coeff_zero]
    exact Ideal.mem_bot.mp (he ▸ hcoeff i)
  obtain ⟨r,hr,hprime⟩:=Ideal.IsPrime.exists_mem_prime_of_ne_bot hj hne
  let D:Ideal (MvPolynomial (Fin 2) F):=Ideal.span {r}
  have hD:D.IsPrime:= (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  have hsome: ∃ i,g.coeff i ∉ D:=by
    by_contra! h
    exact hprime.not_isUnit (hprim r ((Polynomial.C_dvd_iff_dvd_coeff r g).mpr
      (fun i => Ideal.mem_span_singleton.mp (h i))))
  obtain ⟨i,hi⟩:=hsome
  have hlow:D ⊔ Ideal.span {g.coeff i} ≤ J:=sup_le
    ((Ideal.span_singleton_le_iff_mem J).mpr hr)
    ((Ideal.span_singleton_le_iff_mem J).mpr (hcoeff i))
  have hdim: (affineHilbertPolynomial D).natDegree + 1 = 2:=by
    simpa only [Nat.card_fin] using
      natDegree_affineHilbertPolynomial_span_singleton_add_one hprime.ne_zero hD.ne_top
  have hdrop:= (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hD hi (le_rfl: (g.coeff i).totalDegree ≤ (g.coeff i).totalDegree)).1
  have hmono:=natDegree_affineHilbertPolynomial_le_of_le hlow
  apply moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero
  omega

/-- Taylor coefficients in the top variable. Using Hasse derivatives avoids
any division by a factorial in the all-zero branch. -/
def layers (φ:MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial σ F)
    (z:MvPolynomial σ F) (g:Polynomial (MvPolynomial (Fin 2) F)) (i:ℕ) :
    MvPolynomial σ F:=
  (Polynomial.taylor z (g.map φ.toRingHom)).coeff i

theorem vertical_coefficients {φ:MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial σ F}
    {z:MvPolynomial σ F} {g:Polynomial (MvPolynomial (Fin 2) F)}
    {P:Ideal (MvPolynomial σ F)} (h: ∀ i,layers φ z g i ∈ P) :
    ∀ i,g.coeff i ∈ P.comap φ.toRingHom:=by
  let π:=Ideal.Quotient.mk P
  have ht: (Polynomial.taylor z (g.map φ.toRingHom)).map π = 0:=by
    rw [Polynomial.ext_iff]
    intro i
    rw [Polynomial.coeff_map,Polynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
  rw [Polynomial.map_taylor] at ht
  have hm: (g.map φ.toRingHom).map π = 0:=
    Polynomial.taylor_injective (π z) (ht.trans (map_zero (Polynomial.taylor (π z))).symm)
  intro i
  have hc:=congrArg (fun a:Polynomial (MvPolynomial σ F ⧸ P) => a.coeff i) hm
  simp only [Polynomial.coeff_map,Polynomial.coeff_zero] at hc
  change φ.toRingHom (g.coeff i) ∈ P
  exact Ideal.Quotient.eq_zero_iff_mem.mp hc

/-- At a rational point an algebraic coordinate in a domain is already the
corresponding field constant. This works for inseparable residue extensions. -/
theorem algebraic_coordinate {B:Type*} [CommRing B] [IsDomain B] [Algebra F B]
    (u:B) (hu:IsAlgebraic F u) (e:B →ₐ[F] F) :
    algebraMap F B (e u) = u:=by
  apply minpoly.root hu.isIntegral
  have he:=congrArg e (minpoly.aeval F u)
  rw [← Polynomial.aeval_algHom_apply,map_zero] at he
  simpa [Polynomial.IsRoot,Polynomial.aeval_def] using he

theorem vertical_card_le_one {φ:MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial σ F}
    {z:MvPolynomial σ F} {g:Polynomial (MvPolynomial (Fin 2) F)}
    (hg:g ≠ 0) (hprim:g.IsPrimitive)
    {P:Ideal (MvPolynomial σ F)} (hp:P.IsPrime)
    (h: ∀ i,layers φ z g i ∈ P) {x:Msg → σ → F} {S:Finset Msg}
    (hon: ∀ f ∈ S,x f ∈ zeroLocus F P)
    (hid:Set.InjOn (fun f => aeval (x f) (φ (MvPolynomial.X 0))) (S:Set Msg)) :
    S.card ≤ 1:=by
  let J:=P.comap φ.toRingHom
  let hJ:J.IsPrime:=hp.comap φ.toRingHom
  let:Module.Finite F (MvPolynomial (Fin 2) F ⧸ J):=
    primitive_plane_finite hg hprim J hJ (vertical_coefficients h)
  let u:=Ideal.Quotient.mk J (MvPolynomial.X 0)
  have hu:IsAlgebraic F u:=IsAlgebraic.of_finite F u
  have hconst (f:Msg) (hf:f ∈ S) :
      algebraMap F (MvPolynomial (Fin 2) F ⧸ J) (aeval (x f) (φ (MvPolynomial.X 0))) = u:=by
    let e:=Ideal.Quotient.liftₐ J ((aeval (x f)).comp φ)
      (fun p hmem => hon f hf (φ p) hmem)
    exact algebraic_coordinate u hu e
  apply Finset.card_le_one.mpr
  intro f hf f' hf'
  apply hid hf hf'
  exact (algebraMap F (MvPolynomial (Fin 2) F ⧸ J)).injective
    ((hconst f hf).trans (hconst f' hf').symm)

def OrdinaryChart (w:Word) (T:Finset Msg) (x:Msg → σ → F)
    (b:ℕ) (g c:MvPolynomial σ F):Prop:=
  ∀ U ⊆ T,(∀ f ∈ U,aeval (x f) g = 0 ∧ aeval (x f) c ≠ 0) →
    Tests w U x (fun z => 2*b*(k-z))

private theorem rate_pos:1 ≤ rate:=by norm_num [rate]

private theorem one_le_curve_rate {b:ℕ} (hb:0 < b) :
    1 ≤ (b:ℚ) * (2*rate + 1):=by
  have hb' : (1:ℚ) ≤ b:=by exact_mod_cast hb
  exact hb'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [rate_pos]))

/-- On a curve separate the open chart from its proper boundary. The
boundary is charged only once, independently of the number of layers. -/
theorem curve_chart_count {w:Word} {T:Finset Msg} (ht: (T:Set Msg) ⊆ close A w)
    {x:Msg → σ → F} (hi:Set.InjOn x (T:Set Msg))
    {P:Ideal (MvPolynomial σ F)} (hp:P.IsPrime)
    (hd: (affineHilbertPolynomial P).natDegree = 1)
    (hon: ∀ f ∈ T,x f ∈ zeroLocus F P)
    {b:ℕ} (hb:0 < b) {g c:MvPolynomial σ F}
    (hg:g ∈ P) (hc:c ∉ P) (hdeg:c.totalDegree ≤ b)
    (chart:OrdinaryChart w T x b g c) :
    (T.card:ℚ) ≤ affineDegree P * (b * (2*rate + 1)):=by
  let U:=T.filter fun f => aeval (x f) c = 0
  let V:=T.filter fun f => ¬ aeval (x f) c = 0
  have hu:U ⊆ T:=filter_subset _ _
  have hv:V ⊆ T:=filter_subset _ _
  have hU:=curve_boundary (S:=U) (hi.mono hu) hp hd (fun f hf => hon f (hu hf))
    hc hdeg (fun _ hf => (mem_filter.mp hf).2)
  have hR:1 ≤ 2*(b:ℚ)*rate:=by
    have hb' : (1:ℚ) ≤ b:=by exact_mod_cast hb
    have ht' :1 ≤ 2*(b:ℚ):=by linarith
    exact ht'.trans (le_mul_of_one_le_right (zero_le_one.trans ht') rate_pos)
  have htests:=chart V hv fun f hf => ⟨hon f (hv hf) _ hg,(mem_filter.mp hf).2⟩
  have hV:=prime_count (w:=w) (T:=V) (fun _ hf => ht (hv hf))
    (hi.mono hv) hR (fits_ordinary b) htests 1 P hp hd V (Subset.refl V)
      (fun f hf => hon f (hv hf))
  have hcard:U.card + V.card = T.card:=card_filter_add_card_filter_not ..
  rw [← hcard,Nat.cast_add]
  exact (add_le_add hU hV).trans_eq (by ring)

/-- A first surviving Hasse coefficient supplies the predecessor chart.
If no coefficient survives, all marks are paid by the vertical argument. -/
theorem singular_curve {φ:MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial σ F}
    {z:MvPolynomial σ F} {g:Polynomial (MvPolynomial (Fin 2) F)}
    (hg:g ≠ 0) (hprim:g.IsPrimitive)
    {w:Word} {T:Finset Msg} (ht: (T:Set Msg) ⊆ close A w)
    {x:Msg → σ → F} (hid:Set.InjOn (fun f => aeval (x f) (φ (MvPolynomial.X 0))) (T:Set Msg))
    {P:Ideal (MvPolynomial σ F)} (hp:P.IsPrime)
    (hd: (affineHilbertPolynomial P).natDegree = 1)
    (hon: ∀ f ∈ T,x f ∈ zeroLocus F P)
    (h0:layers φ z g 0 ∈ P) (h1:layers φ z g 1 ∈ P)
    {b:ℕ} (hb:0 < b)
    (hdeg: ∀ i,2 ≤ i → (layers φ z g i).totalDegree ≤ b)
    (charts: ∀ j,1 ≤ j → OrdinaryChart w T x b (layers φ z g j) (layers φ z g (j+1))) :
    (T.card:ℚ) ≤ affineDegree P * (b * (2*rate + 1)):=by
  have hi:Set.InjOn x (T:Set Msg):=by
    intro f hf u hu heq
    apply hid hf hu
    simp only [heq]
  by_cases hn: ∃ i,layers φ z g i ∉ P
  · let i:=Nat.find hn
    have hfirst:layers φ z g i ∉ P:=Nat.find_spec hn
    have hne0:i ≠ 0:=fun h => hfirst (h.symm ▸ h0)
    have hne1:i ≠ 1:=fun h => hfirst (h.symm ▸ h1)
    have hprev:layers φ z g (i-1) ∈ P:=by
      by_contra hk
      have hmin:i ≤ i-1:=Nat.find_min' hn hk
      omega
    have hchart:=charts (i-1) (by omega)
    rw [Nat.sub_add_cancel (by omega:1 ≤ i)] at hchart
    exact curve_chart_count ht hi hp hd hon hb hprev hfirst (hdeg i (by omega)) hchart
  · have hsmall:T.card ≤ 1:=
      vertical_card_le_one hg hprim hp (fun i => Classical.byContradiction fun h => hn ⟨i,h⟩) hon hid
    rcases T.eq_empty_or_nonempty with h | ⟨f,hf⟩
    · rw [h,card_empty,Nat.cast_zero]
      exact mul_nonneg (affineDegree_nonneg P) (zero_le_one.trans (one_le_curve_rate hb))
    obtain ⟨q,hq,hqd,hqz⟩:=linear_cut P (by omega) (x f)
    have hcut:=curve_boundary hi hp hd hon hq hqd (fun u hu => by
      rw [Finset.card_le_one.mp hsmall u hu f hf]
      exact hqz)
    rw [Nat.cast_one,one_mul] at hcut
    exact hcut.trans (le_mul_of_one_le_right (affineDegree_nonneg P) (one_le_curve_rate hb))

end Geometry

section Singular
variable {F:Type*} [Field F]

/-- Singular subset of one prime top-variable factor. The only differential
inputs are the chart tests on the regular parts of the predecessors. -/
theorem singular_count
    {φ:MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 3) F}
    {z:MvPolynomial (Fin 3) F} {g:Polynomial (MvPolynomial (Fin 2) F)}
    (hg:g ≠ 0) (hprim:g.IsPrimitive) (hp:Prime (layers φ z g 0))
    (hproper:layers φ z g 1 ∉ Ideal.span {layers φ z g 0})
    {w:Word} {T:Finset Msg} (ht: (T:Set Msg) ⊆ close A w)
    {x:Msg → Fin 3 → F}
    (hid:Set.InjOn (fun f => aeval (x f) (φ (MvPolynomial.X 0))) (T:Set Msg))
    (hzero: ∀ f ∈ T,aeval (x f) (layers φ z g 0) = 0)
    (hsing: ∀ f ∈ T,aeval (x f) (layers φ z g 1) = 0)
    {b:ℕ} (hb:0 < b) (hd0: (layers φ z g 0).totalDegree ≤ b)
    (hd1: (layers φ z g 1).totalDegree ≤ b-1)
    (hdeg: ∀ i,2 ≤ i → (layers φ z g i).totalDegree ≤ b)
    (charts: ∀ j,1 ≤ j → OrdinaryChart w T x b (layers φ z g j) (layers φ z g (j+1))) :
    (T.card:ℚ) ≤ (b:ℚ)^2 * (b-1:ℕ) * (2*rate + 1):=by
  let P:=Ideal.span {layers φ z g 0}
  have hP:P.IsPrime:= (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hd: (affineHilbertPolynomial P).natDegree + 1 = 3:=by
    simpa only [Nat.card_fin] using
      natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero hP.ne_top
  have hon (f:Msg) (hf:f ∈ T):x f ∈ zeroLocus F P:=
    mem_zeroLocus_iff_le_ker_aeval.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hzero f hf)))
  have hr:=zero_le_one.trans (one_le_curve_rate hb)
  have hsum: (T.card:ℚ) ≤ ((b-1:ℕ):ℚ) * affineDegree P * (b * (2*rate + 1)):=by
    refine cut_bound hP hproper hd1 hon hsing hr ?_
    intro Q hQ hdim U hu huq
    have h0:layers φ z g 0 ∈ Q:=
      (le_sup_left.trans hQ.le) (Ideal.mem_span_singleton_self _)
    have h1:layers φ z g 1 ∈ Q:=
      (le_sup_right.trans hQ.le) (Ideal.mem_span_singleton_self _)
    refine singular_curve hg hprim (w:=w) (T:=U) (fun _ hf => ht (hu hf))
      (hid.mono hu) hQ.isPrime (by omega) huq h0 h1 hb hdeg ?_
    intro j hj V hv
    exact charts j hj V (hv.trans hu)
  have hle:affineDegree P ≤ (b:ℚ):=
    (affineDegree_span_singleton hp.ne_zero).trans_le (by exact_mod_cast hd0)
  exact hsum.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (b-1))) hr).trans_eq (by ring))

/-- A factor through the first derivative only. -/
theorem plane_count {w:Word} {T:Finset Msg} (ht: (T:Set Msg) ⊆ close A w)
    {x:Msg → Fin 2 → F} (hi:Set.InjOn x (T:Set Msg))
    {b:ℕ} (hb:0 < b) {g c:MvPolynomial (Fin 2) F}
    (hp:Prime g) (hc:c ∉ Ideal.span {g}) (hg:g.totalDegree ≤ b)
    (hdeg:c.totalDegree ≤ b) (hzero: ∀ f ∈ T,aeval (x f) g = 0)
    (chart:OrdinaryChart w T x b g c) :
    (T.card:ℚ) ≤ (b:ℚ)^2 * (2*rate + 1):=by
  let P:=Ideal.span {g}
  have hP:P.IsPrime:= (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hd: (affineHilbertPolynomial P).natDegree + 1 = 2:=by
    simpa only [Nat.card_fin] using
      natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero hP.ne_top
  have hon (f:Msg) (hf:f ∈ T):x f ∈ zeroLocus F P:=
    mem_zeroLocus_iff_le_ker_aeval.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hzero f hf)))
  have h:=curve_chart_count ht hi hP (by omega) hon hb
    (Ideal.mem_span_singleton_self g) hc hdeg chart
  have hle:affineDegree P ≤ (b:ℚ):=
    (affineDegree_span_singleton hp.ne_zero).trans_le (by exact_mod_cast hg)
  exact h.trans ((mul_le_mul_of_nonneg_right hle
    (zero_le_one.trans (one_le_curve_rate hb))).trans_eq (by ring))

theorem value_count {T:Finset Msg} {y:Msg → F} (hy:Set.InjOn y (T:Set Msg))
    {g:Polynomial F} (hg:g ≠ 0) (hzero: ∀ f ∈ T,g.eval (y f) = 0) :
    T.card ≤ g.natDegree:=by
  rw [← Finset.card_image_of_injOn hy]
  apply Polynomial.card_le_degree_of_subset_roots
  intro a ha
  obtain ⟨f,hf,rfl⟩:=mem_image.mp ha
  exact (Polynomial.mem_roots hg).mpr (hzero f hf)

end Singular

section Filtered
open scoped Pointwise
open Filter
open Module (finrank)

/-- Exponents in a total-degree and derivative-index box. -/
def box (a d:ℕ):Set (Fin 3 →₀ ℕ):=
  {e | e.degree ≤ a ∧ e 1 + 2 * e 2 ≤ d}

instance boxFinite (a d:ℕ):Finite (box a d):=
  ((Finsupp.finite_of_degree_le a).subset
    (show box a d ⊆ {e | e.degree ≤ a} from fun _ h => h.1)).to_subtype

private theorem deg3 (e:Fin 3 →₀ ℕ):e.degree = e 0 + e 1 + e 2:=by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_three,add_assoc]

/-- At fixed top exponent the remaining two coordinates form a capped
triangle. Both parities of d are permitted. -/
private def boxEquiv (a d:ℕ) (h:d ≤ a) :
    box a d ≃ Σ z:Fin (d / 2 + 1),
      cappedDegreeExponents (Fin 2) 1 (a - z) (d - 2*z) where
  toFun e:=by
    have ht:=e.property.1
    have hi:=e.property.2
    rw [deg3] at ht
    refine ⟨⟨e.val 2,by omega⟩,⟨Finsupp.equivFunOnFinite.symm ![e.val 0,e.val 1],?_⟩⟩
    rw [mem_cappedDegreeExponents,Finsupp.degree_eq_sum,Fin.sum_univ_two]
    change e.val 0 + e.val 1 ≤ a - e.val 2 ∧ e.val 1 ≤ d - 2 * e.val 2
    omega
  invFun p:=by
    obtain ⟨z,u⟩:=p
    have ht:=u.property.1
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_two] at ht
    have hi:=u.property.2
    have hz:=z.isLt
    let e:Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![u.val 0,u.val 1,z.val]
    refine ⟨e,?_⟩
    change e.degree ≤ a ∧ e 1 + 2 * e 2 ≤ d
    rw [deg3]
    change u.val 0 + u.val 1 + z.val ≤ a ∧ u.val 1 + 2*z.val ≤ d
    omega
  left_inv e:=by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv p:=by
    rcases p with ⟨⟨z,hz⟩,u⟩
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl

private theorem box_rows (d:ℕ) :
    (∑ z ∈ range (d/2+1),(d - 2*z + 1)) = (d/2+1)*(d+1-d/2):=by
  let e:=d/2
  calc
    _ = ∑ z ∈ range (e+1),(d - 2*(e-z) + 1):=by
      symm
      simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun z => d-2*z+1) (e+1)
    _ = ∑ z ∈ range (e+1),((d-2*e+1) + 2*z):=by
      refine sum_congr rfl fun z hz => ?_
      have:=mem_range.mp hz
      dsimp [e] at *
      omega
    _ = _:=by
      rw [sum_add_distrib,sum_const,card_range,Nat.nsmul_eq_mul,
        ← Finset.mul_sum,mul_comm 2 (∑ z ∈ range (e+1),z),sum_range_id_mul_two,
        Nat.add_sub_cancel,← Nat.mul_add]
      change (d/2+1) * (d-2*(d/2)+1+d/2) = _
      congr 1
      omega

theorem box_card (a d:ℕ) (h:d ≤ a) :
    2 * (box a d).ncard = (d/2+1)*(d+1-d/2)*(2*a+2-d):=by
  rw [← Nat.card_coe_set_eq,Nat.card_congr (boxEquiv a d h),Nat.card_sigma,
    Finset.mul_sum]
  calc
    _ = ∑ z:Fin (d/2+1),(d-2*z.val+1)*(2*a+2-d):=by
      refine sum_congr rfl fun z _ => ?_
      have hz:=z.isLt
      have hcap:d-2*z.val ≤ a-z.val:=by omega
      rw [Nat.card_coe_set_eq,two_mul_ncard_cappedDegreeExponents_fin_two _ _ hcap]
      congr 1
      omega
    _ = _:=by
      rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun z => d-2*z+1),box_rows]

/-- Dimensions of the descended box, the proper direction, and both
versions of the companion. Index 1960 ensures equal parities in the
two principal differences. -/
theorem scalar_box_dimensions :
    (box 147 46).ncard = 72000 ∧ (box 292 89).ncard = 514395 ∧
    (box 6251 1959).ncard = 5068876050 ∧ (box 6251 1960).ncard = 5073567192:=by
  have h₁:2 * (box 147 46).ncard = 144000:=box_card 147 46 (by decide)
  have h₂:2 * (box 292 89).ncard = 1028790:=box_card 292 89 (by decide)
  have h₃:2 * (box 6251 1959).ncard = 10137752100:=box_card 6251 1959 (by decide)
  have h₄:2 * (box 6251 1960).ncard = 10147134384:=box_card 6251 1960 (by decide)
  omega

private def vol (a d ε:ℚ):= ((d+2)^2 - ε)*(2*a+2-d)/8

private theorem box_sandwich (a d:ℕ) (h:d ≤ a) :
    vol a d 1 ≤ ((box a d).ncard:ℚ) ∧ ((box a d).ncard:ℚ) ≤ vol a d 0:=by
  have hc:=congrArg (fun t:ℕ => (t:ℚ)) (box_card a d h)
  have h₁:d/2 ≤ d+1:=by omega
  have h₂:d ≤ 2*a+2:=by omega
  push_cast [Nat.cast_sub h₁,Nat.cast_sub h₂] at hc
  have hf:0 ≤ 2*(a:ℚ)+2-d:=by exact sub_nonneg.mpr (by exact_mod_cast h₂)
  have he:d = 2*(d/2) ∨ d = 2*(d/2)+1:=by omega
  rcases he with he | he
  · have eq: (d:ℚ) = 2*((d/2:ℕ):ℚ):=by exact_mod_cast he
    unfold vol
    rw [eq] at hc hf ⊢
    constructor <;> linarith only [hf,hc]
  · have eq: (d:ℚ) = 2*((d/2:ℕ):ℚ)+1:=by exact_mod_cast he
    unfold vol
    rw [eq] at hc hf ⊢
    constructor <;> linarith only [hf,hc]

private theorem box_add {a d b j:ℕ} {u v:Fin 3 →₀ ℕ}
    (hu:u ∈ box a d) (hv:v ∈ box b j):u+v ∈ box (a+b) (d+j):=by
  change u.degree ≤ a ∧ u 1 + 2*u 2 ≤ d at hu
  change v.degree ≤ b ∧ v 1 + 2*v 2 ≤ j at hv
  change (u+v).degree ≤ a+b ∧ (u+v) 1 + 2*(u+v) 2 ≤ d+j
  simp only [map_add,Finsupp.add_apply]
  omega

private theorem box_scale (a d n:ℕ):n • box a d ⊆ box (a*n) (d*n):=by
  induction n with
  | zero =>
    rw [zero_smul,Set.zero_subset]
    simp [box]
  | succ n ih =>
    rw [succ_nsmul,Nat.mul_succ,Nat.mul_succ]
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact box_add (ih hu) hv

private theorem box_single {v w:ℕ} (hw:0 < w) (hv:w < v) (i:Fin 3) :
    Finsupp.single i 1 ∈ box (2*v) (2*w):=by
  fin_cases i <;> norm_num [box,Finsupp.degree_single,Finsupp.single_apply] <;> omega

variable {F:Type*} [Field F]

def liftedIdeal (g:MvPolynomial (Fin 3) F) (v w:ℕ) :
    Ideal (MvPolynomial (box (2*v) (2*w)) F):=
  (Ideal.span {g}).comap (monomialMap F (box (2*v) (2*w)))

private theorem lifted_dim {g:MvPolynomial (Fin 3) F} (hg:Prime g)
    {v w:ℕ} (hw:0 < w) (hv:w < v) :
    (affineHilbertPolynomial (liftedIdeal g v w)).natDegree = 2:=by
  have hP:= (Ideal.span_singleton_prime hg.ne_zero).mpr hg
  have he:=natDegree_affineHilbertPolynomial_comap_span_singleton_add_one_of_surjective
    (monomialMap F (box (2*v) (2*w))) (monomialMap_surjective (box_single hw hv))
    hg.ne_zero hP.ne_top
  rw [Nat.card_fin] at he
  change (affineHilbertPolynomial (liftedIdeal g v w)).natDegree + 1 = 3 at he
  omega

/-- Multiplication by g injects the shifted box into the kernel. This
is an upper bound and so also permits padded bounds b and j. -/
theorem filtered_difference {g:MvPolynomial (Fin 3) F} (hg:g ≠ 0)
    {b j:ℕ} (hbox:g ∈ restrictSupport F (box b j))
    (v w n:ℕ) (hb:b ≤ 2*v*n) (hj:j ≤ 2*w*n) :
    affineHilbertFunction (liftedIdeal g v w) n +
      (box (2*v*n-b) (2*w*n-j)).ncard ≤ (box (2*v*n) (2*w*n)).ncard:=by
  let I:=Ideal.span {g}
  let E:=box (2*v) (2*w)
  let V:=restrictSupport F (box (2*v*n) (2*w*n))
  let U:=restrictSupport F (box (2*v*n-b) (2*w*n-j))
  let:Module.Finite F V:=restrictSupport_finite (Set.toFinite _)
  let:Module.Finite F U:=restrictSupport_finite (Set.toFinite _)
  let π:= (Ideal.Quotient.mkₐ F I).toLinearMap
  let L:=π.domRestrict V
  have hmap (p:MvPolynomial E F) (h:p.totalDegree ≤ n):monomialMap F E p ∈ V:=
    restrictSupport_mono F (box_scale (2*v) (2*w) n)
      (monomialMap_mem_restrictSupport_nsmul (show 0 ∈ E by simp [E,box]) h)
  have htop:affineHilbertFunction (liftedIdeal g v w) n ≤ finrank F L.range:=by
    rw [show L.range = V.map π from LinearMap.range_domRestrict ..]
    exact affineHilbertFunction_comap_le_finrank_map (monomialMap F E) I V hmap
  have hmul (a:U):g * a.val ∈ V:=by
    intro m hm
    obtain ⟨u,hu,t,ht,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hm)
    have he:=box_add (hbox hu) (a.property ht)
    rwa [Nat.add_sub_of_le hb,Nat.add_sub_of_le hj] at he
  let M:U →ₗ[F] V:=
    ((LinearMap.mulLeft F g).domRestrict U).codRestrict V hmul
  have hinj:Function.Injective M:=
    fun a a' h => Subtype.ext (mul_left_cancel₀ hg (congrArg Subtype.val h))
  have hsub:M.range ≤ L.ker:=by
    rintro _ ⟨a,rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g))
  have hlow:finrank F U ≤ finrank F L.ker:=
    (LinearMap.finrank_range_of_inj hinj).symm.trans_le (Submodule.finrank_mono hsub)
  have hr:= (Nat.add_le_add htop hlow).trans_eq L.finrank_range_add_finrank_ker
  dsimp only [U,V] at hr
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport F _),
    Module.finrank_eq_nat_card_basis (basisRestrictSupport F _),
    Nat.card_coe_set_eq,Nat.card_coe_set_eq] at hr
  exact hr

/-- The normalized quadratic coefficient in the undoubled filtration. -/
def surfaceVolume (b j v w:ℚ):ℚ:=
  (2*b*w^2 + 4*j*v*w - 3*j*w^2) / 4

private def growth (b j v w t:ℚ):ℚ:=
  vol (2*v*t) (2*w*t) 0 - vol (2*v*t-b) (2*w*t-j) 1

private def majorant (b j v w:ℚ):Polynomial ℚ:=
  Polynomial.C (2 * surfaceVolume b j v w) * Polynomial.X^2 +
    Polynomial.C (growth b j v w 1 - growth b j v w 0 - 2 * surfaceVolume b j v w) *
      Polynomial.X^1 +
    Polynomial.C (growth b j v w 0)

private theorem majorant_eval (b j v w t:ℚ) :
    (majorant b j v w).eval t = growth b j v w t:=by
  simp only [majorant,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,growth,vol,surfaceVolume]
  ring

private theorem majorant_degree (b j v w:ℚ): (majorant b j v w).natDegree ≤ 2:=by
  unfold majorant
  apply Polynomial.natDegree_add_le_of_degree_le _ (by simp)
  apply Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_C_mul_X_pow_le _ _)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide)

-- Read the coefficients before simplifying products inside Polynomial.C.
private theorem majorant_coeff (b j v w:ℚ) :
    (majorant b j v w).coeff 2 = 2 * surfaceVolume b j v w:=by
  simp only [majorant,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C] <;> norm_num

/-- The parity error in each two-index box is only linear. The difference
therefore controls the exact leading coefficient at the odd index slopes. -/
theorem lifted_degree {g:MvPolynomial (Fin 3) F} (hg:Prime g)
    {b j:ℕ} (hbox:g ∈ restrictSupport F (box b j))
    {v w:ℕ} (hw:0 < w) (hv:w < v) :
    affineDegree (liftedIdeal g v w) ≤ 4 * surfaceVolume b j v w:=by
  have hmajor: ∀ᶠ n:ℕ in Filter.atTop,
      (affineHilbertFunction (liftedIdeal g v w) n:ℚ) ≤
        (majorant b j v w).eval (n:ℚ):=by
    filter_upwards [Filter.eventually_ge_atTop (b+j)] with n hn
    have hroom:=Nat.mul_le_mul_right n (show 2*w+1 ≤ 2*v by omega)
    rw [Nat.add_mul,one_mul] at hroom
    have hj:j ≤ 2*w*n:=by
      have:=Nat.le_mul_of_pos_left n (show 0 < 2*w by omega)
      omega
    have hb:b ≤ 2*v*n:=by omega
    have hbig:= (box_sandwich (2*v*n) (2*w*n) (by omega)).2
    have hsmall:= (box_sandwich (2*v*n-b) (2*w*n-j) (by omega)).1
    have hdiff:= (Nat.cast_le (α:=ℚ)).mpr (filtered_difference hg.ne_zero hbox v w n hb hj)
    rw [Nat.cast_add] at hdiff
    rw [majorant_eval,growth]
    push_cast [Nat.cast_sub hb,Nat.cast_sub hj] at hbig hsmall
    linarith only [hbig,hsmall,hdiff]
  refine (affineDegree_le_of_eventually_affineHilbertFunction_le
    (lifted_dim hg hw hv) (majorant_degree b j v w) hmajor).trans_eq ?_
  rw [majorant_coeff]
  norm_num [Nat.factorial] <;> ring

/-- Pack the top exponent first. Its index cost is two, so an even
capacity leaves no unusable single slot when a top exponent remains. -/
private theorem split_box {v w n:ℕ} (hv:w < v) {e:Fin 3 →₀ ℕ}
    (he:e ∈ box (2*v*(n+1)) (2*w*(n+1))) :
    ∃ p ∈ box (2*v) (2*w),∃ q ∈ box (2*v*n) (2*w*n),p+q = e:=by
  change e.degree ≤ 2*v*(n+1) ∧ e 1 + 2*e 2 ≤ 2*w*(n+1) at he
  rw [deg3,Nat.mul_succ,Nat.mul_succ] at he
  let c:=min w (e 2)
  let b:=min (2*w-2*c) (e 1)
  let a:=min (2*v-b-c) (e 0)
  let p:Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![a,b,c]
  have hc:c ≤ w ∧ c ≤ e 2 ∧ (c = w ∨ c = e 2):=by dsimp [c]; omega
  have hb:b ≤ 2*w-2*c ∧ b ≤ e 1 ∧ (b = 2*w-2*c ∨ b = e 1):=by
    dsimp [b]; omega
  have ha:a ≤ 2*v-b-c ∧ a ≤ e 0 ∧ (a = 2*v-b-c ∨ a = e 0):=by
    dsimp [a]; omega
  have htail:e 1 - b + 2*(e 2 - c) ≤ 2*w*n:=by omega
  have hn:=Nat.mul_le_mul_right n (show 2*w ≤ 2*v by omega)
  refine ⟨p,?_,e-p,?_,?_⟩
  · change p.degree ≤ 2*v ∧ p 1 + 2*p 2 ≤ 2*w
    rw [deg3]
    change a+b+c ≤ 2*v ∧ b+2*c ≤ 2*w
    omega
  · change (e-p).degree ≤ 2*v*n ∧ _
    rw [deg3]
    change e 0 - a + (e 1 - b) + (e 2 - c) ≤ 2*v*n ∧
      e 1 - b + 2*(e 2 - c) ≤ 2*w*n
    exact ⟨by omega,htail⟩
  · ext i
    fin_cases i
    · change a + (e 0 - a) = e 0
      omega
    · change b + (e 1 - b) = e 1
      omega
    · change c + (e 2 - c) = e 2
      omega

private theorem lift_term {v w:ℕ} (hv:w < v) (n:ℕ) {e:Fin 3 →₀ ℕ}
    (he:e ∈ box (2*v*n) (2*w*n)) :
    ∃ q:MvPolynomial (box (2*v) (2*w)) F,q.totalDegree ≤ n ∧
      monomialMap F (box (2*v) (2*w)) q = monomial e 1:=by
  induction n generalizing e with
  | zero =>
    have hz:=he.1
    rw [Nat.mul_zero] at hz
    have heq:= (Finsupp.degree_eq_zero_iff e).mp (Nat.eq_zero_of_le_zero hz)
    exact ⟨1,by simp,by simp [heq]⟩
  | succ n ih =>
    obtain ⟨p,hp,r,hr,rfl⟩:=split_box hv he
    obtain ⟨q,hq,hm⟩:=ih hr
    let i:box (2*v) (2*w):= ⟨p,hp⟩
    refine ⟨MvPolynomial.X i * q,(totalDegree_mul _ _).trans ?_,?_⟩
    · rw [totalDegree_X]
      omega
    · rw [map_mul,hm,monomialMap_X,monomial_mul_monomial,one_mul]

theorem lift_box {v w:ℕ} (hv:w < v) (n:ℕ) {p:MvPolynomial (Fin 3) F}
    (hp:p ∈ restrictSupport F (box (2*v*n) (2*w*n))) :
    ∃ q:MvPolynomial (box (2*v) (2*w)) F,q.totalDegree ≤ n ∧
      monomialMap F (box (2*v) (2*w)) q = p:=by
  choose q hq hm using fun e:p.support => lift_term (F:=F) hv n (hp e.property)
  refine ⟨∑ e:p.support,C (p.coeff e.val)*q e,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro e _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hq e)
  · simp only [map_sum,map_mul,monomialMap,aeval_C,algebraMap_eq] at hm ⊢
    simp_rw [hm,C_mul_monomial,mul_one]
    rw [Finset.sum_coe_sort p.support (fun e => monomial e (p.coeff e))]
    exact p.support_sum_monomial_coeff

/-- The three input jets x,y,z are free of denominators. After these the
implicit recursion needs at most one slope increment per new entry. -/
def BoxTests (word:Word) (T:Finset Msg) (x:Msg → Fin 3 → F) (v w:ℕ):Prop:=
  ∀ S ⊆ T,1 < S.card → ∀ i ∉ common word S,
    ∃ q:MvPolynomial (Fin 3) F,
      q ∈ restrictSupport F (box (1 + v*(k-(common word S).card-3))
        (2 + w*(k-(common word S).card-3))) ∧
      ∀ f ∈ S,aeval (x f) q = 0 ↔ f.eval (node i) = word i

private theorem slots_room (s z:ℕ) (hs:0 < s) :
    2 + s * (k-z-3) ≤ 2*s*doubleSlots z:=by
  have h:k-z-3+2 ≤ 2 * doubleSlots z:=by unfold doubleSlots; omega
  have hh:=Nat.mul_le_mul_left s h
  rw [Nat.mul_add,mul_left_comm s 2,← mul_assoc] at hh
  omega

theorem lift_tests {word:Word} {T:Finset Msg} {x:Msg → Fin 3 → F}
    {v w:ℕ} (hw:0 < w) (hv:w < v) (tests:BoxTests word T x v w) :
    Tests word T (fun f => monomialPoint (box (2*v) (2*w)) (x f)) doubleSlots:=by
  intro S hs hsize i hi
  obtain ⟨q,hq,heval⟩:=tests S hs hsize i hi
  let z:= (common word S).card
  have hq' :q ∈ restrictSupport F (box (2*v*doubleSlots z) (2*w*doubleSlots z)):=by
    intro e he
    obtain ⟨ht,hi'⟩:=hq he
    exact ⟨ht.trans ((Nat.add_le_add (by decide:1 ≤ 2) le_rfl).trans
      (slots_room v z (hw.trans hv))),hi'.trans (slots_room w z hw)⟩
  obtain ⟨Q,hQ,hm⟩:=lift_box hv (doubleSlots z) hq'
  refine ⟨Q,hQ,fun f hf => ?_⟩
  rw [aeval_monomialPoint,hm]
  exact heval f hf

theorem common_regular_count {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) {x:Msg → Fin 3 → F}
    (hi:Set.InjOn x (T:Set Msg)) {g:MvPolynomial (Fin 3) F}
    (hg:Prime g) (hz: ∀ f ∈ T,aeval (x f) g = 0)
    {b j:ℕ} (hbox:g ∈ restrictSupport F (box b j))
    {v w:ℕ} (hw:0 < w) (hv:w < v) (tests:BoxTests word T x v w) :
    (T.card:ℚ) ≤ surfaceVolume b j v w * rate^2:=by
  let E:=box (2*v) (2*w)
  let y (f:Msg):=monomialPoint E (x f)
  have hy:Set.InjOn y (T:Set Msg):=fun _ hf _ hu he =>
    hi hf hu (monomialPoint_injective (box_single hw hv) he)
  have hP: (liftedIdeal g v w).IsPrime:=
    ((Ideal.span_singleton_prime hg.ne_zero).mpr hg).comap (monomialMap F E).toRingHom
  have hon (f:Msg) (hf:f ∈ T):y f ∈ zeroLocus F (liftedIdeal g v w):=by
    apply (monomialPoint_mem_zeroLocus_comap_iff (box_single hw hv) _ _).mpr
    exact mem_zeroLocus_iff_le_ker_aeval.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hz f hf)))
  have hcount:=prime_count ht hy (by norm_num [rate]:1 ≤ rate/2)
    fits_double (lift_tests hw hv tests) 2 _ hP (lifted_dim hg hw hv) T (Subset.refl T) hon
  exact hcount.trans ((mul_le_mul_of_nonneg_right
    (lifted_degree hg hbox hw hv) (sq_nonneg (rate/2))).trans_eq (by ring))

end Filtered

section Interpolation
variable {F:Type} [Field F]

/-- Taylor entries at a generic centre together with prescribed common
values form an injective linear system over the coefficient field. -/
def observations (ι:CJ0.K →+* F) (t:F) (U:Finset CJ0.Node) :
    Polynomial.degreeLT F k →ₗ[F] ((Fin (k-U.card) → F) × (U → F)):=
  LinearMap.prod
    (LinearMap.pi fun j:Fin (k-U.card) =>
      (Polynomial.lcoeff F j.val).comp
        ((Polynomial.taylor t).comp (Polynomial.degreeLT F k).subtype))
    (FrobeniusLocator.Strata.boundedEvaluation (fun i:U => ι (node i.val)) k)

theorem observations_ker (ι:CJ0.K →+* F) (t:F) (ht: ∀ i,ι (node i) ≠ t)
    (U:Finset CJ0.Node): (observations ι t U).ker = ⊥ :=by
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  apply Subtype.ext
  change p.val = 0
  by_contra hne
  have hdeg:= (Polynomial.natDegree_lt_iff_degree_lt hne).mpr
    (Polynomial.mem_degreeLT.mp p.property)
  have hdvd:Polynomial.X^(k-U.card) ∣ Polynomial.taylor t p.val:=by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro j hj
    exact congrFun (congrArg Prod.fst hp) ⟨j,hj⟩
  obtain ⟨q,hq⟩:=hdvd
  have hq0:q ≠ 0:=by
    intro h
    apply hne
    apply Polynomial.taylor_injective t
    rw [hq,h,mul_zero,map_zero]
  have hcount:U.card ≤ q.natDegree:=by
    refine FrobeniusLocator.Strata.root_nodes_card_le (fun i => ι (node i)-t)
      (fun _ _ he => node.injective (ι.injective (sub_left_inj.mp he))) q hq0 U ?_
    intro i hi
    have heval:p.val.eval (ι (node i)) = 0:=
      congrFun (congrArg Prod.snd hp) ⟨i,hi⟩
    rw [← Polynomial.taylor_eval_sub t,hq,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X] at heval
    exact (mul_eq_zero.mp heval).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (ht i)))
  have he:=Polynomial.natDegree_taylor p.val t
  rw [hq,Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq0,
    Polynomial.natDegree_X_pow] at he
  omega

/-- The combined evaluation and jet data have full rank for every
choice of common sites, including the empty prefix when there are
at least k sites. -/
theorem observations_rank (ι:CJ0.K →+* F) (t:F) (ht: ∀ i,ι (node i) ≠ t)
    (U:Finset CJ0.Node) :
    Module.finrank F (LinearMap.range (observations ι t U)) = 131072:=by
  have inj:Function.Injective (observations ι t U):=
    LinearMap.ker_eq_bot.mp (observations_ker ι t ht U)
  rw [LinearMap.finrank_range_of_inj inj]
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    (Polynomial.degreeLTEquiv F k).finrank_eq

/-- Linear reconstruction of a single site. Its constant term absorbs the
common hits and the prescribed value at that site. -/
theorem site_functional (ι:CJ0.K →+* F) (t:F) (ht: ∀ i,ι (node i) ≠ t)
    {word:Word} {S:Finset Msg} (hs: (S:Set Msg) ⊆ close A word)
    (i:CJ0.Node) :
    ∃ c:F,∃ a:Fin (k-(common word S).card) → F,
      ∀ f ∈ S,c + ∑ j,a j * (Polynomial.taylor t (f.map ι)).coeff j.val =
        ι (f.eval (node i)) - ι (word i):=by
  let U:=common word S
  let L:=k - U.card
  obtain ⟨back,hback⟩:= (observations ι t U).exists_leftInverse_of_injective
    (observations_ker ι t ht U)
  let ev: ((Fin L → F) × (U → F)) →ₗ[F] F:=
    (Polynomial.leval (ι (node i))).comp ((Polynomial.degreeLT F k).subtype.comp back)
  let given (u:U):=ι (word u.val)
  let basisVec (j:Fin L): ((Fin L → F) × (U → F)):= (Pi.single j 1,0)
  refine ⟨ev (0,given) - ι (word i),fun j => ev (basisVec j),?_⟩
  intro f hf
  let p:Polynomial.degreeLT F k:=
    ⟨f.map ι,Polynomial.mem_degreeLT.mpr (Polynomial.degree_map_le.trans_lt (hs hf).1)⟩
  let entry (j:Fin L):= (Polynomial.taylor t (f.map ι)).coeff j.val
  have heq:observations ι t U p =
      (0,given) + ∑ j:Fin L,entry j • basisVec j:=by
    apply Prod.ext
    · funext j
      change entry j = ((0,given) + ∑ j:Fin L,entry j • basisVec j).1 j
      simp [basisVec,Prod.fst_sum,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,
        smul_eq_mul,mul_ite]
    · funext u
      change (f.map ι).eval (ι (node u.val)) =
        ((0,given) + ∑ j:Fin L,entry j • basisVec j).2 u
      have hcommon:= (mem_filter.mp (show u.val ∈ common word S from u.property)).2 f hf
      simp [basisVec,Prod.snd_sum,given,Polynomial.eval_map_apply,hcommon]
  have hv:ev (observations ι t U p) = ι (f.eval (node i)):=by
    have hinv:back (observations ι t U p) = p:=LinearMap.congr_fun hback p
    change (back (observations ι t U p)).val.eval (ι (node i)) = _
    rw [hinv]
    exact Polynomial.eval_map_apply ι (node i) (p:=f)
  rw [heq,map_add,map_sum] at hv
  have he: (∑ j:Fin L,ev (basisVec j) * entry j) =
      ∑ j:Fin L,ev (entry j • basisVec j):=by
    exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]
  change ev (0,given) - ι (word i) + (∑ j:Fin L,ev (basisVec j) * entry j) = _
  rw [he,← hv]
  ring

variable {σ:Type*}

/-- A chart returning cleared Taylor coefficients. This is a purely
differential input and makes no assertion about hits or cardinalities. -/
def Prefixes (ι:CJ0.K →+* F) (t:F) (T:Finset Msg) (x:Msg → σ → F)
    (B:ℕ → Submodule F (MvPolynomial σ F)):Prop:=
  ∀ l:ℕ,1 ≤ l → l ≤ k →
    ∃ D ∈ B l,∃ N:Fin l → MvPolynomial σ F,(∀ j,N j ∈ B l) ∧
      ∀ f ∈ T,aeval (x f) D ≠ 0 ∧
        ∀ j,aeval (x f) (N j) = aeval (x f) D * (Polynomial.taylor t (f.map ι)).coeff j.val

-- Keep the length abstract while distributing the common denominator.
private theorem eval_prefix_sum {l:ℕ} (y:σ → F) (D:MvPolynomial σ F)
    (num:Fin l → MvPolynomial σ F) (c:F) (a u:Fin l → F)
    (hu: ∀ j,aeval y (num j) = aeval y D * u j) :
    aeval y (c • D + ∑ j,a j • num j) =
      aeval y D * (c + ∑ j,a j * u j):=by
  rw [map_add,map_sum,mul_add,Finset.mul_sum]
  refine congrArg₂ (fun s t:F => s + t) ?_ ?_
  · rw [map_smul,smul_eq_mul,mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul,hu j,mul_left_comm]

theorem site_of_prefix {ι:CJ0.K →+* F} {t:F} (ht: ∀ i,ι (node i) ≠ t)
    {word:Word} {T S:Finset Msg} (hT: (T:Set Msg) ⊆ close A word)
    {x:Msg → σ → F} {B:ℕ → Submodule F (MvPolynomial σ F)}
    (hpre:Prefixes ι t T x B) (hs:S ⊆ T) (hm:1 < S.card) (i:CJ0.Node) :
    ∃ q ∈ B (k-(common word S).card),
      ∀ f ∈ S,aeval (x f) q = 0 ↔ f.eval (node i) = word i:=by
  have hc: (S:Set Msg) ⊆ close A word:=fun _ hf => hT (hs hf)
  let l:=k-(common word S).card
  obtain ⟨D,hD,N',hN,heval⟩:=hpre l (Nat.sub_pos_of_lt (common_lt hc hm)) (Nat.sub_le _ _)
  obtain ⟨c,a,ha⟩:=site_functional ι t ht hc i
  refine ⟨c • D + ∑ j,a j • N' j,(B l).add_mem ((B l).smul_mem c hD)
    (Submodule.sum_mem _ fun j _ => (B l).smul_mem (a j) (hN j)),?_⟩
  intro f hf
  obtain ⟨hnz,hval⟩:=heval f (hs hf)
  have he:aeval (x f) (c • D + ∑ j,a j • N' j) =
      aeval (x f) D * (ι (f.eval (node i)) - ι (word i)):=
    (eval_prefix_sum (l:=l) (x f) D N' c a
      (fun j => (Polynomial.taylor t (f.map ι)).coeff j.val) hval).trans
        (congrArg (fun s:F => aeval (x f) D * s) (ha f hf))
  rw [he,mul_eq_zero,or_iff_right hnz,sub_eq_zero,ι.injective.eq_iff]

theorem boxTests_of_prefix {ι:CJ0.K →+* F} {t:F} (ht: ∀ i,ι (node i) ≠ t)
    {word:Word} {T:Finset Msg} (hT: (T:Set Msg) ⊆ close A word)
    {x:Msg → Fin 3 → F} {v w:ℕ}
    (hpre:Prefixes ι t T x (fun l =>
      restrictSupport F (box (1 + v*(l-3)) (2 + w*(l-3))))) :
    BoxTests word T x v w:=by
  intro S hs hm i _
  exact site_of_prefix ht hT hpre hs hm i

theorem ordinaryTests_of_prefix [Finite σ] {ι:CJ0.K →+* F} {t:F}
    (ht: ∀ i,ι (node i) ≠ t) {word:Word} {T:Finset Msg}
    (hT: (T:Set Msg) ⊆ close A word) {x:Msg → σ → F} {b:ℕ}
    (hpre:Prefixes ι t T x (fun l => restrictTotalDegree σ F (2*b*l))) :
    Tests word T x (fun z => 2*b*(k-z)):=by
  intro S hs hm i _
  obtain ⟨q,hq,h⟩:=site_of_prefix ht hT hpre hs hm i
  exact ⟨q,(mem_restrictTotalDegree _ _ _).mp hq,h⟩

-- Iterating a filtration step uses only the monoid laws.
private theorem pad_power {R:Type*} [Monoid R] (mem:ℕ → R → Prop) (D:R)
    (hmul: ∀ n p,mem n p → mem (n+1) (D*p))
    {n:ℕ} {p:R} (hp:mem n p) (m:ℕ):mem (n+m) (D^m*p):=by
  induction m with
  | zero => simpa only [pow_zero,one_mul,Nat.add_zero] using hp
  | succ m ih =>
    rw [pow_succ' D m,mul_assoc D (D^m) p]
    exact hmul (n+m) _ ih

private theorem prefixes_of_taylor_rows {ι:CJ0.K →+* F} {t:F}
    {T:Finset Msg} {x:Msg → σ → F}
    (B:ℕ → Submodule F (MvPolynomial σ F))
    (step:ℕ → ℕ) (hstep:Monotone step) (D:MvPolynomial σ F)
    (h1: (1:MvPolynomial σ F) ∈ B 0)
    (hmul: ∀ n p,p ∈ B n → D*p ∈ B (n+1))
    (hd: ∀ f ∈ T,aeval (x f) D ≠ 0)
    (rows: ∀ j < k,∃ p ∈ B (step j),∀ f ∈ T,aeval (x f) p =
      aeval (x f) D ^ step j * (Polynomial.taylor t (f.map ι)).coeff j) :
    Prefixes ι t T x (fun l => B (step (l-1))):=by
  intro l _ hk
  let M:=step (l-1)
  choose P hP he using fun j:Fin l => rows j.val (j.isLt.trans_le hk)
  have hm (j:Fin l):step j.val ≤ M:=hstep (Nat.le_sub_one_of_lt j.isLt)
  refine ⟨D^M,?_,fun j => D^(M-step j.val)*P j,?_,?_⟩
  · have h:=pad_power (R:=MvPolynomial σ F) (fun n p => p ∈ B n) D hmul h1 M
    simpa only [mul_one,zero_add] using h
  · intro j
    have h:=pad_power (R:=MvPolynomial σ F) (fun n p => p ∈ B n) D hmul
      (hP j) (M-step j.val)
    simpa only [Nat.add_sub_of_le (hm j)] using h
  · intro f hf
    refine ⟨by rw [map_pow]; exact pow_ne_zero _ (hd f hf),?_⟩
    intro j
    rw [map_mul,map_pow,he j f hf,map_pow,← mul_assoc,← pow_add,
      Nat.sub_add_cancel (hm j)]

end Interpolation

section Proper
variable {F:Type} [Field F]

/-- A single noncommon site pays for the exact length of the shortened
prefix. The site is chosen again after each restriction to a prime. -/
theorem heavy_site {word:Word} {S:Finset Msg}
    (hs: (S:Set Msg) ⊆ close A word) (hm:1 < S.card) :
    ∃ i ∉ common word S,
      (S.card:ℚ) * ((k - (common word S).card:ℕ):ℚ) ≤ rate * (hits word S i).card:=by
  let z:= (common word S).card
  let U:Finset CJ0.Node:=univ \ common word S
  have hz:z < k:=common_lt hs hm
  have ha:0 < A-z:=Nat.sub_pos_of_lt (hz.trans (show k < A by decide))
  have hn:U.card ≤ 262144:=by
    have h:=card_le_card (subset_univ U)
    rw [card_univ,ProximityPrize.Benchmark.IRSProfile.card_index] at h
    exact h
  have hi:S.card * (A-z) ≤ ∑ i ∈ U,(hits word S i).card:=noncommon_incidence hs
  have hu:U.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,sum_empty] at hi
    exact (not_lt_of_ge hi) (Nat.mul_pos (by omega) ha)
  obtain ⟨i,him,hmax⟩:=exists_max_image U (fun j => (hits word S j).card) hu
  refine ⟨i,(mem_sdiff.mp him).2,?_⟩
  have ht:S.card * (A-z) ≤ 262144 * (hits word S i).card:=calc
    _ ≤ ∑ j ∈ U,(hits word S j).card:=hi
    _ ≤ ∑ _j ∈ U,(hits word S i).card:=sum_le_sum hmax
    _ = U.card * (hits word S i).card:=by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ _:=Nat.mul_le_mul_right _ hn
  have pay:S.card * (k-z) * A ≤ 34359738368 * (hits word S i).card:=by
    refine Nat.le_of_mul_le_mul_left ?_ ha
    calc
      _ = (S.card * (A-z)) * ((k-z)*A):=by ring
      _ ≤ (262144 * (hits word S i).card) * (k*(A-z)):=
        Nat.mul_le_mul ht (scalarSlots_bound hz)
      _ = _:=by unfold k; ring
  have hq: (S.card:ℚ) * ((k-z:ℕ):ℚ) * 179633 ≤
      34359738368 * (hits word S i).card:=by exact_mod_cast pay
  change (S.card:ℚ) * ((k-z:ℕ):ℚ) ≤ rate * (hits word S i).card
  unfold rate
  linarith only [hq]

private theorem mixed_box {p:MvPolynomial (Fin 3) F} {b j:ℕ}
    (hp:p ∈ restrictSupport F (box b j)):p ∈ Mixed.Box.space F b j:=by
  intro m hm
  obtain ⟨hd,hw⟩:=hp hm
  exact ⟨hd,(Mixed.Box.coords m).2.trans_le hw⟩

/-- Transfer to point sets without asking for injectivity off the current
family. At index slope 89 even a one-entry prefix fits one slice. -/
theorem proper_tests {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) {x:Msg → Fin 3 → F}
    (hi:Set.InjOn x (T:Set Msg)) (tests:BoxTests word T x 292 89) :
    Mixed.Tests (Mixed.Box.windows F 292 89 (by decide) (by decide)) (T.image x) rate:=by
  intro W hw hm
  let S:=T.filter fun f => x f ∈ W
  have hs:S ⊆ T:=filter_subset _ _
  have he:S.image x = W:=by
    ext y
    constructor
    · intro hy
      obtain ⟨f,hf,rfl⟩:=mem_image.mp hy
      exact (mem_filter.mp hf).2
    · intro hy
      obtain ⟨f,hf,rfl⟩:=mem_image.mp (hw hy)
      exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,hy⟩,rfl⟩
  have hc:W.card = S.card:=by rw [← he,card_image_of_injOn (hi.mono hs)]
  have hsize:1 < S.card:=by rwa [← hc]
  have hclose: (S:Set Msg) ⊆ close A word:=fun _ hf => ht (hs hf)
  obtain ⟨i,hi',hpay⟩:=heavy_site hclose hsize
  obtain ⟨q,hq,hit⟩:=tests S hs hsize i hi'
  let l:=k - (common word S).card
  have hl:0 < l:=Nat.sub_pos_of_lt (common_lt hclose hsize)
  have hq' :q ∈ Mixed.Box.space F (l*292) (l*89):=by
    apply mixed_box
    intro e he'
    obtain ⟨hd,hj⟩:=hq he'
    change e.degree ≤ 1 + 292*(l-3) at hd
    change e 1 + 2*e 2 ≤ 2 + 89*(l-3) at hj
    exact ⟨hd.trans (by omega),hj.trans (by omega)⟩
  have hsub:hits word S i ⊆ S:=filter_subset _ _
  refine ⟨l,q,(hits word S i).image x,hl,hq',?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hy
    exact (mem_filter.mp (hsub hf)).2
  · intro y hy
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hy
    exact (hit f (hsub hf)).mpr (mem_filter.mp hf).2
  · by_contra! h
    apply hi'
    refine mem_filter.mpr ⟨mem_univ _,fun f hf => (hit f hf).mp ?_⟩
    exact h (x f) (mem_filter.mp hf).2
  · rw [hc,card_image_of_injOn (hi.mono (hsub.trans hs))]
    exact hpay

/-- The mixed linear coefficient for the padded companion is
87220 b + (866999/2) j. The principal quotients are computed at
the actual degrees, so we enlarge to the stated caps last. -/
theorem proper_regular_count {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) {x:Msg → Fin 3 → F}
    (hi:Set.InjOn x (T:Set Msg)) {g r:MvPolynomial (Fin 3) F}
    (hg:Prime g) (hz: ∀ f ∈ T,aeval (x f) g = 0)
    {b j:ℕ} (hbox:g ∈ restrictSupport F (box b j))
    (hproper:r ∉ Ideal.span {g}) (hr:r ∈ restrictSupport F (box 6251 1960))
    (hrz: ∀ f ∈ T,aeval (x f) r = 0) (tests:BoxTests word T x 292 89) :
    (T.card:ℚ) ≤ b * (87220 * rate) + j * (866999/2 * rate):=by
  have hon: ∀ y ∈ T.image x,y ∈ zeroLocus F (Ideal.span {g} ⊔ Ideal.span {r}):=by
    intro y hy
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hy
    refine mem_zeroLocus_sup_span_singleton_iff.mpr ⟨?_,hrz f hf⟩
    exact mem_zeroLocus_iff_le_ker_aeval.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (hz f hf)))
  have h:=Mixed.Box.companion (by norm_num [rate]:2 ≤ rate) hg rfl rfl
    hproper (mixed_box hr) hon (proper_tests ht hi tests)
  rw [card_image_of_injOn hi] at h
  obtain ⟨hb,hj⟩:=Mixed.Box.mem.mp (mixed_box hbox)
  calc
    _ ≤ rate * Mixed.Box.mixed g.totalDegree (g.weightedTotalDegree Fin.val:ℕ) 6251 1960 292 89:=h
    _ = (g.totalDegree:ℚ) * (87220 * rate) +
        ((g.weightedTotalDegree Fin.val:ℕ):ℚ) * (866999/2 * rate):=by
      unfold Mixed.Box.mixed
      ring
    _ ≤ _:=add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by norm_num [rate]))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by norm_num [rate]))

end Proper

section Assembly
variable {F:Type} [Field F]

/-- The two types of regular pieces differ only by the presence of a
second proper equation. The bounds concern the defining equations. -/
def RegularPiece (F:Type) [Field F] (word:Word) (v w:ℕ) (proper:Bool)
    (U:Finset Msg) (b j:ℕ):Prop:=
  ∃ (x:Msg → Fin 3 → F) (g:MvPolynomial (Fin 3) F),
    Set.InjOn x (U:Set Msg) ∧ Prime g ∧
    (∀ f ∈ U,aeval (x f) g = 0) ∧ g ∈ restrictSupport F (box b j) ∧
    BoxTests word U x v w ∧
    (proper = true → ∃ r:MvPolynomial (Fin 3) F,
      r ∉ Ideal.span {g} ∧ r ∈ restrictSupport F (box 6251 1960) ∧
      ∀ f ∈ U,aeval (x f) r = 0)

/-- Only singular top-factor marks and factors of order at most one
need this allowance. -/
inductive Exceptional (F:Type) [Field F] (word:Word) (U:Finset Msg) (b:ℕ):Prop
  | value (y:Msg → F) (hi:Set.InjOn y (U:Set Msg)) (g:Polynomial F)
      (hg:g ≠ 0) (hd:g.natDegree ≤ b) (hz: ∀ f ∈ U,g.eval (y f) = 0)
  | plane (x:Msg → Fin 2 → F) (hi:Set.InjOn x (U:Set Msg))
      (g c:MvPolynomial (Fin 2) F) (hb:0 < b) (hp:Prime g)
      (hc:c ∉ Ideal.span {g}) (hd:g.totalDegree ≤ b) (hdc:c.totalDegree ≤ b)
      (hz: ∀ f ∈ U,aeval (x f) g = 0) (chart:OrdinaryChart word U x b g c)
  | singular (φ:MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 3) F)
      (z:MvPolynomial (Fin 3) F) (g:Polynomial (MvPolynomial (Fin 2) F))
      (hg:g ≠ 0) (hprim:g.IsPrimitive) (hp:Prime (layers φ z g 0))
      (hc:layers φ z g 1 ∉ Ideal.span {layers φ z g 0})
      (x:Msg → Fin 3 → F)
      (hi:Set.InjOn (fun f => aeval (x f) (φ (MvPolynomial.X 0))) (U:Set Msg))
      (hz: ∀ f ∈ U,aeval (x f) (layers φ z g 0) = 0)
      (hs: ∀ f ∈ U,aeval (x f) (layers φ z g 1) = 0)
      (hb:0 < b) (hd: (layers φ z g 0).totalDegree ≤ b)
      (hdc: (layers φ z g 1).totalDegree ≤ b-1)
      (hdeg: ∀ i,2 ≤ i → (layers φ z g i).totalDegree ≤ b)
      (charts: ∀ i,1 ≤ i → OrdinaryChart word U x b (layers φ z g i) (layers φ z g (i+1)))

theorem exceptional_count {word:Word} {U:Finset Msg} {b:ℕ}
    (ht: (U:Set Msg) ⊆ close A word) (hb:b ≤ 147) (piece:Exceptional F word U b) :
    (U.card:ℚ) ≤ (b:ℚ) * (147^2 * (2*rate+1)):=by
  have hb' : (b:ℚ) ≤ 147:=by exact_mod_cast hb
  have hr:0 ≤ 2*rate+1:=by linarith [rate_pos]
  have hpos:=Nat.cast_nonneg (α:=ℚ) b
  cases piece with
  | value y hi g hg hd hz =>
    have hu: (U.card:ℚ) ≤ b:=by exact_mod_cast (value_count hi hg hz).trans hd
    exact hu.trans (le_mul_of_one_le_right hpos (by linarith [rate_pos]))
  | plane x hi g c hb0 hp hc hd hdc hz chart =>
    refine (plane_count ht hi hb0 hp hc hd hdc hz chart).trans ?_
    rw [pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hr) hpos
  | singular φ z g hg hprim hp hc x hi hz hs hb0 hd hdc hdeg charts =>
    refine (singular_count hg hprim hp hc ht hi hz hs hb0 hd hdc hdeg charts).trans ?_
    have hle: ((b-1:ℕ):ℚ) ≤ 147:=by
      exact_mod_cast (Nat.sub_le b 1).trans hb
    have hprod:=mul_le_mul hb' hle (Nat.cast_nonneg (b-1)) (by norm_num)
    calc
      _ = (b:ℚ) * ((b * ((b-1:ℕ):ℚ)) * (2*rate+1)):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by norm_num at hprod ⊢; exact hprod) hr) hpos

/-- Covers may overlap. Both budgets are sums of factor bounds. -/
def Covered (T:Finset Msg) (B J:ℕ) (piece:Finset Msg → ℕ → ℕ → Prop):Prop:=
  ∃ (m:ℕ) (sets:Fin m → Finset Msg) (b j:Fin m → ℕ),
    T ⊆ univ.biUnion sets ∧ (∀ i,sets i ⊆ T ∧ piece (sets i) (b i) (j i)) ∧
      (∑ i,b i) ≤ B ∧ (∑ i,j i) ≤ J

theorem covered_bound {T:Finset Msg} {B J:ℕ} {piece:Finset Msg → ℕ → ℕ → Prop}
    (hcov:Covered T B J piece)
    {u r:ℚ} (hu:0 ≤ u) (hr:0 ≤ r)
    (hpart: ∀ U ⊆ T,∀ b j,b ≤ B → piece U b j →
      (U.card:ℚ) ≤ b*u + j*r) :
    (T.card:ℚ) ≤ B*u + J*r:=by
  obtain ⟨m,sets,b,j,hc,hf,hb,hj⟩:=hcov
  have hsum:T.card ≤ ∑ i,(sets i).card:=
    (card_le_card hc).trans card_biUnion_le
  calc
    _ ≤ ∑ i,((sets i).card:ℚ):=by exact_mod_cast hsum
    _ ≤ ∑ i,((b i:ℚ)*u + j i*r):=by
      apply sum_le_sum
      intro i _
      have hbi:b i ≤ ∑ k,b k:=single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact hpart _ (hf i).1 _ _ (hbi.trans hb) (hf i).2
    _ ≤ _:=by
      rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hu)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hr)

private theorem volume_cover {T:Finset Msg} {B J:ℕ} {v w D:ℚ}
    {piece:Finset Msg → ℕ → ℕ → Prop} (hcov:Covered T B J piece)
    (hw:0 ≤ w) (hv:w ≤ v) (hD:0 ≤ D)
    (hpart: ∀ U ⊆ T,∀ b j,piece U b j →
      (U.card:ℚ) ≤ surfaceVolume b j v w * D) :
    (T.card:ℚ) ≤ surfaceVolume B J v w * D:=by
  have hu:0 ≤ w^2/2*D:=by positivity
  have hr:0 ≤ ((4*v-3*w)*w/4)*D:=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) hw) (by norm_num)) hD
  refine (covered_bound hcov hu hr ?_).trans_eq ?_
  · intro U hs b j _ hp
    exact (hpart U hs b j hp).trans_eq (by unfold surfaceVolume; ring)
  · unfold surfaceVolume
    ring

/-- Endpoints for the possible common products. The empty product may
use the first row with an empty cover. -/
def Row (B J v w:ℕ):Prop:=
  (B = 24 ∧ J = 2 ∧ v = 46 ∧ w = 1) ∨
  (B = 22 ∧ J = 3 ∧ v = 42 ∧ w = 3) ∨
  (B = 20 ∧ J = 4 ∧ v = 38 ∧ w = 5) ∨
  (B = 17 ∧ J = 5 ∧ v = 32 ∧ w = 7) ∨
  (B = 11 ∧ J = 6 ∧ v = 20 ∧ w = 9)

theorem row_bound {B J v w:ℕ} (h:Row B J v w) :
    0 < w ∧ w < v ∧ surfaceVolume B J v w ≤ 5411 / 4:=by
  rcases h with h | h | h | h | h <;> rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;>
    norm_num [surfaceVolume]

theorem common_cover_count {word:Word} {T:Finset Msg} (ht: (T:Set Msg) ⊆ close A word)
    {B J v w:ℕ} (h:Row B J v w)
    (hc:Covered T B J (RegularPiece F word v w false)) :
    (T.card:ℚ) ≤ 5411 / 4 * rate^2:=by
  obtain ⟨hw,hv,hvol⟩:=row_bound h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hvol (sq_nonneg rate))
  refine volume_cover hc (Nat.cast_nonneg w) (by exact_mod_cast hv.le) (sq_nonneg rate) ?_
  intro U hs b j hp
  obtain ⟨x,g,hi,hg,hz,hbox,tests,_⟩:=hp
  exact common_regular_count (word:=word) (fun _ hf => ht (hs hf)) hi hg hz hbox hw hv tests

theorem proper_cover_count {word:Word} {T:Finset Msg} (ht: (T:Set Msg) ⊆ close A word)
    (hc:Covered T 147 46 (RegularPiece F word 292 89 true)) :
    (T.card:ℚ) ≤ 32762317 * rate:=by
  refine (covered_bound hc (by norm_num [rate]:0 ≤ 87220 * rate)
    (by norm_num [rate]:0 ≤ 866999/2 * rate) ?_).trans_eq (by norm_num [rate])
  intro U hs b j _ hp
  obtain ⟨x,g,hi,hg,hz,hbox,tests,proper⟩:=hp
  obtain ⟨r,hn,hr,hrz⟩:=proper rfl
  exact proper_regular_count (word:=word) (fun _ hf => ht (hs hf)) hi hg hz hbox
    hn hr hrz tests

theorem exceptional_cover_count {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word)
    (hc:Covered T 147 0 (fun U b _ => Exceptional F word U b)) :
    (T.card:ℚ) ≤ 147^3 * (2*rate + 1):=by
  have hcost:0 ≤ (147:ℚ)^2 * (2*rate + 1):=by norm_num [rate]
  have hsum:=covered_bound hc hcost (le_refl (0:ℚ))
    (fun U hs b _ hb hp => by
      rw [mul_zero,add_zero]
      exact exceptional_count (word:=word) (fun _ hf => ht (hs hf)) hb hp)
  exact hsum.trans_eq (by norm_num [rate])

/-- Round the three prices separately when assembling integer counts. -/
theorem common_cover_card {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) {B J v w:ℕ} (h:Row B J v w)
    (hc:Covered T B J (RegularPiece F word v w false)) :
    T.card ≤ 49493138338935:=by
  have hlt: (T.card:ℚ) < 49493138338936:=
    (common_cover_count ht h hc).trans_lt (by norm_num [rate])
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

theorem proper_cover_card {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word)
    (hc:Covered T 147 46 (RegularPiece F word 292 89 true)) :
    T.card ≤ 6266691757357:=by
  have hlt: (T.card:ℚ) < 6266691757358:=
    (proper_cover_count ht hc).trans_lt (by norm_num [rate])
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

theorem exceptional_cover_card {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word)
    (hc:Covered T 147 0 (fun U b _ => Exceptional F word U b)) :
    T.card ≤ 1215197480464:=by
  have hlt: (T.card:ℚ) < 1215197480465:=
    (exceptional_cover_count ht hc).trans_lt (by norm_num [rate])
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

/-- Geometric input to the scalar bound. No bound on the number of
messages appears in this predicate. -/
def ScalarCover (F:Type) [Field F] (word:Word) (T:Finset Msg):Prop:=
  ∃ (C D E:Finset Msg) (B J v w:ℕ),
    T = C ∪ D ∪ E ∧ Row B J v w ∧
    Covered C B J (RegularPiece F word v w false) ∧
    Covered D 147 46 (RegularPiece F word 292 89 true) ∧
    Covered E 147 0 (fun U b _ => Exceptional F word U b)

/-- The integer prices save one further unit relative to rounding the
combined rational expression. -/
theorem scalar_cover_card {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) (cov:ScalarCover F word T) :
    T.card ≤ 56975027576756:=by
  obtain ⟨C,D,E,B,J,v,w,rfl,hrow,hc,hd,he⟩:=cov
  have hc' : (C:Set Msg) ⊆ close A word:=
    fun _ hf => ht (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hf))))
  have hd' : (D:Set Msg) ⊆ close A word:=
    fun _ hf => ht (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hf))))
  have he' : (E:Set Msg) ⊆ close A word:=fun _ hf => ht (mem_union.mpr (Or.inr hf))
  have hsum:=Nat.add_le_add
    (Nat.add_le_add (common_cover_card hc' hrow hc) (proper_cover_card hd' hd))
    (exceptional_cover_card he' he)
  exact (card_union_le (C ∪ D) E).trans ((Nat.add_le_add (card_union_le C D) le_rfl).trans
    hsum)

theorem scalar_cover_count {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) (cov:ScalarCover F word T) :
    T.card ≤ 56975027576757:=
  (scalar_cover_card ht cov).trans (by decide)

theorem scalar_list_of_covers_bound (F:Type) [Field F]
    (cover: ∀ word:Word,∀ T:Finset Msg,(T:Set Msg) = close A word →
      ScalarCover F word T) :
    CJ0.ScalarList 179633 56975027576757:=by
  intro word
  have hf: (close A word).Finite:=
    ReedSolomon.closePolynomialSet_finite node word (show k ≤ A by decide)
  have he: (hf.toFinset:Set Msg) = close A word:=hf.coe_toFinset
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact scalar_cover_count he.subset (cover word _ he)

/-- The allocation used by Protocol6980 also accepts this cover. -/
theorem scalar_list_of_covers (F:Type) [Field F]
    (cover: ∀ word:Word,∀ T:Finset Msg,(T:Set Msg) = close A word →
      ScalarCover F word T) :
    CJ0.ScalarList 179633 102383026934613:=by
  intro word
  obtain ⟨hf,hc⟩:=scalar_list_of_covers_bound F cover word
  exact ⟨hf,hc.trans (by decide)⟩

end Assembly


section Coefficients
open scoped Pointwise

/-- The imperfect-field realization used before any extension of constants. -/
abbrev physical:Msg →+* CJ0.FX:=algebraMap Msg CJ0.FX
abbrev scalar:CJ0.K →+* CJ0.FX:=physical.comp Polynomial.C
abbrev centre:CJ0.FX:=physical Polynomial.X

theorem physical_injective:Function.Injective physical:=
  IsFractionRing.injective Msg CJ0.FX

theorem away_nodes (i:CJ0.Node):scalar (node i) ≠ centre:=by
  intro h
  exact Polynomial.X_sub_C_ne_zero (node i) (sub_eq_zero.mpr (physical_injective h.symm))

def jetPoint (d:ℕ) (f:Msg) (i:Fin d):CJ0.FX:=
  physical (Polynomial.hasseDeriv i.val f)

theorem jetPoint_injective {d:ℕ} (hd:0 < d):Function.Injective (jetPoint d):=by
  intro f g he
  apply physical_injective
  simpa only [jetPoint,Polynomial.hasseDeriv_zero'] using congrFun he ⟨0,hd⟩

theorem physical_taylor (f:Msg) (i:ℕ) :
    (Polynomial.taylor centre (f.map scalar)).coeff i =
      physical (Polynomial.hasseDeriv i f):=by
  rw [Polynomial.taylor_coeff,Polynomial.hasseDeriv_map,Polynomial.eval_map]
  simpa only [scalar,centre,Polynomial.eval₂_C_X] using
    (Polynomial.hom_eval₂ (Polynomial.hasseDeriv i f) Polynomial.C physical Polynomial.X).symm


/-- Clear a common denominator across any prefix. The exponent of a later
jet need not strictly increase. In particular, x, y, z can all use zero. -/
theorem prefixes_of_rows {d:ℕ} {T:Finset Msg}
    (B:ℕ → Submodule CJ0.FX (MvPolynomial (Fin d) CJ0.FX))
    (step:ℕ → ℕ) (hstep:Monotone step)
    (D:MvPolynomial (Fin d) CJ0.FX)
    (h1: (1:MvPolynomial (Fin d) CJ0.FX) ∈ B 0)
    (hmul: ∀ n p,p ∈ B n → D*p ∈ B (n+1))
    (hd: ∀ f ∈ T,aeval (jetPoint d f) D ≠ 0)
    (rows: ∀ j < k,∃ p ∈ B (step j),∀ f ∈ T,aeval (jetPoint d f) p =
      aeval (jetPoint d f) D ^ step j * physical (Polynomial.hasseDeriv j f)) :
    Prefixes scalar centre T (jetPoint d) (fun l => B (step (l-1))):=by
  refine prefixes_of_taylor_rows (ι:=scalar) (t:=centre) (x:=jetPoint d)
    (T:=T) B step hstep D h1 hmul hd ?_
  intro j hj
  obtain ⟨p,hp,hval⟩:=rows j hj
  refine ⟨p,hp,fun f hf => ?_⟩
  exact (hval f hf).trans (congrArg (fun a:CJ0.FX => aeval (jetPoint d f) D ^ step j * a)
    (physical_taylor f j).symm)

/-- A single increment is enough for each multiplication by the squared
separant D. The other inputs here are individual numerator identities. -/
theorem physical_box_prefixes {T:Finset Msg} {v w:ℕ}
    {D:MvPolynomial (Fin 3) CJ0.FX}
    (hD:D ∈ restrictSupport CJ0.FX (box v w))
    (hd: ∀ f ∈ T,aeval (jetPoint 3 f) D ≠ 0)
    (rows: ∀ j < k,∃ p ∈ restrictSupport CJ0.FX (box (1+v*(j-2)) (2+w*(j-2))),
      ∀ f ∈ T,aeval (jetPoint 3 f) p =
        aeval (jetPoint 3 f) D ^ (j-2) * physical (Polynomial.hasseDeriv j f)) :
    Prefixes scalar centre T (jetPoint 3) (fun l =>
      restrictSupport CJ0.FX (box (1+v*(l-3)) (2+w*(l-3)))):=by
  let B (n:ℕ):=restrictSupport CJ0.FX (box (1+v*n) (2+w*n))
  have h1: (1:MvPolynomial (Fin 3) CJ0.FX) ∈ B 0:=by
    intro e he
    have hz:e = 0:=by simpa [MvPolynomial.support_one] using he
    simp [hz,box]
  have hm (n:ℕ) (p:MvPolynomial (Fin 3) CJ0.FX) (hp:p ∈ B n):D*p ∈ B (n+1):=by
    intro e he
    obtain ⟨u,hu,t,ht,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul D p he)
    have h:=box_add (hD hu) (hp ht)
    rw [show v+(1+v*n) = 1+v*(n+1) by ring,show w+(2+w*n) = 2+w*(n+1) by ring] at h
    exact h
  have h:=prefixes_of_rows B (fun j => j-2) (fun _ _ hj => Nat.sub_le_sub_right hj 2)
    D h1 hm hd rows
  simpa only [B,Nat.sub_sub] using h

theorem physical_ordinary_prefixes {d:ℕ} {T:Finset Msg} {b:ℕ}
    {D:MvPolynomial (Fin d) CJ0.FX} (hD:D.totalDegree ≤ 2*b)
    (hd: ∀ f ∈ T,aeval (jetPoint d f) D ≠ 0)
    (rows: ∀ j < k,∃ p:MvPolynomial (Fin d) CJ0.FX,p.totalDegree ≤ 2*b*(j+1) ∧
      ∀ f ∈ T,aeval (jetPoint d f) p =
        aeval (jetPoint d f) D ^ j * physical (Polynomial.hasseDeriv j f)) :
    Prefixes scalar centre T (jetPoint d) (fun l => restrictTotalDegree (Fin d) CJ0.FX (2*b*l)):=by
  let B (n:ℕ):=restrictTotalDegree (Fin d) CJ0.FX (2*b*(n+1))
  have h1: (1:MvPolynomial (Fin d) CJ0.FX) ∈ B 0:=
    (mem_restrictTotalDegree _ _ _).mpr (by simp)
  have hm (n:ℕ) (p:MvPolynomial (Fin d) CJ0.FX) (hp:p ∈ B n):D*p ∈ B (n+1):=by
    apply (mem_restrictTotalDegree _ _ _).mpr
    have hdeg:p.totalDegree ≤ 2*b*(n+1):= (mem_restrictTotalDegree _ _ _).mp hp
    exact (totalDegree_mul D p).trans ((Nat.add_le_add hD hdeg).trans_eq (by ring))
  have h:=prefixes_of_rows B id monotone_id D h1 hm hd (fun j hj => by
    obtain ⟨p,hp,he⟩:=rows j hj
    exact ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp,he⟩)
  intro l hl hk
  simpa only [id,B,Nat.sub_add_cancel hl] using h l hl hk

theorem ordinary_chart_of_physical {d:ℕ} {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) {b:ℕ} {g c:MvPolynomial (Fin d) CJ0.FX}
    (prefixes: ∀ U ⊆ T,
      (∀ f ∈ U,aeval (jetPoint d f) g = 0 ∧ aeval (jetPoint d f) c ≠ 0) →
      Prefixes scalar centre U (jetPoint d) (fun l => restrictTotalDegree (Fin d) CJ0.FX (2*b*l))) :
    OrdinaryChart word T (jetPoint d) b g c:=by
  intro U hu hreg
  exact ordinaryTests_of_prefix away_nodes (word:=word) (T:=U)
    (fun _ hf => ht (hu hf)) (prefixes U hu hreg)

theorem physical_piece {word:Word} {T:Finset Msg}
    (ht: (T:Set Msg) ⊆ close A word) {g:MvPolynomial (Fin 3) CJ0.FX}
    (hp:Prime g) (hz: ∀ f ∈ T,aeval (jetPoint 3 f) g = 0)
    {b j v w:ℕ} (hbox:g ∈ restrictSupport CJ0.FX (box b j))
    (hpre:Prefixes scalar centre T (jetPoint 3) (fun l =>
      restrictSupport CJ0.FX (box (1 + v*(l-3)) (2 + w*(l-3)))))
    {proper:Bool} (hr:proper = true → ∃ r:MvPolynomial (Fin 3) CJ0.FX,
      r ∉ Ideal.span {g} ∧ r ∈ restrictSupport CJ0.FX (box 6251 1960) ∧
      ∀ f ∈ T,aeval (jetPoint 3 f) r = 0) :
    RegularPiece CJ0.FX word v w proper T b j:=
  ⟨jetPoint 3,g,(jetPoint_injective (by decide:0 < 3)).injOn,hp,hz,hbox,
    boxTests_of_prefix away_nodes ht hpre,hr⟩

end Coefficients

section Separant
variable {F:Type} [Field F]

/-- In any polynomial presentation of the top variable, the first Hasse
layer is proper below the characteristic. No perfection assumption. -/
theorem first_layer_proper
    (φ:MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 3) F)
    (z:MvPolynomial (Fin 3) F)
    (e:Polynomial (MvPolynomial (Fin 2) F) ≃+* MvPolynomial (Fin 3) F)
    (he: ∀ q,e q = (q.map φ.toRingHom).eval z)
    {g:Polynomial (MvPolynomial (Fin 2) F)} (hd:0 < g.natDegree)
    (hc: (g.natDegree:F) ≠ 0) :
    layers φ z g 1 ∉ Ideal.span {layers φ z g 0}:=by
  have hn:g ≠ 0:=fun h => by simp [h] at hd
  have hcast: (g.natDegree:MvPolynomial (Fin 2) F) ≠ 0:=by
    rw [← map_natCast (MvPolynomial.C:F →+* MvPolynomial (Fin 2) F)]
    exact fun h => hc ((MvPolynomial.C_injective (Fin 2) F)
      (h.trans (map_zero (MvPolynomial.C:F →+* MvPolynomial (Fin 2) F)).symm))
  have hder:g.derivative ≠ 0:=by
    intro h
    have hcoeff:=congrArg (fun q:Polynomial (MvPolynomial (Fin 2) F) =>
      q.coeff (g.natDegree - 1)) h
    rw [Polynomial.coeff_derivative,← Nat.cast_add_one,
      Nat.sub_add_cancel (Nat.succ_le_of_lt hd),Polynomial.coeff_natDegree,
      Polynomial.coeff_zero] at hcoeff
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hn) hcast hcoeff
  have h0:layers φ z g 0 = e g:=by rw [he,layers,Polynomial.taylor_coeff_zero]
  have h1:layers φ z g 1 = e g.derivative:=by
    rw [he,layers,Polynomial.taylor_coeff,Polynomial.hasseDeriv_one',Polynomial.derivative_map]
  intro h
  rw [h0,h1,Ideal.mem_span_singleton,map_dvd_iff] at h
  exact (not_le_of_gt (Polynomial.natDegree_derivative_lt hd.ne'))
    (Polynomial.natDegree_le_of_dvd h hder)

/-- The derivative of the predecessor is the first surviving coefficient
times its order. This explains the regular open used in singular_curve. -/
theorem predecessor_derivative (g:Polynomial (MvPolynomial (Fin 2) F)) (j:ℕ) :
    Polynomial.derivative (Polynomial.hasseDeriv j g) =
      Polynomial.C ((j+1:ℕ):MvPolynomial (Fin 2) F) * Polynomial.hasseDeriv (j+1) g:=by
  have h:=LinearMap.congr_fun
    (Polynomial.hasseDeriv_comp (R:=MvPolynomial (Fin 2) F) 1 j) g
  simpa [Polynomial.hasseDeriv_one',Nat.choose_one_right,nsmul_eq_mul,
    Polynomial.C_eq_natCast,Nat.add_comm,add_mul] using h

end Separant


end
end Koala6980.Part11
