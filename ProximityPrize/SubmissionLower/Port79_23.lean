import ProximityPrize.SubmissionLower.Contact99
import ProximityPrize.SubmissionLower.Jet4_Bezout5D
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure

/-!
Length-weighted filtered images for the low window of Koala 6979.

All ranks are taken over the ground field. In particular, a minimal prime
is counted before extending the ground field. The only imported intersection
theory used here is the local length API for arbitrary commutative rings.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

namespace Koala6979.Part23
noncomputable section

open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight cycleLength_step
  cycleLength_eq_zero_of_not_le cycleLength_self exists_prime_colon)
open Module (finrank)

variable {k R:Type*} [Field k] [CommRing R] [Algebra k R]

/-- Image of a slice in the coordinate ring. -/
def imageSlice (I:Ideal R) (V:Submodule k R):Submodule k (R ⧸ I):=
  V.map (Ideal.Quotient.mkₐ k I).toLinearMap

instance (I:Ideal R) (V:Submodule k R) [Module.Finite k V] :
    Module.Finite k (imageSlice I V):=by
  unfold imageSlice
  infer_instance

def sliceRank (I:Ideal R) (V:Submodule k R):ℕ:=
  finrank k (imageSlice I V)

theorem sliceRank_mono (I:Ideal R) {U V:Submodule k R} [Module.Finite k V]
    (h:U ≤ V):sliceRank I U ≤ sliceRank I V:=by
  have hs:imageSlice I U ≤ imageSlice I V:=by
    unfold imageSlice
    exact Submodule.map_mono h
  exact Submodule.finrank_mono hs

/-- A colon step on two possibly different slices. The second conclusion
gives exact subtraction if every kernel class has a lift in the source
slice. Only the inequality is needed for the prime filtration. -/
theorem slice_step (I:Ideal R) (g:R) (U V:Submodule k R)
    [Module.Finite k U] [Module.Finite k V] (hmul: ∀ x ∈ U,g * x ∈ V) :
    sliceRank (I ⊔ Ideal.span {g}) V + sliceRank (I.colon {g}) U ≤ sliceRank I V ∧
    ((∀ x ∈ V,x ∈ I ⊔ Ideal.span {g} → ∃ y ∈ U,x - g * y ∈ I) →
      sliceRank (I ⊔ Ideal.span {g}) V + sliceRank (I.colon {g}) U = sliceRank I V):=by
  let J:=I ⊔ Ideal.span {g}
  let A:=I.colon {g}
  let q:=Ideal.Quotient.factorₐ k (show I ≤ J from le_sup_left)
  let cut:imageSlice I V →ₗ[k] imageSlice J V:=
    (q.toLinearMap.domRestrict _).codRestrict _ fun z => by
      obtain ⟨x,hx,he⟩:=z.property
      change q z.val ∈ _
      rw [← he]
      exact ⟨x,hx,rfl⟩
  have onto:Function.Surjective cut:=by
    intro z
    obtain ⟨x,hx,he⟩:=z.property
    exact ⟨⟨Ideal.Quotient.mk I x,x,hx,rfl⟩,Subtype.ext he⟩
  let m:= (Ideal.Quotient.mkₐ k I).toLinearMap.comp (LinearMap.mulLeft k g)
  have hz (x:R):m x = 0 ↔ x ∈ A:=by
    change Ideal.Quotient.mk I (g * x) = 0 ↔ x ∈ I.colon {g}
    rw [Ideal.Quotient.eq_zero_iff_mem,Submodule.mem_colon_singleton,
      smul_eq_mul,mul_comm]
  let mul: (R ⧸ A) →ₗ[k] (R ⧸ I):=
    (A.restrictScalars k).liftQ m fun x hx => LinearMap.mem_ker.mpr ((hz x).mpr hx)
  have hinj:Function.Injective mul:=by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro z h
    obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hz x).mp (LinearMap.mem_ker.mp h))
  let emb:imageSlice A U →ₗ[k] imageSlice I V:=
    (mul.domRestrict _).codRestrict _ fun z => by
      obtain ⟨x,hx,he⟩:=z.property
      change mul z.val ∈ _
      rw [← he]
      exact ⟨g * x,hmul x hx,rfl⟩
  have einj:Function.Injective emb:=
    fun _ _ he => Subtype.ext (hinj (congrArg Subtype.val he))
  have sub:LinearMap.range emb ≤ LinearMap.ker cut:=by
    rintro _ ⟨z,rfl⟩
    obtain ⟨x,_,he⟩:=z.property
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change q (mul z.val) = 0
    rw [← he]
    change Ideal.Quotient.mk J (g * x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_right (Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self g)))
  have rank:=cut.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at rank
  have erank:=LinearMap.finrank_range_of_inj einj
  constructor
  · exact (Nat.add_le_add_left (erank.symm.le.trans (Submodule.finrank_mono sub))
      (finrank k (imageSlice J V))).trans rank.le
  · intro hex
    have eq:LinearMap.range emb = LinearMap.ker cut:=by
      refine le_antisymm sub ?_
      intro z h
      obtain ⟨x,hx,he⟩:=z.property
      have hq:q z.val = 0:=congrArg Subtype.val (LinearMap.mem_ker.mp h)
      rw [← he] at hq
      change Ideal.Quotient.mk J x = 0 at hq
      have hxJ:x ∈ J:=Ideal.Quotient.eq_zero_iff_mem.mp hq
      obtain ⟨y,hy,hxy⟩:=hex x hx hxJ
      refine ⟨⟨Ideal.Quotient.mk A y,y,hy,rfl⟩,Subtype.ext ?_⟩
      change Ideal.Quotient.mk I (g * y) = z.val
      rw [← he]
      have e:=Ideal.Quotient.eq_zero_iff_mem.mpr hxy
      rw [map_sub,sub_eq_zero] at e
      exact e.symm
    rw [← eq,erank] at rank
    exact rank

/-- A degree filtration, stated using the precise translation
property needed for lifting cyclic generators. -/
structure Slices (k R:Type*) [Field k] [CommRing R] [Algebra k R] where
  space:ℕ → Submodule k R
  finite: ∀ n,Module.Finite k (space n)
  mono:Monotone space
  shift: ∀ g:R,∃ c:ℕ,∀ n,∀ x ∈ space n,g * x ∈ space (n + c)

attribute [instance] Slices.finite

def H (F:Slices k R) (I:Ideal R) (n:ℕ):ℕ:=sliceRank I (F.space n)

theorem H_mono (F:Slices k R) (I:Ideal R):Monotone (H F I):=
  fun _ _ h => sliceRank_mono I (F.mono h)

theorem H_step (F:Slices k R) (I:Ideal R) (g:R) {c:ℕ}
    (h: ∀ n,∀ x ∈ F.space n,g * x ∈ F.space (n + c)) (n:ℕ) :
    H F (I ⊔ Ideal.span {g}) (n + c) + H F (I.colon {g}) n ≤ H F I (n + c):=
  (slice_step I g _ _ (h n)).1

section Filtration
variable [IsNoetherianRing R]

/-- Simultaneous lower bound, with a *single* shift independent of n. The
chosen set may omit components outside the open of interest. -/
theorem prime_filtration (F:Slices k R) (J:Ideal R) (T:Finset (Ideal R))
    (hT: ∀ P ∈ T,J.IsMinimalPrime P) :
    (∀ P (hp:J.IsMinimalPrime P),@cycleLength R _ J P hp.isPrime ≠ ⊤) ∧
    ∃ c:ℕ,∀ n,(∑ P ∈ T,cycleWeight J P * H F P n) ≤ H F J (n + c):=by
  classical
  suffices aux: ∀ I:Ideal R,J ≤ I →
      (∀ P (hp:J.IsMinimalPrime P),@cycleLength R _ I P hp.isPrime ≠ ⊤) ∧
      ∃ c:ℕ,∀ n,(∑ P ∈ T,cycleWeight I P * H F P n) ≤ H F I (n + c) from
    aux J le_rfl
  intro I
  induction I using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
  | h I ih =>
    intro hJI
    by_cases ht:I = ⊤
    · subst I
      have hz (P:Ideal R) (hp:P.IsPrime): @cycleLength R _ ⊤ P hp = 0:=
        @cycleLength_eq_zero_of_not_le R _ ⊤ P hp (by simpa using hp.ne_top)
      refine ⟨fun P hp => by simp [hz P hp.isPrime],0,fun n => ?_⟩
      have he: (∑ P ∈ T,cycleWeight ⊤ P * H F P n) = 0:=by
        apply Finset.sum_eq_zero
        intro P hP
        have h:= (hT P hP).isPrime
        simp [cycleWeight,h,hz P h]
      rw [he]
      exact Nat.zero_le _
    obtain ⟨g,hg,hpA⟩:=exists_prime_colon I ht
    let A:=I.colon {g}
    let B:=I ⊔ Ideal.span {g}
    have hIA:I ≤ A:=Ideal.le_colon
    have hIB:I < B:=lt_of_le_not_ge le_sup_left
      (fun he => hg (he (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))))
    obtain ⟨hfin,b,hb⟩:=ih B hIB (hJI.trans hIB.le)
    have step (P:Ideal R) (hp:J.IsMinimalPrime P) :
        @cycleLength R _ I P hp.isPrime =
          @cycleLength R _ A P hp.isPrime + @cycleLength R _ B P hp.isPrime:=
      @cycleLength_step R _ I P hp.isPrime g
    have term (P:Ideal R) (hp:J.IsMinimalPrime P) :
        @cycleLength R _ A P hp.isPrime = if P = A then 1 else 0:=by
      split_ifs with he
      · subst P
        exact @cycleLength_self R _ A hp.isPrime
      · exact @cycleLength_eq_zero_of_not_le R _ A P hp.isPrime
          (fun hAP => he (le_antisymm (hp.2 ⟨hpA,hJI.trans hIA⟩ hAP) hAP))
    have finA (P:Ideal R) (hp:J.IsMinimalPrime P) :
        @cycleLength R _ A P hp.isPrime ≠ ⊤ :=by
      rw [term P hp]
      split_ifs <;> simp
    have weight (P:Ideal R) (hP:P ∈ T) :
        cycleWeight I P = cycleWeight B P + (if P = A then 1 else 0):=by
      have hp:=hT P hP
      simp only [cycleWeight,dite_eq_left hp.isPrime]
      rw [step P hp,ENat.toNat_add (finA P hp) (hfin P hp),term P hp]
      split_ifs <;> simp [add_comm]
    obtain ⟨a,ha⟩:=F.shift g
    refine ⟨fun P hp => ?_,b + a,fun n => ?_⟩
    · rw [step P hp]
      exact WithTop.add_ne_top.mpr ⟨finA P hp,hfin P hp⟩
    · rw [← Nat.add_assoc]
      calc
        _ = (∑ P ∈ T,cycleWeight B P * H F P n) +
            (if A ∈ T then H F A n else 0):=by
          rw [← Finset.sum_ite_eq' T A (fun P => H F P n),← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun P hP => ?_
          rw [weight P hP,add_mul,ite_mul,one_mul,zero_mul]
        _ ≤ H F B (n + b + a) + H F A (n + b):=by
          refine Nat.add_le_add ((hb n).trans (H_mono F B (by omega))) ?_
          split_ifs
          · exact H_mono F A (by omega)
          · exact Nat.zero_le _
        _ ≤ _:=H_step F I g ha (n + b)
end Filtration


/-! A shifted polynomial minorant absorbs the fixed costs of lifting
generators. The supremum is taken only after all finite-slice comparisons.
See also `upper_of_subsequence` below. -/

/-- Lower coefficient in dimension d, with factorial normalization. -/
def Lower (F:Slices k R) (I:Ideal R) (d:ℕ) (a:ℝ):Prop:=
  0 ≤ a ∧ ∃ c:ℕ,∀ n:ℕ,
    a * (n:ℝ) ^ d ≤ (d.factorial:ℝ) * H F I (n + c)

/-- The upper-bound form also records boundedness. -/
def Upper (F:Slices k R) (I:Ideal R) (d:ℕ) (b:ℝ):Prop:=
  ∀ a,Lower F I d a → a ≤ b

def delta (F:Slices k R) (I:Ideal R) (d:ℕ):ℝ:=
  sSup {a:ℝ | Lower F I d a}

theorem lower_zero (F:Slices k R) (I:Ideal R) (d:ℕ):Lower F I d 0:=
  ⟨le_rfl,0,fun _ => by rw [zero_mul]; positivity⟩

theorem Upper.delta_le {F:Slices k R} {I:Ideal R} {d:ℕ} {b:ℝ}
    (h:Upper F I d b):delta F I d ≤ b:=by
  unfold delta
  exact csSup_le ⟨0,lower_zero F I d⟩ fun a ha => h a ha

theorem Upper.at_delta {F:Slices k R} {I:Ideal R} {d:ℕ} {b:ℝ}
    (h:Upper F I d b):Upper F I d (delta F I d):=by
  intro a ha
  unfold delta
  exact le_csSup ⟨b,fun x hx => h x hx⟩ ha

theorem Upper.delta_nonneg {F:Slices k R} {I:Ideal R} {d:ℕ} {b:ℝ}
    (h:Upper F I d b):0 ≤ delta F I d:=
  h.at_delta 0 (lower_zero F I d)

theorem filtration_lower [IsNoetherianRing R] (F:Slices k R)
    (J:Ideal R) (T:Finset (Ideal R)) (hT: ∀ P ∈ T,J.IsMinimalPrime P)
    (d:ℕ) (a:Ideal R → ℝ) (ha: ∀ P,Lower F P d (a P)) :
    Lower F J d (∑ P ∈ T,(cycleWeight J P:ℝ) * a P):=by
  classical
  obtain ⟨s,hs⟩:= (prime_filtration F J T hT).2
  choose t ht using fun P => (ha P).2
  let b:=T.sup t
  refine ⟨Finset.sum_nonneg fun P _ => mul_nonneg (Nat.cast_nonneg _) (ha P).1,
    b + s,fun n => ?_⟩
  rw [← Nat.add_assoc,Finset.sum_mul]
  calc
    _ ≤ ∑ P ∈ T,(d.factorial:ℝ) * ((cycleWeight J P:ℝ) * H F P (n + b)):=by
      refine Finset.sum_le_sum fun P hP => ?_
      have htb:t P ≤ b:=Finset.le_sup (f:=t) hP
      have h1: (H F P (n + t P):ℝ) ≤ H F P (n + b):=by
        exact_mod_cast H_mono F P (Nat.add_le_add_left htb n)
      rw [mul_assoc,mul_left_comm (d.factorial:ℝ)]
      exact mul_le_mul_of_nonneg_left ((ht P n).trans
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    _ ≤ _:=by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact_mod_cast hs (n + b)

/-- Pass to a finite sum of independent suprema. No uniform convergence
or existence of Hilbert polynomials for the filtration is required. -/
private theorem sum_delta (F:Slices k R) (d:ℕ) (w:Ideal R → ℕ)
    (T:Finset (Ideal R)) (b:ℝ)
    (h: ∀ a:Ideal R → ℝ,(∀ P,Lower F P d (a P)) →
      ∑ P ∈ T,(w P:ℝ) * a P ≤ b) :
    ∑ P ∈ T,(w P:ℝ) * delta F P d ≤ b:=by
  classical
  induction T using Finset.induction_on generalizing b with
  | empty => simpa only [Finset.sum_empty] using h (fun _ => 0) (fun P => lower_zero F P d)
  | @insert P T hP ih =>
    rw [Finset.sum_insert hP]
    let y:= ∑ Q ∈ T,(w Q:ℝ) * delta F Q d
    have step (x:ℝ) (hx:Lower F P d x): (w P:ℝ) * x + y ≤ b:=by
      rw [add_comm,← le_sub_iff_add_le]
      apply ih
      intro a ha
      let u:=fun Q => if Q = P then x else a Q
      have hu (Q):Lower F Q d (u Q):=by
        by_cases he:Q = P
        · subst Q
          simpa [u] using hx
        · simpa [u,he] using ha Q
      have ht:=h u hu
      rw [Finset.sum_insert hP,show u P = x by simp [u]] at ht
      have heq: (∑ Q ∈ T,(w Q:ℝ) * u Q) = ∑ Q ∈ T,(w Q:ℝ) * a Q:=by
        refine Finset.sum_congr rfl fun Q hQ => ?_
        have hne:Q ≠ P:=fun e => hP (e ▸ hQ)
        simp [u,hne]
      rw [heq,add_comm] at ht
      exact le_sub_iff_add_le.mpr ht
    by_cases hw:w P = 0
    · simpa only [hw,Nat.cast_zero,zero_mul,y] using step 0 (lower_zero F P d)
    · have hw' : (0:ℝ) < w P:=by exact_mod_cast Nat.pos_of_ne_zero hw
      have hu:Upper F P d ((b - y) / w P):=by
        intro x hx
        rw [le_div_iff₀ hw',le_sub_iff_add_le,mul_comm]
        exact step x hx
      have hle:= (le_div_iff₀ hw').mp hu.delta_le
      rw [mul_comm,le_sub_iff_add_le] at hle
      exact hle

/-- Localized length times filtered size, on any selection of minimal
primes. This also applies to the kernel of restriction to a proper open. -/
theorem prime_budget [IsNoetherianRing R] (F:Slices k R)
    (J:Ideal R) (T:Finset (Ideal R)) (hT: ∀ P ∈ T,J.IsMinimalPrime P)
    {d:ℕ} {b:ℝ} (h:Upper F J d b) :
    ∑ P ∈ T,(cycleWeight J P:ℝ) * delta F P d ≤ b:=
  sum_delta F d (cycleWeight J) T b fun a ha => h _ (filtration_lower F J T hT d a ha)


/-! Powers of regular equations. -/

def RegularMod (I:Ideal R) (g:R):Prop:=
  ∀ x,g * x ∈ I → x ∈ I

theorem RegularMod.of_prime {I:Ideal R} {g:R} (hp:I.IsPrime) (hg:g ∉ I) :
    RegularMod I g:=
  fun _ h => (hp.mem_or_mem h).resolve_left hg

theorem RegularMod.colon_eq {I:Ideal R} {g:R} (h:RegularMod I g) :
    I.colon {g} = I:=by
  refine le_antisymm ?_ Ideal.le_colon
  intro x hx
  rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm] at hx
  exact h x hx

theorem RegularMod.pow {I:Ideal R} {g:R} (h:RegularMod I g) (m:ℕ) :
    RegularMod I (g ^ m):=by
  induction m with
  | zero => intro x hx; simpa using hx
  | succ m ih =>
    intro x hx
    rw [pow_succ,mul_assoc] at hx
    exact h x (ih _ hx)

theorem RegularMod.pow_colon {I:Ideal R} {g:R} (h:RegularMod I g) (m:ℕ) :
    (I ⊔ Ideal.span {g ^ (m + 1)}).colon {g} = I ⊔ Ideal.span {g ^ m}:=by
  ext x
  rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm x]
  constructor
  · intro hx
    obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hx
    obtain ⟨r,rfl⟩:=Ideal.mem_span_singleton.mp hv
    have e:g * (x - g ^ m * r) = u:=by
      rw [mul_sub,← mul_assoc,← pow_succ',← he,add_sub_cancel_right]
    refine Submodule.mem_sup.mpr ⟨x - g ^ m * r,h _ ?_,g ^ m * r,
      Ideal.mem_span_singleton.mpr ⟨r,rfl⟩,sub_add_cancel _ _⟩
    rw [e]
    exact hu
  · intro hx
    obtain ⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hx
    obtain ⟨r,rfl⟩:=Ideal.mem_span_singleton.mp hv
    exact Submodule.mem_sup.mpr ⟨g * u,I.mul_mem_left _ hu,g ^ (m + 1) * r,
      Ideal.mem_span_singleton.mpr ⟨r,rfl⟩,by rw [mul_add,pow_succ',mul_assoc]⟩

private theorem pow_sup (I:Ideal R) (g:R) (m:ℕ) :
    I ⊔ Ideal.span {g ^ (m + 1)} ⊔ Ideal.span {g} = I ⊔ Ideal.span {g}:=by
  rw [sup_assoc,sup_eq_right.mpr
    (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self g (Nat.succ_ne_zero m)))]

/-- The m successive copies of the unpowered quotient appear within the
enlarged slice. This works with a base ideal already containing other
equations, hence can be iterated in several slots. -/
theorem power_copies {I:Ideal R} {g:R} (h:RegularMod I g)
    (V:ℕ → Submodule k R) [∀ i,Module.Finite k (V i)] (hv:Monotone V)
    (hmul: ∀ i,∀ x ∈ V i,g * x ∈ V (i + 1)) (m:ℕ) :
    m * sliceRank (I ⊔ Ideal.span {g}) (V 0) ≤
      sliceRank (I ⊔ Ideal.span {g ^ m}) (V m):=by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs:= (slice_step (I ⊔ Ideal.span {g ^ (m + 1)}) g _ _ (hmul m)).1
    rw [pow_sup,h.pow_colon] at hs
    rw [Nat.succ_mul,Nat.add_comm]
    exact (Nat.add_le_add (sliceRank_mono (I ⊔ Ideal.span {g})
      (hv (Nat.zero_le (m + 1)))) ih).trans hs

theorem power_lower {F:Slices k R} {I:Ideal R} {g:R}
    (h:RegularMod I g) (m:ℕ) {d:ℕ} {a:ℝ}
    (ha:Lower F (I ⊔ Ideal.span {g}) d a) :
    Lower F (I ⊔ Ideal.span {g ^ m}) d ((m:ℝ) * a):=by
  obtain ⟨ha0,b,hb⟩:=ha
  obtain ⟨r,hr⟩:=F.shift g
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ha0,b + m * r,fun n => ?_⟩
  let V:ℕ → Submodule k R:=fun i => F.space (n + b + i * r)
  have hv:Monotone V:=fun i j hij =>
    F.mono (Nat.add_le_add_left (Nat.mul_le_mul_right r hij) _)
  have hm (i:ℕ): ∀ x ∈ V i,g * x ∈ V (i + 1):=by
    simpa only [V,Nat.add_mul,one_mul,Nat.add_assoc] using hr (n + b + i * r)
  have copies:m * H F (I ⊔ Ideal.span {g}) (n + b) ≤
      H F (I ⊔ Ideal.span {g ^ m}) (n + (b + m * r)):=by
    simpa only [V,H,zero_mul,add_zero,Nat.add_assoc] using power_copies h V hv hm m
  rw [mul_assoc]
  calc
    _ ≤ (m:ℝ) * ((d.factorial:ℝ) * H F (I ⊔ Ideal.span {g}) (n + b)):=
      mul_le_mul_of_nonneg_left (hb n) (Nat.cast_nonneg _)
    _ ≤ _:=by
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact_mod_cast copies

/-! Discrete integration of the proper-cut inequality, valid also for
dimension zero on the child. -/

private theorem power_difference (n c d:ℕ) :
    n ^ (d + 1) ≤ (n - c) ^ (d + 1) + (d + 1) * c * n ^ d:=by
  induction d with
  | zero => simp only [zero_add,pow_one,one_mul,pow_zero,mul_one]; omega
  | succ d ih =>
    calc
      n ^ (d + 1 + 1) = n ^ (d + 1) * n:=pow_succ _ _
      _ ≤ ((n - c) ^ (d + 1) + (d + 1) * c * n ^ d) * n:=
        Nat.mul_le_mul_right _ ih
      _ = (n - c) ^ (d + 1) * n + (d + 1) * c * n ^ (d + 1):=by
        rw [Nat.add_mul,pow_succ n d,Nat.mul_assoc ((d + 1) * c)]
      _ ≤ ((n - c) ^ (d + 1) * (n - c) + n ^ (d + 1) * c) +
          (d + 1) * c * n ^ (d + 1):=by
        apply Nat.add_le_add_right
        calc
          _ ≤ (n - c) ^ (d + 1) * (n - c + c):=
            Nat.mul_le_mul_left _ (by omega)
          _ ≤ _:=by
            rw [Nat.mul_add]
            exact Nat.add_le_add_left
              (Nat.mul_le_mul_right c (Nat.pow_le_pow_left (Nat.sub_le n c) _)) _
      _ = _:=by rw [pow_succ (n - c) (d + 1)]; ring

theorem integrate_cut {F:Slices k R} {I:Ideal R} {g:R}
    (h:RegularMod I g) {c:ℕ} (hc:0 < c)
    (hcost: ∀ n,∀ x ∈ F.space n,g * x ∈ F.space (n + c))
    {d:ℕ} {a:ℝ} (ha:Lower F (I ⊔ Ideal.span {g}) d a) :
    Lower F I (d + 1) (a / c):=by
  obtain ⟨ha0,b,hb⟩:=ha
  have hc' : (0:ℝ) < c:=by exact_mod_cast hc
  let J:=I ⊔ Ideal.span {g}
  have step (n:ℕ):H F J (n + b + c) + H F I (n + b) ≤ H F I (n + b + c):=by
    have e:=H_step F I g hcost (n + b)
    rw [h.colon_eq] at e
    exact e
  let D:ℝ:= (c:ℝ) * ((d + 1).factorial:ℝ)
  have hD:0 ≤ D:=by unfold D; positivity
  have bound (n:ℕ):a * (n:ℝ) ^ (d + 1) ≤ D * H F I (n + b + c):=by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn:n = 0
      · subst n
        simp only [Nat.cast_zero,zero_pow (Nat.succ_ne_zero d),mul_zero]
        exact mul_nonneg hD (Nat.cast_nonneg _)
      have prev:a * ((n - c:ℕ):ℝ) ^ (d + 1) ≤ D * H F I (n + b):=by
        by_cases hcn:c ≤ n
        · have e:=ih (n - c) (by omega)
          rwa [show n - c + b + c = n + b by omega] at e
        · rw [Nat.sub_eq_zero_of_le (by omega:n ≤ c),Nat.cast_zero,
            zero_pow (Nat.succ_ne_zero d),mul_zero]
          exact mul_nonneg hD (Nat.cast_nonneg _)
      have nextTerm:a * (((d:ℝ) + 1) * c * (n:ℝ) ^ d) ≤
          D * H F J (n + b + c):=by
        have hr: (H F J (n + b):ℝ) ≤ H F J (n + b + c):=by
          exact_mod_cast H_mono F J (Nat.le_add_right (n + b) c)
        have hchild:= (hb n).trans (mul_le_mul_of_nonneg_left hr
          (Nat.cast_nonneg d.factorial))
        unfold D
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        calc
          _ = (((d:ℝ) + 1) * c) * (a * (n:ℝ) ^ d):=by ring
          _ ≤ (((d:ℝ) + 1) * c) * ((d.factorial:ℝ) * H F J (n + b + c)):=
            mul_le_mul_of_nonneg_left hchild (by positivity)
          _ = _:=by ring
      have diff: (n:ℝ) ^ (d + 1) ≤ ((n - c:ℕ):ℝ) ^ (d + 1) +
          ((d:ℝ) + 1) * c * (n:ℝ) ^ d:=by exact_mod_cast power_difference n c d
      refine (mul_le_mul_of_nonneg_left diff ha0).trans ?_
      rw [mul_add,add_comm]
      refine (add_le_add nextTerm prev).trans ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hD
      exact_mod_cast step n
  refine ⟨div_nonneg ha0 hc'.le,b + c,fun n => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hc',← Nat.add_assoc]
  calc
    _ ≤ D * H F I (n + b + c):=bound n
    _ = _:=by unfold D; ring

/-- Rational cost p/q is checked on the qth power. -/
theorem cut_upper {F:Slices k R} {I:Ideal R} {g:R}
    (h:RegularMod I g) {p q:ℕ} (hp:0 < p) (hq:0 < q)
    (hcost: ∀ n,∀ x ∈ F.space n,g ^ q * x ∈ F.space (n + p))
    {d:ℕ} {b:ℝ} (hb:Upper F I (d + 1) b) :
    Upper F (I ⊔ Ideal.span {g}) d ((p:ℝ) / q * b):=by
  intro a ha
  have h1:=hb _ (integrate_cut (h.pow q) hp hcost (power_lower h q ha))
  have h2:= (div_le_iff₀ (by exact_mod_cast hp: (0:ℝ) < p)).mp h1
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hq: (0:ℝ) < q)]
  simpa only [mul_comm] using h2

/-- Length-weighted proper cut of §2, including rational costs. -/
theorem proper_cut [IsNoetherianRing R] (F:Slices k R) {I:Ideal R}
    (hI:I.IsPrime) {g:R} (hg:g ∉ I) {p q:ℕ} (hp:0 < p) (hq:0 < q)
    (hcost: ∀ n,∀ x ∈ F.space n,g ^ q * x ∈ F.space (n + p))
    (T:Finset (Ideal R)) (hT: ∀ P ∈ T,(I ⊔ Ideal.span {g}).IsMinimalPrime P)
    {d:ℕ} {b:ℝ} (h:Upper F I (d + 1) b) :
    ∑ P ∈ T,(cycleWeight (I ⊔ Ideal.span {g}) P:ℝ) * delta F P d ≤
      (p:ℝ) / q * delta F I (d + 1):=
  prime_budget F _ T hT
    (cut_upper (RegularMod.of_prime hI hg) hp hq hcost h.at_delta)


/-- An upper estimate need only hold at arbitrarily large indices.
In particular the indices may be divisible by a prescribed denominator. -/
theorem upper_of_subsequence {F:Slices k R} {I:Ideal R} {d:ℕ} {b:ℝ}
    (h: ∀ ε:ℝ,0 < ε → ∀ N:ℕ,∃ n:ℕ,N ≤ n ∧
      (d.factorial:ℝ) * H F I n ≤ (b + ε) * (n:ℝ) ^ d):Upper F I d b:=by
  rintro a ⟨ha,c,hc⟩
  by_contra! hba
  let ε:= (a - b) / 2
  have he:0 < ε:=by unfold ε; linarith
  have gap:0 < a - (b + ε):=by unfold ε; linarith
  obtain ⟨M,hM⟩:=exists_nat_gt (a * ((d:ℝ) + 1) * c / (a - (b + ε)))
  obtain ⟨n,hn,hu⟩:=h ε he (M + c + 1)
  have hn0: (0:ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
  have hm:a * ((d:ℝ) + 1) * c < (n:ℝ) * (a - (b + ε)):=
    (div_lt_iff₀ gap).mp (hM.trans_le (by exact_mod_cast (show M ≤ n by omega)))
  have hlow:=hc (n - c)
  rw [Nat.sub_add_cancel (by omega:c ≤ n)] at hlow
  have hd:n ^ d * n ≤ (n - c) ^ d * n + (d + 1) * c * n ^ d:=by
    rw [← pow_succ]
    refine (power_difference n c d).trans ?_
    rw [pow_succ (n - c)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le n c)) _
  have hdr: (n:ℝ) ^ d * n ≤ ((n - c:ℕ):ℝ) ^ d * n +
      ((d:ℝ) + 1) * c * (n:ℝ) ^ d:=by exact_mod_cast hd
  have hm' :=mul_lt_mul_of_pos_right hm (pow_pos hn0 d)
  have hlow' :=mul_le_mul_of_nonneg_right (hlow.trans hu) hn0.le
  linarith only [hm',hlow',mul_le_mul_of_nonneg_left hdr ha]

/-- Characterization by arbitrarily late normalized slices, i.e. an
upper bound on the lower limit. -/
theorem upper_iff {F:Slices k R} {I:Ideal R} {d:ℕ} {b:ℝ} :
    Upper F I d b ↔ ∀ ε:ℝ,0 < ε → ∀ N:ℕ,∃ n:ℕ,N ≤ n ∧
      (d.factorial:ℝ) * H F I n ≤ (b + ε) * (n:ℝ) ^ d:=by
  refine ⟨?_,upper_of_subsequence⟩
  intro hb ε he N
  by_contra! h
  have h0:=hb 0 (lower_zero F I d)
  have hbe:0 ≤ b + ε:=add_nonneg h0 he.le
  have hlo:Lower F I d (b + ε):=by
    refine ⟨hbe,N,fun n => ?_⟩
    refine le_trans ?_ (h (n + N) (by omega)).le
    apply mul_le_mul_of_nonneg_left _ hbe
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_add_right n N) d
  exact (not_lt_of_ge (hb _ hlo)) (by linarith)


/-! Simultaneous degree bounds for the low-window polynomial rings. -/

abbrev Caps (s:ℕ):=Fin s → ℕ
abbrev Jets (k:Type*) (r:ℕ) [Field k]:=MvPolynomial (Fin r) k

structure Weights (r s:ℕ) where
  wt:Fin s → Fin r → ℕ
  total: ∃ i,wt i = 1

def four:Weights 4 2:= ⟨![1,Fin.val],0,rfl⟩
def five:Weights 5 3:= ⟨![1,Fin.val,Pi.single (4:Fin 5) 1],0,rfl⟩

namespace Weights
variable {r s:ℕ} (W:Weights r s)

def lattice (a:Caps s):Set (Fin r →₀ ℕ):=
  {m | ∀ i,m.weight (W.wt i) ≤ a i}

theorem finite_lattice (a:Caps s): (W.lattice a).Finite:=by
  obtain ⟨i,hi⟩:=W.total
  refine (Finsupp.finite_of_nat_weight_le (W.wt i) ?_ (a i)).subset (fun _ h => h i)
  intro j
  rw [hi]
  exact one_ne_zero

def count (a:Caps s):ℕ:= (W.finite_lattice a).toFinset.card

def box (k:Type*) [Field k] (a:Caps s):Submodule k (Jets k r):=
  MvPolynomial.restrictSupport k (W.lattice a)

instance (a:Caps s):Module.Finite k (W.box k a):=
  MvPolynomial.restrictSupport_finite (W.finite_lattice a)

theorem rank_box (k:Type*) [Field k] (a:Caps s) :
    finrank k (W.box k a) = W.count a:=by
  let T:= (W.finite_lattice a).toFinset
  have he: (T:Set (Fin r →₀ ℕ)) = W.lattice a:=
    Set.Finite.coe_toFinset (W.finite_lattice a)
  rw [box,← he]
  exact MvPolynomial.finrank_restrictSupport_finset (K:=k) T

def degrees (f:Jets k r):Caps s:=
  fun i => MvPolynomial.weightedTotalDegree (W.wt i) f

theorem mem_box {a:Caps s} {f:Jets k r} :
    f ∈ W.box k a ↔ W.degrees f ≤ a:=by
  rw [box,MvPolynomial.mem_restrictSupport_iff]
  constructor
  · intro h i
    exact Finset.sup_le fun m hm => h hm i
  · intro h m hm i
    exact (MvPolynomial.le_weightedTotalDegree (W.wt i) hm).trans (h i)

theorem box_mono (k:Type*) [Field k]:Monotone (W.box k):=
  fun _ _ h _ hf => W.mem_box.mpr ((W.mem_box.mp hf).trans h)

theorem degrees_mul {f g:Jets k r} (hf:f ≠ 0) (hg:g ≠ 0) :
    W.degrees (f * g) = W.degrees f + W.degrees g:=by
  funext i
  exact MvPolynomial.weightedTotalDegree_mul (W.wt i) _ _ hf hg

theorem mul_box {f g:Jets k r} {a b:Caps s} (hf:f ∈ W.box k a)
    (hg:g ∈ W.box k b):f * g ∈ W.box k (a + b):=by
  apply W.mem_box.mpr
  intro i
  exact (MvPolynomial.weightedTotalDegree_mul_le (W.wt i) f g).trans
    (Nat.add_le_add (W.mem_box.mp hf i) (W.mem_box.mp hg i))

theorem pow_box {f:Jets k r} {a:Caps s} (hf:f ∈ W.box k a) (m:ℕ) :
    f ^ m ∈ W.box k (m • a):=by
  induction m with
  | zero =>
    rw [pow_zero,zero_smul,W.mem_box]
    apply le_of_eq
    funext i
    simp [degrees,MvPolynomial.weightedTotalDegree,MvPolynomial.support_one]
  | succ m ih =>
    rw [pow_succ,succ_nsmul]
    exact W.mul_box ih hf

theorem degrees_pow {f:Jets k r} (hf:f ≠ 0) (m:ℕ) :
    W.degrees (f ^ m) = m • W.degrees f:=by
  induction m with
  | zero =>
    rw [pow_zero,zero_smul]
    funext i
    simp [degrees,MvPolynomial.weightedTotalDegree,MvPolynomial.support_one]
  | succ m ih =>
    rw [pow_succ,W.degrees_mul (pow_ne_zero _ hf) hf,ih,succ_nsmul]

theorem cancel_box {a t:Caps s} {f g:Jets k r} (hf:f ≠ 0) (he:W.degrees f = a)
    (h:f * g ∈ W.box k (t + a)):g ∈ W.box k t:=by
  by_cases hg:g = 0
  · rw [hg]
    exact Submodule.zero_mem _
  rw [W.mem_box,W.degrees_mul hf hg,he,add_comm t a] at h
  apply W.mem_box.mpr
  intro i
  have hi:a i + W.degrees g i ≤ a i + t i:=h i
  exact Nat.le_of_add_le_add_left hi

theorem shift_box {a v:Caps s} {g:Jets k r} (hg:g ∈ W.box k a) (n:ℕ)
    (h:a ≤ n • v) (m:ℕ) :
    ∀ x ∈ W.box k (m • v),g * x ∈ W.box k ((m + n) • v):=by
  intro x hx
  rw [add_comm m n,add_smul]
  exact W.mul_box (W.box_mono k h hg) hx

/-- Degree filtration for a strictly positive measuring direction. -/
def along (k:Type*) [Field k] (v:Caps s) (hv: ∀ i,0 < v i) :
    Slices k (Jets k r) where
  space n:=W.box k (n • v)
  finite _:=inferInstance
  mono:=by
    intro m n h
    apply W.box_mono k
    intro i
    simp only [Pi.smul_apply,nsmul_eq_mul]
    exact Nat.mul_le_mul_right (v i) h
  shift:=by
    intro g
    let c:=Finset.univ.sup (W.degrees g)
    refine ⟨c,W.shift_box (v:=v) (g:=g) (W.mem_box.mpr (le_refl (W.degrees g))) c ?_⟩
    intro i
    simp only [Pi.smul_apply,nsmul_eq_mul]
    exact (Finset.le_sup (f:=W.degrees g) (Finset.mem_univ i)).trans
      (Nat.le_mul_of_pos_right c (hv i))

theorem proper_cut_caps {v a:Caps s} (hv: ∀ i,0 < v i)
    {I:Ideal (Jets k r)} (hI:I.IsPrime) {g:Jets k r} (hg:g ∉ I)
    (ha:g ∈ W.box k a) {p q:ℕ} (hp:0 < p) (hq:0 < q) (hc:q • a ≤ p • v)
    (T:Finset (Ideal (Jets k r))) (hT: ∀ P ∈ T,(I ⊔ Ideal.span {g}).IsMinimalPrime P)
    {d:ℕ} {b:ℝ} (h:Upper (W.along k v hv) I (d + 1) b) :
    ∑ P ∈ T,(cycleWeight (I ⊔ Ideal.span {g}) P:ℝ) * delta (W.along k v hv) P d ≤
      (p:ℝ) / q * delta (W.along k v hv) I (d + 1):=
  proper_cut (W.along k v hv) hI hg hp hq (W.shift_box (W.pow_box ha q) p hc) T hT h

end Weights


/-! Bounded multiples and their intersections. The first equation has its
actual multidegree. Its cap is therefore recovered by division, even on
a wall of the measuring chamber. -/

def pairIdeal (f g:R):Ideal R:=Ideal.span {f} ⊔ Ideal.span {g}

theorem pairIdeal_swap (f g:R):pairIdeal f g = pairIdeal g f:=
  sup_comm (Ideal.span {f}) (Ideal.span {g})

theorem pairIdeal_eq (f g:R):pairIdeal f g = Ideal.span {f,g}:=by
  rw [pairIdeal,← Ideal.span_union,Set.singleton_union]

theorem RegularMod.swap_pair {f g:R} [IsDomain R] (hf:f ≠ 0)
    (h:RegularMod (Ideal.span {f}) g):RegularMod (Ideal.span {g}) f:=by
  intro x hx
  obtain ⟨y,hy⟩:=Ideal.mem_span_singleton.mp hx
  obtain ⟨z,hz⟩:=Ideal.mem_span_singleton.mp
    (h y (Ideal.mem_span_singleton.mpr ⟨x,hy.symm⟩))
  refine Ideal.mem_span_singleton.mpr ⟨z,mul_left_cancel₀ hf ?_⟩
  rw [hy,hz]
  ring

theorem RegularMod.pow_left {f g:R} [IsDomain R] (hf:f ≠ 0)
    (h:RegularMod (Ideal.span {f}) g) (m:ℕ) :
    RegularMod (Ideal.span {f ^ m}) g:=by
  induction m with
  | zero =>
    intro x _
    exact Ideal.mem_span_singleton.mpr ⟨x,by simp⟩
  | succ m ih =>
    intro x hx
    obtain ⟨y,hy⟩:=Ideal.mem_span_singleton.mp hx
    rw [pow_succ',mul_assoc] at hy
    obtain ⟨z,hz⟩:=Ideal.mem_span_singleton.mp
      (h x (Ideal.mem_span_singleton.mpr ⟨f ^ m * y,hy⟩))
    have he:g * z = f ^ m * y:=by
      apply mul_left_cancel₀ hf
      rw [mul_left_comm f g,← hz,hy]
    obtain ⟨u,hu⟩:=Ideal.mem_span_singleton.mp
      (ih z (Ideal.mem_span_singleton.mpr ⟨y,he⟩))
    exact Ideal.mem_span_singleton.mpr ⟨u,by rw [hz,hu,pow_succ',mul_assoc]⟩

private theorem rank_with_relations (I:Ideal R) (V U:Submodule k R)
    [Module.Finite k V] (hu:U ≤ V) (hi: ∀ x ∈ U,x ∈ I) :
    sliceRank I V + finrank k U ≤ finrank k V:=by
  let p:= (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict V
  let j:U →ₗ[k] LinearMap.ker p:=
    (Submodule.inclusion hu).codRestrict _ fun x =>
      LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hi x x.property))
  have hj:Function.Injective j:=fun _ _ e =>
    Submodule.inclusion_injective hu (congrArg Subtype.val e)
  have he:LinearMap.range p = imageSlice I V:=LinearMap.range_domRestrict ..
  have hr:=p.finrank_range_add_finrank_ker
  rw [he] at hr
  exact (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hj)
    (finrank k (imageSlice I V))).trans hr.le

private abbrev multiples (f:R) (U:Submodule k R):Submodule k R:=
  U.map (LinearMap.mulLeft k f)

private theorem rank_multiples [IsDomain R] {f:R} (hf:f ≠ 0) (U:Submodule k R) :
    finrank k (multiples f U) = finrank k U:=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft k f)
    (fun _ _ h => mul_left_cancel₀ hf h) U).finrank_eq.symm

namespace Weights
variable {r s:ℕ} (W:Weights r s) {f g u:Jets k r} {a b c:Caps s}

/-- Relations in the homogenized pair, represented in the affine slice
by bounding the two multipliers separately. -/
def relations (f g:Jets k r) (t a b:Caps s):Submodule k (Jets k r):=
  multiples f (W.box k (t + b)) ⊔ multiples g (W.box k (t + a))

instance (t a b:Caps s):Module.Finite k (W.relations f g t a b):=by
  unfold relations multiples
  infer_instance

theorem relations_le (ha:f ∈ W.box k a) (hb:g ∈ W.box k b) (t:Caps s) :
    W.relations f g t a b ≤ W.box k (t + a + b):=by
  apply sup_le
  · rintro _ ⟨x,hx,rfl⟩
    rw [show t + a + b = a + (t + b) by ac_rfl]
    exact W.mul_box ha hx
  · rintro _ ⟨x,hx,rfl⟩
    rw [add_comm (t + a) b]
    exact W.mul_box hb hx

theorem relations_mem {t:Caps s} {x:Jets k r} (hx:x ∈ W.relations f g t a b) :
    x ∈ pairIdeal f g:=by
  obtain ⟨_,⟨p,_,rfl⟩,_,⟨q,_,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr ⟨p,rfl⟩,
    _,Ideal.mem_span_singleton.mpr ⟨q,rfl⟩,rfl⟩

/-- The only overlap consists of the multiples of the product. -/
theorem overlap (hf:f ≠ 0) (ha:W.degrees f = a)
    (hb:g ∈ W.box k b) (hr:RegularMod (Ideal.span {f}) g) (t:Caps s) :
    multiples f (W.box k (t + b)) ⊓ multiples g (W.box k (t + a)) =
      multiples (f * g) (W.box k t):=by
  apply le_antisymm
  · rintro _ ⟨⟨x,hx,he⟩,⟨y,hy,rfl⟩⟩
    change f * x = g * y at he
    obtain ⟨z,hz⟩:=Ideal.mem_span_singleton.mp
      (hr y (Ideal.mem_span_singleton.mpr ⟨x,he.symm⟩))
    rw [hz] at hy
    refine ⟨z,W.cancel_box hf ha hy,?_⟩
    change f * g * z = g * y
    rw [hz]
    ring
  · rintro _ ⟨z,hz,rfl⟩
    have h1:g * z ∈ W.box k (t + b):=by rw [add_comm]; exact W.mul_box hb hz
    have h2:f * z ∈ W.box k (t + a):=by
      rw [add_comm]
      exact W.mul_box (W.mem_box.mpr ha.le) hz
    constructor
    · exact ⟨g * z,h1,(mul_assoc f g z).symm⟩
    · exact ⟨f * z,h2,by change g * (f * z) = f * g * z; ring⟩

def diff₂ (t a b:Caps s):ℕ:=
  W.count (t + a + b) + W.count t - (W.count (t + b) + W.count (t + a))

theorem rank_relations (hf:f ≠ 0) (hg:g ≠ 0) (ha:W.degrees f = a)
    (hb:g ∈ W.box k b) (hr:RegularMod (Ideal.span {f}) g) (t:Caps s) :
    finrank k (W.relations f g t a b) + W.diff₂ t a b = W.count (t + a + b):=by
  have h:=Submodule.finrank_sup_add_finrank_inf_eq
    (multiples f (W.box k (t + b))) (multiples g (W.box k (t + a)))
  rw [W.overlap hf ha hb hr,rank_multiples (mul_ne_zero hf hg),rank_multiples hf,
    rank_multiples hg,W.rank_box,W.rank_box,W.rank_box] at h
  change finrank k (W.relations f g t a b) + W.count t =
    W.count (t + b) + W.count (t + a) at h
  have hle:=Submodule.finrank_mono (W.relations_le (W.mem_box.mpr ha.le) hb t)
  rw [W.rank_box] at hle
  unfold diff₂
  omega

/-- Two cuts and the full four-corner lattice difference. -/
theorem pair_difference (hf:f ≠ 0) (hg:g ≠ 0) (ha:W.degrees f = a)
    (hb:g ∈ W.box k b) (hr:RegularMod (Ideal.span {f}) g) (t:Caps s) :
    sliceRank (pairIdeal f g) (W.box k (t + a + b)) ≤ W.diff₂ t a b:=by
  have h:=rank_with_relations (pairIdeal f g) _ _
    (W.relations_le (W.mem_box.mpr ha.le) hb t) (fun _ hx => W.relations_mem hx)
  rw [W.rank_box] at h
  have he:=W.rank_relations hf hg ha hb hr t
  omega

/-- The additional geometric condition at the third slot is injectivity
on the indicated homogeneous piece of the pair quotient. -/
def ThirdRegular (f g u:Jets k r) (t a b c:Caps s):Prop:=
  ∀ z ∈ W.box k (t + a + b),u * z ∈ W.relations f g (t + c) a b →
    z ∈ W.relations f g t a b

def diff₃ (t a b c:Caps s):ℕ:=
  W.diff₂ (t + c) a b - W.diff₂ t a b

/-- Three cuts and the eight-corner difference. Affine relations may
be more numerous than those with the displayed multiplier bounds. -/
theorem triple_difference (hf:f ≠ 0) (hg:g ≠ 0) (hu:u ≠ 0)
    (ha:W.degrees f = a) (hb:g ∈ W.box k b) (hc:u ∈ W.box k c)
    (hr:RegularMod (Ideal.span {f}) g) (t:Caps s) (h3:W.ThirdRegular f g u t a b c) :
    sliceRank (pairIdeal f g ⊔ Ideal.span {u}) (W.box k (t + c + a + b)) ≤
      W.diff₃ t a b c:=by
  let A:=W.relations f g (t + c) a b
  let B:=multiples u (W.box k (t + a + b))
  have hsub:A ⊓ B ≤ multiples u (W.relations f g t a b):=by
    rintro _ ⟨h,⟨z,hz,rfl⟩⟩
    exact ⟨z,h3 z hz h,rfl⟩
  have hi:=Submodule.finrank_mono hsub
  rw [rank_multiples hu] at hi
  have hs:=Submodule.finrank_sup_add_finrank_inf_eq A B
  have he:finrank k B = W.count (t + a + b):=by
    unfold B
    rw [rank_multiples hu,W.rank_box]
  rw [he] at hs
  have hv:A ⊔ B ≤ W.box k (t + c + a + b):=by
    refine sup_le (W.relations_le (W.mem_box.mpr ha.le) hb (t + c)) ?_
    rintro _ ⟨z,hz,rfl⟩
    rw [show t + c + a + b = c + (t + a + b) by ac_rfl]
    exact W.mul_box hc hz
  have hm: ∀ x ∈ A ⊔ B,x ∈ pairIdeal f g ⊔ Ideal.span {u}:=by
    intro x hx
    obtain ⟨y,hy,_,⟨z,_,rfl⟩,heq⟩:=Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨y,W.relations_mem hy,_,
      Ideal.mem_span_singleton.mpr ⟨z,rfl⟩,heq⟩
  have h:=rank_with_relations _ _ _ hv hm
  rw [W.rank_box] at h
  have h0:=W.rank_relations hf hg ha hb hr t
  have h1:finrank k A + W.diff₂ (t + c) a b = W.count (t + c + a + b):=
    W.rank_relations hf hg ha hb hr (t + c)
  unfold diff₃
  omega

end Weights


/-! Regularity along the successive copies used by the third equation. -/

theorem RegularMod.swap_mod {I:Ideal R} {f g:R} (hf:RegularMod I f)
    (hg:RegularMod (I ⊔ Ideal.span {f}) g) :
    RegularMod (I ⊔ Ideal.span {g}) f:=by
  intro x hx
  obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hx
  obtain ⟨y,rfl⟩:=Ideal.mem_span_singleton.mp hv
  have hy:g * y ∈ I ⊔ Ideal.span {f}:=
    Submodule.mem_sup.mpr ⟨-u,I.neg_mem hu,f * x,Ideal.mem_span_singleton.mpr ⟨x,rfl⟩,
      by rw [← he]; ring⟩
  obtain ⟨w,hw,z,hz,he'⟩:=Submodule.mem_sup.mp (hg y hy)
  obtain ⟨t,rfl⟩:=Ideal.mem_span_singleton.mp hz
  have hx' :f * (x - g * t) ∈ I:=by
    rw [mul_sub,← he,← he']
    have heq:u + g * (w + f * t) - f * (g * t) = u + g * w:=by ring
    rw [heq]
    exact I.add_mem hu (I.mul_mem_left _ hw)
  exact Submodule.mem_sup.mpr ⟨x - g * t,hf _ hx',g * t,
    Ideal.mem_span_singleton.mpr ⟨t,rfl⟩,sub_add_cancel _ _⟩

theorem RegularMod.raise_mod {I:Ideal R} {f g:R} (hf:RegularMod I f)
    (hg:RegularMod (I ⊔ Ideal.span {f}) g) (m:ℕ) :
    RegularMod (I ⊔ Ideal.span {f ^ m}) g:=by
  induction m with
  | zero =>
    intro x _
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨x,by simp⟩)
  | succ m ih =>
    intro x hx
    have hle:I ⊔ Ideal.span {f ^ (m + 1)} ≤ I ⊔ Ideal.span {f}:=
      sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr
        (dvd_pow_self f (Nat.succ_ne_zero m))) I
    obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp (hg x (hle hx))
    obtain ⟨y,rfl⟩:=Ideal.mem_span_singleton.mp hv
    let J:=I ⊔ Ideal.span {f ^ (m + 1)}
    have huJ:u ∈ J:=Ideal.mem_sup_left hu
    have hy:g * y ∈ I ⊔ Ideal.span {f ^ m}:=by
      rw [← hf.pow_colon m,Submodule.mem_colon_singleton,smul_eq_mul]
      rw [← he,mul_add] at hx
      have hsub:=J.sub_mem hx (J.mul_mem_left g huJ)
      rw [add_sub_cancel_left] at hsub
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hsub
    have hy' :=ih y hy
    rw [← hf.pow_colon m,Submodule.mem_colon_singleton,smul_eq_mul,mul_comm y] at hy'
    rw [← he]
    exact J.add_mem huJ hy'

namespace Weights
variable {r s:ℕ} (W:Weights r s) {f g u:Jets k r} {a b c:Caps s}

/-- A coordinatewise shift by arbitrary polynomial caps. -/
theorem copies_box {I:Ideal (Jets k r)} (hr:RegularMod I f)
    (ha:f ∈ W.box k a) (t:Caps s) (m:ℕ) :
    m * sliceRank (I ⊔ Ideal.span {f}) (W.box k t) ≤
      sliceRank (I ⊔ Ideal.span {f ^ m}) (W.box k (t + m • a)):=by
  let V:=fun i:ℕ => W.box k (t + i • a)
  have hv:Monotone V:=by
    intro i j hij
    apply W.box_mono k
    intro l
    simp only [Pi.add_apply,nsmul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (a l) hij) _
  have hm (i:ℕ) (x:Jets k r) (hx:x ∈ V i):f * x ∈ V (i + 1):=by
    unfold V
    rw [succ_nsmul,← add_assoc,add_comm (t + i • a)]
    exact W.mul_box ha hx
  simpa only [V,zero_smul,add_zero] using power_copies hr V hv hm m

/-- Pair estimate at finite scale. Both power copies are proved in the
actual affine quotients. -/
theorem pair_power_bound (hf:f ≠ 0) (hg:g ≠ 0) (ha:W.degrees f = a)
    (hb:g ∈ W.box k b) (hr:RegularMod (Ideal.span {f}) g) (t:Caps s) (m:ℕ) :
    m ^ 2 * sliceRank (pairIdeal f g) (W.box k t) ≤ W.diff₂ t (m • a) (m • b):=by
  have h1:=W.copies_box (RegularMod.swap_pair hf hr) (W.mem_box.mpr ha.le) t m
  rw [sup_comm (Ideal.span {g}) (Ideal.span {f}),
    sup_comm (Ideal.span {g}) (Ideal.span {f ^ m})] at h1
  have h2:=W.copies_box (RegularMod.pow_left hf hr m) hb (t + m • a) m
  have h3:=W.pair_difference (pow_ne_zero m hf) (pow_ne_zero m hg)
    ((W.degrees_pow hf m).trans (congrArg (fun x => m • x) ha))
    (W.pow_box hb m) ((RegularMod.pow_left hf hr m).pow m) t
  rw [pow_two,Nat.mul_assoc]
  exact (Nat.mul_le_mul_left m h1).trans (h2.trans h3)

/-- Triple estimate at finite scale. The two regularity tests are
distinct. The affine one controls the copies, while the homogeneous one
controls the kernel in the third subtraction. -/
theorem triple_power_bound (hf:f ≠ 0) (hg:g ≠ 0) (hu:u ≠ 0)
    (ha:W.degrees f = a) (hb:g ∈ W.box k b) (hc:u ∈ W.box k c)
    (hr:RegularMod (Ideal.span {f}) g) (hs:RegularMod (pairIdeal f g) u)
    (t:Caps s) (m:ℕ)
    (h3:W.ThirdRegular (f ^ m) (g ^ m) (u ^ m) t (m • a) (m • b) (m • c)) :
    m ^ 3 * sliceRank (pairIdeal f g ⊔ Ideal.span {u}) (W.box k t) ≤
      W.diff₃ t (m • a) (m • b) (m • c):=by
  have h1:=W.copies_box hs hc t m
  have rg:RegularMod (Ideal.span {f} ⊔ Ideal.span {u ^ m}) g:=
    RegularMod.swap_mod hr (hs.pow m)
  have h2:=W.copies_box rg hb (t + m • c) m
  have rf:RegularMod (Ideal.span {g ^ m}) f:=
    RegularMod.pow_left hg (RegularMod.swap_pair hf hr) m
  have ru:RegularMod (Ideal.span {g ^ m} ⊔ Ideal.span {f}) (u ^ m):=by
    rw [sup_comm]
    exact (RegularMod.raise_mod hr hs m).pow m
  have h4:=W.copies_box (RegularMod.swap_mod rf ru) (W.mem_box.mpr ha.le)
    (t + m • c + m • b) m
  have h5:=W.triple_difference (pow_ne_zero m hf) (pow_ne_zero m hg) (pow_ne_zero m hu)
    ((W.degrees_pow hf m).trans (congrArg (fun x => m • x) ha)) (W.pow_box hb m)
    (W.pow_box hc m) ((RegularMod.pow_left hf hr m).pow m) t h3
  have align (x y z:Ideal (Jets k r)):x ⊔ z ⊔ y = x ⊔ y ⊔ z:=by
    rw [sup_assoc,sup_comm z y,← sup_assoc]
  rw [align (Ideal.span {f}) (Ideal.span {g}) (Ideal.span {u ^ m}),
    align (Ideal.span {f}) (Ideal.span {g ^ m}) (Ideal.span {u ^ m})] at h2
  have rot (x y z:Ideal (Jets k r)):y ⊔ z ⊔ x = x ⊔ y ⊔ z:=by
    rw [sup_comm (y ⊔ z) x,← sup_assoc]
  rw [rot (Ideal.span {f}) (Ideal.span {g ^ m}) (Ideal.span {u ^ m}),
    rot (Ideal.span {f ^ m}) (Ideal.span {g ^ m}) (Ideal.span {u ^ m}),
    show t + m • c + m • b + m • a = t + m • c + m • a + m • b by ac_rfl] at h4
  rw [show m ^ 3 = m * (m * m) by ring,Nat.mul_assoc,Nat.mul_assoc m m]
  exact (Nat.mul_le_mul_left m ((Nat.mul_le_mul_left m h1).trans h2)).trans (h4.trans h5)

end Weights


/-! From the lattice computation to the low mixed length estimates.
The scale n measures the special affine image and m is the power of
each equation. The larger base cap t allows approaching a wall from
inside a chamber. -/

private theorem cancel_copies {N D M d n:ℕ} {b:ℝ}
    (hM:0 < M) (h:M * N ≤ D)
    (hu: (d.factorial:ℝ) * D ≤ (M:ℝ) * (b * (n:ℝ) ^ d)) :
    (d.factorial:ℝ) * N ≤ b * (n:ℝ) ^ d:=by
  have h' : (M:ℝ) * N ≤ D:=by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hM: (0:ℝ) < M)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans hu

namespace Weights
variable {r s:ℕ} (W:Weights r s) {f g:Jets k r} {a b c v:Caps s}

/-- A pure lattice input. No quotient ranks, lengths or ideals enter. -/
def PairLattice (v a b:Caps s) (d:ℕ) (B:ℝ):Prop:=
  ∀ ε:ℝ,0 < ε → ∀ N:ℕ,∃ (n m:ℕ) (t:Caps s),
    N ≤ n ∧ 0 < m ∧ n • v ≤ t ∧
    (d.factorial:ℝ) * W.diff₂ t (m • a) (m • b) ≤
      ((m ^ 2:ℕ):ℝ) * ((B + ε) * (n:ℝ) ^ d)

/-- On pairs with the first cap attained in each coordinate, no
specialization or generic deformation is required. -/
theorem pair_upper (hv: ∀ i,0 < v i) (hf:f ≠ 0) (hg:g ≠ 0)
    (ha:W.degrees f = a) (hb:g ∈ W.box k b) (hr:RegularMod (Ideal.span {f}) g)
    {d:ℕ} {B:ℝ} (hl:W.PairLattice v a b d B) :
    Upper (W.along k v hv) (pairIdeal f g) d B:=by
  apply upper_of_subsequence
  intro ε he N
  obtain ⟨n,m,t,hn,hm,ht,hu⟩:=hl ε he N
  refine ⟨n,hn,cancel_copies (pow_pos hm 2) ?_ hu⟩
  exact (Nat.mul_le_mul_left _ (sliceRank_mono (pairIdeal f g) (W.box_mono k ht))).trans
    (W.pair_power_bound hf hg ha hb hr t m)

/-- Formula (7.1) for two cuts. Take W = four and d = 2, or
W = five and d = 3. The measuring direction is independent of the two
slot caps. -/
theorem mixed_pair (hv: ∀ i,0 < v i) (hf:f ≠ 0) (hg:g ≠ 0)
    (ha:W.degrees f = a) (hb:g ∈ W.box k b) (hr:RegularMod (Ideal.span {f}) g)
    {d:ℕ} {B:ℝ} (hl:W.PairLattice v a b d B) (T:Finset (Ideal (Jets k r)))
    (hT: ∀ P ∈ T,(pairIdeal f g).IsMinimalPrime P) :
    ∑ P ∈ T,(cycleWeight (pairIdeal f g) P:ℝ) * delta (W.along k v hv) P d ≤ B:=
  prime_budget _ _ T hT (W.pair_upper hv hf hg ha hb hr hl)

/-- The third difference must be evaluated in degrees where the
homogeneous multiplication is injective. The predicate Good selects
such slices without mentioning multiplicities or affine image sizes. -/
def TripleLattice (v a b c:Caps s) (d:ℕ) (B:ℝ)
    (Good:ℕ → Caps s → Prop):Prop:=
  ∀ ε:ℝ,0 < ε → ∀ N:ℕ,∃ (n m:ℕ) (t:Caps s),
    N ≤ n ∧ 0 < m ∧ n • v ≤ t ∧ Good m t ∧
    (d.factorial:ℝ) * W.diff₃ t (m • a) (m • b) (m • c) ≤
      ((m ^ 3:ℕ):ℝ) * ((B + ε) * (n:ℝ) ^ d)

variable {K:Type*} [Field K]

/-- Formula (7.1) for three cuts. I can be the restriction ideal of the
special open over k, while the regular equations live over a generic
field K. The specialization inequality is needed only before powering. -/
theorem mixed_triple (hv: ∀ i,0 < v i) (I:Ideal (Jets k r))
    {F G U:Jets K r} (hf:F ≠ 0) (hg:G ≠ 0) (hu:U ≠ 0)
    (ha:W.degrees F = a) (hb:G ∈ W.box K b) (hc:U ∈ W.box K c)
    (hr:RegularMod (Ideal.span {F}) G) (hs:RegularMod (pairIdeal F G) U)
    (hspec: ∀ n:ℕ,sliceRank I (W.box k (n • v)) ≤
      sliceRank (pairIdeal F G ⊔ Ideal.span {U}) (W.box K (n • v)))
    {Good:ℕ → Caps s → Prop}
    (h3: ∀ m t,Good m t → W.ThirdRegular (F ^ m) (G ^ m) (U ^ m)
      t (m • a) (m • b) (m • c))
    {d:ℕ} {B:ℝ} (hl:W.TripleLattice v a b c d B Good)
    (T:Finset (Ideal (Jets k r))) (hT: ∀ P ∈ T,I.IsMinimalPrime P) :
    ∑ P ∈ T,(cycleWeight I P:ℝ) * delta (W.along k v hv) P d ≤ B:=by
  apply prime_budget _ _ T hT
  apply upper_of_subsequence
  intro ε he N
  obtain ⟨n,m,t,hn,hm,ht,hgood,hbound⟩:=hl ε he N
  refine ⟨n,hn,cancel_copies (pow_pos hm 3) ?_ hbound⟩
  have le:= (hspec n).trans (sliceRank_mono (pairIdeal F G ⊔ Ideal.span {U}) (W.box_mono K ht))
  exact (Nat.mul_le_mul_left _ le).trans
    (W.triple_power_bound hf hg hu ha hb hc hr hs t m (h3 m t hgood))

end Weights


/-! Reduction of the remaining lattice input to individual ray volumes.
Here V is ordinary volume, with no factorial. The order of the two choices
is important. First choose the ratio of the measuring scale to the power,
then dilate every corner by a common arbitrarily large integer. -/

open Filter
open scoped Topology

namespace Weights
variable {r s:ℕ} (W:Weights r s)

def RayCounts (V:Caps s → ℝ):Prop:=
  ∀ a,Tendsto (fun m:ℕ => (W.count (m • a):ℝ) / (m:ℝ) ^ r) atTop (𝓝 (V a))

def vol₂ (V:Caps s → ℝ) (t a b:Caps s):ℝ:=
  max (V (t + a + b) + V t - (V (t + b) + V (t + a))) 0

def vol₃ (V:Caps s → ℝ) (t a b c:Caps s):ℝ:=
  max (vol₂ V (t + c) a b - vol₂ V t a b) 0

private theorem sub_ratio (a b m r:ℕ) :
    ((a - b:ℕ):ℝ) / (m:ℝ) ^ r =
      max ((a:ℝ) / (m:ℝ) ^ r - (b:ℝ) / (m:ℝ) ^ r) 0:=by
  rw [← sub_div]
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h,max_eq_left]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity)
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) (by positivity)

theorem tendsto_diff₂ {V:Caps s → ℝ} (hV:W.RayCounts V) (t a b:Caps s) :
    Tendsto (fun m:ℕ =>
      (W.diff₂ (m • t) (m • a) (m • b):ℝ) / (m:ℝ) ^ r)
      atTop (𝓝 (vol₂ V t a b)):=by
  have h:= ((hV (t + a + b)).add (hV t)).sub ((hV (t + b)).add (hV (t + a)))
  have h0:Tendsto (fun _:ℕ => (0:ℝ)) atTop (𝓝 0):=tendsto_const_nhds
  simpa only [diff₂,vol₂,sub_ratio,Nat.cast_add,add_div,nsmul_add] using h.max h0

theorem tendsto_diff₃ {V:Caps s → ℝ} (hV:W.RayCounts V) (t a b c:Caps s) :
    Tendsto (fun m:ℕ =>
      (W.diff₃ (m • t) (m • a) (m • b) (m • c):ℝ) / (m:ℝ) ^ r)
      atTop (𝓝 (vol₃ V t a b c)):=by
  have h:= (W.tendsto_diff₂ hV (t + c) a b).sub (W.tendsto_diff₂ hV t a b)
  have h0:Tendsto (fun _:ℕ => (0:ℝ)) atTop (𝓝 0):=tendsto_const_nhds
  simpa only [diff₃,vol₃,sub_ratio,nsmul_add] using h.max h0

private theorem scale_choice {d e l:ℕ} {D:ℕ → ℕ} {x y:ℝ}
    (ht:Tendsto (fun m:ℕ => (D m:ℝ) / (m:ℝ) ^ (e + d)) atTop (𝓝 x))
    (h: (d.factorial:ℝ) * x < y * (l:ℝ) ^ d) :
    ∀ᶠ m:ℕ in atTop,(d.factorial:ℝ) * D m ≤
      ((m ^ e:ℕ):ℝ) * (y * ((m * l:ℕ):ℝ) ^ d):=by
  have hfact:Tendsto (fun _:ℕ => (d.factorial:ℝ)) atTop (𝓝 (d.factorial:ℝ)):=
    tendsto_const_nhds
  have hsmall:= (tendsto_order.mp (hfact.mul ht)).2 _ h
  filter_upwards [hsmall,eventually_gt_atTop (0:ℕ)] with m hm hm0
  change (d.factorial:ℝ) * ((D m:ℝ) / (m:ℝ) ^ (e + d)) < _ at hm
  rw [← mul_div_assoc] at hm
  have hm' := (div_lt_iff₀ (by positivity: (0:ℝ) < (m:ℝ) ^ (e + d))).mp hm
  refine hm'.le.trans (le_of_eq ?_)
  rw [Nat.cast_pow,Nat.cast_mul,mul_pow,pow_add]
  ring

private theorem scale_mono {v t:Caps s} {l:ℕ} (h:l • v ≤ t) (m:ℕ) :
    (m * l) • v ≤ m • t:=by
  intro i
  have hi:=h i
  simp only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_id] at hi ⊢
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left m hi

/-- The volume comparison only concerns real numbers evaluated at four
corners. The desired price B may be approached from above. -/
theorem pair_lattice_of_volume {V:Caps s → ℝ} (hV:W.RayCounts V)
    {d:ℕ} (hr:r = 2 + d) {v a b:Caps s} {B:ℝ}
    (hpol: ∀ ε:ℝ,0 < ε → ∃ (l:ℕ) (t:Caps s),0 < l ∧ l • v ≤ t ∧
      (d.factorial:ℝ) * vol₂ V t a b < (B + ε) * (l:ℝ) ^ d) :
    W.PairLattice v a b d B:=by
  intro ε he N
  obtain ⟨l,t,hl,ht,h⟩:=hpol ε he
  have hlim:=W.tendsto_diff₂ hV t a b
  have hlim' :Tendsto (fun m:ℕ =>
      (W.diff₂ (m • t) (m • a) (m • b):ℝ) / (m:ℝ) ^ (2 + d))
      atTop (𝓝 (vol₂ V t a b)):=by
    simpa only [← hr] using hlim
  have hbig:=scale_choice (D:=fun m => W.diff₂ (m • t) (m • a) (m • b))
    (e:=2) hlim' h
  obtain ⟨m,hm,hmN⟩:= (hbig.and (eventually_ge_atTop (N + 1))).exists
  exact ⟨m * l,m,m • t,le_trans (by omega:N ≤ m) (Nat.le_mul_of_pos_right _ hl),
    by omega,scale_mono ht m,hm⟩

theorem triple_lattice_of_volume {V:Caps s → ℝ} (hV:W.RayCounts V)
    {d:ℕ} (hr:r = 3 + d) {v a b c:Caps s} {B:ℝ}
    {Good:ℕ → Caps s → Prop}
    (hpol: ∀ ε:ℝ,0 < ε → ∃ (l:ℕ) (t:Caps s),0 < l ∧ l • v ≤ t ∧
      (∀ᶠ m:ℕ in atTop,Good m (m • t)) ∧
      (d.factorial:ℝ) * vol₃ V t a b c < (B + ε) * (l:ℝ) ^ d) :
    W.TripleLattice v a b c d B Good:=by
  intro ε he N
  obtain ⟨l,t,hl,ht,hgood,h⟩:=hpol ε he
  have hlim:=W.tendsto_diff₃ hV t a b c
  have hlim' :Tendsto (fun m:ℕ =>
      (W.diff₃ (m • t) (m • a) (m • b) (m • c):ℝ) / (m:ℝ) ^ (3 + d))
      atTop (𝓝 (vol₃ V t a b c)):=by
    simpa only [← hr] using hlim
  have hbig:=scale_choice (D:=fun m => W.diff₃ (m • t) (m • a) (m • b) (m • c))
    (e:=3) hlim' h
  obtain ⟨m,hm,hgm,hmN⟩:= (hbig.and (hgood.and (eventually_ge_atTop (N + 1)))).exists
  exact ⟨m * l,m,m • t,le_trans (by omega:N ≤ m) (Nat.le_mul_of_pos_right _ hl),
    by omega,scale_mono ht m,hgm,hm⟩

end Weights


/-! Realization of the individual ray limits by the Euclidean volumes
of the capped monomial polytopes. -/

namespace Weights
open MeasureTheory
open scoped Pointwise
variable {r s:ℕ} (W:Weights r s)

def body (a:Caps s):Set (Fin r → ℝ):=
  {x | (∀ j,0 ≤ x j) ∧ ∀ i,(∑ j,x j * (W.wt i j:ℝ)) ≤ (a i:ℝ)}

def vol (a:Caps s):ℝ:= (volume (W.body a)).toReal

private theorem closed_body (a:Caps s):IsClosed (W.body a):=by
  have he:W.body a =
      (⋂ j,{x:Fin r → ℝ | 0 ≤ x j}) ∩
      (⋂ i,{x:Fin r → ℝ | (∑ j,x j * (W.wt i j:ℝ)) ≤ (a i:ℝ)}):=by
    ext x
    simp only [body,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  rw [he]
  refine IsClosed.inter (isClosed_iInter fun j => isClosed_le continuous_const
    (continuous_apply j)) ?_
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

private theorem compact_body (a:Caps s):IsCompact (W.body a):=by
  obtain ⟨i,hi⟩:=W.total
  apply isCompact_Icc.of_isClosed_subset (W.closed_body a)
    (t:=W.body a) (s:=Set.Icc (0:Fin r → ℝ) (fun _ => (a i:ℝ)))
  intro x hx
  have hsum: (∑ j,x j) ≤ (a i:ℝ):=by simpa [hi] using hx.2 i
  exact ⟨hx.1,fun j =>
    (Finset.single_le_sum (fun l _ => hx.1 l) (Finset.mem_univ j)).trans hsum⟩

private theorem convex_body (a:Caps s):Convex ℝ (W.body a):=by
  intro x hx y hy u v hu hv huv
  refine ⟨fun j => ?_,fun i => ?_⟩
  · change 0 ≤ u * x j + v * y j
    exact add_nonneg (mul_nonneg hu (hx.1 j)) (mul_nonneg hv (hy.1 j))
  · calc
      _ = u * (∑ j,x j * (W.wt i j:ℝ)) + v * (∑ j,y j * (W.wt i j:ℝ)):=by
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
      _ ≤ u * (a i:ℝ) + v * (a i:ℝ):=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) hu)
          (mul_le_mul_of_nonneg_left (hy.2 i) hv)
      _ = _:=by rw [← add_mul,huv,one_mul]

private def grid (r m:ℕ):Set (Fin r → ℝ):=
  (m:ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin r))):Set (Fin r → ℝ))

private theorem div_body (a:Caps s) {m:ℕ} (hm:0 < m) (e:Fin r →₀ ℕ) :
    (fun j => (e j:ℝ) / (m:ℝ)) ∈ W.body a ↔ e ∈ W.lattice (m • a):=by
  have hm' : (0:ℝ) < m:=by exact_mod_cast hm
  have he (i:Fin s) :
      (∑ j,(e j:ℝ) / (m:ℝ) * W.wt i j) = (e.weight (W.wt i):ℝ) / m:=by
    rw [Finsupp.weight_eq_sum,Nat.cast_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_mul_eq_mul_div]
    simp only [smul_eq_mul,Nat.cast_mul,mul_comm]
  have htest (i:Fin s) :
      (∑ j,(e j:ℝ) / (m:ℝ) * W.wt i j) ≤ (a i:ℝ) ↔
        e.weight (W.wt i) ≤ (m • a) i:=by
    rw [he,div_le_iff₀ hm',mul_comm (a i:ℝ),Pi.smul_apply,nsmul_eq_mul]
    exact_mod_cast Iff.rfl
  exact ⟨fun hx i => (htest i).mp (hx.2 i),
    fun hx => ⟨fun _ => by positivity,fun i => (htest i).mpr (hx i)⟩⟩

private theorem count_grid (a:Caps s) {m:ℕ} (hm:0 < m) :
    W.count (m • a) = (W.body a ∩ grid r m).ncard:=by
  classical
  let:NeZero m:= ⟨hm.ne'⟩
  have hm' : (0:ℝ) < m:=by exact_mod_cast hm
  let toPoint (e:W.lattice (m • a)): ↥(W.body a ∩ grid r m):=
    ⟨fun j => (e.val j:ℝ) / (m:ℝ),(W.div_body a hm e.val).mpr e.property,
      BoxIntegral.unitPartition.mem_smul_span_iff.mpr fun j => ⟨(e.val j:ℤ),by
        simp [mul_comm (m:ℝ),hm'.ne']⟩⟩
  have inj:Function.Injective toPoint:=by
    intro e f h
    apply Subtype.ext
    ext j
    have hv: (e.val j:ℝ) / (m:ℝ) = (f.val j:ℝ) / (m:ℝ):=
      congrFun (congrArg Subtype.val h) j
    exact_mod_cast (div_left_inj₀ hm'.ne').mp hv
  have onto:Function.Surjective toPoint:=by
    intro x
    have hgrid:=BoxIntegral.unitPartition.mem_smul_span_iff.mp x.property.2
    choose z hz using hgrid
    let e:Fin r →₀ ℕ:=Finsupp.equivFunOnFinite.symm fun j => (z j).toNat
    have he: (fun j => (e j:ℝ) / (m:ℝ)) = x.val:=by
      funext j
      have hj: (z j:ℝ) = (m:ℝ) * x.val j:=hz j
      have hz0:0 ≤ z j:=by
        have hnonneg:0 ≤ (z j:ℝ):=hj.symm ▸ mul_nonneg hm'.le (x.property.1.1 j)
        exact_mod_cast hnonneg
      have hnat: (e j:ℝ) = (z j:ℝ):=by
        change ((z j).toNat:ℝ) = (z j:ℝ)
        exact_mod_cast Int.toNat_of_nonneg hz0
      rw [hnat,hj,mul_comm (m:ℝ),mul_div_cancel_right₀ _ hm'.ne']
    have he' :e ∈ W.lattice (m • a):= (W.div_body a hm e).mp (he.symm ▸ x.property.1)
    exact ⟨⟨e,he'⟩,Subtype.ext he⟩
  rw [count,← Set.ncard_eq_toFinset_card _ (W.finite_lattice (m • a))]
  exact Nat.card_congr (Equiv.ofBijective toPoint ⟨inj,onto⟩)

/-- Ray asymptotics in arbitrary dimension, including zero-volume caps. -/
theorem ray_counts:W.RayCounts W.vol:=by
  intro a
  have ht:Tendsto (fun m:ℕ => ((W.body a ∩ grid r m).ncard:ℝ) / (m:ℝ) ^ r)
      atTop (𝓝 (W.vol a)):=by
    simpa only [grid,vol,Nat.card_coe_set_eq,Fintype.card_fin,measureReal_def] using
      tendsto_card_div_pow_atTop_volume (W.body a) (W.compact_body a).isBounded
        (W.closed_body a).measurableSet ((W.convex_body a).addHaar_frontier volume)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [W.count_grid a hm]

end Weights


/-- Quotient by a larger ideal can only decrease each slice rank. -/
theorem sliceRank_antitone {I J:Ideal R} (h:I ≤ J)
    (V:Submodule k R) [Module.Finite k V]:sliceRank J V ≤ sliceRank I V:=by
  let q:= (Ideal.Quotient.factorₐ k h).toLinearMap
  have he:imageSlice J V = (imageSlice I V).map q:=by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨Ideal.Quotient.mk I x,⟨x,hx,rfl⟩,rfl⟩
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
  rw [sliceRank,he]
  exact Submodule.finrank_map_le q (imageSlice I V)

/-- A component can be used as input to the next proper cut. -/
theorem Upper.of_le {F:Slices k R} {I J:Ideal R} {d:ℕ} {b:ℝ}
    (h:Upper F I d b) (hle:I ≤ J):Upper F J d b:=by
  rintro a ⟨ha,c,hc⟩
  refine h a ⟨ha,c,fun n => (hc n).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast sliceRank_antitone hle (F.space (n + c))

namespace Weights
variable {r s:ℕ} (W:Weights r s) {f g:Jets k r} {v a b:Caps s}

/-- For fixed positive l the normalized four-corner difference is already
a valid price. The measuring degree t may be padded above l times v. -/
theorem pair_volume_upper {d:ℕ} (hd:r = 2 + d) (hv: ∀ i,0 < v i)
    (hf:f ≠ 0) (hg:g ≠ 0) (ha:W.degrees f = a) (hb:g ∈ W.box k b)
    (hr:RegularMod (Ideal.span {f}) g)
    {l:ℕ} (hl:0 < l) {t:Caps s} (ht:l • v ≤ t) :
    Upper (W.along k v hv) (pairIdeal f g) d
      ((d.factorial:ℝ) * vol₂ W.vol t a b / (l:ℝ) ^ d):=by
  apply W.pair_upper hv hf hg ha hb hr
  apply W.pair_lattice_of_volume W.ray_counts hd
  intro ε he
  refine ⟨l,t,hl,ht,?_⟩
  have hp: (0:ℝ) < (l:ℝ) ^ d:=by positivity
  exact (div_lt_iff₀ hp).mp (lt_add_of_pos_right _ he)

/-- Mixed length bound directly in terms of ordinary Euclidean volumes. -/
theorem pair_volume {d:ℕ} (hd:r = 2 + d) (hv: ∀ i,0 < v i)
    (hf:f ≠ 0) (hg:g ≠ 0) (ha:W.degrees f = a) (hb:g ∈ W.box k b)
    (hr:RegularMod (Ideal.span {f}) g)
    (T:Finset (Ideal (Jets k r))) (hT: ∀ P ∈ T,(pairIdeal f g).IsMinimalPrime P)
    {l:ℕ} (hl:0 < l) {t:Caps s} (ht:l • v ≤ t) :
    ∑ P ∈ T,(cycleWeight (pairIdeal f g) P:ℝ) * delta (W.along k v hv) P d ≤
      (d.factorial:ℝ) * vol₂ W.vol t a b / (l:ℝ) ^ d:=
  prime_budget _ _ T hT (W.pair_volume_upper hd hv hf hg ha hb hr hl ht)

/-- The upper bound passes to any limiting polarization of the volumes.
At a wall it suffices to approach from above. -/
theorem pair_limit {d:ℕ} (hd:r = 2 + d) (hv: ∀ i,0 < v i)
    (hf:f ≠ 0) (hg:g ≠ 0) (ha:W.degrees f = a) (hb:g ∈ W.box k b)
    (hr:RegularMod (Ideal.span {f}) g)
    (T:Finset (Ideal (Jets k r))) (hT: ∀ P ∈ T,(pairIdeal f g).IsMinimalPrime P)
    {B:ℝ} (hB:Tendsto (fun l:ℕ =>
      (d.factorial:ℝ) * vol₂ W.vol (l • v) a b / (l:ℝ) ^ d) atTop (𝓝 B)) :
    ∑ P ∈ T,(cycleWeight (pairIdeal f g) P:ℝ) * delta (W.along k v hv) P d ≤ B:=by
  by_contra! h
  obtain ⟨l,hlt,hl⟩:= (((tendsto_order.mp hB).2 _ h).and
    (eventually_gt_atTop (0:ℕ))).exists
  exact (not_lt_of_ge (W.pair_volume hd hv hf hg ha hb hr T hT hl le_rfl)) hlt

end Weights


/-! Low graph specialization. These are the cap coordinates used for
allocation 01, including the zero fifth-jet cap of the lower equation. -/

def graphDirection (b j:ℕ):Caps 3:= ![b - 1,j - 2,1]
def firstCap (b j:ℕ):Caps 3:= ![b,j,0]
def graphCap (b j:ℕ):Caps 3:= ![b,j + 1,1]
def lowerCap [c:ContactRegime87] : Caps 3 := ![capTotal97 c.tier,capIndex97 c.tier,0]

theorem graphDirection_pos {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j) :
    ∀ i,0 < graphDirection b j i:=by
  intro i
  fin_cases i <;> simp [graphDirection] <;> omega

/-- The four-dimensional estimate covers the singular pair, the lower
graph pair and the generator pair by changing the second slot and v. -/
theorem low_four_pair {f g:Jets K1_13_6.GenericField 4}
    (hf:Prime f) (hg:g ∉ Ideal.span {f}) {a b v:Caps 2}
    (hdeg:four.degrees f = a) (hbox:g ∈ four.box K1_13_6.GenericField b)
    (hv: ∀ i,0 < v i)
    (T:Finset (Ideal (Jets K1_13_6.GenericField 4)))
    (hT: ∀ P ∈ T,(pairIdeal f g).IsMinimalPrime P)
    {l:ℕ} (hl:0 < l) :
    ∑ P ∈ T,(cycleWeight (pairIdeal f g) P:ℝ) *
        delta (four.along K1_13_6.GenericField v hv) P 2 ≤
      (Nat.factorial 2:ℝ) * Weights.vol₂ four.vol (l • v) a b / (l:ℝ) ^ 2:=by
  have hprime:= (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hgn:g ≠ 0:=fun h => hg (h.symm ▸ (Ideal.span {f}).zero_mem)
  exact four.pair_volume (d:=2) rfl hv hf.ne_zero hgn hdeg hbox
    (RegularMod.of_prime hprime hg) T hT hl le_rfl

/-- The graph pair over the native field. Its hypotheses only use
the primality of the first equation and properness of the second. -/
theorem low_graph_pair {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j)
    {f g:Jets k 5} (hf:Prime f) (hg:g ∉ Ideal.span {f})
    (hdeg:five.degrees f = firstCap b j) (hbox:g ∈ five.box k (graphCap b j))
    (T:Finset (Ideal (Jets k 5))) (hT: ∀ P ∈ T,(pairIdeal f g).IsMinimalPrime P)
    {l:ℕ} (hl:0 < l) :
    ∑ P ∈ T,(cycleWeight (pairIdeal f g) P:ℝ) *
        delta (five.along k (graphDirection b j) (graphDirection_pos hb hj)) P 3 ≤
      (Nat.factorial 3:ℝ) * Weights.vol₂ five.vol (l • graphDirection b j)
        (firstCap b j) (graphCap b j) / (l:ℝ) ^ 3:=by
  have hprime:= (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hgn:g ≠ 0:=fun h => hg (h.symm ▸ (Ideal.span {f}).zero_mem)
  exact five.pair_volume (d:=3) rfl (graphDirection_pos hb hj) hf.ne_zero hgn hdeg
    hbox (RegularMod.of_prime hprime hg) T hT hl le_rfl

/-- The graph with the three-jet lower equation. The third multiplication
only needs to be regular for sufficiently large powers on the chosen ray. -/
theorem low_graph_triple [ContactRegime87] {K:Type*} [Field K] {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j)
    (I:Ideal (Jets k 5)) {F G U:Jets K 5} (hf:F ≠ 0) (hg:G ≠ 0) (hu:U ≠ 0)
    (hdeg:five.degrees F = firstCap b j) (hG:G ∈ five.box K (graphCap b j))
    (hU:U ∈ five.box K lowerCap) (hr:RegularMod (Ideal.span {F}) G)
    (hs:RegularMod (pairIdeal F G) U)
    (hspec: ∀ n:ℕ,sliceRank I (five.box k (n • graphDirection b j)) ≤
      sliceRank (pairIdeal F G ⊔ Ideal.span {U}) (five.box K (n • graphDirection b j)))
    (T:Finset (Ideal (Jets k 5))) (hT: ∀ P ∈ T,I.IsMinimalPrime P)
    {l:ℕ} (hl:0 < l) {t:Caps 3} (ht:l • graphDirection b j ≤ t)
    (h3: ∀ᶠ m:ℕ in atTop,five.ThirdRegular (F ^ m) (G ^ m) (U ^ m)
      (m • t) (m • firstCap b j) (m • graphCap b j) (m • lowerCap)) :
    ∑ P ∈ T,(cycleWeight I P:ℝ) *
        delta (five.along k (graphDirection b j) (graphDirection_pos hb hj)) P 2 ≤
      (Nat.factorial 2:ℝ) * Weights.vol₃ five.vol t
        (firstCap b j) (graphCap b j) lowerCap / (l:ℝ) ^ 2:=by
  let Good:=fun (m:ℕ) (w:Caps 3) => five.ThirdRegular (F ^ m) (G ^ m) (U ^ m)
    w (m • firstCap b j) (m • graphCap b j) (m • lowerCap)
  refine five.mixed_triple (graphDirection_pos hb hj) I hf hg hu hdeg hG hU hr hs
    hspec (Good:=Good) (fun _ _ h => h) ?_ T hT
  apply five.triple_lattice_of_volume five.ray_counts (d:=2) rfl
  intro ε he
  refine ⟨l,t,hl,ht,h3,?_⟩
  have hp: (0:ℝ) < (l:ℝ) ^ 2:=by positivity
  exact (div_lt_iff₀ hp).mp (lt_add_of_pos_right _ he)

/-- After computing the ordinary volume limit the low triple costs
12110 times the normalized price. Padding is allowed along the sequence. -/
theorem low_graph_triple_limit [ContactRegime87] {K:Type*} [Field K] {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j)
    (I:Ideal (Jets k 5)) {F G U:Jets K 5} (hf:F ≠ 0) (hg:G ≠ 0) (hu:U ≠ 0)
    (hdeg:five.degrees F = firstCap b j) (hG:G ∈ five.box K (graphCap b j))
    (hU:U ∈ five.box K lowerCap) (hr:RegularMod (Ideal.span {F}) G)
    (hs:RegularMod (pairIdeal F G) U)
    (hspec: ∀ n:ℕ,sliceRank I (five.box k (n • graphDirection b j)) ≤
      sliceRank (pairIdeal F G ⊔ Ideal.span {U}) (five.box K (n • graphDirection b j)))
    (T:Finset (Ideal (Jets k 5))) (hT: ∀ P ∈ T,I.IsMinimalPrime P)
    (t:ℕ → Caps 3) (ht: ∀ᶠ l:ℕ in atTop,l • graphDirection b j ≤ t l)
    (h3: ∀ᶠ l:ℕ in atTop,∀ᶠ m:ℕ in atTop,five.ThirdRegular (F ^ m) (G ^ m) (U ^ m)
      (m • t l) (m • firstCap b j) (m • graphCap b j) (m • lowerCap))
    {R₀:ℝ} (hvol:Tendsto (fun l:ℕ =>
      (Nat.factorial 2:ℝ) * Weights.vol₃ five.vol (t l)
        (firstCap b j) (graphCap b j) lowerCap / (l:ℝ) ^ 2) atTop (𝓝 (12110 * R₀))) :
    ∑ P ∈ T,(cycleWeight I P:ℝ) *
        delta (five.along k (graphDirection b j) (graphDirection_pos hb hj)) P 2 ≤
      12110 * R₀:=by
  by_contra! h
  have hsmall:= (tendsto_order.mp hvol).2 _ h
  obtain ⟨l,hlt,hl,htl,h3l⟩:= (hsmall.and
    ((eventually_gt_atTop (0:ℕ)).and (ht.and h3))).exists
  exact (not_lt_of_ge (low_graph_triple hb hj I hf hg hu hdeg hG hU hr hs hspec T hT
    hl htl h3l)) hlt


end
end Koala6979.Part23
