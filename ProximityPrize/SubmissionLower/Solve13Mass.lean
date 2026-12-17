import ProximityPrize.SubmissionLower.Solve13Curve

/-! Pointwise allocation of the order of a proper divisor, via the lengths
of infinitesimal neighbourhoods.  Embedded point contributions are bounded
uniformly in the order of the neighbourhood. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Solve13
noncomputable section

open Finset
open Part26 (NativeJets)
open Proof06 (Surface)
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight cycleLength_step
  cycleLength_eq_zero_of_not_le cycleLength_self exists_prime_colon)
open MvPolynomial (affineHilbertPolynomial)
open scoped Classical BigOperators ENat

variable {I J M P C:Surface} {x:NativeJets}

abbrev dim (I:Surface):= (affineHilbertPolynomial I).natDegree

theorem drop_dim (hp:P.IsPrime) (hm:M.IsPrime) (lt:P < M):dim M < dim P:=by
  letI:=hp
  letI:=hm
  obtain ⟨y,hy,hy'⟩:=Set.not_subset.mp
    (show ¬ (M:Set NativeJets) ⊆ (P:Set NativeJets) from lt.not_ge)
  have le:P ⊔ Ideal.span {y} ≤ M:=sup_le lt.le ((Ideal.span_singleton_le_iff_mem _).mpr hy)
  obtain ⟨T,hT,hTM⟩:=Ideal.exists_minimalPrimes_le le
  have step:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hy' hT
  have down:=MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hTM
  unfold dim
  omega

theorem finite_len (hm:J.IsMinimalPrime M) :
    @cycleLength _ _ J M hm.isPrime = (cycleWeight J M:ℕ∞):=by
  let V:=Part23.four.along K1_13_6.GenericField (![1,1]:Part23.Caps 2)
    (by intro i; fin_cases i <;> exact Nat.zero_lt_one)
  have h:= (Part23.prime_filtration V J ∅
    (fun _ h => (notMem_empty _ h).elim)).1 M hm
  unfold cycleWeight
  rw [dite_eq_left hm.isPrime]
  exact (ENat.natCast_toNat h).symm

section AtPoint

variable [hm:M.IsPrime]

theorem len_mono (h:I ≤ J):cycleLength J M ≤ cycleLength I M:=by
  have le:=Ideal.map_mono (f:=algebraMap NativeJets (Localization.AtPrime M)) h
  exact Module.length_le_of_surjective (Submodule.factor le) (Submodule.factor_surjective le)

/-- A lower estimate independent of every divisor and its order. -/
def Growth (P M:Surface) [M.IsPrime]:Prop:=
  ∀ n:ℕ,((n*n:ℕ):ℕ∞) ≤ 2 * cycleLength (P ⊔ M^n) M

theorem power_upper (hp:P.IsPrime) (hx:x ∉ P) (hM:x ∈ M)
    (hc: (P ⊔ Ideal.span {x}).IsMinimalPrime M) (n:ℕ) :
    cycleLength (P ⊔ M^n) M ≤ ((n * cycleWeight (P ⊔ Ideal.span {x}) M:ℕ):ℕ∞):=by
  have h:cycleLength (P ⊔ Ideal.span {x^n}) M =
      (n:ℕ∞) * cycleLength (P ⊔ Ideal.span {x}) M:=
    Part24.length_cut_pow (Part24.regular_of_proper hp hx) n ⟨M,hm⟩
  rw [Nat.cast_mul,← finite_len hc,← h]
  exact len_mono (sup_le_sup_left
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hM n)) _)

theorem proper_below (hp:P.IsPrime) (vol:Growth P M)
    (hx:x ∉ P) (hc: (P ⊔ Ideal.span {x}).IsMinimalPrime M):False:=by
  let w:=cycleWeight (P ⊔ Ideal.span {x}) M
  have hm' :x ∈ M:=hc.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have h:= (vol (2*w+1)).trans
    (mul_le_mul_of_nonneg_left (power_upper hp hx hm' hc (2*w+1)) (zero_le: (0:ℕ∞) ≤ 2))
  have e: (2*w+1)*(2*w+1) ≤ 2*((2*w+1)*w):=by exact_mod_cast h
  nlinarith

theorem curve_minimal (hc:C.IsPrime) (hd:dim C = 1) (hle:C ≤ M)
    (hx:x ∉ C) (hx' :x ∈ M): (C ⊔ Ideal.span {x}).IsMinimalPrime M:=by
  refine ⟨⟨hm,sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr hx')⟩,?_⟩
  intro D hD le
  have hcD:C < D:=lt_of_le_not_ge (le_sup_left.trans hD.2)
    (fun e => hx (e (hD.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
  by_contra no
  have a:=drop_dim hc hD.1 hcD
  have b:=drop_dim hD.1 hm (lt_of_le_not_ge le no)
  omega

def PointMass (C M:Surface) (w:ℕ):Prop:=
  C < M ∧ ∀ y:NativeJets,y ∉ C → y ∈ M →
    (C ⊔ Ideal.span {y}).IsMinimalPrime M ∧ w ≤ cycleWeight (C ⊔ Ideal.span {y}) M

theorem least_section (hc:C.IsPrime) (hd:dim C = 1) (lt:C < M) :
    ∃ w,PointMass C M w ∧
      ∀ n:ℕ,cycleLength (C ⊔ M^n) M ≤ ((n*w:ℕ):ℕ∞):=by
  obtain ⟨y,hy,hout⟩:=Set.not_subset.mp
    (show ¬ (M:Set NativeJets) ⊆ (C:Set NativeJets) from lt.not_ge)
  have hex: ∃ k:ℕ,∃ u:NativeJets,u ∉ C ∧ u ∈ M ∧
      cycleWeight (C ⊔ Ideal.span {u}) M = k:= ⟨_,y,hout,hy,rfl⟩
  obtain ⟨u,hu,hm',he⟩:=Nat.find_spec hex
  refine ⟨Nat.find hex,⟨lt,fun v hv hv' => ⟨curve_minimal hc hd lt.le hv hv',
    Nat.find_min' hex ⟨v,hv,hv',rfl⟩⟩⟩,fun n => ?_⟩
  rw [← he]
  exact power_upper hc hu hm' (curve_minimal hc hd lt.le hu hm') n

/-- A colon step with an arbitrary extra ideal. This is the upper
inequality, in the opposite direction from restriction of a degree slice. -/
theorem len_step (I D:Surface) (g:NativeJets) :
    cycleLength (I ⊔ D) M ≤ cycleLength (I.colon {g} ⊔ D) M +
      cycleLength ((I ⊔ Ideal.span {g}) ⊔ D) M:=by
  rw [cycleLength_step _ _ g,sup_right_comm I D (Ideal.span {g})]
  refine add_le_add (len_mono (sup_le ?_ (le_sup_right.trans Ideal.le_colon))) le_rfl
  intro z hz
  rw [Submodule.mem_colon_singleton] at hz ⊢
  exact Ideal.mem_sup_left hz

/-- The constant absorbs the embedded factors of the filtration which
contract to the point. Off-point factors cost zero. -/
theorem local_linear (T:Finset Surface) (w:Surface → ℕ)
    (hT: ∀ C ∈ T,J.IsMinimalPrime C)
    (all: ∀ C:Surface,C.IsPrime → J ≤ C → C < M → C ∈ T)
    (hw: ∀ C ∈ T,∀ n:ℕ,cycleLength (C ⊔ M^n) M ≤ ((n*w C:ℕ):ℕ∞)) :
    ∃ c:ℕ,∀ n:ℕ,cycleLength (J ⊔ M^n) M ≤
      ((c + n * ∑ C ∈ T,cycleWeight J C * w C:ℕ):ℕ∞):=by
  suffices aux: ∀ I:Surface,J ≤ I →
      (∀ C ∈ T,∀ h:C.IsPrime,@cycleLength _ _ I C h ≠ ⊤) ∧
      ∃ c:ℕ,∀ n:ℕ,cycleLength (I ⊔ M^n) M ≤
        ((c + n * ∑ C ∈ T,cycleWeight I C * w C:ℕ):ℕ∞) from (aux J le_rfl).2
  intro I
  induction I using WellFounded.induction (wellFounded_gt (α:=Surface)) with
  | h I ih =>
    intro hJI
    by_cases ht:I = ⊤
    · subst I
      refine ⟨fun C _ h => ?_,0,fun n => ?_⟩
      · rw [@cycleLength_eq_zero_of_not_le _ _ ⊤ C h (by simpa using h.ne_top)]
        simp
      · rw [top_sup_eq,cycleLength_eq_zero_of_not_le (by simpa using hm.ne_top: ¬ (⊤ :Surface) ≤ M)]
        exact zero_le
    obtain ⟨g,hg,hA⟩:=exists_prime_colon I ht
    let A:=I.colon {g}
    let B:=I ⊔ Ideal.span {g}
    have hJA:J ≤ A:=hJI.trans Ideal.le_colon
    have hIB:I < B:=lt_of_le_not_ge le_sup_left
      (fun e => hg (e (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    obtain ⟨fin,c,bd⟩:=ih B hIB (hJI.trans hIB.le)
    have ind (C:Surface) (hC:C ∈ T) (hc:C.IsPrime) :
        @cycleLength _ _ A C hc = if C = A then 1 else 0:=by
      split_ifs with e
      · subst C
        exact @cycleLength_self _ _ A hc
      exact @cycleLength_eq_zero_of_not_le _ _ A C hc
        (fun le => e (le_antisymm ((hT C hC).2 ⟨hA,hJA⟩ le) le))
    have finA (C:Surface) (hC:C ∈ T) (hc:C.IsPrime) :
        @cycleLength _ _ A C hc ≠ ⊤ :=by rw [ind C hC hc]; split <;> simp
    have weight (C:Surface) (hC:C ∈ T) :
        cycleWeight I C = cycleWeight B C + (if C = A then 1 else 0):=by
      have hc:= (hT C hC).isPrime
      simp only [cycleWeight,dite_eq_left hc]
      rw [cycleLength_step I C g,ENat.toNat_add (finA C hC hc) (fin C hC hc),ind C hC hc]
      split_ifs <;> simp [add_comm]
    have total: (∑ C ∈ T,cycleWeight I C * w C) =
        (∑ C ∈ T,cycleWeight B C * w C) + (if A ∈ T then w A else 0):=by
      rw [← Finset.sum_ite_eq' T A w,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun C hC => by rw [weight C hC,add_mul,ite_mul,one_mul,zero_mul]
    refine ⟨fun C hC hc => ?_,c+1,fun n => ?_⟩
    · rw [@cycleLength_step _ _ I C hc g]
      exact WithTop.add_ne_top.mpr ⟨finA C hC hc,fin C hC hc⟩
    have up:cycleLength (A ⊔ M^n) M ≤ ((1 + n*(if A ∈ T then w A else 0):ℕ):ℕ∞):=by
      by_cases h:A ≤ M
      · rcases h.eq_or_lt with e | lt
        · have h' :=len_mono (M:=M) (show M ≤ A ⊔ M^n from e.ge.trans le_sup_left)
          rw [cycleLength_self] at h'
          exact h'.trans (by exact_mod_cast (Nat.le_add_right 1 _))
        have mem:=all A hA hJA lt
        rw [if_pos mem]
        exact (hw A mem n).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
      rw [cycleLength_eq_zero_of_not_le (fun he => h (le_sup_left.trans he): ¬ A ⊔ M^n ≤ M)]
      exact zero_le
    refine (len_step I (M^n) g).trans ((add_le_add up (bd n)).trans_eq ?_)
    rw [total,← Nat.cast_add]
    congr 1
    ring

theorem step_order {r:ℕ} (h:x ∈ M^r ⊔ P) (n:ℕ) :
    cycleLength (P ⊔ M^(n+r)) M ≤ cycleLength (P ⊔ M^n) M +
      cycleLength ((P ⊔ Ideal.span {x}) ⊔ M^(n+r)) M:=by
  rw [cycleLength_step _ _ x,sup_right_comm P (M^(n+r)) (Ideal.span {x})]
  refine add_le_add (len_mono (sup_le (le_sup_left.trans Ideal.le_colon) ?_)) le_rfl
  intro z hz
  rw [Submodule.mem_colon_singleton,smul_eq_mul,pow_add]
  obtain ⟨u,hu,v,hv,e⟩:=Submodule.mem_sup.mp h
  rw [← e,mul_add]
  exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_mul hz hu))
    (Ideal.mem_sup_left (P.mul_mem_left _ hv))

theorem mass_ge (vol:Growth P M) {r c a:ℕ} (hr:0 < r)
    (h:x ∈ M^r ⊔ P)
    (bound: ∀ n:ℕ,cycleLength ((P ⊔ Ideal.span {x}) ⊔ M^n) M ≤
      ((c+n*a:ℕ):ℕ∞)):r ≤ a:=by
  have up (n:ℕ):2 * cycleLength (P ⊔ M^(n*r)) M ≤
      ((2*n*c + n*(n+1)*r*a:ℕ):ℕ∞):=by
    induction n with
    | zero =>
      rw [zero_mul,pow_zero,Ideal.one_eq_top,sup_top_eq,
        cycleLength_eq_zero_of_not_le (by simpa using hm.ne_top: ¬ (⊤ :Surface) ≤ M)]
      simp
    | succ n ih =>
      rw [Nat.succ_mul]
      refine (mul_le_mul_of_nonneg_left (step_order h (n*r)) (zero_le: (0:ℕ∞) ≤ 2)).trans ?_
      rw [mul_add]
      refine (add_le_add ih (mul_le_mul_of_nonneg_left (bound (n*r+r))
        (zero_le: (0:ℕ∞) ≤ 2))).trans_eq ?_
      push_cast
      ring
  by_contra! lt
  let n:=2*c+r*a+1
  have ineq:n*r*(n*r) ≤ 2*n*c + n*(n+1)*r*a:=
    ENat.natCast_le_natCast.mp ((vol (n*r)).trans (up n))
  have hn:2*c+r*a < n:=Nat.lt_succ_self _
  have h1:=Nat.mul_le_mul_left (n*n*r) (show a+1 ≤ r from lt)
  have h2:=Nat.mul_le_mul_left (n*n) (show 1 ≤ r from hr)
  have h3:=Nat.mul_lt_mul_of_pos_left hn (show 0 < n from Nat.zero_lt_succ _)
  nlinarith only [ineq,h1,h2,h3]

/-- The full pointwise demand follows just from quadratic growth on the
parent. The weights work simultaneously for all proper last sections. -/
theorem allocate (hp:P.IsPrime) (hd:dim P = 2) (vol:Growth P M)
    (hx:x ∉ P) {r:ℕ} (hr:0 < r) (h:x ∈ M^r ⊔ P) :
    let J:=P ⊔ Ideal.span {x}
    ∃ w:Surface → ℕ,
      r ≤ ∑ C ∈ J.minimalPrimesFinset,cycleWeight J C * w C ∧
      ∀ C ∈ J.minimalPrimesFinset,0 < w C → PointMass C M (w C):=by
  letI:=hp
  let J:=P ⊔ Ideal.span {x}
  let T:=J.minimalPrimesFinset
  have hT (C:Surface) (hc:C ∈ T):J.IsMinimalPrime C:=
    Ideal.mem_minimalPrimesFinset.mp hc
  have one (C:Surface) (hc:C ∈ T):dim C = 1:=by
    have h1:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hx (hT C hc)
    unfold dim at hd ⊢
    omega
  have all (A:Surface) (ha:A.IsPrime) (le:J ≤ A) (lt:A < M):A ∈ T:=by
    letI:=ha
    obtain ⟨C,hc,hca⟩:=Ideal.exists_minimalPrimes_le le
    have mem:C ∈ T:=Ideal.mem_minimalPrimesFinset.mpr hc
    rcases hca.eq_or_lt with e | hlt
    · exact e ▸ mem
    have h1:=one C mem
    have h2:=drop_dim hc.isPrime ha hlt
    have h3:=drop_dim ha hm lt
    omega
  have pick (C:Surface): ∃ w:ℕ,C ∈ T →
      (0 < w → PointMass C M w) ∧
      ∀ n:ℕ,cycleLength (C ⊔ M^n) M ≤ ((n*w:ℕ):ℕ∞):=by
    by_cases hc:C ∈ T
    · by_cases le:C ≤ M
      · have lt:C < M:=lt_of_le_of_ne le
          (fun e => proper_below hp vol hx (e ▸ hT C hc))
        obtain ⟨w,hw,upper⟩:=least_section (hT C hc).isPrime (one C hc) lt
        exact ⟨w,fun _ => ⟨fun _ => hw,upper⟩⟩
      refine ⟨0,fun _ => ⟨fun h => (Nat.lt_irrefl 0 h).elim,fun n => ?_⟩⟩
      rw [cycleLength_eq_zero_of_not_le (fun e => le (le_sup_left.trans e): ¬ C ⊔ M^n ≤ M)]
      exact zero_le
    exact ⟨0,fun h => (hc h).elim⟩
  choose w hw using pick
  obtain ⟨c,upper⟩:=local_linear T w hT all (fun C hc => (hw C hc).2)
  exact ⟨w,mass_ge vol hr h upper,fun C hc => (hw C hc).1⟩

end AtPoint


end
end Koala6979.Solve13
