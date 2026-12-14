import ProximityPrize.SubmissionLower.Seed6981Factors
namespace Gap82.Quotient
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1000000
abbrev SeedVar := Option (Fin 3)
abbrev SeedRow (R : Type*) [CommSemiring R] := MvPolynomial SeedVar R
abbrev Exponent := SeedVar →₀ ℕ
structure Shape where
  b : ℕ
  j : ℕ
  t : ℕ
def secondBox : Shape := ⟨6820,2300,1150⟩
def jetTotal {R : Type*} [CommSemiring R] (F : SeedRow R) : ℕ :=
  F.weightedTotalDegree (fun i => i.elim 0 (fun _ => 1))
def jetIndex {R : Type*} [CommSemiring R] (F : SeedRow R) : ℕ :=
  F.weightedTotalDegree (fun i => i.elim 0 Fin.val)
def seedDegree {R : Type*} [CommSemiring R] (F : SeedRow R) : ℕ := F.degreeOf none
def Caps {R : Type*} [CommSemiring R] (a : Shape) (F : SeedRow R) : Prop :=
  jetTotal F ≤ a.b ∧ jetIndex F ≤ a.j ∧ F.degreeOf (some 2) ≤ a.t ∧
    seedDegree F ≤ 70000
def Caps27 {R : Type*} [CommSemiring R] (a : Shape) (F : SeedRow R) := Caps a F ∧ seedDegree F ≤ 28800
variable {GenericX : Type*} [Field GenericX]
local notation "GenericRow" => SeedRow GenericX
def slotExponent (q : ℕ × ℕ × ℕ × ℕ) : Exponent :=
  Finsupp.equivFunOnFinite.symm (fun i => i.elim q.2.2.2 (![q.2.2.1, q.2.1, q.1] ·))
theorem sum_value_choices {k : ℕ} (hk : k ≤ 1150) :
    (∑ j ∈ Finset.range (2301 - 2*k), (6821 - k - j)) = (2301 - 2*k) * 5671 := by
  let n := 2301 - 2*k
  have hpair : (∑ j ∈ Finset.range n, (6821 - k - j)) +
      (∑ j ∈ Finset.range n, (6821 - k - (n - 1 - j))) = n * (5671 + 5671) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ Finset.range n, (5671 + 5671) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        dsimp [n] at hj' ⊢
        omega
      _ = _ := by simp
  let s := ∑ j ∈ Finset.range n, (6821 - k - j)
  have hs : (∑ j ∈ Finset.range n, (6821 - k - (n - 1 - j))) = s :=
    Finset.sum_range_reflect (fun j => 6821 - k - j) n
  rw [hs, Nat.mul_add] at hpair
  change s + s = n * 5671 + n * 5671 at hpair
  change s = n * 5671
  omega
theorem sum_odds (n : ℕ) : (∑ k ∈ Finset.range n, (2*k + 1)) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
theorem sum_index_choices (a : ℕ) :
    (∑ k ∈ Finset.Ico a 1151, (2301 - 2*k)) = (1151 - a)^2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  let n := 1151 - a
  calc
    _ = ∑ k ∈ Finset.range n, (2 * (n - 1 - k) + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      dsimp [n] at hk' ⊢
      omega
    _ = _ := by
      rw [Finset.sum_range_reflect (fun k => 2*k + 1) n, sum_odds]
theorem rank_le_coeffs {σ 𝕜 : Type*} [Field 𝕜]
    (A : Finset (σ →₀ ℕ)) {r : ℕ} (e : Fin r → MvPolynomial σ 𝕜)
    (he : LinearIndependent 𝕜 e)
    (h : ∀ R ∈ Submodule.span 𝕜 (Set.range e), R ≠ 0 → ∃ m ∈ A, R.coeff m ≠ 0) :
    r ≤ A.card := by
  classical
  let V := Submodule.span 𝕜 (Set.range e)
  let proj : MvPolynomial σ 𝕜 →ₗ[𝕜] (↥A → 𝕜) :=
    LinearMap.pi fun m => MvPolynomial.lcoeff 𝕜 m.val
  let L := proj.comp V.subtype
  have hker : LinearMap.ker L = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro R hR
    apply Subtype.ext
    change R.val = 0
    by_contra hn
    obtain ⟨m, hm, hcoeff⟩ := h R.val R.property hn
    exact hcoeff (congrFun hR ⟨m, hm⟩)
  have hli : LinearIndependent 𝕜
      (fun i => (⟨e i, Submodule.subset_span (Set.mem_range_self i)⟩ : V)) :=
    LinearIndependent.of_comp V.subtype he
  have hr : Fintype.card (Fin r) ≤ Module.finrank 𝕜 (↥A → 𝕜) :=
    (hli.map' L hker).fintype_card_le_finrank
  simpa only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hr
theorem sum_squares (n : ℕ) :
    6 * (∑ k ∈ Finset.range n, (n - k)^2) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [Nat.mul_add, ih]
    ring
open MvPolynomial
def multiples (D : GenericRow) : Submodule GenericX GenericRow :=
  (Ideal.span {D}).restrictScalars GenericX
theorem mem_multiples {F D : GenericRow} : F ∈ multiples D ↔ D ∣ F :=
  Ideal.mem_span_singleton
theorem weighted_pow (v : SeedVar → ℕ) (D : GenericRow) (hD : D ≠ 0) (n : ℕ) :
    (D ^ n).weightedTotalDegree v = n * D.weightedTotalDegree v := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← MvPolynomial.C_1, MvPolynomial.weightedTotalDegree_C]
  | succ n ih =>
    rw [pow_succ, MvPolynomial.weightedTotalDegree_mul v _ _ (pow_ne_zero _ hD) hD,
      ih, Nat.succ_mul]
@[irreducible] def tuples (b j k u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (1151-k)).biUnion (fun a =>
    (Finset.range (2301-j-2*a)).biUnion (fun q =>
      (Finset.range (6821-b-a-q)).biUnion (fun i =>
        (Finset.range (28801-u)).image (fun z => (a,q,i,z)))))

private theorem exponent_mem {b j k u : ℕ} {m : Exponent}
    (hB : b + (m (some 0) + m (some 1) + m (some 2)) ≤ 6820)
    (hJ : j + (m (some 1) + 2 * m (some 2)) ≤ 2300)
    (hT : k + m (some 2) ≤ 1150)
    (hU : u + m none ≤ 28800) :
    m ∈ (tuples b j k u).image slotExponent := by
  refine Finset.mem_image.mpr ⟨(m (some 2), m (some 1), m (some 0), m none), ?_, ?_⟩
  · simp only [tuples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨m (some 2), by omega, m (some 1), by omega, m (some 0), by omega, m none, by omega, rfl⟩
  · ext i
    cases i with
    | none => simp [slotExponent]
    | some i => fin_cases i <;> simp [slotExponent]

private theorem quotient_degree (v : SeedVar → ℕ) {D Q : GenericRow}
    (hD : D ≠ 0) (hQ : Q ≠ 0) (n : ℕ) :
    (D^n*Q).weightedTotalDegree v = n * D.weightedTotalDegree v + Q.weightedTotalDegree v := by
  rw [weightedTotalDegree_mul v _ _ (pow_ne_zero n hD) hQ, weighted_pow _ _ hD]

private theorem quotient_caps {D Q : GenericRow} (hD : D ≠ 0) (hQ : Q ≠ 0)
    {n : ℕ} (hc : Caps27 secondBox (D^n*Q)) :
    n * jetTotal D + jetTotal Q ≤ 6820 ∧
    n * jetIndex D + jetIndex Q ≤ 2300 ∧
    n * D.degreeOf (some 2) + Q.degreeOf (some 2) ≤ 1150 ∧
    n * seedDegree D + seedDegree Q ≤ 28800 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [secondBox, jetTotal, quotient_degree _ hD hQ] using hc.1.1
  · simpa only [secondBox, jetIndex, quotient_degree _ hD hQ] using hc.1.2.1
  · let v : SeedVar → ℕ := Pi.single (some 2) 1
    have eq := quotient_degree v hD hQ n
    simp only [v, weightedTotalDegree_piSingle] at eq
    rw [← eq]
    exact hc.1.2.2.1
  · let v : SeedVar → ℕ := Pi.single none 1
    have eq := quotient_degree v hD hQ n
    simp only [v, weightedTotalDegree_piSingle] at eq
    unfold seedDegree
    rw [← eq]
    exact hc.2

private theorem exponent_caps {Q : GenericRow} {m : Exponent} (hm : m ∈ Q.support) :
    m (some 0) + m (some 1) + m (some 2) ≤ jetTotal Q ∧
    m (some 1) + 2 * m (some 2) ≤ jetIndex Q ∧
    m (some 2) ≤ Q.degreeOf (some 2) ∧ m none ≤ seedDegree Q := by
  refine ⟨?_, ?_, le_degreeOf_of_mem_support _ hm, le_degreeOf_of_mem_support _ hm⟩
  · simpa [jetTotal, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, Nat.add_assoc, Nat.nsmul_eq_mul, Nat.mul_one, Nat.mul_zero] using
        (le_weightedTotalDegree (fun i : SeedVar => i.elim (0 : ℕ) (fun _ => 1)) hm)
  · simpa [jetIndex, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, Nat.nsmul_eq_mul, Nat.mul_comm] using
        (le_weightedTotalDegree (fun i : SeedVar => i.elim 0 Fin.val) hm)

private theorem independent_quotients {V : Submodule GenericX GenericRow} {r : ℕ}
    {f : GenericRow}
    (hb : ∃ u : Fin r → GenericRow, LinearIndependent GenericX u ∧ ∀ i, u i ∈ V)
    (hdvd : V ≤ multiples f) :
    ∃ q : Fin r → GenericRow, LinearIndependent GenericX q ∧
      ∀ Q ∈ Submodule.span GenericX (Set.range q), f * Q ∈ V := by
  obtain ⟨u, hu, hs⟩ := hb
  choose q hq using fun i => mem_multiples.mp (hdvd (hs i))
  let mul := LinearMap.mulLeft GenericX f
  have hmul : mul ∘ q = u := funext (fun i => (hq i).symm)
  have hspan : Submodule.span GenericX (Set.range q) ≤ V.comap mul := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f * q i ∈ V
    rw [← hq i]
    exact hs i
  exact ⟨q, LinearIndependent.of_comp mul (hmul.symm ▸ hu), fun _ hQ => hspan hQ⟩
private theorem blocks (e : ℕ) (he : 0 < e) (q : ℕ → ℕ) (n : ℕ) :
    (∑ t ∈ Finset.range (n * e), q (t / e)) = e * ∑ k ∈ Finset.range n, q k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.mul_add]
    congr 1
    calc
      (∑ t ∈ Finset.range e, q ((n * e + t) / e)) =
          ∑ _ ∈ Finset.range e, q n := by
        apply Finset.sum_congr rfl
        intro t ht
        have ht' := Finset.mem_range.mp ht
        rw [Nat.mul_comm n e, Nat.mul_add_div he, Nat.div_eq_of_lt ht', Nat.add_zero]
      _ = _ := by simp
theorem cutoff_sum_le {W e n : ℕ} (he : 0 < e) (r q : ℕ → ℕ)
    (h : ∀ t ≤ W, r t ≤ q ((W - t) / e)) (hz : ∀ k, n ≤ k → q k = 0) :
    (∑ t ∈ Finset.range (W + 1), r t) ≤ e * ∑ k ∈ Finset.range n, q k := by
  calc
    _ ≤ ∑ t ∈ Finset.range (W + 1), q ((W - t) / e) :=
      Finset.sum_le_sum fun t ht => h t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
    _ = ∑ t ∈ Finset.range (W + 1), q (t / e) := by
      simpa only [Nat.add_sub_cancel] using
        (Finset.sum_range_reflect (fun t => q (t / e)) (W + 1))
    _ ≤ _ := by
      rw [← blocks e he q n]
      by_cases hW : W + 1 ≤ n * e
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hW) (fun _ _ _ => Nat.zero_le _)
      · have hs := Finset.range_mono (show n * e ≤ W + 1 by omega)
        refine (Finset.sum_subset hs ?_).ge
        intro t _ ht
        apply hz
        apply (Nat.le_div_iff_mul_le he).mpr
        exact Nat.le_of_not_gt (fun hlt => ht (Finset.mem_range.mpr hlt))

def qslots (a : ℕ) := (28801-a)*5671*(1151-a)^2
private theorem tuplim (a : ℕ) : (tuples a (2*a) a a).card ≤ qslots a := by
  unfold tuples
  calc
    _ ≤ ∑ k ∈ Finset.range (1151-a), ∑ j ∈ Finset.range (2301-2*a-2*k),
        ∑ _ ∈ Finset.range (6821-a-k-j), (28801-a) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.card_image_le.trans (le_of_eq (Finset.card_range _))
    _ = _ := by
      unfold qslots
      rw [← sum_index_choices, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      simp_rw [show 2301-2*a-2*k = 2301-2*(a+k) by omega, show 6821-a-k = 6821-(a+k) by omega]
      rw [← Finset.sum_mul, sum_value_choices (by omega : a+k ≤ 1150)]
      ring

theorem quotient_rank {D : GenericRow} {r a : ℕ} {V : Submodule GenericX GenericRow}
    (hD : D ≠ 0) (hz : 1 ≤ D.degreeOf (some 2)) (hs : 1 ≤ seedDegree D)
    (hc : ∀ F ∈ V, Caps27 secondBox F)
    (hb : ∃ u : Fin r → GenericRow, LinearIndependent GenericX u ∧ ∀ i, u i ∈ V)
    (hd : V ≤ multiples (D ^ a)) : r ≤ qslots a := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup D.support
    (MvPolynomial.support_nonempty.mpr hD) (fun u => u (some 2))
  rw [MvPolynomial.degreeOf_eq_sup, he] at hz
  obtain ⟨b,j,_,_⟩ := exponent_caps hm
  have hb' := Nat.mul_le_mul_left a (show 1 ≤ jetTotal D by omega)
  have hj' := Nat.mul_le_mul_left a (show 2 ≤ jetIndex D by omega)
  have ht' := Nat.mul_le_mul_left a (show 1 ≤ D.degreeOf (some 2) by rw [MvPolynomial.degreeOf_eq_sup, he]; exact hz)
  have hu' := Nat.mul_le_mul_left a hs
  obtain ⟨q, hi, hmap⟩ := independent_quotients hb hd
  refine (rank_le_coeffs ((tuples a (2*a) a a).image slotExponent) q hi ?_).trans
    (Finset.card_image_le.trans (tuplim a))
  intro Q hQ hn
  obtain ⟨e, he'⟩ := support_nonempty.mpr hn
  obtain ⟨qb,qj,qt,qu⟩ := quotient_caps hD hn (hc _ (hmap Q hQ))
  obtain ⟨eb,ej,et,eu⟩ := exponent_caps he'
  simp only [Nat.mul_one, Nat.mul_comm a 2] at hb' hj' ht' hu'
  exact ⟨e, exponent_mem (by omega) (by omega) (by omega) (by omega), mem_support_iff.mp he'⟩

set_option maxRecDepth 20000
theorem sum_qslots : ∑ k ∈ Finset.range 1150, qslots (1+k) = 82080347649265625 := by
  let f (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun i z => z + qslots (1+i)) n
  have eq (n : ℕ) : ∑ k ∈ Finset.range n, qslots (1+k) = f n := by
    induction n with
    | zero => simp [f]
    | succ n ih => rw [Finset.sum_range_succ, ih]
  rw [eq]
  decide +kernel

theorem top_exclusion {W e : ℕ} (he : 0 < e) (r : ℕ → ℕ)
    (hr : e * 82080347649265625 < ∑ t ∈ Finset.range (W+1), r t)
    (h : ∀ t ≤ W, r t ≤ qslots (1+(W-t)/e)) : False := by
  have hb := cutoff_sum_le (W := W) (n := 1150) he r (fun k => qslots (1+k)) h
    (fun k hk => by simp [qslots, show 1151-(1+k)=0 by omega])
  rw [sum_qslots] at hb
  exact (not_lt_of_ge hb) hr
end
end Gap82.Quotient
