import ProximityPrize.SubmissionLower.RelaySum66

/-! A degree projection for the one-seed Plücker bank. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
section
namespace RelayCap66
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4
def Caps27 (c : ℕ) {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ c
end
end RelayCap66
end
section
namespace RelayCap66Slots
noncomputable section
open K1 K1_13 K1_13_4
open K1_13_4_4 (capSpace mem_capSpace toGeneric_caps toGeneric_injective)
open RelayCap66 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024
open K1_13_4_4 (Exponent slotExponent sum_value_choices sum_index_choices sum_odds rank_le_coeffs sum_squares)
variable {relaySeedBound : ℕ}
def capSpace27 (relaySeedBound : ℕ) (a : Shape) : Submodule GenericX GenericRow :=
  capSpace a ⊓
  MvPolynomial.restrictWeightedDegree (Pi.single (none : SeedVar) 1) relaySeedBound
theorem mem_capSpace27 {a : Shape} {F : GenericRow} : F ∈ capSpace27 relaySeedBound a ↔ Caps27 relaySeedBound a F := by
  classical
  simp only [capSpace27, Submodule.mem_inf, mem_capSpace,
    MvPolynomial.mem_restrictWeightedDegree_iff_weightedTotalDegree_le,
    MvPolynomial.weightedTotalDegree_piSingle, Caps27, seedDegree]
def shape66 : Shape := ⟨6820,2270,1135⟩
end
end RelayCap66Slots
end

namespace Koala7000.Relay66
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_3
def weightAt80 (cap:ℕ) (a:SeedVar →₀ ℕ):ℕ:=
  (3 * cap) * a none + 47729 * a.some.degree

theorem weightAt80_add (cap:ℕ) (a b:SeedVar →₀ ℕ) :
    weightAt80 cap (a + b) = weightAt80 cap a + weightAt80 cap b:=by
  have hd: (a + b).some.degree = a.some.degree + b.some.degree:=by
    change ((a + b).some.sum fun _ n => n) = (a.some.sum fun _ n => n) + (b.some.sum fun _ n => n)
    have hs: (a + b).some = a.some + b.some:=by ext i; rfl
    rw [hs,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  unfold weightAt80
  rw [Finsupp.add_apply,hd,Nat.mul_add,Nat.mul_add]
  omega

theorem weightAt80_le_71 (cap:ℕ) (a:SeedVar →₀ ℕ) :
    weightAt80 cap a ≤ Koala6971.HeightContact.weightAt cap a:=by
  unfold weightAt80 Koala6971.HeightContact.weightAt
  omega

def OrderAtHeight80 (cap:ℕ) (F:GenericRow) (z:GenericX) (y:Fin 3 → GenericX) (d:ℕ):Prop:=
  ∀ a ∈ (K1_13_4.translate (atPoint z y) F).support,d ≤ weightAt80 cap a

theorem orderAtHeight80_iff_coeff {cap d:ℕ} {F:GenericRow} {z:GenericX}
    {y:Fin 3 → GenericX} :
    OrderAtHeight80 cap F z y d ↔
      ∀ a,weightAt80 cap a < d → (K1_13_4.translate (atPoint z y) F).coeff a = 0:=by
  constructor
  · intro h a ha
    by_contra hne
    exact (Nat.not_lt_of_ge (h a (MvPolynomial.mem_support_iff.mpr hne))) ha
  · intro h a ha
    by_contra! hlt
    exact (MvPolynomial.mem_support_iff.mp ha) (h a hlt)

theorem translated_const80 (F:GenericRow) (z:GenericX) (y:Fin 3 → GenericX) :
    (K1_13_4.translate (atPoint z y) F).coeff 0 = MvPolynomial.eval (atPoint z y) F:=by
  let e:GenericRow →+* GenericX:=MvPolynomial.eval (fun _ => 0)
  have he:e.comp (K1_13_4.translate (atPoint z y)) = MvPolynomial.eval (atPoint z y):=by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [e,K1_13_4.translate]
    · intro i; simp [e,K1_13_4.translate]
  rw [← MvPolynomial.constantCoeff_eq,← MvPolynomial.eval_zero']
  exact DFunLike.congr_fun he F

end
end Koala7000.Relay66

namespace RelayCap66Slots
noncomputable section
open K1 K1_13 K1_13_4 Koala7000.Relay66
open RelayCap66 (Caps27)
open scoped Polynomial
variable {Γ : Finset K} {s : K → Polynomial K} {y t : ℕ} {P : PoleData Γ s}

/-- Depth t is measured backwards from a fixed ceiling above all physical weights. -/
def layerSpan (y : ℕ) (P : PoleData Γ s) (t : ℕ) : Submodule GenericX GenericRow where
  carrier := {Q | Q ∈ capSpace27 y shape66 ∧ ∀ γ ∈ Γ,
    OrderAtHeight80 446 Q (inclConst (P.z γ)) (trajectory (extend (s γ))) (901083706-t)}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => by
    apply orderAtHeight80_iff_coeff.mpr
    intro a _
    simp⟩
  add_mem' := by
    rintro f g ⟨cf,hf⟩ ⟨cg,hg⟩
    refine ⟨Submodule.add_mem _ cf cg,fun γ hγ => orderAtHeight80_iff_coeff.mpr ?_⟩
    intro a ha
    rw [map_add,MvPolynomial.coeff_add,orderAtHeight80_iff_coeff.mp (hf γ hγ) a ha,
      orderAtHeight80_iff_coeff.mp (hg γ hγ) a ha,add_zero]
  smul_mem' := by
    rintro c f ⟨cf,hf⟩
    refine ⟨Submodule.smul_mem _ c cf,fun γ hγ => orderAtHeight80_iff_coeff.mpr ?_⟩
    intro a ha
    rw [MvPolynomial.smul_eq_C_mul,map_mul]
    simp only [K1_13_4.translate,MvPolynomial.eval₂Hom_C,MvPolynomial.coeff_C_mul]
    exact mul_eq_zero.mpr (Or.inr (orderAtHeight80_iff_coeff.mp (hf γ hγ) a ha))

theorem layerSpan_caps {Q : GenericRow} (h : Q ∈ layerSpan y P t) :
    Caps27 y shape66 Q := mem_capSpace27.mp h.1

theorem wider {Q : GenericRow} (h : Caps27 y shape66 Q) : Caps27 y secondBox Q :=
  ⟨⟨h.1.1,h.1.2.1.trans (by decide : 2270 ≤ 23*100),h.1.2.2.1.trans (by decide : 1135 ≤ 23*50),h.1.2.2.2⟩,h.2⟩
end
end RelayCap66Slots
section
namespace RelayCap66Quotient
noncomputable section
open K1 K1_13
open K1_13_4 hiding secondCut
open K1_13_4_4 (Exponent slotExponent rank_le_coeffs multiples mem_multiples weighted_pow)
open RelayCap66 (Caps27)
open RelayCap66Slots (layerSpan layerSpan_caps shape66)
open MvPolynomial
open scoped BigOperators
private theorem quotient_degree (v : SeedVar → ℕ) {D Q : GenericRow}
    (hD : D ≠ 0) (hQ : Q ≠ 0) (n : ℕ) :
    (D^n*Q).weightedTotalDegree v = n * D.weightedTotalDegree v + Q.weightedTotalDegree v := by
  rw [weightedTotalDegree_mul v _ _ (pow_ne_zero n hD) hQ, weighted_pow _ _ hD]
theorem quotient_caps {relaySeedBound : ℕ} {D Q : GenericRow} (hD : D ≠ 0) (hQ : Q ≠ 0)
    {n : ℕ} (hc : Caps27 relaySeedBound shape66 (D^n*Q)) :
    n * jetTotal D + jetTotal Q ≤ 6820 ∧
    n * jetIndex D + jetIndex Q ≤ 2270 ∧
    n * D.degreeOf (some 2) + Q.degreeOf (some 2) ≤ 1135 ∧
    n * seedDegree D + seedDegree Q ≤ relaySeedBound := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [shape66, jetTotal, quotient_degree _ hD hQ] using hc.1.1
  · simpa only [shape66, jetIndex, quotient_degree _ hD hQ] using hc.1.2.1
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
theorem index_le_total (F : GenericRow) : jetIndex F ≤ 2 * jetTotal F := by
  apply Finset.sup_le
  intro m hm
  have h := (exponent_caps hm).1
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option, Fin.sum_univ_succ,
    Nat.mul_comm]
  omega

private theorem seed_product {D Q : GenericRow} (hD : D ≠ 0) (hQ : Q ≠ 0) (n : ℕ) :
    seedDegree (D^n*Q) = n*seedDegree D + seedDegree Q := by
  simpa only [seedDegree, weightedTotalDegree_piSingle] using
    quotient_degree (Pi.single (none : SeedVar) 1) hD hQ n

theorem sum_value_choices {k : ℕ} (hk : k ≤ 1135) :
    (∑ j ∈ Finset.range (2271 - 2*k), (6821 - k - j)) = (2271 - 2*k) * 5686 := by
  let n := 2271 - 2*k
  have hpair : (∑ j ∈ Finset.range n, (6821 - k - j)) +
      (∑ j ∈ Finset.range n, (6821 - k - (n - 1 - j))) = n * (5686 + 5686) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ Finset.range n, (5686 + 5686) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        dsimp [n] at hj' ⊢
        omega
      _ = _ := by simp
  let s := ∑ j ∈ Finset.range n, (6821 - k - j)
  have hs : (∑ j ∈ Finset.range n, (6821 - k - (n - 1 - j))) = s :=
    Finset.sum_range_reflect (fun j => 6821 - k - j) n
  rw [hs, Nat.mul_add] at hpair
  change s + s = n * 5686 + n * 5686 at hpair
  change s = n * 5686
  omega
theorem sum_odds (n : ℕ) : (∑ k ∈ Finset.range n, (2*k + 1)) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring
theorem sum_index_choices (a : ℕ) :
    (∑ k ∈ Finset.Ico a 1136, (2271 - 2*k)) = (1136 - a)^2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  let n := 1136 - a
  calc
    _ = ∑ k ∈ Finset.range n, (2 * (n - 1 - k) + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      dsimp [n] at hk' ⊢
      omega
    _ = _ := by
      rw [Finset.sum_range_reflect (fun k => 2*k + 1) n, sum_odds]

def jointSlots (a d u : ℕ) := (u) * (5686 - d) * (1136-a)^2
private def jointTuples (a d u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Ico a 1136).biUnion (fun k =>
    (Finset.range (2271 - 2*k)).biUnion (fun j =>
      (Finset.range (6821 - k - j - d)).biUnion (fun i =>
        (Finset.range (u)).image (fun z => (k, j, i, z)))))
private theorem slice_card {k d : ℕ} (hk : k ≤ 1135) (hd : d ≤ 4550) :
    (∑ j ∈ Finset.range (2271 - 2*k), (6821 - k - j - d)) =
      (2271 - 2*k) * (5686 - d) := by
  apply Nat.add_right_cancel (m := (2271 - 2*k) * d)
  rw [← Nat.mul_add, Nat.sub_add_cancel (show d ≤ 5686 by omega), ← sum_value_choices hk]
  conv_lhs =>
    rhs
    rw [← Finset.card_range (2271 - 2*k), ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => by
    have := Finset.mem_range.mp hj
    omega
private theorem joint_card (a d u : ℕ) (hd : d ≤ 4550) :
    (jointTuples a d u).card ≤ jointSlots a d u := by
  unfold jointTuples
  calc
    _ ≤ ∑ k ∈ Finset.Ico a 1136, ∑ j ∈ Finset.range (2271 - 2*k),
        ∑ _ ∈ Finset.range (6821 - k - j - d), (u) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = jointSlots a d u := by
      unfold jointSlots
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      calc
        _ = ∑ k ∈ Finset.Ico a 1136, ((u) * (5686-d)) * (2271 - 2*k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ 1135 := by have h := (Finset.mem_Ico.mp hk).2; omega
          rw [← Finset.sum_mul, slice_card hk' hd]
          ring
        _ = _ := by rw [← Finset.mul_sum, sum_index_choices]

theorem top_axes {D : GenericRow} (hD : D ≠ 0) (ht : 0 < D.degreeOf (some 2)) :
    1 ≤ jetTotal D ∧ 2 ≤ jetIndex D := by
  have aux : ∃ m ∈ D.support, D.degreeOf (some 2) = m (some 2) := by
    obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup D.support
      (MvPolynomial.support_nonempty.mpr hD) (fun u => u (some 2))
    exact ⟨m,hm,by rw [MvPolynomial.degreeOf_eq_sup,he]⟩
  obtain ⟨z,hz,ze⟩ := aux
  obtain ⟨zb,zj,_,_⟩ := exponent_caps hz
  omega

/-- For a common divisor of fixed power, quotient seed degrees are shifted
down by the same amount at the top and the bottom of the projection. -/
theorem project {Γ s} {P : PoleData Γ s}
    {relaySeedBound t r n a d u : ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hb : ∃ v : Fin r → GenericRow, LinearIndependent GenericX v ∧
      ∀ i, v i ∈ layerSpan relaySeedBound P t)
    (hdvd : layerSpan relaySeedBound P t ≤ multiples (D ^ n))
    (bounds : ∀ Q : GenericRow, Q ≠ 0 → D^n*Q ∈ layerSpan relaySeedBound P t →
       a + d + jetTotal Q ≤ 6820 ∧ 2*a + jetIndex Q ≤ 2270 ∧
       relaySeedBound+1 - seedDegree (D^n*Q) ≤ u) (hd : d ≤ 4550) :
    r ≤ jointSlots a d u := by
  classical
  obtain ⟨q, hli, hmap⟩ := independent_quotients hb hdvd
  let offset := relaySeedBound+1 - n*seedDegree D - u
  let pack (x : ℕ × ℕ × ℕ × ℕ) := slotExponent (x.1-a,x.2.1,x.2.2.1,x.2.2.2+offset)
  refine (rank_le_coeffs ((jointTuples a d u).image pack) q hli ?_).trans
    (Finset.card_image_le.trans (joint_card a d u hd))
  intro Q hQ hn
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup Q.support
    (support_nonempty.mpr hn) (fun v => v none)
  have hm' : seedDegree Q = m none := by rw [seedDegree, degreeOf_eq_sup, he]
  have ⟨Qb,Qj,hslot⟩ := bounds Q hn (hmap Q hQ)
  have Qu := (quotient_caps hD hn (layerSpan_caps (hmap Q hQ))).2.2.2
  rw [seed_product hD hn] at hslot
  have ⟨mb, mj, _, _⟩ := exponent_caps hm
  have enough : offset ≤ m none := by unfold offset; omega
  have less : m none - offset < u := by unfold offset; omega
  refine ⟨m,Finset.mem_image.mpr ⟨(m (some 2)+a,m (some 1),m (some 0),m none-offset),?_,?_⟩,
    mem_support_iff.mp hm⟩
  · simp only [jointTuples, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_image]
    exact ⟨m (some 2)+a, ⟨by omega, by omega⟩, m (some 1), by omega,
      m (some 0), by omega, m none-offset, less, rfl⟩
  · simp only [pack, Nat.add_sub_cancel, Nat.sub_add_cancel enough]
    ext i
    cases i with
    | none => simp [slotExponent]
    | some i => fin_cases i <;> simp [slotExponent]

theorem mixed_project {Γ s} {P : PoleData Γ s}
    {relaySeedBound t r n b j u : ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hb : ∃ v : Fin r → GenericRow, LinearIndependent GenericX v ∧
      ∀ i, v i ∈ layerSpan relaySeedBound P t)
    (hdvd : layerSpan relaySeedBound P t ≤ multiples (D ^ n))
    (hB : 2*b+j ≤ 2*jetTotal D) (hJ : j ≤ jetIndex D) (hU : u ≤ seedDegree D) :
    r ≤ jointSlots (n*j/2) (min 4550 (n*b)) (relaySeedBound+1-n*u) := by
  refine project hD hb hdvd ?_ (min_le_left _ _)
  intro Q hn hQ
  obtain ⟨bt,ij,_,ss⟩ := quotient_caps hD hn (layerSpan_caps hQ)
  have hd := Nat.mul_le_mul_left n hB
  have hh : 2*(n*b) + n*j ≤ 2*(n*jetTotal D) := by
    simpa only [Nat.mul_add, Nat.mul_left_comm n 2] using hd
  have hj := Nat.mul_le_mul_left n hJ
  have hu := Nat.mul_le_mul_left n hU
  rw [seed_product hD hn]
  omega

theorem vanish {Γ s} {P : PoleData Γ s}
    {relaySeedBound t r n b j u : ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hb : ∃ v : Fin r → GenericRow, LinearIndependent GenericX v ∧
      ∀ i, v i ∈ layerSpan relaySeedBound P t)
    (hdvd : layerSpan relaySeedBound P t ≤ multiples (D ^ n))
    (hB : 2*b+j ≤ 2*jetTotal D) (hJ : j ≤ jetIndex D) (hU : u ≤ seedDegree D)
    (bad : 6820 < n*b ∨ 2270 < n*j ∨ relaySeedBound < n*u) : r = 0 := by
  by_contra hn
  obtain ⟨v,li,hv⟩ := hb
  let i : Fin r := ⟨0,Nat.pos_of_ne_zero hn⟩
  obtain ⟨Q,hQ⟩ := mem_multiples.mp (hdvd (hv i))
  have hne : v i ≠ 0 := li.ne_zero i
  rw [hQ] at hne
  have hh := layerSpan_caps (hv i)
  rw [hQ] at hh
  obtain ⟨bt,ij,_,ss⟩ := quotient_caps hD (right_ne_zero_of_mul hne) hh
  have ht := Nat.mul_le_mul_left n (show b ≤ jetTotal D by omega)
  have hj := Nat.mul_le_mul_left n hJ
  have hu := Nat.mul_le_mul_left n hU
  omega
end
end RelayCap66Quotient
end
