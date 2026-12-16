import ProximityPrize.SubmissionLower.Order2BankExists
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators

def Clipped2 {R : Type} [CommSemiring R] (U : ℕ) (P : TrueSource2 R) : Prop :=
  ∀ e a u, sourceCoeff2 P e a u ≠ 0 → ∀ i, u i ≤ U

def ClipWindow {F : Type} [Field F] (U d : ℕ) (side : Fin 2) (g : Seed F) : Prop :=
  ∀ u, g.coeff u ≠ 0 → ∀ i, u i ≤ U + if i=side then d else 0

theorem clipped2_map {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {U : ℕ} {P : TrueSource2 R} (h : Clipped2 U P) :
    Clipped2 U (mapSource2 f P) := by
  intro e a u hne
  apply h e a u
  intro hz
  apply hne
  simpa [sourceCoeff2, mapSource2, jetMap2, MvPolynomial.coeff_map, Polynomial.coeff_map] using
    (congrArg f hz).trans (map_zero f)

theorem clipped2_combination {F ι : Type} [Field F] [Fintype ι]
    {U : ℕ} {P : ι → TrueSource2 F} (hP : ∀ k, Clipped2 U (P k)) (v : ι → F) :
    Clipped2 U (Fintype.linearCombination F P v) := by
  intro e a u hne
  by_contra hbad
  apply hne
  rw [Fintype.linearCombination_apply]
  change ((((∑ k, v k • P k).coeff e).coeff a).coeff u) = 0
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro k _
  have hz : sourceCoeff2 (P k) e a u = 0 := by
    by_contra hc
    exact hbad (hP k e a u hc)
  change v k * sourceCoeff2 (P k) e a u = 0
  rw [hz, mul_zero]

private theorem inputTaylor2_clip {F : Type} [Field F] {U : ℕ} (α : F)
    {P : TrueSource2 F} (hP : Clipped2 U P) (e : Fin 3 →₀ ℕ) (t : ℕ) :
    ∀ u, ((inputTaylor2 α P e).coeff t).coeff u ≠ 0 → ∀ i, u i ≤ U := by
  intro u hu
  rw [inputTaylor2, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range, MvPolynomial.coeff_sum] at hu
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [Polynomial.hasseDeriv_coeff] at hk
  have he : ((k + t).choose t : Seed F) * (P.coeff e).coeff (k + t) * (MvPolynomial.C α) ^ k =
      MvPolynomial.C (((k + t).choose t : F) * α ^ k) * (P.coeff e).coeff (k + t) := by
    simp only [map_mul, map_pow, map_natCast]; ring
  rw [he, MvPolynomial.coeff_C_mul] at hk
  exact hP e _ u (right_ne_zero_of_mul hk)

private theorem clipWindow_mul_factor {F : Type} [Field F] {U d : ℕ} (side : Fin 2)
    {g f : Seed F} (hg : ∀u,g.coeff u ≠ 0 → ∀i,u i ≤ U)
    (hf : ∀ u, f.coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ d) :
    ClipWindow U d side (f * g) := by
  intro w hw i
  rw [MvPolynomial.coeff_mul] at hw
  obtain ⟨⟨u, v⟩, huv, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hu := hf u (left_ne_zero_of_mul hprod)
  have hv := hg v (right_ne_zero_of_mul hprod) i
  have hw_eq : u + v = w := Finset.mem_antidiagonal.mp huv
  rw [← hw_eq,Finsupp.add_apply]
  by_cases e : i = side
  · rw [if_pos e,e]
    rw [e] at hv
    omega
  · have eq : i = otherBlock side := by fin_cases i <;> fin_cases side <;> first | rfl | contradiction
    rw [if_neg e,eq,hu.1,zero_add,add_zero]
    exact eq ▸ hv

private theorem seedWindow_resFactor {F : Type} [Field F] (side : Fin 2) (a b c : F)
    (d k : ℕ) (hk : k ≤ d) :
    ∀ u, (resDen side b c ^ (d - k) * resNum side a ^ k).coeff u ≠ 0 →
      u (otherBlock side) = 0 ∧ u side ≤ d := by
  have hpow : ∀ (p : Seed F) (n : ℕ),
      (∀ u, p.coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ 1) →
      ∀ u, (p ^ n).coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ n := by
    intro p n hp
    induction n with
    | zero =>
      intro u hu
      simp only [pow_zero, MvPolynomial.coeff_one] at hu
      have : u = 0 := by by_contra h; exact hu (if_neg (Ne.symm h))
      subst this; simp
    | succ n ih =>
      intro u hu
      rw [pow_succ, MvPolynomial.coeff_mul] at hu
      obtain ⟨⟨u₁, u₂⟩, hadd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have h1 := ih u₁ (left_ne_zero_of_mul hne)
      have h2 := hp u₂ (right_ne_zero_of_mul hne)
      have heq : u₁ + u₂ = u := Finset.mem_antidiagonal.mp hadd
      rw [← heq, Finsupp.add_apply, Finsupp.add_apply]
      omega
  have hden : ∀ u, (resDen side b c).coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ 1 := by
    intro u hu
    simp only [resDen, MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X'] at hu
    by_cases h0 : u = 0
    · subst h0; simp
    · by_cases hs : u = Finsupp.single side 1
      · subst hs
        have hne : otherBlock side ≠ side := by fin_cases side <;> decide
        simp [Finsupp.single_eq_of_ne hne]
      · exfalso; apply hu
        rw [if_neg (Ne.symm h0), if_neg (Ne.symm hs)]; simp
  have hnum : ∀ u, (resNum side a).coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ 1 := by
    intro u hu
    simp only [resNum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X'] at hu
    by_cases hs : u = Finsupp.single side 1
    · subst hs
      have hne : otherBlock side ≠ side := by fin_cases side <;> decide
      simp [Finsupp.single_eq_of_ne hne]
    · exfalso; apply hu; rw [if_neg (Ne.symm hs), mul_zero]
  intro u hu
  rw [MvPolynomial.coeff_mul] at hu
  obtain ⟨⟨u₁, u₂⟩, hadd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have h1 := hpow _ (d - k) hden u₁ (left_ne_zero_of_mul hne)
  have h2 := hpow _ k hnum u₂ (right_ne_zero_of_mul hne)
  have heq : u₁ + u₂ = u := Finset.mem_antidiagonal.mp hadd
  rw [← heq, Finsupp.add_apply, Finsupp.add_apply]
  omega

private theorem clearedPart2_coeff_clip {F : Type} [Field F] {B J U q : ℕ}
    (α : F) (side : Fin 2) (a b c : F) {P : TrueSource2 F} (hP : Clipped2 U P)
    (e : Fin 3 →₀ ℕ) (t : ℕ) :
    ClipWindow U (B - q) side (((clearedPart2 B J q α side a b c P).coeff e).coeff t) := by
  unfold clearedPart2
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  have hsum : ∀ (S : Finset (Fin 3 →₀ ℕ)) (g : (Fin 3 →₀ ℕ) → Seed F),
      (∀ x ∈ S, ClipWindow U (B - q) side (g x)) → ClipWindow U (B - q) side (∑ x ∈ S, g x) := by
    intro S g hg u hu
    by_contra hbad
    apply hu
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun x hx => not_imp_comm.mp (hg x hx u) hbad
  apply hsum; intro e' _
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · rw [Polynomial.finsetSum_coeff]
    have hsum2 : ∀ (S : Finset ℕ) (g : ℕ → Seed F),
        (∀ k ∈ S, ClipWindow U (B - q) side (g k)) → ClipWindow U (B - q) side (∑ k ∈ S, g k) := by
      intro S g hg u hu
      by_contra hbad; apply hu; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun k hk => not_imp_comm.mp (hg k hk u) hbad
    apply hsum2; intro k hk
    have hkle : k ≤ B - q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, mul_assoc]
    have hsc : ClipWindow U (B - q) side
        ((resDen side b c ^ (B - q - k) * resNum side a ^ k) *
          (inputTaylor2 α P (e' + Finsupp.single 0 k)).coeff t) :=
      clipWindow_mul_factor side (inputTaylor2_clip α hP _ t)
        (seedWindow_resFactor side a b c (B - q) k hkle)
    intro u hu
    rw [MvPolynomial.coeff_C_mul] at hu
    exact hsc u (right_ne_zero_of_mul hu)
  · intro u hu; simp at hu
theorem localProbe2_clip {F : Type} [Field F] {B J U : ℕ}
    (α : F) (side : Fin 2) (a b c : F) (r : LocalPoleIndex2 B J)
    {P : TrueSource2 F} (hP : Clipped2 U P) :
    ClipWindow U (B - r.1.val) side (localProbe2 B J α side a b c r P) := by
  change ClipWindow U (B - r.1.val) side
    (probe r.1.val r.2.2.val r.2.1.val (clearedPart2 B J r.1.val α side a b c P))
  unfold probe
  split_ifs
  · exact clearedPart2_coeff_clip α side a b c hP r.2.2.val r.2.1.val
  · -- `canonical X` on a `JetPolys2 (Seed F)` only forms `ℕ`-linear combinations of shifted `Seed F` coeffs!
    let G := clearedPart2 B J r.1.val α side a b c P
    have hG_win : ∀ e t, ClipWindow U (B - r.1.val) side ((G.coeff e).coeff t) :=
      clearedPart2_coeff_clip α side a b c hP
    suffices hcan : ∀ (Q : JetPolys2 (Seed F)),
        (∀ e t, ClipWindow U (B - r.1.val) side ((Q.coeff e).coeff t)) →
        ∀ e t, ClipWindow U (B - r.1.val) side (((canonical Polynomial.X Q).coeff e).coeff t) from
      hcan G hG_win r.2.2.val (r.1.val + r.2.1.val)
    intro Q hQ
    have hwin_add : ∀ {x y : Seed F}, ClipWindow U (B - r.1.val) side x →
        ClipWindow U (B - r.1.val) side y → ClipWindow U (B - r.1.val) side (x + y) := by
      intro x y hx hy u hu
      by_contra hbad; apply hu; rw [MvPolynomial.coeff_add]
      rw [not_imp_comm.mp (hx u) hbad, not_imp_comm.mp (hy u) hbad, add_zero]
    have hwin_sum : ∀ {ι : Type} (S : Finset ι) (g : ι → Seed F),
        (∀ k ∈ S, ClipWindow U (B - r.1.val) side (g k)) →
        ClipWindow U (B - r.1.val) side (∑ k ∈ S, g k) := by
      intro ι S g hg u hu
      by_contra hbad; apply hu; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun k hk => not_imp_comm.mp (hg k hk u) hbad
    have hwin_mul_C : ∀ {p : Polynomial (Seed F)} {M : JetPolys2 (Seed F)},
        (∀ t, ClipWindow U (B - r.1.val) side (p.coeff t)) →
        (∀ e t, ∃ n : ℤ, ((M.coeff e).coeff t) = (n : Seed F)) →
        ∀ e t, ClipWindow U (B - r.1.val) side (((MvPolynomial.C p * M).coeff e).coeff t) := by
      intro p M hp hM e t
      rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_mul]
      apply hwin_sum; intro k _
      obtain ⟨n, hn⟩ := hM e k.2
      rw [hn]
      intro u hu
      have hcast : (p.coeff k.1 * (n : Seed F)).coeff u = (n : F) * (p.coeff k.1).coeff u := by
        rw [mul_comm, ← map_intCast (MvPolynomial.C (σ := Fin 2) (R := F)), MvPolynomial.coeff_C_mul]
      rw [hcast] at hu
      exact hp k.1 u (right_ne_zero_of_mul hu)
    have hnat_canon : ∀ (d : Fin 3 →₀ ℕ) (e : Fin 3 →₀ ℕ) (t : ℕ),
        ∃ n : ℤ, (((canonical (Polynomial.X : Polynomial (Seed F))
          (MvPolynomial.monomial d (1 : Polynomial (Seed F)))).coeff e).coeff t) = (n : Seed F) := by
      intro d
      let φ : JetPolys2 ℤ →+* JetPolys2 (Seed F) := jetMap2 (Int.castRingHom (Seed F))
      have hcomm : canonical (Polynomial.X : Polynomial (Seed F)) (MvPolynomial.monomial d 1) =
          φ (canonical (Polynomial.X : Polynomial ℤ) (MvPolynomial.monomial d 1)) := by
        have heq : (canonical (Polynomial.X : Polynomial (Seed F))).comp φ =
            φ.comp (canonical (Polynomial.X : Polynomial ℤ)) := by
          apply MvPolynomial.ringHom_ext
          · intro p; simp [φ, jetMap2]
          · intro j; fin_cases j <;> simp [φ, jetMap2, canonicalJet]
        have h1 : φ (MvPolynomial.monomial d (1 : Polynomial ℤ)) = MvPolynomial.monomial d 1 := by
          simp [φ, jetMap2]
        rw [← h1]
        exact DFunLike.congr_fun heq (MvPolynomial.monomial d 1)
      intro e t
      refine ⟨(((canonical (Polynomial.X : Polynomial ℤ) (MvPolynomial.monomial d 1)).coeff e).coeff t), ?_⟩
      rw [hcomm]
      dsimp only [φ, jetMap2]
      rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      simp
    intro e t
    rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
    apply hwin_sum; intro d _
    have hmono : MvPolynomial.monomial d (Q.coeff d) =
        MvPolynomial.C (Q.coeff d) * MvPolynomial.monomial d 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hmono, map_mul, canonical_C]
    exact hwin_mul_C (hQ d) (hnat_canon d) e t

end
end Koala6971.Order2
