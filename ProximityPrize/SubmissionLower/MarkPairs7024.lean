import ProximityPrize.SubmissionLower.Fees7024
import ProximityPrize.SubmissionLower.CascadePair7014
import ProximityPrize.SubmissionLower.ResidualSeed7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-! Per-mark estimates and the first, multiplicity-five, step. -/

namespace Koala7024
open Finset
open K1 (K)
open K1_14_1 (PoleData MarkResidues)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.StaticDiff (T7000 b7000 zCoeff)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4
  Poly3 Poly5 emb34 specFrob hasseZ5)
open Koala7000.Cascade26A
open Koala7014.Bezout4Cap
open Koala7014.CascadePair
open Koala7024.Contact
open scoped Classical

noncomputable section

abbrev Marks := K → Ideal Poly4

def locus (Γ : Finset K) (J : Marks) (p : Poly4) := Γ.filter fun γ => p ∈ J γ

structure Estimates (σ : Share) (R : Pricing) (A : Finset K) (J : Marks) : Prop where
  depth_pos : 1 ≤ R.depth
  c0 : Chamber4 R.C0
  c1 : Chamber4 R.C1
  prime : ∀ γ, (J γ).IsPrime
  ordinary : ∀ {p q : Poly4} {yCap xCap y : Class4}, Irreducible p → ¬p ∣ q →
    Chamber4 xCap.1 → Chamber4 yCap.1 → Chamber4 y.1 → leClass4 (exactClass4 p) xCap →
    HasCap4 q y → leClass4 y yCap → R.guards xCap yCap = true →
    ∀ B ⊆ A, (∀ γ ∈ B, p ∈ J γ) → (∀ γ ∈ B, q ∈ J γ) →
      σ.total B ≤ R.bill xCap yCap (exactClass4 p) y
  diagonal : ∀ {p : Poly4} {Q : Class4}, Irreducible p → 1 ≤ p.degreeOf 3 →
    p.degreeOf 3 < p7000 → Chamber4 Q.1 → leClass4 (exactClass4 p) Q →
    R.guards Q Q = true → extraGuards R.k Q = true →
    ∀ B ⊆ A, (∀ γ ∈ B, p ∈ J γ) →
      (∑ γ ∈ B, σ γ * (seedWeight hasseZ4 R.depth (J γ) p : ℚ)) ≤ R.pair Q (exactClass4 p) (exactClass4 p)
  zfree_cross : ∀ {p q : Poly4} {xCap yCap : Class4} {g0 : ℕ},
    Irreducible p → p.degreeOf 3 = 0 → ¬p ∣ q →
    q.degreeOf 3 < p7000 →
    Chamber4 xCap.1 → Chamber4 yCap.1 →
    leClass4 (exactClass4 p) xCap → HasCap4 q yCap →
    R.guards xCap yCap = true →
    (1 ≤ g0 → extraGuardsAsym R.k xCap yCap = true) →
    ∀ B ⊆ A, (∀ γ ∈ B, p ∈ J γ) → (∀ γ ∈ B, ∀ r ≤ g0, hasseZ4 r q ∈ J γ) →
      ((g0 + 1 : ℕ) : ℚ) * σ.total B ≤
        R.bill xCap yCap (exactClass4 p) yCap +
          (g0 : ℚ) * (extraCostAsym R.k (exactClass4 p) yCap xCap yCap : ℚ)

variable {σ : Share}

theorem estimates {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    {R : Pricing} (hd : 1 ≤ R.depth) (hk : b7000 + M.overhead.toNat ≤ R.k)
    (hC0 : Chamber4 R.C0) (hC1 : Chamber4 R.C1)
    {H0 : Poly5} (hne0 : H0 ≠ 0)
    (hprim0 : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0.coeff j))
    (hdeg0 : H0.natDegree ≤ R.B0) (hcap0 : ∀ j, HasCap4 (H0.coeff j) (R.C0,R.B0))
    {A : Finset K} (hA : A ⊆ Γ)
    (hv0 : ∀ γ ∈ A, ∀ i ≤ R.g0, ∀ j ≤ R.g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv j (hasseZ5 i H0))) = 0)
    (hv1 : Offer M F A σ R.off R.fl R.B0 R.g0 R.C1) :
    Estimates σ R A (fun γ => pointKer4 (jetPoint M F γ)) := by
  classical
  refine ⟨hd,hC0,hC1,fun _ => RingHom.ker_isPrime _,?_,?_,?_⟩
  · intro p q yCap xCap y hp hn hX hY hy hpx hq hqy hg B hb hvp hvq
    exact cascade_pair_bound_Q M F hlo hhi Dpole hres h22J hk (chamber4_exactClass4 p) hy hX hY
      hpx hqy hp hn (hasCap4_exactClass4 p) hq hC0 hC1 hne0 hprim0 hdeg0 hcap0
      hg (hb.trans hA) (fun γ hγ => RingHom.mem_ker.mp (hvp γ hγ))
      (fun γ hγ => RingHom.mem_ker.mp (hvq γ hγ))
      (fun γ hγ => hv0 γ (hb hγ)) (hv1.subset hb)
  · intro p Q hp hpos hlt hQ hle hg he B hb hvp
    let D := fun i : ℕ => hasseZ4 (i+1) p
    let J := fun γ : K => pointKer4 (jetPoint M F γ)
    let C := B.filter fun γ => D 0 ∈ J γ
    have hCsub : C ⊆ A := (Finset.filter_subset _ _).trans hb
    have hsum : ∑ γ ∈ C, σ γ * (weight D R.depth (J γ) : ℚ) = ∑ γ ∈ B, σ γ * (weight D R.depth (J γ) : ℚ) := by
      refine Finset.sum_filter_of_ne fun γ _ hn => ?_
      have hpos' : 0 < weight D R.depth (J γ) := Nat.pos_of_ne_zero fun h => hn (by rw [h,Nat.cast_zero,mul_zero])
      exact weight_spec _ _ _ 0 hpos'
    have hcap : ∀ i, HasCap4 (D i) (exactClass4 p) := fun i =>
      hasCap4_mono (c1 := ((exactClass4 p).1,(exactClass4 p).2 - (i+1))) ⟨leCap4_refl _,Nat.sub_le _ _⟩
        (hasCap4_hasseZ4 (i+1) (hasCap4_exactClass4 p))
    have hbound := weighted_pair_bound M F hlo hhi Dpole hres h22J hk
      (chamber4_exactClass4 p) (chamber4_exactClass4 p) hQ hQ hle hle hp
      (prime_not_dvd_hasse hp hpos hlt) (hasCap4_exactClass4 p) (hcap 0)
      hC0 hC1 hne0 hprim0 hdeg0 hcap0 hg (hCsub.trans hA)
      (fun γ hγ => RingHom.mem_ker.mp (hvp γ (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2)
      (fun γ hγ => hv0 γ (hCsub hγ)) (hv1.subset hCsub)
      (D := D) (g := R.depth) hd rfl (fun i _ => hasCap4_mono hle (hcap i)) (fun _ => ⟨rfl,he⟩)
      (fun S hm hs => length_seed hs hm hlt _ (by
        rintro (_|i) hi
        · rw [hasseZ4_zero]
          exact hm.le (Ideal.subset_span (by simp))
        · exact weight_spec D R.depth S i hi))
    change (∑ γ ∈ B, σ γ * (weight D R.depth (J γ) : ℚ)) ≤ _
    rw [← hsum]
    simpa only [Pricing.pair, Pricing.bill, Pricing.B1, Pricing.g1] using hbound
  · intro p q xCap yCap g0 hp hpZ hn hq_lt hX hY hpx hq hg hex B hb hvp hvq
    let D := fun i : ℕ => hasseZ4 i q
    have hcap : ∀ i < g0 + 1, HasCap4 (D i) yCap := fun i _ =>
      hasCap4_mono (c1 := (yCap.1, yCap.2 - i)) ⟨leCap4_refl _, Nat.sub_le _ _⟩
        (hasCap4_hasseZ4 i hq)
    have hbound := weighted_pair_bound_asym M F hlo hhi Dpole hres h22J hk
      (chamber4_exactClass4 p) hY hX hY hpx (leClass4_refl yCap) hp hn
      (hasCap4_exactClass4 p) hq hC0 hC1 hne0 hprim0 hdeg0 hcap0 hg (hb.trans hA)
      (fun γ hγ => RingHom.mem_ker.mp (hvp γ hγ))
      (fun γ hγ => RingHom.mem_ker.mp (show q ∈ pointKer4 (jetPoint M F γ) by
        simpa only [hasseZ4_zero] using hvq γ hγ 0 (Nat.zero_le g0)))
      (fun γ hγ => hv0 γ (hb hγ)) (hv1.subset hb)
      (D := D) (g := g0 + 1) (Nat.succ_pos g0) (hasseZ4_zero q) hcap
      (fun hbig => hex (by omega))
      (fun S hm hs => length_zfree_pair hs hm hpZ hq_lt _ (weight_spec D (g0 + 1) S))
    have hw : ∀ γ ∈ B, weight D (g0 + 1) (pointKer4 (jetPoint M F γ)) = g0 + 1 := fun γ hγ =>
      le_antisymm (weight_le _ _ _) (le_weight le_rfl fun i hi => hvq γ hγ i (by omega))
    have hsum : (∑ γ ∈ B, σ γ * (weight D (g0 + 1) (pointKer4 (jetPoint M F γ)) : ℚ)) =
        ((g0 + 1 : ℕ) : ℚ) * σ.total B := by
      rw [Share.total, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [hw γ hγ, mul_comm]
    rw [hsum, Nat.add_sub_cancel] at hbound
    simpa only [Pricing.bill, Pricing.B1, Pricing.g1] using hbound

variable {R : Pricing} {A : Finset K} {J : Marks}

lemma Estimates.simple (h : Estimates σ R A J) {p q : Poly4} {xCap yCap : Class4}
    (hp : Irreducible p) (hn : ¬ p ∣ q) (hX : Chamber4 xCap.1) (hY : Chamber4 yCap.1)
    (hx : leClass4 (exactClass4 p) xCap) (hy : HasCap4 q yCap) (hg : R.guards xCap yCap = true)
    {B : Finset K} (hb : B ⊆ A) (hvp : ∀ γ ∈ B, p ∈ J γ) (hvq : ∀ γ ∈ B, q ∈ J γ) :
    σ.total B ≤ fee (R.rates xCap yCap) (exactClass4 p) := by
  exact (h.ordinary hp hn hX hY hY hx hy (leClass4_refl yCap) hg B hb hvp hvq).trans
    (bill_le h.c0 h.c1 hg hX hY (chamber4_exactClass4 p) hY (leClass4_refl yCap))

lemma Estimates.cross (h : Estimates σ R A J) {p q : Poly4} {xCap yCap : Class4} {g0 : ℕ}
    (hp : Irreducible p) (hpZ : p.degreeOf 3 = 0) (hn : ¬ p ∣ q)
    (hq_lt : q.degreeOf 3 < p7000)
    (hX : Chamber4 xCap.1) (hY : Chamber4 yCap.1)
    (hx : leClass4 (exactClass4 p) xCap) (hy : HasCap4 q yCap)
    (hg : R.guards xCap yCap = true) (hex : 1 ≤ g0 → extraGuardsAsym R.k xCap yCap = true)
    {B : Finset K} (hb : B ⊆ A) (hvp : ∀ γ ∈ B, p ∈ J γ)
    (hvq : ∀ γ ∈ B, ∀ r ≤ g0, hasseZ4 r q ∈ J γ) :
    σ.total B ≤ fee (R.crossRate xCap yCap g0) (exactClass4 p) := by
  have h1 := h.zfree_cross hp hpZ hn hq_lt hX hY hx hy hg hex B hb hvp hvq
  have h2 := h1.trans (cross_fee h.c0 h.c1 hg hX hY (chamber4_exactClass4 p) g0)
  exact le_of_mul_le_mul_left h2 (Nat.cast_pos.mpr (Nat.succ_pos g0))

lemma Estimates.split (h : Estimates σ R A J) {p q t : Poly4} {xCap yCap zCap : Class4}
    (hp : Irreducible p) (hn : ¬ p ∣ q*t)
    (hX : Chamber4 xCap.1) (hY : Chamber4 yCap.1) (hZ : Chamber4 zCap.1)
    (hx : leClass4 (exactClass4 p) xCap) (hy : HasCap4 q yCap) (hz : HasCap4 t zCap)
    (hg : R.guards xCap yCap = true) (hg' : R.guards xCap zCap = true)
    {B : Finset K} (hb : B ⊆ A) (hvp : ∀ γ ∈ B, p ∈ J γ)
    (hv : ∀ γ ∈ B, q*t ∈ J γ) :
    σ.total B ≤ fee (fun i => R.rates xCap yCap i + R.rates xCap zCap i) (exactClass4 p) := by
  have hu : B ⊆ locus B J q ∪ locus B J t := by
    intro γ hγ
    rcases (h.prime γ).mem_or_mem (hv γ hγ) with hq | ht
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,hq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ,ht⟩)
  rw [fee_add,Nat.cast_add]
  refine (σ.mono hu).trans ((σ.union _ _).trans (add_le_add ?_ ?_))
  · exact h.simple hp (fun hq => hn (dvd_mul_of_dvd_left hq t)) hX hY hx hy hg
      ((Finset.filter_subset _ _).trans hb) (fun γ hγ => hvp γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  · exact h.simple hp (fun ht => hn (dvd_mul_of_dvd_right ht q)) hX hZ hx hz hg'
      ((Finset.filter_subset _ _).trans hb) (fun γ hγ => hvp γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)

/-- Sum the ordered pair estimates using the pure moving rate `R.earlyMov`. -/
theorem early_count_mov (h : Estimates σ R A J) {P : Poly4} (f : Factors P)
    (E : Finset Poly4) (hE : E ⊆ f.s) (hl : ∀ p ∈ E, f.m p ≤ R.depth)
    (hm : ∀ p ∈ E, 1 ≤ p.degreeOf 3 ∧ p.degreeOf 3 < p7000)
    {Q : Class4} (hQ : Chamber4 Q.1) (hc : leClass4 (mass E f.m) Q)
    (hg : R.guards Q Q = true) (he : extraGuards R.k Q = true)
    {B : Finset K} (hb : B ⊆ A) (hvan : ∀ γ ∈ B, ∀ i ≤ R.depth, hasseZ4 i P ∈ J γ)
    (hact : ∀ γ ∈ B, ∀ p ∈ f.s, p ∈ J γ → p ∈ E) :
    σ.total B ≤ fee (R.earlyMov Q) (mass E f.m) := by
  classical
  have hne : ∀ p ∈ E, p ≠ 0 := fun _ hp => (f.irr _ (hE hp)).ne_zero
  have hpQ : ∀ p ∈ E, leClass4 (exactClass4 p) Q := fun p hp =>
    leClass4_trans (mass_single hne hp (f.pos _ (hE hp))) hc
  have hentry : ∀ p ∈ E, ∀ q ∈ E,
      ∑ γ ∈ both B J p q, σ γ * (entry hasseZ4 R.depth (J γ) p q : ℚ) ≤
        R.pair Q (exactClass4 p) (exactClass4 q) := by
    intro p hp q hq
    have hs : both B J p q ⊆ A := (Finset.filter_subset _ _).trans hb
    have hvp : ∀ γ ∈ both B J p q, p ∈ J γ := fun γ hγ => (Finset.mem_filter.mp hγ).2.1
    by_cases heq : p = q
    · subst q
      simp only [entry, ↓reduceIte]
      exact h.diagonal (f.irr _ (hE hp)) (hm p hp).1 (hm p hp).2 hQ (hpQ p hp) hg he _ hs hvp
    · have hvq : ∀ γ ∈ both B J p q, q ∈ J γ := fun γ hγ => (Finset.mem_filter.mp hγ).2.2
      simp only [entry,ite_eq_right heq,Nat.cast_one,Finset.sum_const,nsmul_eq_mul,mul_one]
      have hcost := h.ordinary (f.irr _ (hE hp)) (f.not_dvd (hE hp) (hE hq) heq)
        hQ hQ (chamber4_exactClass4 q) (hpQ p hp) (hasCap4_exactClass4 q) (hpQ q hq) hg _ hs hvp hvq
      have hex : 0 ≤ (extraCost R.k (exactClass4 p) (exactClass4 q) Q Q : ℚ) := by
        exact_mod_cast extra_nonneg R.k (chamber4_exactClass4 p) (chamber4_exactClass4 q) hQ
      exact hcost.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg (R.depth - 1)) hex))
  have hpoint := weight_at_all hasseZ4 hasseZ4_zero hasseZ4_mul f E hE hl B J
    (fun γ _ => h.prime γ) hvan hact σ σ.nn
  have htotal : (R.depth : ℚ) * σ.total B ≤ R.depth * (fee (R.earlyMov Q) (mass E f.m) : ℚ) := by
    refine hpoint.trans ?_
    rw [fee_mass _ _ hne]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [mul_left_comm (R.depth:ℚ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (hentry p hp q hq) (Nat.cast_nonneg (f.m q))).trans ?_
    rw [pair_mass R Q (exactClass4 p) E f.m hne]
    exact depth_fee_mov h.depth_pos h.c0 h.c1 hg hQ (chamber4_exactClass4 p) (chamber4_exactClass4 _) hc
  exact (le_of_mul_le_mul_left htotal (Nat.cast_pos.mpr h.depth_pos : (0:ℚ) < R.depth))

/-- Sum the ordered pair estimates before taking coordinate ceilings. -/
theorem early_count (h : Estimates σ R A J) {P : Poly4} (f : Factors P)
    (E : Finset Poly4) (hE : E ⊆ f.s) (hl : ∀ p ∈ E, f.m p ≤ R.depth)
    (hm : ∀ p ∈ E, 1 ≤ p.degreeOf 3 ∧ p.degreeOf 3 < p7000)
    {Q : Class4} (hQ : Chamber4 Q.1) (hc : leClass4 (mass E f.m) Q)
    (hg : R.guards Q Q = true) (he : extraGuards R.k Q = true)
    {B : Finset K} (hb : B ⊆ A) (hvan : ∀ γ ∈ B, ∀ i ≤ R.depth, hasseZ4 i P ∈ J γ)
    (hact : ∀ γ ∈ B, ∀ p ∈ f.s, p ∈ J γ → p ∈ E) :
    σ.total B ≤ fee (R.early Q) (mass E f.m) :=
  (early_count_mov h f E hE hl hm hQ hc hg he hb hvan hact).trans
    (by exact_mod_cast fee_mono (earlyMov_le_early R Q) (leClass4_refl _))

end
end Koala7024
