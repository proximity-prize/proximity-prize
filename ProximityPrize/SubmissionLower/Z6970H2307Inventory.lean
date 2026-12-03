import ProximityPrize.SubmissionLower.Z6970H2307SlopeShape
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import ProximityPrize.SubmissionLower.Z6970ExpandedRankBudget
import ProximityPrize.SubmissionLower.Z6969Pack0832
set_option Elab.async false

-- merge9 module CP_LowJoinOrder
section Merged_CP_LowJoinOrder

set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

namespace LowJoinOrder
noncomputable section
open K1_13 (Geom Row shape InBox Contact)
open P3 (I K)
abbrev physicalDegree : ℕ := 133365
abbrev agreement : ℕ := 179720
abbrev TrueWeightLE {n : ℕ} (P : Row n) (T : ℕ) :=
  ExpandedPrimary6970.TrueWeightLE physicalDegree P T
abbrev primaryBox := ExpandedPrimary6970.primaryBox
abbrev primaryCutoff : ℕ := 3000 * agreement - 1
abbrev sourceRank : ℕ := ExpandedWidePrimary6970.sourceRank agreement physicalDegree
abbrev layerWidth : ℕ := agreement - physicalDegree + 3
abbrev layerNeed := sourceRank / layerWidth + 1
structure Messages (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree
  hits : ∀ γ ∈ Γ, ∃ T : Finset I, agreement ≤ T.card ∧
    ∀ i ∈ T, (s γ).eval (P3.node i) = w i
def PrimaryRank (w : I → K) : Prop :=
  ∃ e : Fin sourceRank → Row 4, LinearIndependent Geom e ∧
    ∀ i, InBox (shape (e i)) primaryBox ∧ TrueWeightLE (e i) primaryCutoff ∧
      ExpandedPrimary6970.JetsBounded (e i) ∧ Contact w (e i)
theorem primary_rank (w : I → K) : PrimaryRank w :=
  ExpandedWidePrimary6970.primary_family agreement physicalDegree (by decide) (by decide) (by decide) w le_rfl
end
end LowJoinOrder
section
namespace LowJoinOrderProof
noncomputable section
open P3 (I K)
open LowJoinOrder (TrueWeightLE primaryBox primaryCutoff layerWidth)
open K1_13 (Row InBox shape Contact)
def requiredOrder (T : ℕ) : ℕ :=
  (primaryCutoff - T) / layerWidth + 1
def BankRow (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox ∧ TrueWeightLE P T ∧
    ExpandedPrimary6970.JetsBounded P ∧ Contact w P
end
end LowJoinOrderProof
end
section
namespace LowJoinOrderProof
noncomputable section
open Polynomial
open P3 (I K node)
open LowJoinOrder (agreement)
open LowJoinOrder (Messages TrueWeightLE physicalDegree primaryBox PrimaryRank primaryCutoff layerWidth layerNeed sourceRank)

open K1_13 (Geom embed extend Row shape InBox OrderAt indexDegree)
open K1_13_3 (symbolAt symbolIndex cofactor_rank)
open scoped BigOperators
open P0_9_3 (exists_fresh specialization_bounds sum_by_layer)

def c3 : Prop :=
  ∀ (w : I → K) (x : Geom), PrimaryRank w →
    (∀ i : I, x ≠ embed (node i)) →
    ∃ r : ℕ → ℕ, sourceRank ≤ ∑ T ∈ Finset.range (primaryCutoff + 1), r T ∧
      ∀ T ≤ primaryCutoff, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow w T (e i)) ∧
        LinearIndependent Geom (fun i => symbolAt x (e i))

end
end LowJoinOrderProof
end
section
set_option maxRecDepth 12000
namespace LowJoinOrderProof_1
noncomputable section
open Polynomial FrobeniusLocator ProximityPrize.Benchmark
open P3 (I K node)
open LowJoinOrder (agreement)
open LowJoinOrder (TrueWeightLE physicalDegree primaryCutoff layerWidth)
open LowJoinOrderProof (BankRow requiredOrder)
open K1_13 (Geom embed Row jet Contact)
open K1_13_3_1 (line)
open scoped BigOperators
open K1_13_3_1 (eval_line line_contacts_zero)
open K1_13_3_1 (order_of_locator_lines)
private def Bounded (Q : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (Q.coeff j).natDegree ≤ b + layerWidth * j
private theorem bounded_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded F a) (hG : Bounded G b) : Bounded (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega
private theorem bounded_C (f : (Polynomial Geom)) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]
private theorem bounded_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded (f i) (b i)) :
    Bounded (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded_C (1 : (Polynomial Geom)) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
private theorem bounded_pow {f : Polynomial (Polynomial Geom)} {b : ℕ} (hf : Bounded f b) (n : ℕ) :
    Bounded (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded_C (1 : (Polynomial Geom)) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded_mul ih hf
private theorem line_degree (P : Row 4) (S U : (Polynomial Geom)) (T : ℕ)
    (hP : TrueWeightLE P T) (hS : S.natDegree ≤ physicalDegree)
    (hU : U.natDegree ≤ agreement + 3) (j : ℕ) :
    ((line P S U).coeff j).natDegree ≤ T + layerWidth * j := by
  let b (i : Fin 4) : ℕ := physicalDegree - i.val
  let F (i : Fin 4) : Polynomial (Polynomial Geom) :=
    Polynomial.C (jet S i) + Polynomial.C (jet U i) * Polynomial.X
  have hF (i : Fin 4) : Bounded (F i) (b i) := by
    intro k
    have hs : (jet S i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hS _)
    have hu : (jet U i).natDegree ≤ b i + layerWidth := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi : i.val ≤ physicalDegree := (Nat.le_of_lt_succ i.isLt).trans (by decide)
      have hwidth : agreement + 3 = layerWidth + physicalDegree := by decide
      change agreement + 3 - i.val ≤ (physicalDegree - i.val) + layerWidth
      rw [hwidth, Nat.add_sub_assoc hi, Nat.add_comm layerWidth]
    change ((Polynomial.C (jet S i) + Polynomial.C (jet U i) *
      Polynomial.X).coeff k).natDegree ≤ b i + layerWidth * k
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    by_cases h0 : k = 0
    · simpa [h0] using hs
    · by_cases h1 : k = 1
      · simpa [h1] using hu
      · simp [h0, h1]
  unfold line
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hterm := bounded_mul (bounded_C (P.coeff m) le_rfl)
    (bounded_prod m.support (fun i => F i ^ m i) (fun i => b i * m i)
      (fun i _ => bounded_pow (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)
private theorem line_coeff_zero (w : I → K) (T : ℕ) (P : Row 4) (S : (Polynomial Geom))
    (hw : TrueWeightLE P T) (hc : Contact w P) (hS : S.natDegree ≤ physicalDegree)
    (A : Finset I) (hA : A.card = agreement)
    (hhit : ∀ i ∈ A, S.eval (embed (node i)) = embed (w i))
    (V : (Polynomial Geom)) (hV : V.natDegree ≤ 3) (j : ℕ)
    (hj : T + layerWidth * j ≤ primaryCutoff) :
    (line P S (locator (fun i => embed (node i)) A * V)).coeff j = 0 := by
  classical
  let x (i : I) : Geom := embed (node i)
  let L := locator x A
  let U := L * V
  have hU : U.natDegree ≤ agreement + 3 := by
    exact natDegree_mul_le.trans (by rw [locator_natDegree, hA]; exact Nat.add_le_add_left hV _)
  let Q := line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - C (x i)) ^ 3000 ∣ Q.eval (C c) := by
    rw [show Q = line P S U from rfl, eval_line]
    apply hc
    have hL : L.eval (x i) = 0 := locator_eval_zero x A i hi
    have hU0 : U.eval (x i) = 0 := by simp [U, hL]
    simpa [x, eval_smul, hU0] using hhit i hi
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp IRSProfile.domain.injective
  have hb := (line_degree P S U T hw hS hU j).trans hj
  have hdegree : (Q.coeff j).natDegree < 3000 * A.card := by
    rw [hA]
    exact hb.trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact line_contacts_zero Q A x hx 3000 hcontact j hdegree
theorem order_of_contact (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ primaryCutoff)
    (hw : TrueWeightLE P T) (hc : Contact w P) {S : (Polynomial Geom)} (hS : S.natDegree ≤ physicalDegree)
    {H : Finset I} (hH : agreement ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    K1_13.OrderAt P S (requiredOrder T) := by
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  apply order_of_locator_lines P S (locator x A) (locator_monic x A).ne_zero
  intro V hV j hj
  apply line_coeff_zero w T P S hw hc hS A hA (fun i hi => hits i (hAH hi)) V hV j
  have hj' : j ≤ (primaryCutoff - T) / layerWidth := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (primaryCutoff - T) layerWidth
  rw [Nat.mul_comm _ layerWidth] at hq
  calc
    T + layerWidth * j ≤ T + layerWidth * ((primaryCutoff - T) / layerWidth) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth hj') T
    _ ≤ T + (primaryCutoff - T) := Nat.add_le_add_left hq T
    _ = primaryCutoff := Nat.add_sub_of_le hT

end
end LowJoinOrderProof_1
end
section
namespace LowJoinOrderProof_2
noncomputable section
open Polynomial
open LowJoinOrder (TrueWeightLE physicalDegree primaryBox primaryCutoff)
open K1_13 (Geom embed extend Row Shape shape InBox indexDegree)
open P0_9_3_2 (translateTop topHasse topHasse_coeff source_support sum_add_top total_add_top apply_add_top erase_top_add topHasse_order topHasse_zero exact_hasse_not_dvd)

end
end LowJoinOrderProof_2
end
section
namespace LowJoinOrderProof_3
noncomputable section
open Polynomial
open P3 (I K node)
open LowJoinOrder (TrueWeightLE physicalDegree primaryCutoff)
open LowJoinOrderProof (BankRow)
open K1_13 (Geom embed Row InBox shape indexDegree Contact atJet)
open K1_13_3 (Symbol symbolAt)
open P0_9_3 (jetEval jetEval_apply dvd_smul_poly coefficientArray symbolLinear linearFactor linearFactor_ne linearFactor_degree divide_specialization support_linear_mul)
open scoped BigOperators
set_option maxRecDepth 1024
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
private abbrev Exponent := Fin 4 →₀ ℕ
private def jetWeight (m : Exponent) : ℕ :=
  m.sum (fun i a => (physicalDegree - i.val) * a)
private theorem bankRow_iff {w : I → K} {T : ℕ} {P : Row 4} :
    BankRow w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 4024 ∧
        m.sum (fun i a => i.val * a) ≤ 1679 ∧ m 3 ≤ 500 ∧
        (P.coeff m).natDegree + jetWeight m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents) ∧ Contact w P := by
  simp only [BankRow, InBox, shape, indexDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_le_iff, Finset.sup_le_iff, TrueWeightLE, ExpandedPrimary6970.JetsBounded]
  constructor
  · rintro ⟨⟨hb, hj, ht⟩, hT, hs, hc⟩
    exact ⟨fun m hm => ⟨hb m hm, hj m hm, ht m hm, hT m hm, hs m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2.1⟩,
      fun m hm => (h m hm).2.2.2.1, fun m hm => (h m hm).2.2.2.2, hc⟩
private def bank (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | BankRow w T P}
  zero_mem' := by
    apply bankRow_iff.mpr
    simp [Contact, atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow_iff.mp hQ
    apply bankRow_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds :
          m.sum (fun _ a => a) ≤ 4024 ∧ m.sum (fun i a => i.val * a) ≤ 1679 ∧
            m 3 ≤ 500 ∧ jetWeight m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hQ m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
      obtain ⟨hb, hj, ht, hw, hjets⟩ := bounds
      refine ⟨hb, hj, ht, ?_, hjets⟩
      have hsum : ((P + Q).coeff m).natDegree ≤
          max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change ((P.coeff m) + (Q.coeff m)).natDegree ≤ _
        exact natDegree_add_le _ _
      have hdegree (R : Row 4) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight m := by
        by_cases h : m ∈ R.support
        · have := hR h
          omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz
            exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, natDegree_zero]
          exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2.1)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2.1)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval_apply, map_add, jetEval_apply, jetEval_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow_iff.mp hP
    apply bankRow_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_, hjets⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval S (c • P) = c • jetEval S P := (jetEval S).map_smul c P
      rw [jetEval_apply, jetEval_apply] at h
      rw [h]
      exact dvd_smul_poly _ _ c (hp i S hS)
private def wideCoefficientArray (T : ℕ) :
    Row 4 →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row 4 →ₗ[(Polynomial Geom)] (Polynomial Geom)).restrictScalars Geom)
private instance finiteBank (w : I → K) (T : ℕ) : Module.Finite Geom (bank w T) := by
  classical
  let f : bank w T →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
    (wideCoefficientArray T).comp (bank w T).subtype
  have hzero (Q : bank w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    change BankRow w T P at hP
    apply Subtype.ext
    change P = 0
    apply MvPolynomial.ext
    intro m
    change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    let u : Fin 4 → Fin 4025 := fun i => ⟨m i, Nat.lt_succ_of_le <|
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
        (P.degreeOf_le_totalDegree i).trans hP.1.1⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h
  apply sub_eq_zero.mp
  have hz := f.map_sub P Q
  rw [h, sub_self] at hz
  exact hzero (P - Q) hz
private def bankEval (w : I → K) (x : Geom) (T : ℕ) : bank w T →ₗ[Geom] Symbol :=
  (symbolLinear x).comp (bank w T).subtype
private theorem mul_cutoff_iff (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) (P : Row 4) :
    BankRow w (T + 1) (MvPolynomial.C (linearFactor x) * P) ↔ BankRow w T P := by
  rw [bankRow_iff, bankRow_iff, support_linear_mul]
  apply and_congr
  · refine forall_congr' fun m => forall_congr' fun hm => ?_
    rw [MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x)
      (MvPolynomial.mem_support_iff.mp hm), linearFactor_degree]
    constructor <;> rintro ⟨hb, hj, ht, hw, hJets⟩ <;>
      exact ⟨hb, hj, ht, by omega, hJets⟩
  · simp only [Contact, atJet, map_mul, MvPolynomial.eval_C]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro S
    apply forall_congr'
    intro hS
    generalize (3000 : ℕ) = m
    have hc : IsCoprime (linearFactor (embed (node i))) (linearFactor x) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx i).symm).isUnit
    have hd : IsCoprime (linearFactor (embed (node i)) ^ m) (linearFactor x) := hc.pow_left
    exact hd.dvd_mul_left_iff
private theorem zero_cutoff_kernel (w : I → K) (x : Geom) :
    LinearMap.ker (bankEval w x 0) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro P hP
  change symbolAt x P.val = 0 at hP
  obtain ⟨Q, hQ⟩ := divide_specialization P.val x hP
  have hp : TrueWeightLE P.val 0 := P.property.2.1
  apply Subtype.ext
  change P.val = 0
  rw [← hQ]
  suffices Q = 0 by simp [this]
  apply MvPolynomial.ext
  intro m
  change _ = 0
  by_contra hnz
  have hm : m ∈ P.val.support := by
    rw [← hQ, support_linear_mul]
    exact MvPolynomial.mem_support_iff.mpr hnz
  have h := hp m hm
  rw [← hQ, MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x) hnz,
    linearFactor_degree] at h
  omega
private theorem kernel_finrank (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval w x (T + 1))) =
      Module.finrank Geom (bank w T) := by
  let L : bank w T →ₗ[Geom] (LinearMap.ker (bankEval w x (T + 1))) :=
    LinearMap.codRestrict _ (LinearMap.codRestrict (bank w (T + 1))
      ((LinearMap.mulLeft Geom (MvPolynomial.C (linearFactor x))).comp (bank w T).subtype)
      (fun P => (mul_cutoff_iff w x hx T P.val).mpr P.property)) (fun P => by
        rw [LinearMap.mem_ker]
        simp only [bankEval, LinearMap.comp_apply, Submodule.subtype_apply,
          LinearMap.codRestrict_apply, LinearMap.mulLeft_apply]
        change symbolAt x (MvPolynomial.C (linearFactor x) * P.val) = 0
        have h0 : symbolAt x (MvPolynomial.C (linearFactor x)) = 0 := by
          simp only [symbolAt, linearFactor, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
        rw [RingHom.map_mul, h0, zero_mul])
  have hL : Function.Bijective L := by
    have hnz : (MvPolynomial.C (linearFactor x) : Row 4) ≠ 0 := by
      simpa only [ne_eq, MvPolynomial.C_eq_zero] using linearFactor_ne x
    constructor
    · intro P Q h
      apply Subtype.ext
      have heq := congrArg (fun V : LinearMap.ker (bankEval w x (T + 1)) => V.val.val) h
      change MvPolynomial.C (linearFactor x) * P.val = MvPolynomial.C (linearFactor x) * Q.val at heq
      exact mul_left_cancel₀ hnz heq
    · intro P
      have h : symbolAt x P.val.val = 0 := LinearMap.mem_ker.mp P.property
      obtain ⟨Q, hQ⟩ := divide_specialization P.val.val x h
      have hmem : BankRow w (T + 1) (MvPolynomial.C (linearFactor x) * Q) := by
        rw [hQ]
        exact P.val.property
      refine ⟨⟨Q, (mul_cutoff_iff w x hx T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm
theorem proof : LowJoinOrderProof.c3 := by
  classical
  intro w x hr hx
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval w x T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bank w T) =
        ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank w 0) (V₂ := Symbol) (bankEval w x 0)
        rw [zero_cutoff_kernel, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank w (T + 1)) (V₂ := Symbol) (bankEval w x (T + 1))
        rw [kernel_finrank w x hx, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]
        exact h.symm
    obtain ⟨e, he, hmem⟩ := hr
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bank w primaryCutoff)) :=
      LinearIndependent.of_comp (bank w primaryCutoff).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval w x T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval w x T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]
end
end LowJoinOrderProof_3
end

namespace LowJoinOrder
export LowJoinOrderProof (BankRow requiredOrder)
export LowJoinOrderProof_1 (order_of_contact)
theorem symbol_families : LowJoinOrderProof.c3 := LowJoinOrderProof_3.proof
end LowJoinOrder
end Merged_CP_LowJoinOrder

-- merge9 module Z6970ExpandedAmbientCore
section Merged_Z6970ExpandedAmbientCore
set_option Elab.async false

-- merged module Z6970H2307Cofactor
section Merged_Z6970H2307Cofactor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Height2307Cofactor
noncomputable section

open K1_13 (Geom)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open ExpandedColumns6970 (jetColumns jetExponents)

open MvPolynomial
open scoped BigOperators

def fitsBox (b j t : ℕ) (m : JetExp) : Prop :=
  m.weight gradeWeight≤b ∧ m.weight oldWeight≤j ∧ m 3≤t

noncomputable instance (b j t : ℕ) (m : JetExp) : Decidable (fitsBox b j t m) := by
  unfold fitsBox
  infer_instance

noncomputable def ambCount (b j t : ℕ) : ℕ :=
  (jetColumns.filter (fitsBox b j t)).card

private theorem down {a b : JetExp} (h : a+b ∈ jetExponents) : b ∈ jetExponents := by
  obtain ⟨hB,hJ,hT,hcap⟩ := h
  change (a+b).weight gradeWeight ≤ 4024 at hB
  change (a+b).weight oldWeight ≤ 1679 at hJ
  change (a+b) 3 ≤ 500 at hT
  change (a+b) 1 + (a+b) 2 + (a+b) 3 ≤
    ExpandedTaper6970.cap ((a+b).weight gradeWeight) at hcap
  rw [map_add] at hB hJ hcap
  simp only [Finsupp.add_apply] at hT hcap
  have hc := ExpandedTaper6970.cap_antitone
    (show b.weight gradeWeight ≤ a.weight gradeWeight+b.weight gradeWeight by omega)
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- The leading monomial remains in the ambient columns after removing a fixed factor. -/
private theorem lead_in_box {P Q : MvPolynomial (Fin 4) Geom} {b j : ℕ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hB : P.totalDegree = b)
    (hJ : weightedTotalDegree oldWeight P = j)
    (support : ∀ m ∈ (P*Q).support, m ∈ jetExponents) :
    MonomialOrder.degLex.degree Q ∈ jetColumns.filter (fitsBox (4024-b) (1679-j) 500) := by
  let m := MonomialOrder.degLex.degree Q
  have hm : m ∈ Q.support := MonomialOrder.degLex.degree_mem_support hQ
  have hp := support _ (MonomialOrder.degLex.degree_mem_support (mul_ne_zero hP hQ))
  rw [MonomialOrder.degLex.degree_mul hP hQ] at hp
  have hd : m ∈ jetExponents := down hp
  have hdeg (w : Fin 4 → ℕ) (H : ∀ s ∈ (P*Q).support, s.weight w ≤ 4024) :
      weightedTotalDegree w (P*Q) ≤ 4024 :=
    Finset.sup_le H
  have bd : (P*Q).totalDegree ≤ 4024 := by
    rw [← weightedTotalDegree_one]
    exact hdeg gradeWeight (fun a ha => (support a ha).1)
  have id : weightedTotalDegree oldWeight (P*Q) ≤ 1679 :=
    Finset.sup_le fun a ha => (support a ha).2.1
  rw [totalDegree_mul_of_isDomain hP hQ,hB] at bd
  rw [weightedTotalDegree_mul _ _ _ hP hQ,hJ] at id
  have bq : m.weight gradeWeight ≤ Q.totalDegree := by
    rw [← weightedTotalDegree_one]
    exact le_weightedTotalDegree gradeWeight hm
  have jq : m.weight oldWeight ≤ weightedTotalDegree oldWeight Q :=
    le_weightedTotalDegree oldWeight hm
  change m ∈ jetColumns.filter (fitsBox (4024-b) (1679-j) 500)
  exact Finset.mem_filter.mpr ⟨ExpandedColumns6970.jetExponents_finite.mem_toFinset.mpr hd,
    ⟨show m.weight gradeWeight ≤ 4024-b by omega,
      show m.weight oldWeight ≤ 1679-j by omega,hd.2.2.1⟩⟩

noncomputable def remaining (b j : ℕ) : ℕ :=
  if b≤4024 ∧ j≤1679 then ambCount (4024-b) (1679-j) 500 else 0

/-- Projection to the surviving wide columns is injective on all cofactors of a fixed product. -/
theorem rank {r b j : ℕ} (P : MvPolynomial (Fin 4) Geom) (hP : P ≠ 0)
    (hB : P.totalDegree = b) (hJ : weightedTotalDegree oldWeight P = j)
    (e : Fin r → MvPolynomial (Fin 4) Geom) (hli : LinearIndependent Geom e)
    (hs : ∀ i m, m ∈ (e i).support → m ∈ jetExponents)
    (hd : ∀ i, P ∣ e i) :
    r ≤ remaining b j := by
  classical
  by_cases h0 : r=0
  · simp [h0]
  choose Q hQ using hd
  have hQne (i : Fin r) : Q i ≠ 0 := by
    intro hz
    exact hli.ne_zero i (by rw [hQ i,hz,mul_zero])
  have hQli : LinearIndependent Geom Q := by
    apply LinearIndependent.of_comp (LinearMap.mulLeft Geom P)
    have heq : (LinearMap.mulLeft Geom P) ∘ Q = e := funext fun i => (hQ i).symm
    rwa [heq]
  let U := restrictSupport Geom jetExponents
  let V := U.comap (LinearMap.mulLeft Geom P)
  let C := jetColumns.filter (fitsBox (4024-b) (1679-j) 500)
  let W := restrictSupport Geom (C : Set JetExp)
  have memV (i : Fin r) : Q i ∈ V := by
    change P * Q i ∈ U
    rw [← hQ i]
    exact (mem_restrictSupport_iff Geom).mpr (hs i)
  have projMem (q : V) : filterSupport (fun m => m∈C) q.val ∈ W := by
    apply (mem_restrictSupport_iff Geom).mpr
    intro m hm
    by_contra hmc
    have hc := mem_support_iff.mp hm
    rw [coeff_filterSupport] at hc
    exact hc (if_neg hmc)
  let project : V →ₗ[Geom] W :=
    ((filterSupport (fun m => m∈C)).domRestrict V).codRestrict W projMem
  have ker : LinearMap.ker project = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro q hz
    apply Subtype.ext
    by_contra hq
    have support : ∀ m ∈ (P*q.val).support, m ∈ jetExponents :=
      (mem_restrictSupport_iff Geom).mp q.property
    have member := lead_in_box hP hq hB hJ support
    have hc := congrArg (fun z : W => z.val.coeff (MonomialOrder.degLex.degree q.val)) hz
    change (filterSupport (fun m => m∈C) q.val).coeff _ = 0 at hc
    rw [coeff_filterSupport,if_pos member] at hc
    exact (MonomialOrder.degLex.coeff_degree_ne_zero_iff.mpr hq) hc
  have independent : LinearIndependent Geom (fun i => (⟨Q i,memV i⟩ : V)) :=
    LinearIndependent.of_comp V.subtype hQli
  have projected := (project.linearIndependent_iff_of_injOn
    (LinearMap.ker_eq_bot.mp ker).injOn).mpr independent
  letI : Module.Finite Geom W := restrictSupport_finite C.finite_toSet
  have dim : r ≤ Module.finrank Geom W := by simpa using projected.fintype_card_le_finrank
  rw [finrank_restrictSupport_finset] at dim
  let i : Fin r := ⟨0, Nat.pos_of_ne_zero h0⟩
  have capB : (e i).totalDegree ≤ 4024 := by
    rw [← weightedTotalDegree_one]
    exact Finset.sup_le fun a ha => (hs i a ha).1
  have capJ : weightedTotalDegree oldWeight (e i) ≤ 1679 :=
    Finset.sup_le fun a ha => (hs i a ha).2.1
  rw [hQ i, totalDegree_mul_of_isDomain hP (hQne i),hB] at capB
  rw [hQ i,weightedTotalDegree_mul _ _ _ hP (hQne i),hJ] at capJ
  simpa [remaining, show b≤4024 by omega,show j≤1679 by omega,C,ambCount] using dim

end
end Height2307Cofactor

end Merged_Z6970H2307Cofactor

-- merged module Z6970ExpandedAmbientCore
section Merged_Z6970ExpandedAmbientCore

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedLayerBank6970
noncomputable section
open K1_13_6 (GenericField)
open MvPolynomial
open ExpandedColumns6970 (jetExponents)

def ambient : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
  restrictSupport GenericField jetExponents

instance : Module.Finite GenericField ambient :=
  restrictSupport_finite ExpandedColumns6970.jetExponents_finite

end
end ExpandedLayerBank6970

end Merged_Z6970ExpandedAmbientCore

end Merged_Z6970ExpandedAmbientCore

-- merge9 module Z6970ExpandedGateBox
section Merged_Z6970ExpandedGateBox

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

namespace ExpandedGateBox6970

open K1_13_6 (GenericField)
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open ExpandedColumns6970 (jetColumns jetExponents)
open MvPolynomial Finset
open ExpandedLayerBank6970 (ambient)

def fitsBox (b j t : ℕ) (m : JetExp) : Prop :=
  m.weight gradeWeight ≤ b ∧ m.weight oldWeight ≤ j ∧ m 3 ≤ t

noncomputable instance (b j t : ℕ) (m : JetExp) : Decidable (fitsBox b j t m) := by
  unfold fitsBox; infer_instance

noncomputable def ambCount (b j t : ℕ) : ℕ := (jetColumns.filter (fitsBox b j t)).card




theorem ambCount_mono {b j t b' j' t' : ℕ} (hb : b ≤ b') (hj : j ≤ j') (ht : t ≤ t') :
    ambCount b j t ≤ ambCount b' j' t' := by
  unfold ambCount
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hc, hf⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hc, ⟨hf.1.trans hb, hf.2.1.trans hj, hf.2.2.trans ht⟩⟩

end ExpandedGateBox6970

namespace ExpandedExactAmbient6970
open K1_13_2_2 (JetExp oldWeight gradeWeight mem_cumulativeColumns)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open ExpandedColumns6970 (jetColumns sumGrade sumOld gradeCap)
open Low6969GateCell (cappedN capped_eq sumUpTo sumUpTo_eq)
open scoped BigOperators

def bound (b : ℕ) : ℕ := min 4025 (b+1)
def index (j : ℕ) : ℕ := min 1679 j

def count (b j t : ℕ) : ℤ :=
  sumUpTo (fun q => cappedN (gradeCap q) (index j) (min 500 t)) (bound b)

private noncomputable def grid (b j t : ℕ) : Finset (Σ _ : ℕ, JetExp) :=
  (Finset.range (bound b)).sigma fun q => cappedColumns (gradeCap q) (index j) (min 500 t)

private noncomputable def pad (x : Σ _ : ℕ, JetExp) : JetExp :=
  x.2 + Finsupp.single 0 (x.1 - gradeCap x.1)

private theorem pad_spec {b j t : ℕ} {x : Σ _ : ℕ, JetExp} (hx : x ∈ grid b j t) :
    (pad x).weight gradeWeight = x.1 ∧
    (pad x).weight oldWeight = x.2.weight oldWeight ∧
    (∀ i : Fin 4, i ≠ 0 → pad x i = x.2 i) := by
  obtain ⟨q,m⟩ := x
  have hm := (mem_cappedColumns.mp (Finset.mem_sigma.mp hx).2).1
  have hg : m.weight gradeWeight = gradeCap q := by
    exact_mod_cast (mem_cumulativeColumns.mp hm).1
  have hq : gradeCap q ≤ q := min_le_left _ _
  have h0 : pad ⟨q,m⟩ 0 = m 0 + (q-gradeCap q) := by simp [pad]
  have hsucc (i : Fin 4) (hi : i ≠ 0) : pad ⟨q,m⟩ i = m i := by
    simp [pad,Finsupp.single_eq_of_ne hi]
  refine ⟨?_, ?_, hsucc⟩
  · change (pad ⟨q,m⟩).weight gradeWeight = q
    rw [sumGrade, h0, hsucc 1 (by decide), hsucc 2 (by decide), hsucc 3 (by decide)]
    rw [sumGrade] at hg
    omega
  · rw [sumOld,sumOld,hsucc 1 (by decide),hsucc 2 (by decide),hsucc 3 (by decide)]

private theorem map_mem {b j t : ℕ} {x : Σ _ : ℕ, JetExp} (hx : x ∈ grid b j t) :
    pad x ∈ jetColumns.filter (ExpandedGateBox6970.fitsBox b j t) := by
  obtain ⟨q,m⟩ := x
  have hq : q < bound b := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
  obtain ⟨hm,ht⟩ := mem_cappedColumns.mp (Finset.mem_sigma.mp hx).2
  obtain ⟨hg,hi⟩ := mem_cumulativeColumns.mp hm
  obtain ⟨eB,eJ,eOther⟩ := pad_spec hx
  dsimp only at eB eJ eOther
  have hgrade : m.weight gradeWeight = gradeCap q := by exact_mod_cast hg
  have hindex : m.weight oldWeight ≤ index j := by exact_mod_cast hi
  have htop : m 3 ≤ min 500 t := by exact_mod_cast ht
  have hD : gradeCap q ≤ ExpandedTaper6970.cap q := min_le_right _ _
  have hb : q ≤ 4024 ∧ q ≤ b := by unfold bound at hq; omega
  apply Finset.mem_filter.mpr
  refine ⟨?_,⟨eB.trans_le hb.2,eJ.trans_le (hindex.trans (min_le_right _ _)),?_⟩⟩
  · apply ExpandedColumns6970.jetExponents_finite.mem_toFinset.mpr
    change (pad ⟨q,m⟩).weight gradeWeight ≤ 4024 ∧
      (pad ⟨q,m⟩).weight oldWeight ≤ 1679 ∧ _
    refine ⟨eB.trans_le hb.1,eJ.trans_le (hindex.trans (min_le_left _ _)),?_,?_⟩
    · rw [eOther 3 (by decide)]
      exact htop.trans (min_le_left _ _)
    · rw [eB,eOther 1 (by decide),eOther 2 (by decide),eOther 3 (by decide)]
      rw [sumGrade] at hgrade
      omega
  · rw [eOther 3 (by decide)]
    exact htop.trans (min_le_right _ _)

private theorem pad_injective (b j t : ℕ) : Set.InjOn pad (grid b j t : Set (Σ _ : ℕ, JetExp)) := by
  intro x hx y hy hxy
  obtain ⟨q,m⟩ := x
  obtain ⟨q',m'⟩ := y
  have eQ : q = q' := (pad_spec hx).1.symm.trans
    ((congrArg (fun e : JetExp => e.weight gradeWeight) hxy).trans (pad_spec hy).1)
  subst q'
  have em : m = m' := by
    apply add_right_cancel (b := Finsupp.single (0 : Fin 4) (q-gradeCap q))
    exact hxy
  subst m'
  rfl

private noncomputable def unpad (m : JetExp) : Σ _ : ℕ, JetExp :=
  let q := m.weight gradeWeight
  ⟨q,Finsupp.equivFunOnFinite.symm ![m 0-(q-gradeCap q),m 1,m 2,m 3]⟩

private theorem unpad_coeff_zero (m : JetExp) :
    (unpad m).2 0 = m 0-(m.weight gradeWeight-gradeCap (m.weight gradeWeight)) := rfl

private theorem unpad_coeff_succ (m : JetExp) (i : Fin 4) (hi : i ≠ 0) :
    (unpad m).2 i = m i := by
  fin_cases i <;> first | exact (hi rfl).elim | rfl

private theorem unpad_removed {m : JetExp} (hm : m ∈ ExpandedColumns6970.jetExponents) :
    m.weight gradeWeight-gradeCap (m.weight gradeWeight) ≤ m 0 := by
  let q := m.weight gradeWeight
  have hc : m 1 + m 2 + m 3 ≤ ExpandedTaper6970.cap q := hm.2.2.2
  have hg := sumGrade m
  have hq : q = m 0 + m 1 + m 2 + m 3 := hg
  show q-gradeCap q ≤ m 0
  unfold gradeCap
  omega

private theorem unpad_mem {b j t : ℕ} {m : JetExp}
    (hm : m ∈ jetColumns.filter (ExpandedGateBox6970.fitsBox b j t)) :
    unpad m ∈ grid b j t := by
  obtain ⟨hcol,hfit⟩ := Finset.mem_filter.mp hm
  have hm' := ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp hcol
  let q := m.weight gradeWeight
  have hq : q < bound b := by
    have h := hm'.1
    have h' := hfit.1
    unfold bound
    change q ≤ 4024 at h
    change q ≤ b at h'
    omega
  have hremove := unpad_removed hm'
  have hg : (unpad m).2.weight gradeWeight = gradeCap q := by
    rw [sumGrade,unpad_coeff_zero,unpad_coeff_succ m 1 (by decide),
      unpad_coeff_succ m 2 (by decide),unpad_coeff_succ m 3 (by decide)]
    have h := sumGrade m
    have hq' : gradeCap q ≤ q := min_le_left _ _
    change q = _ at h
    change m 0-(q-gradeCap q)+m 1+m 2+m 3 = _
    change q-gradeCap q ≤ m 0 at hremove
    omega
  have hi : (unpad m).2.weight oldWeight = m.weight oldWeight := by
    rw [sumOld,sumOld,unpad_coeff_succ m 1 (by decide),
      unpad_coeff_succ m 2 (by decide),unpad_coeff_succ m 3 (by decide)]
  have htop : (unpad m).2 3 ≤ min 500 t := by
    rw [unpad_coeff_succ m 3 (by decide)]
    exact le_min hm'.2.2.1 hfit.2.2
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_range.mpr hq, mem_cappedColumns.mpr ⟨mem_cumulativeColumns.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact_mod_cast hg
  · rw [hi]
    exact_mod_cast (show m.weight oldWeight ≤ index j from le_min hm'.2.1 hfit.2.1)
  · exact_mod_cast htop

private theorem pad_unpad {m : JetExp} (hm : m ∈ ExpandedColumns6970.jetExponents) :
    pad (unpad m) = m := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp only [pad,Finsupp.add_apply,Finsupp.single_eq_same]
    change (unpad m).2 0 + (m.weight gradeWeight-gradeCap (m.weight gradeWeight)) = m 0
    rw [unpad_coeff_zero,Nat.sub_add_cancel (unpad_removed hm)]
  · simp [pad,Finsupp.single_eq_of_ne hi,unpad_coeff_succ m i hi]

theorem count_eq (b j t : ℕ) : count b j t = (ExpandedGateBox6970.ambCount b j t : ℤ) := by
  have size : ((grid b j t).card : ℤ) = count b j t := by
    unfold grid count
    rw [Finset.card_sigma,Nat.cast_sum,sumUpTo_eq]
    apply Finset.sum_congr rfl
    intro q _
    rw [capped_card K1_13_2_2_2.proof]
    have h : min (500 : ℤ) (t : ℤ) = ((min 500 t : ℕ) : ℤ) := by omega
    rw [h,capped_eq]
  rw [← size]
  unfold ExpandedGateBox6970.ambCount
  exact_mod_cast Finset.card_bij
    (s := grid b j t) (t := jetColumns.filter (ExpandedGateBox6970.fitsBox b j t))
    (fun x _ => pad x) (fun _ hx => map_mem hx)
    (fun _ hx _ hy h => pad_injective b j t hx hy h)
    (fun y hy => ⟨unpad y,unpad_mem hy,pad_unpad
      (ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp (Finset.mem_filter.mp hy).1)⟩)


end ExpandedExactAmbient6970

end Merged_Z6970ExpandedGateBox

-- merge9 module Z6970H2307AllocWeight
section Merged_Z6970H2307AllocWeight
set_option Elab.async false

-- merged module Z6970H2307BankBase
section Merged_Z6970H2307BankBase

-- Source: ProximityPrize.SubmissionLower.Low6969RetainedCount
section Z6969Source2398
set_option autoImplicit true
set_option Elab.async false

-- merged module R6960Low6969RetainedBank
section Merged_R6960Low6969RetainedBank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Low6969RetainedCut
noncomputable section
open P3 (I K node)
open K1_13 (Row Geom Shape shape InBox atJet extend OrderAt embed indexDegree)
open K1_13_3 (symbolAt symbolIndex cofactor_rank)
open Low6969Prices (Messages SmallFactor ActiveFits primaryBox primaryCutoff layerWidth layerNeed
  TrueWeightLE)
open scoped Polynomial BigOperators
open P0_9_3 (exists_fresh specialization_bounds sum_by_layer)
def levelOrder (T : ℕ) : ℕ := (primaryCutoff-T)/layerWidth+1
structure Bank (Γ : Finset K) (s : K → (Polynomial K)) where
  row : ℕ → Row 4 → Prop
  bounds : ∀ T ≤ primaryCutoff, ∀ P, row T P →
    InBox (shape P) primaryBox ∧ TrueWeightLE P primaryCutoff ∧ ActiveFits P 5192
  order : ∀ T ≤ primaryCutoff, ∀ P, row T P → ∀ γ ∈ Γ, OrderAt P (extend (s γ)) (levelOrder T)
variable {Γ : Finset K} {s : K → (Polynomial K)}
def Bank.Ranked (D : Bank Γ s) : Prop :=
  ∀ x : Geom, (∀ i : I, x ≠ embed (node i)) →
    ∃ r : ℕ → ℕ, layerWidth*(layerNeed-1) < ∑ T ∈ Finset.range (primaryCutoff+1), r T ∧
      ∀ T ≤ primaryCutoff, r T ≤ Low6969Prices.symbolCount ∧ ∃ e : Fin (r T) → Row 4,
        (∀ i, D.row T (e i)) ∧ LinearIndependent Geom (fun i => symbolAt x (e i))
def Bank.Admissible (D : Bank Γ s) (f : Row 4) (l : ℕ) : Prop :=
  ∀ T ≤ primaryCutoff, ∀ P, D.row T P → f^(levelOrder T-l) ∣ P
private theorem some_admissible (D : Bank Γ s) (f : Row 4) : ∃ l, D.Admissible f l := by
  refine ⟨primaryCutoff/layerWidth+1, fun T _ P _ => ?_⟩
  have hle : levelOrder T ≤ primaryCutoff/layerWidth+1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) _
  rw [Nat.sub_eq_zero_of_le hle,pow_zero]
  exact one_dvd P
def Bank.availability (D : Bank Γ s) (f : Row 4) : ℕ := by
  classical
  exact Nat.find (some_admissible D f)
theorem Bank.available (D : Bank Γ s) (f : Row 4) : D.Admissible f (D.availability f) := by
  classical
  exact Nat.find_spec (some_admissible D f)
theorem Bank.extremal (D : Bank Γ s) (f : Row 4) (hp : 0 < D.availability f) :
    ∃ T ≤ primaryCutoff, ∃ P, D.row T P ∧ D.availability f ≤ levelOrder T ∧
      f^(levelOrder T - D.availability f) ∣ P ∧ ¬ f^(levelOrder T - D.availability f+1) ∣ P := by
  classical
  let l := D.availability f
  have hbad : ¬ D.Admissible f (l-1) := Nat.find_min (some_admissible D f) (by
    change l-1 < l
    dsimp only [l]
    omega)
  dsimp only [Bank.Admissible] at hbad
  push Not at hbad
  obtain ⟨T,hT,P,hP,hn⟩ := hbad
  have hl : l ≤ levelOrder T := by
    by_contra! hh
    have heq : levelOrder T-(l-1)=0 := by omega
    exact hn (by rw [heq,pow_zero]; exact one_dvd P)
  have heq : levelOrder T-(l-1)=levelOrder T-l+1 := by dsimp only [l] at *; omega
  exact ⟨T,hT,P,hP,hl,D.available f T hT P hP,by rwa [heq] at hn⟩
end
end Low6969RetainedCut
end Merged_R6960Low6969RetainedBank
end Z6969Source2398

end Merged_Z6970H2307BankBase

-- merged module Z6970H2307AllocWeight
section Merged_Z6970H2307AllocWeight
set_option Elab.async false

namespace Low6969AllocWeight
open K1_13 (Shape)
open scoped BigOperators

def fullCharge (j t : ℕ) : Prop := 58 ≤ j ∨ 16 ≤ t

instance (j t : ℕ) : Decidable (fullCharge j t) := by unfold fullCharge; infer_instance

def weight (b j t : ℕ) : ℕ := if fullCharge j t then 383 else min (b+4*j) 383

theorem mono {b j t B J T : ℕ} (hb : b ≤ B) (hj : j ≤ J) (ht : t ≤ T) :
    weight b j t ≤ weight B J T := by
  by_cases h : fullCharge j t
  · have h' : fullCharge J T := h.imp (fun k => k.trans hj) (fun k => k.trans ht)
    simp [weight, h, h']
  · by_cases h' : fullCharge J T
    · simpa [weight, h, h'] using (min_le_right (b+4*j) 383)
    · simpa [weight, h, h'] using
        (min_le_min (Nat.add_le_add hb (Nat.mul_le_mul_left 4 hj)) (le_refl 383))

theorem sum_le {top n : ℕ} (htop : top ≤ 16) (a : Fin n → Shape) (hfits : LowProfile6969.Fits top a)
    (s : Finset (Fin n)) : (∑ i ∈ s, weight (a i).b (a i).j (a i).t) ≤ 383 := by
  classical
  have part (f : Fin n → ℕ) : ∑ i ∈ s, f i ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  by_cases hall : ∃ i ∈ s, fullCharge (a i).j (a i).t
  · obtain ⟨i, hi, hc⟩ := hall
    have only (j : Fin n) (hji : j ≠ i) : False := by
      have pair (f : Fin n → ℕ) : f i+f j ≤ ∑ k, f k := by
        rw [← Finset.sum_pair (Ne.symm hji)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      obtain ⟨ht,hj,_⟩ := hfits.1 j
      have hJ := (pair fun k => (a k).j).trans hfits.2.2.1
      have hT := (pair fun k => (a k).t).trans hfits.2.2.2
      rcases hc with h | h <;> omega
    have he : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j _ => by
      by_contra hne
      exact only j hne⟩
    rw [he, Finset.sum_singleton]
    simp [weight, hc]
  · have hw : ∀ i ∈ s, weight (a i).b (a i).j (a i).t ≤ (a i).b+4*(a i).j := by
      intro i hi
      simp [weight, show ¬ fullCharge (a i).j (a i).t from fun h => hall ⟨i,hi,h⟩]
    refine (Finset.sum_le_sum hw).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact Nat.add_le_add ((part _).trans hfits.2.1)
      (Nat.mul_le_mul_left 4 ((part _).trans hfits.2.2.1))

end Low6969AllocWeight

end Merged_Z6970H2307AllocWeight

end Merged_Z6970H2307AllocWeight

-- merge9 module Z6970H2307Inventory
section Merged_Z6970H2307Inventory

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

namespace Height2307Inventory
noncomputable section

open P3 (I K node)
open K1_13 (Geom Row Shape shape extend indexDegree InBox)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_3 (symbolAt)
open Low6969Prices (Messages primaryCutoff symbolCount)
open Low6969RetainedCut (Bank levelOrder)
open Height2307Cofactor (remaining)
open ExpandedColumns6970 (jetColumns jetExponents)
open P0_9_3 (exists_fresh sum_by_layer)
open scoped BigOperators

abbrev layerWidth : ℕ := ExpandedOrderH2307.layerWidth
abbrev layerNeed : ℕ := Low6969Prices.layerNeed
abbrev layerCount : ℕ := 1+primaryCutoff/layerWidth

def LayerBudget {n : ℕ} (a : Fin n → Shape) (l : Fin n → ℕ) : Prop :=
  layerNeed ≤ ∑ k ∈ Finset.range layerCount,
    remaining (∑ i, (k+1-l i)*(a i).b) (∑ i, (k+1-l i)*(a i).j)

private theorem cap_active {P : Row 4} (h : ExpandedPrimary6970.JetsBounded P) :
    Final50Price.ActiveFits P 5192 := by
  intro m hm
  obtain ⟨hB,hJ,hT,hD⟩ := h m hm
  change m.weight gradeWeight ≤ 4024 at hB
  change m 1 + m 2 + m 3 ≤ ExpandedTaper6970.cap (m.weight gradeWeight) at hD
  rw [TaperColumns.sumGrade] at hB hD
  unfold ExpandedTaper6970.cap at hD
  split at hD <;> omega


def bank {w Γ s} (hm : Messages w Γ s) : Bank Γ s where
  row := ExpandedOrderH2307.BankRow w
  bounds := by
    intro T hT P hP
    refine ⟨hP.1,?_,cap_active hP.2.2.1⟩
    intro m hm
    exact (hP.2.1 m hm).trans hT
  order := by
    intro T hT P hP γ hγ
    obtain ⟨S,hS,hval⟩ := hm.hits γ hγ
    exact ExpandedOrderH2307.order_of_contact w P hT hP.2.1 hP.2.2.2
      (Polynomial.natDegree_map_le.trans (hm.degree γ hγ)) hS
      (fun i hi => by rw [Polynomial.eval_map,Polynomial.eval₂_hom,hval i hi])


theorem remaining_anti {b j B J : ℕ} (hb : b≤B) (hj : j≤J) :
    remaining B J ≤ remaining b j := by
  by_cases h : B≤4024 ∧ J≤1679
  · unfold Height2307Cofactor.remaining
    rw [if_pos h, if_pos ⟨hb.trans h.1,hj.trans h.2⟩]
    exact ExpandedGateBox6970.ambCount_mono
      (Nat.sub_le_sub_left hb _) (Nat.sub_le_sub_left hj _) le_rfl
  · simp [Height2307Cofactor.remaining,h]

theorem layer_budget {w Γ s} (hm : Messages w Γ s)
    (hceil : layerWidth*(layerNeed-1) < ExpandedOrderH2307.sourceRank)
    {n : ℕ} (f : Fin n → Row 4)
    (hirr : ∀ i, Irreducible (f i)) (hdiff : ∀ i j, i≠j → ¬ Associated (f i) (f j)) :
    LayerBudget (fun i => shape (f i)) (fun i => (bank hm).availability (f i)) := by
  classical
  let l (i : Fin n) := (bank hm).availability (f i)
  obtain ⟨x,hx,hsup⟩ := exists_fresh f
  obtain ⟨r,hrank,hfamilies⟩ :=
    ExpandedOrderH2307.symbol_families w x (ExpandedOrderH2307.primary_rank w) hx
  have hnz : ∀ i, symbolAt x (f i) ≠ 0 := by
    intro i hz
    have hzero := hsup i
    rw [hz,MvPolynomial.support_zero,eq_comm,MvPolynomial.support_eq_empty] at hzero
    exact (hirr i).ne_zero hzero
  let cost (k : ℕ) := remaining (∑ i, (k+1-l i)*(shape (f i)).b)
    (∑ i, (k+1-l i)*(shape (f i)).j)
  have hcost (T : ℕ) (hT : T ≤ primaryCutoff) : r T ≤ cost ((primaryCutoff-T)/layerWidth) := by
    obtain ⟨e,he,hei⟩ := hfamilies T hT
    let a (i : Fin n) := levelOrder T-l i
    let product := ∏ i, symbolAt x (f i) ^ a i
    have hproduct : product ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hnz i))
    have hdiv (i : Fin (r T)) : (∏ j, f j ^ a j) ∣ e i := by
      apply Fintype.prod_dvd_of_isRelPrime
      · intro j k hjk
        exact ((hirr j).isRelPrime_iff_not_dvd.mpr
          (fun h => hdiff j k hjk ((hirr j).associated_of_dvd (hirr k) h))).pow
      · intro j
        exact (bank hm).available (f j) T hT _ (he i)
    have weight_pow (wgt : Fin 4 → ℕ) (i : Fin n) (k : ℕ) :
        MvPolynomial.weightedTotalDegree wgt (symbolAt x (f i) ^ k) =
          k*MvPolynomial.weightedTotalDegree wgt (symbolAt x (f i)) := by
      induction k with
      | zero => rw [pow_zero,zero_mul,← MvPolynomial.C_1,MvPolynomial.weightedTotalDegree_C]
      | succ k ih =>
        rw [pow_succ,MvPolynomial.weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (hnz i)) (hnz i),
          ih,Nat.succ_mul]
    have wd (wgt : Fin 4 → ℕ) : MvPolynomial.weightedTotalDegree wgt product =
        ∑ i, a i * MvPolynomial.weightedTotalDegree wgt (symbolAt x (f i)) := by
      unfold product
      rw [MvPolynomial.weightedTotalDegree_prod wgt Finset.univ _ (fun i _ => pow_ne_zero _ (hnz i))]
      exact Finset.sum_congr rfl (fun i _ => weight_pow wgt i (a i))
    have hb (i : Fin n) : (symbolAt x (f i)).totalDegree = (shape (f i)).b := by
      change (symbolAt x (f i)).totalDegree = (f i).totalDegree
      unfold MvPolynomial.totalDegree
      rw [hsup]
    have hj (i : Fin n) : MvPolynomial.weightedTotalDegree oldWeight (symbolAt x (f i)) =
        (shape (f i)).j := by
      change MvPolynomial.weightedTotalDegree Fin.val (symbolAt x (f i)) = indexDegree (f i)
      rw [K1_13_1.indexDegree_eq]
      unfold MvPolynomial.weightedTotalDegree
      rw [hsup]
    have hbP : product.totalDegree = ∑ i, a i * (shape (f i)).b := by
      simpa only [MvPolynomial.weightedTotalDegree_one,hb] using wd (1 : Fin 4 → ℕ)
    have hjP : MvPolynomial.weightedTotalDegree oldWeight product =
        ∑ i, a i * (shape (f i)).j := by rw [wd]; simp only [hj]
    have hsupport (i : Fin (r T)) (m : JetExp) (hm : m ∈ (symbolAt x (e i)).support) :
        m ∈ jetExponents := (he i).2.2.1 m (MvPolynomial.support_map_subset _ _ hm)
    have hk := Height2307Cofactor.rank product hproduct hbP hjP (fun i => symbolAt x (e i)) hei
      hsupport (fun i => by simpa only [product,map_prod,map_pow] using map_dvd (symbolAt x) (hdiv i))
    exact hk
  have hsum := hrank.trans ((Finset.sum_le_sum fun T hT =>
    hcost T (Nat.le_of_lt_succ (Finset.mem_range.mp hT))).trans
    (sum_by_layer primaryCutoff layerWidth (by decide) cost))
  change layerNeed ≤ ∑ k ∈ Finset.range layerCount, cost k
  by_contra! small
  have cap : (∑ k ∈ Finset.range layerCount,cost k) ≤ layerNeed-1 := by omega
  exact (not_lt_of_ge (hsum.trans (Nat.mul_le_mul_left layerWidth cap))) hceil

def layerTerm (r x : Shape) (L k : ℕ) : ℕ :=
  remaining ((k+1)*r.b+(k+1-L)*x.b) ((k+1)*r.j+(k+1-L)*x.j)

def availableMass (r x : Shape) (L : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (L+1679/(r.j+x.j)), layerTerm r x L k

theorem layerTerm_anti {r r' x x' : Shape} {L L' k : ℕ}
    (hr : InBox r r') (hx : x.b≤x'.b ∧ x.j≤x'.j) (hL : L≤L') :
    layerTerm r' x' L k ≤ layerTerm r x L' k := by
  unfold layerTerm
  have hgap : k+1-L' ≤ k+1-L := Nat.sub_le_sub_left hL _
  exact remaining_anti
    (Nat.add_le_add (Nat.mul_le_mul_left _ hr.1) (Nat.mul_le_mul hgap hx.1))
    (Nat.add_le_add (Nat.mul_le_mul_left _ hr.2.1) (Nat.mul_le_mul hgap hx.2))

private theorem layer_zero {r x : Shape} {L k : ℕ} (hj : 0<r.j+x.j)
    (hk : L+1679/(r.j+x.j)≤k) : layerTerm r x L k = 0 := by
  have hz : 1679/(r.j+x.j) < k+1-L := by omega
  have hj' : 1679 < (k+1-L)*(r.j+x.j) :=
    (Nat.div_lt_iff_lt_mul hj).mp hz
  have hp := Nat.mul_le_mul_right r.j (Nat.sub_le (k+1) L)
  have hindex : 1679 < (k+1)*r.j+(k+1-L)*x.j := by
    rw [Nat.mul_add] at hj'
    omega
  simp [layerTerm,Height2307Cofactor.remaining,not_le.mpr hindex]

theorem availableMass_anti {r r' x x' : Shape} {L L' : ℕ}
    (hr : InBox r r') (hx : x.b≤x'.b ∧ x.j≤x'.j) (hL : L≤L')
    (hj : 0<r.j+x.j) : availableMass r' x' L ≤ availableMass r x L' := by
  have hj' : 0<r'.j+x'.j := by have := hr.2.1; have := hx.2; omega
  let a := L + 1679/(r'.j+x'.j)
  let b := L' + 1679/(r.j+x.j)
  let N := max a b
  have ha : min N a = a := min_eq_right (le_max_left _ _)
  have hb : min N b = b := min_eq_right (le_max_right _ _)
  have ea :
      (∑ k ∈ Finset.range N, layerTerm r' x' L k) = availableMass r' x' L := by
    rw [K1_13_8.sum_range_min N a (fun _ h => layer_zero hj' h), ha]
    rfl
  have eb :
      (∑ k ∈ Finset.range N, layerTerm r x L' k) = availableMass r x L' := by
    rw [K1_13_8.sum_range_min N b (fun _ h => layer_zero hj h), hb]
    rfl
  rw [←ea, ←eb]
  exact Finset.sum_le_sum fun _ _ => layerTerm_anti hr hx hL

theorem availableMass_mono_order {r x : Shape} {L L' : ℕ}
    (hj : 0<r.j+x.j) (hL : L≤L') : availableMass r x L ≤ availableMass r x L' :=
  availableMass_anti ⟨le_rfl, le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hL hj

theorem availableMass_anti_right {r x x' : Shape} {L : ℕ}
    (hj : 0<r.j+x.j) (hx : x.b≤x'.b ∧ x.j≤x'.j) :
    availableMass r x' L ≤ availableMass r x L :=
  availableMass_anti ⟨le_rfl, le_rfl, le_rfl⟩ hx le_rfl hj

theorem full_le_available {r x : Shape} {L : ℕ} (hj : 0<r.j+x.j) :
    (∑ k ∈ Finset.range layerCount, layerTerm r x L k) ≤ availableMass r x L := by
  rw [K1_13_8.sum_range_min layerCount (L+1679/(r.j+x.j)) (fun _ h => layer_zero hj h)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (min_le_right _ _))

theorem mass_le {n : ℕ} {a : Fin n → Shape} {l : Fin n → ℕ}
    (hlayers : LayerBudget a l) {z s : Finset (Fin n)} {q : Shape} {L : ℕ}
    (hz : ∀ i∈z, l i=0) (hs : ∀ i∈s, l i≤L)
    (hdisj : Disjoint z s) (hq : InBox q (P3_6_8.shapeSum a z)) :
    layerNeed ≤ ∑ k ∈ Finset.range layerCount, layerTerm q (P3_6_8.shapeSum a s) L k := by
  refine hlayers.trans (Finset.sum_le_sum fun k _ => remaining_anti ?_ ?_)
  · exact P3_6_8.spend_le (fun i => (a i).b) hz hs hdisj hq.1
  · exact P3_6_8.spend_le (fun i => (a i).j) hz hs hdisj hq.2.1

end
end Height2307Inventory

end Merged_Z6970H2307Inventory
