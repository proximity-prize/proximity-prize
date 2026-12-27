import ProximityPrize.SubmissionLower.LiftLine
import ProximityPrize.SubmissionLower.LiftMotion
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

open Koala6971.Order2 (physical2)
open K1 (node)
open K1_13 (OrderAt)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable {D w t u A₀ A₁ k W m τ C q : ℕ} {P : Source2}
variable {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}
variable {h a b n v j : ℕ} {Dpole : PoleData h} {Crt : CRTLift Dpole}
variable {U : Polynomial L}

lemma lower_price {r l : ℕ} (hc : C ≤ τ) (he : r+l ≤ j)
    (hcost : τ*j+C*(a+b) ≤ v) :
    τ*r+C*(l+a+b) ≤ v ∧ τ*r+C*(a+(l+b)) ≤ v := by
  have hu := Nat.mul_le_mul_left τ he
  have ht := Nat.mul_le_mul_right l hc
  simp only [Nat.mul_add] at *
  omega

lemma pole_order (m₀ : Motion (Dpole.block 0) C q) (m₁ : Motion (Dpole.block 1) C q)
    (hres : MarkResidues Dpole z f)
    (h0 : P ∈ singleBlockPoleSliceSpace Crt 0 n 0)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n 0)
    (hu : m₀.M*m₁.M ∣ U) (hc : C ≤ τ) (hcost : τ*j+C*(a+b) ≤ v)
    (ih : ∀ r < j, ∀ l d, τ*r+C*(l+d) ≤ v →
      atL ((tangent U)^[r] (mixed l d P)) z (liftPoly f) = 0) :
    ((Dpole.block 0)^n * (Dpole.block 1)^n) ∣
      (m₀.weight a*m₁.weight b)*atL ((tangent U)^[j] (mixed a b P)) z (liftPoly f) := by
  apply Dpole.coprime.pow.mul_dvd
  · have hkeep := keep_slice h0 b
    rw [show K1_14_1.otherBlock 0 = 1 by decide] at hkeep
    have he := validAt.of_high hkeep (a:=0) le_rfl
    rw [Function.iterate_zero_apply] at he
    rw [mixed,(seed_comm 1 0).iterate_iterate b a,mul_comm (m₀.weight a),mul_assoc]
    apply dvd_mul_of_dvd_right _ _
    apply m₀.controls he a hres ((dvd_mul_right _ _).trans hu)
    intro r l hr hl
    rw [← Function.iterate_add_apply,(seed_comm 0 1).iterate_iterate (l+a) b]
    exact ih r hr (l+a) b (lower_price hc hl hcost).1
  · have hkeep := keep_slice h1 a
    rw [show K1_14_1.otherBlock 1 = 0 by decide] at hkeep
    have he := validAt.of_high hkeep (a:=0) le_rfl
    rw [Function.iterate_zero_apply] at he
    rw [mul_assoc]
    apply dvd_mul_of_dvd_right _ _
    apply m₁.controls he b hres ((dvd_mul_left _ _).trans hu)
    intro r l hr hl
    rw [← Function.iterate_add_apply]
    exact ih r hr a (l+b) (lower_price hc hl hcost).2

lemma zero_order (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (A : Finset I) (hA : A.card = T)
    (hhits : ∀ j ∈ A, (liftPoly f).eval (nodeL j) = word j)
    {B R : Polynomial L} (hB : B ≠ 0) (hR : R ≠ 0) (hnode : ∀ j, B.eval (nodeL j) ≠ 0)
    (hu : locator nodeL A ∣ U) (hsize : U.natDegree ≤ k+τ)
    (hpole : B ∣ R*atL ((tangent U)^[j] P) z (liftPoly f))
    (hcost : W+τ*j+R.natDegree ≤ S*T + B.natDegree) :
    atL ((tangent U)^[j] P) z (liftPoly f) = 0 := by
  let F := line (specialize P z) (liftPoly f) U
  let Q := atL ((tangent U)^[j] P) z (liftPoly f)
  have he : Q = Polynomial.C (j.factorial:L)*F.coeff j := tangent_value _ _ _ _ _
  have hc (i : I) (hi : i ∈ A) :
      (Polynomial.X - Polynomial.C (nodeL i))^S ∣ R*Q := by
    rw [he]
    apply dvd_mul_of_dvd_right _ _
    apply dvd_mul_of_dvd_right _ _
    apply coeff_contact F _ _
    intro c
    rw [show F = _ from rfl,eval_line,atJet_eq]
    apply contact_lift hp
    have hz : U.eval (nodeL i) = 0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hu
      (locator_eval_zero nodeL A i hi)
    simp only [Polynomial.eval_add,Polynomial.eval_smul,hz,smul_zero,add_zero]
    exact hhits i hi
  change Q = 0
  by_contra hne
  have hlt : (R*Q).natDegree < S*T + B.natDegree := by
    have hf : (F.coeff j).natDegree < W+τ*j := loss_degree hP hk hW z hdeg hsize j
    have hq : Q.natDegree ≤ (F.coeff j).natDegree := by
      rw [he]
      apply Polynomial.natDegree_mul_le.trans
      rw [Polynomial.natDegree_C,zero_add]
    apply Polynomial.natDegree_mul_le.trans_lt
    omega
  obtain ⟨Q₁,hY⟩ := hpole
  change R*Q = B*Q₁ at hY
  have hn : Q₁ ≠ 0 := fun e => mul_ne_zero hR hne (by rw [hY,e,mul_zero])
  rw [hY,Polynomial.natDegree_mul hB hn] at hlt
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  apply hn
  apply K1_11.eq_zero_of_many_contacts A nodeL hinj S
  · intro i hi
    have cop : IsCoprime (Polynomial.X - Polynomial.C (nodeL i)) B :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
        rw [Polynomial.dvd_iff_isRoot]; exact hnode i)
    exact cop.pow_left.dvd_of_dvd_mul_left (hY ▸ hc i hi)
  · rw [hA];omega

theorem order_motion (m₀ : Motion (Dpole.block 0) C q) (m₁ : Motion (Dpole.block 1) C q)
    (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    (hres : MarkResidues Dpole z f) (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    (h0 : P ∈ singleBlockPoleSliceSpace Crt 0 n 0)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n 0)
    (hsize : T+2*q+2 ≤ k+τ) (hl : 6 ≤ C) (hc : C ≤ τ) (hv : v < 6*p)
    (hbase : W+v ≤ S*T + 2*h*n)
    (hcost : τ*m + C*(a+b) ≤ v) :
    OrderAt (specialize (mixed a b P) z) (liftPoly f) (m+1) := by
  let H := m₀.M*m₁.M
  let B := Dpole.block 0^n*Dpole.block 1^n
  have hn₀ := (Dpole.monic 0).ne_zero
  have hn₁ := (Dpole.monic 1).ne_zero
  have hH : H ≠ 0 := mul_ne_zero m₀.ne m₁.ne
  have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁)
  have hd : B.natDegree = 2*h*n := by
    rw [show B = _ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁),
      Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree,Dpole.degree]
    ring
  have hn (i : I) : B.eval (nodeL i) ≠ 0 := by
    rw [show B = _ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
    exact mul_ne_zero (pow_ne_zero _ (hnode 0 i)) (pow_ne_zero _ (hnode 1 i))
  obtain ⟨A,hsub,hcardA⟩ := Finset.exists_subset_card_eq hcard
  let R := locator nodeL A
  have hR : R ≠ 0 := (locator_monic nodeL A).ne_zero
  apply order_of_locator_lines _ _ (R*H) (mul_ne_zero hR hH)
  intro V hV j hj
  let U := R * H * V
  have hU : U.natDegree ≤ k+τ := by
    have hlen : R.natDegree = T := (locator_natDegree _ _).trans hcardA
    have hlen' : H.natDegree ≤ 2*q :=
      Polynomial.natDegree_mul_le.trans (by have := m₀.size; have := m₁.size;omega)
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_mul hR hH,hlen]
      omega)
  have hr : R ∣ U := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hh : H ∣ U := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hz (s : ℕ) : ∀ l d, τ*s+C*(l+d) ≤ v →
      atL ((tangent U)^[s] (mixed l d P)) z (liftPoly f) = 0 := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro l d hs
      apply zero_order (mixed_amb hP l d) hk hW (mixed_phys hp l d) hdeg A hcardA
        (fun i hi => hhits i (hsub hi)) hB (mul_ne_zero (m₀.weight_ne l) (m₁.weight_ne d))
        hn hr hU (pole_order m₀ m₁ hres h0 h1 hh hc hs ih)
      rw [hd,Polynomial.natDegree_mul (m₀.weight_ne l) (m₁.weight_ne d)]
      have := m₀.weight_cost l
      have := m₁.weight_cost d
      rw [Nat.mul_add] at hs
      omega
  have hjm : j ≤ m := Nat.le_of_lt_succ hj
  have hjt := Nat.mul_le_mul_left τ hjm
  have hjp : j < p := by
    have := Nat.mul_le_mul_right j (hl.trans hc)
    omega
  have he := hz j a b (by omega)
  rw [tangent_value] at he
  exact (mul_eq_zero.mp he).resolve_left (factorial_regular hjp).ne_zero

end
end Atlas71.Lift
