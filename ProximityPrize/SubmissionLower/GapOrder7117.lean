import ProximityPrize.SubmissionLower.GapLift7117
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift.Strip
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

variable {s : ℕ} (data : Pack Dpole s)

lemma pole_order (m₀ : Motion (Dpole.block 0) C q) (m₁ : Motion (Dpole.block 1) C q)
    (hres : MarkResidues Dpole z f)
    (h0 : P ∈ singleBlockPoleSliceSpace Crt 0 n 0)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n 0)
    (hu : data.Mirrors U) (hc : C ≤ τ) (hcost : τ*j+C*(a+b) ≤ v)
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
    apply data.controls m₀ he a hres hu
    intro r l hr hl
    rw [← Function.iterate_add_apply,(seed_comm 0 1).iterate_iterate (l+a) b]
    exact ih r hr (l+a) b (lower_price hc hl hcost).1
  · have hkeep := keep_slice h1 a
    rw [show K1_14_1.otherBlock 1 = 0 by decide] at hkeep
    have he := validAt.of_high hkeep (a:=0) le_rfl
    rw [Function.iterate_zero_apply] at he
    rw [mul_assoc]
    apply dvd_mul_of_dvd_right _ _
    apply data.controls m₁ he b hres hu
    intro r l hr hl
    rw [← Function.iterate_add_apply]
    exact ih r hr a (l+b) (lower_price hc hl hcost).2

include data in
theorem order_motion (m₀ : Motion (Dpole.block 0) C q) (m₁ : Motion (Dpole.block 1) C q)
    (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    (hres : MarkResidues Dpole z f) (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    (h0 : P ∈ singleBlockPoleSliceSpace Crt 0 n 0)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n 0)
    (hstart : 2 ≤ T) (hsize : T+2*(h-s)+2 ≤ k+τ) (hstop : k+τ < p) (hl : 6 ≤ C) (hc : C ≤ τ) (hv : v < 6*p)
    (hbase : W+v ≤ S*T + 2*h*n)
    (hcost : τ*m + C*(a+b) ≤ v) :
    OrderAt (specialize (mixed a b P) z) (liftPoly f) (m+1) := by
  let B := Dpole.block 0^n*Dpole.block 1^n
  have hn₀ := (Dpole.monic 0).ne_zero
  have hn₁ := (Dpole.monic 1).ne_zero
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
  have hlen : R.natDegree = T := (locator_natDegree _ _).trans hcardA
  obtain ⟨U₁,U₂,U₃,hX,hXY,hYZ,hZ,hspan⟩ :=
    data.directions R hR (by omega) (d:=k+τ) (by omega)
  apply order_of_three _ _ U₁ U₂ U₃ hX hXY hYZ (lt_of_le_of_lt hZ hstop)
  intro x y z' j hj
  let U := x • U₁ + y • U₂ + z' • U₃
  obtain ⟨hr,hU,hh⟩ := hspan x y z'
  have hz (s : ℕ) : ∀ l d, τ*s+C*(l+d) ≤ v →
      atL ((tangent U)^[s] (mixed l d P)) z (liftPoly f) = 0 := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro l d hs
      apply zero_order (mixed_amb hP l d) hk hW (mixed_phys hp l d) hdeg A hcardA
        (fun i hi => hhits i (hsub hi)) hB (mul_ne_zero (m₀.weight_ne l) (m₁.weight_ne d))
        hn hr hU (pole_order data m₀ m₁ hres h0 h1 hh hc hs ih)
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
end Atlas71.Lift.Strip
