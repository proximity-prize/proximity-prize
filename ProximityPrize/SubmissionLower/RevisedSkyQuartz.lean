import ProximityPrize.SubmissionLower.RevisedLegacyPart173
import ProximityPrize.SubmissionLower.RevisedLegacyPart171
import ProximityPrize.SubmissionLower.Sky009
import ProximityPrize.SubmissionLower.LegacyPart174
import ProximityPrize.SubmissionLower.Paired7101
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- QuartzBase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
abbrev XField := RatFunc L
abbrev Law := MvPolynomial (Fin 4) XField
def jetDegree : Law → ℕ := weightedTotalDegree ![1,1,0,0]
def physical (H : Polynomial K) : XField := algebraMap (Polynomial L) XField (liftPoly H)
def seed (z : K) : XField := RatFunc.C (algebraMap K L z)
def point (g : Decoders) (z : K) : Fin 4 → XField :=
  ![physical (g z), physical (Polynomial.derivative (g z)), seed z, seed (σ z)]
theorem physical_injective : Function.Injective physical := by
  intro f g h
  apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  exact RatFunc.algebraMap_injective L h
theorem seed_injective : Function.Injective seed := by
  intro x y h
  exact (algebraMap K L).injective (RatFunc.C.injective h)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
structure Input (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K)
    (F : Decoders) (a : ℕ) (w : K) : Prop extends Chord r g t B V F a w where
  hits : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card
  lower : a + 1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a
  upper : B.natDegree ≤ a + 5526
theorem Input.degree71 (h : Input r g t B V F a w) {z : K} (hz : z ∈ t) :
    (g z).natDegree ≤ 136597 := by
  have h₀ := h.degree z hz
  have h₁ := h.upper
  omega
theorem Input.fixedL (h : Input r g t B V F a w) {z : K} (hz : z ∈ t) :
    (liftPoly (g z)).map (frobenius L K1.p) = liftPoly (g z) := by
  rw [← K1_14.twist_lift]
  exact congrArg liftPoly (h.fixed z hz)
theorem Input.value_inj (h : Input r g t B V F a w) :
    Set.InjOn (fun z => point g z 0) t := by
  intro x hx y hy he
  exact h.inj hx hy (physical_injective he)
def properCost (x b : ℕ) := (6*(9*b+1)*(2*x-1)+b-1)/b + 4
def unbalanced (x A b : ℕ) : ℕ :=
  properCost x b ^ 3 * b * A * (A+b) + 2130706433*(A+b)*(2*b+1) +
    10^12 + 8 * 200200^2 * x * b
inductive Fee : ℕ → ℕ → ℕ → ℕ → Prop
| cubic {x a b : ℕ} (hx : x ≤ 3) (ha : a ≤ 500) (hb : b ≤ 18) :
    Fee x a b (397*10^12)
| cubic20 {x a b : ℕ} (hx : x ≤ 3) (ha : a ≤ 500) (hb : b ≤ 20) :
    Fee x a b (401*10^12)
| cubic30 {x a b : ℕ} (hx : x ≤ 3) (ha : a ≤ 750) (hb : b ≤ 30) :
    Fee x a b (1055*10^12)
| quartic {a b : ℕ} (ha : a ≤ 500) (hb : b ≤ 5) :
    Fee 4 a b (1476*10^12)
| quartic20 {a b : ℕ} (ha : a ≤ 500) (hb : b ≤ 20) :
    Fee 4 a b (9737*10^12)
| quartic30 {a b : ℕ} (ha : a ≤ 750) (hb : b ≤ 30) :
    Fee 4 a b (23663*10^12)
| uneven {x a b A B : ℕ} (hx : 3 ≤ x) (hX : x ≤ 6) (ha : a ≤ A)
    (hA : A ≤ 30000) (hb : b ≤ B) (hB : B ≤ 30) (hne : B < a) :
    Fee x a b (unbalanced x A B)
def Counts (g : Decoders) (Γ : Finset K) (H : Law) : Prop :=
  ∀ z ∈ Γ, eval (point g z) H = 0
def Direct : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K} {F : Decoders}
    {a : ℕ} {w : K} {Γ : Finset K} {H : Law} {N : ℕ},
    Input r g t B V F a w → Γ ⊆ t → Irreducible H → degreeOf 1 H = 1 →
    0 < degreeOf 2 H → 0 < degreeOf 3 H →
    Fee (jetDegree H) (degreeOf 2 H) (degreeOf 3 H) N → Counts g Γ H → Γ.card ≤ N
end Quartz72
end
end

/- QuartzNodes -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def SplitAt (r : I → K) (g : Decoders) (Γ : Finset K) (e : ℕ) : Prop :=
  ∀ i : I, (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card ≤ e ∨
    (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card ≤ e
theorem Input.mark_difference (h : Input r g t B V F a w)
    {z y : K} (hz : z ∈ t) (hy : y ∈ t) (hne : z ≠ y) :
    41708 ≤ (marks r (g z) \ marks r (g y)).card := by
  have hp : (marks r (g z) ∩ marks r (g y)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (fun he => hne (h.inj hz hy he))) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  have hdeg := hp.trans ((Polynomial.natDegree_sub_le ..).trans
    (max_le (h.degree71 hz) (h.degree71 hy)))
  have ha := h.hits z hz
  have hs := card_sdiff_add_card_inter (marks r (g z)) (marks r (g y))
  omega
theorem disagreement_sum (r : I → K) (g : Decoders) (Γ : Finset K) :
    ∑ z ∈ Γ, ∑ y ∈ Γ, (marks r (g z) \ marks r (g y)).card =
      ∑ i : I, (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card *
        (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card := by
  let s (i : I) (z : K) : Prop := Polynomial.eval (P1.node i) (g z) = r i
  have hs (z y : K) : (marks r (g z) \ marks r (g y)).card =
      ∑ i : I, if s i z ∧ ¬ s i y then 1 else 0 := by
    rw [← card_filter]
    exact congrArg Finset.card (by ext i; simp only [marks,mem_sdiff,mem_filter,mem_univ,true_and,s])
  simp_rw [hs]
  conv_lhs =>
    enter [2,z]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hm (z : K) : (∑ y ∈ Γ, if s i z ∧ ¬ s i y then 1 else 0) =
      if s i z then (Γ.filter fun y => ¬ s i y).card else 0 := by
    by_cases h : s i z
    · simp only [h,true_and,↓reduceIte,← card_filter]
    · simp [h]
  simp_rw [hm]
  rw [sum_ite,sum_const_zero,add_zero,sum_const,smul_eq_mul]
theorem Input.dichotomy_compare (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) {e : ℕ}
    (he : 2 * e ≤ Γ.card) (hd : SplitAt r g Γ e) :
    41708 * (Γ.card * (Γ.card - 1)) ≤ 262144 * (e * (Γ.card - e)) := by
  have hlo : 41708 * (Γ.card * (Γ.card - 1)) ≤
      ∑ z ∈ Γ, ∑ y ∈ Γ, (marks r (g z) \ marks r (g y)).card := by
    calc
      _ = ∑ z ∈ Γ, ∑ _y ∈ Γ.erase z, 41708 := by
        have h1 : ∀ z ∈ Γ, ∑ _y ∈ Γ.erase z, 41708 = (Γ.card - 1) * 41708 := by
          intro z hz
          rw [sum_const,card_erase_of_mem hz,smul_eq_mul]
        rw [sum_congr rfl h1,sum_const,smul_eq_mul]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun z hz => ?_
        refine le_trans ?_ (sum_le_sum_of_subset (erase_subset z Γ))
        refine sum_le_sum fun y hy => ?_
        exact h.mark_difference (hΓ hz) (hΓ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
  rw [disagreement_sum] at hlo
  have hhi : ∑ i : I, (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card *
      (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card ≤
      262144 * (e * (Γ.card - e)) := by
    calc
      _ ≤ ∑ _ : I, e * (Γ.card - e) := by
        refine sum_le_sum fun i _ => ?_
        let c := (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) = r i).card
        let d := (Γ.filter fun z => Polynomial.eval (P1.node i) (g z) ≠ r i).card
        have hsum : c + d = Γ.card := card_filter_add_card_filter_not _
        have hquad : ∀ x y : ℕ, x + y = Γ.card → x ≤ e → x * y ≤ e * (Γ.card - e) := by
          intro x y hxy hxe
          have hy : y = Γ.card - x := by omega
          rw [hy]
          zify [show x ≤ Γ.card by omega,show e ≤ Γ.card by omega]
          nlinarith
        rcases hd i with h1|h2
        · exact hquad c d hsum h1
        · rw [mul_comm]
          exact hquad d c (by omega) h2
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  exact hlo.trans hhi
theorem Input.lt_seven (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) {e : ℕ} (he : 1 ≤ e)
    (hd : SplitAt r g Γ e) : Γ.card < 7 * e := by
  by_contra! hlarge
  have hcmp : 7 * e * (Γ.card - e) ≤ Γ.card * (Γ.card - 1) := Nat.mul_le_mul hlarge (by omega)
  have hpos : 0 < e * (Γ.card - e) := Nat.mul_pos he (by omega)
  have hval := (Nat.mul_le_mul_left 41708 hcmp).trans (h.dichotomy_compare hΓ (by omega) hd)
  rw [mul_assoc 7] at hval
  omega
end Quartz72
end
end

/- QuartzPacket -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
namespace Curve
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala6971.Order2 (hasse2)
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.ShiftedBasis (shiftedGen)
structure Model where
  word : I → K
  overhead : ℤ
  shift : K
def Model.label (M : Model) (z : K) := z - M.shift
structure Agrees where
  support : Finset I
  agreement : 178305 ≤ support.card
structure Mark (M : Model) (S : Polynomial K) where
  bad : Agrees
  scalar_degree : S = 0 ∨ (S.natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead
  scalar_hits : ∀ i ∈ bad.support, S.eval (P1.node i) = M.word i
structure Family (M : Model) (Γ : Finset K) where
  scalar : Decoders
  mark : ∀ z ∈ Γ, Mark M (scalar z)
  distinct : Set.InjOn scalar Γ
def model (r : I → K) (h : ℕ) : Model := ⟨r,h,0⟩
def fromInput (h : Input r g t B V F a w) : Family (model r (B.natDegree-a)) t where
  scalar := g
  mark z hz :=
    { bad := ⟨marks r (g z),h.hits z hz⟩
      scalar_degree := by
        right
        have h₀ := h.degree z hz
        have h₁ := h.lower
        simp only [model]
        omega
      scalar_hits := fun i hi => (Finset.mem_filter.mp hi).2 }
  distinct := h.inj
structure Keep where
  first : Bool
  second : Bool
def full : Keep := ⟨true,true⟩
def first : Keep := ⟨true,false⟩
def value : Keep := ⟨false,false⟩
def Admissible (keep : Keep) (L0 : Cap4) : Prop :=
  (keep.first = true ∨ L0.2.1 = 0) ∧ (keep.second = true ∨ L0.2.2.1 = 0)
def selectedJet (keep : Keep) (M : Model) {Γ : Finset K}
    (F : Family M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, if keep.first then ι sL.derivative else 0, if keep.second then ι (hasse2 sL) else 0,
    ι (Polynomial.C (algebraMap K L (M.label γ)))]
def jetPoint (M : Model) {Γ : Finset K} (F : Family M Γ) (γ : K) :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), ι (Polynomial.C (algebraMap K L (M.label γ)))]
theorem eval_shift_selected (keep : Keep) (M : Model)
    {Γ : Finset K} (F : Family M Γ) (γ : K) (a b : L[X] × L[X]) (d t : ℕ)
    (idx : ℕ × ℕ × ℕ × ℕ) (hc : (keep.first = true ∨ idx.2.2.1 = 0) ∧
      (keep.second = true ∨ idx.2.2.2 = 0)) :
    MvPolynomial.aeval (selectedJet keep M F γ) (shiftedGen a b d t idx) =
      MvPolynomial.aeval (jetPoint M F γ) (shiftedGen a b d t idx) := by
  rcases hc with ⟨h₁|h₁,h₂|h₂⟩ <;>
    simp [selectedJet,jetPoint,shiftedGen,Koala7014.ShiftedBasis.linFormY,h₁,h₂]
end Curve
end Quartz72
end
end

/- QuartzZero -/
section
/- Adapted from ZeroVertDiff7014. The 71-bit scalar family and the derivative switches
are specified in QuartzPacket. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Quartz72.Curve
noncomputable section
open scoped BigOperators Classical Polynomial
open K1 (K)
open K1_14 (L liftPoly)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000
open ZeroVertDiff7000 (zero_vert_diff_node_dichotomy)
open RevisedBezoutian4Cap7014
open Koala7000.IsolatedJet22J (Poly4 BaseField)
open Koala7014.Bezout4Cap (Cap4 Support4Cap Support4Cap_finite)
open Koala7014.RevisedJet22J (IsolatedCurve22J_7014)
lemma double_count_lt_seven_mul_7014 {ι : Type*} (Γ_C : Finset ι) (s_of : ι → L[X])
    (hs_inj : Set.InjOn s_of Γ_C)
    (hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 136597)
    (nodeL : P1.I → L) (hnode_inj : Function.Injective nodeL)
    (wordL : P1.I → L)
    (hagree : ∀ γ ∈ Γ_C,
      178305 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card)
    (a : ℕ) (ha_pos : 1 ≤ a)
    (hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a) :
    Γ_C.card < 7 * a := by
  by_contra hge; push Not at hge
  let N : ℕ := Γ_C.card
  let A : ι → Finset P1.I := fun γ =>
    Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i
  let S : P1.I → Finset ι := fun i =>
    Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i
  have hdiff_ge : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C, γ₁ ≠ γ₂ → 41708 ≤ (A γ₁ \ A γ₂).card := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    let dPoly : L[X] := s_of γ₁ - s_of γ₂
    have hd_ne : dPoly ≠ 0 := sub_ne_zero.mpr fun h => hne (hs_inj hγ₁ hγ₂ h)
    have hd_deg : dPoly.natDegree ≤ 136597 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hs_deg γ₁ hγ₁) (hs_deg γ₂ hγ₂))
    have hinter_le : (A γ₁ ∩ A γ₂).card ≤ 136597 := by
      have hroots_sub : (A γ₁ ∩ A γ₂).image nodeL ⊆ dPoly.roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
        have h1 : (s_of γ₁).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₁).2
        have h2 : (s_of γ₂).eval (nodeL i) = wordL i := (Finset.mem_filter.mp hi₂).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hd_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, h1, h2, sub_self]
      calc (A γ₁ ∩ A γ₂).card
          = ((A γ₁ ∩ A γ₂).image nodeL).card := (Finset.card_image_of_injective _ hnode_inj).symm
        _ ≤ dPoly.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ dPoly.roots.card := Multiset.toFinset_card_le _
        _ ≤ dPoly.natDegree := Polynomial.card_roots' dPoly
        _ ≤ 136597 := hd_deg
    have hsplit : (A γ₁ \ A γ₂).card + (A γ₁ ∩ A γ₂).card = (A γ₁).card :=
      Finset.card_sdiff_add_card_inter (A γ₁) (A γ₂)
    have hA1 : 178305 ≤ (A γ₁).card := hagree γ₁ hγ₁
    omega
  have hdouble : ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card =
      ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
    have hLHS : ∀ γ₁ ∈ Γ_C, ∀ γ₂ ∈ Γ_C.erase γ₁,
        (A γ₁ \ A γ₂).card = ∑ i : P1.I,
          if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 := by
      intro γ₁ _ γ₂ _
      rw [← Finset.card_filter]
      exact congr_arg Finset.card (by
        ext i; simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and])
    calc ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card
        = ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, ∑ i : P1.I,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun γ₁ hγ₁ => Finset.sum_congr rfl fun γ₂ hγ₂ => hLHS γ₁ hγ₁ γ₂ hγ₂
      _ = ∑ γ₁ ∈ Γ_C, ∑ i : P1.I, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : P1.I, ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁,
            if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : P1.I, (S i).card *
            (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hinner : ∀ γ₁ ∈ Γ_C,
              (∑ γ₂ ∈ Γ_C.erase γ₁,
                if (s_of γ₁).eval (nodeL i) = wordL i ∧ (s_of γ₂).eval (nodeL i) ≠ wordL i
                then 1 else 0) =
              if (s_of γ₁).eval (nodeL i) = wordL i then
                (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card else 0 := by
            intro γ₁ _
            split_ifs with h1
            · simp only [h1, true_and, ← Finset.card_filter]
              congr 1; ext γ₂
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hmem⟩, hne⟩; exact ⟨hmem, hne⟩
              · rintro ⟨hmem, hne⟩
                refine ⟨⟨fun hEq => hne (hEq ▸ h1), hmem⟩, hne⟩
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
  have hlo : 41708 * (N * (N - 1)) ≤
      ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card := by
    calc 41708 * (N * (N - 1))
        = ∑ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41708 := by
          have h1 : ∀ γ₁ ∈ Γ_C, ∑ _γ₂ ∈ Γ_C.erase γ₁, 41708 = (N - 1) * 41708 := fun γ₁ hγ₁ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem hγ₁, smul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ γ₁ ∈ Γ_C, ∑ γ₂ ∈ Γ_C.erase γ₁, (A γ₁ \ A γ₂).card :=
          Finset.sum_le_sum fun γ₁ hγ₁ => Finset.sum_le_sum fun γ₂ hγ₂ =>
            hdiff_ge γ₁ hγ₁ γ₂ (Finset.mem_erase.mp hγ₂).2 (Finset.mem_erase.mp hγ₂).1.symm
  have hhi : ∑ i : P1.I, (S i).card *
        (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤
      262144 * (a * (N - a)) := by
    have hcard_I : Fintype.card P1.I = 262144 := by
      rw [show Fintype.card P1.I = Fintype.card (Fin (2 ^ 18)) from rfl, Fintype.card_fin]
      norm_num
    have hterm : ∀ i : P1.I,
        (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a * (N - a) := by
      intro i
      let c := (S i).card
      let c' := (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
      have hsum : c + c' = N := Finset.card_filter_add_card_filter_not _
      have hquad : ∀ x y : ℕ, x + y = N → x ≤ a → x * y ≤ a * (N - a) := fun x y hxy hxa => by
        have hy : y = N - x := by omega
        rw [hy]
        zify [show x ≤ N by omega, show a ≤ N by omega]
        nlinarith
      rcases hdich i with h1 | h2
      · exact hquad c c' hsum h1
      · rw [mul_comm]; exact hquad c' c (by omega) h2
    calc ∑ i : P1.I, (S i).card * (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card
        ≤ ∑ _i : P1.I, a * (N - a) := Finset.sum_le_sum fun i _ => hterm i
      _ = Fintype.card P1.I * (a * (N - a)) := by simp
      _ = 262144 * (a * (N - a)) := by rw [hcard_I]
  have hcmp : 7 * a * (N - a) ≤ N * (N - 1) :=
    Nat.mul_le_mul hge (by omega)
  have hpos_prod : 1 ≤ a * (N - a) := by
    have : 1 ≤ N - a := by omega
    nlinarith
  have hfinal : 41708 * (7 * a * (N - a)) ≤ 262144 * (a * (N - a)) :=
    (Nat.mul_le_mul_left 41708 hcmp).trans (hlo.trans (hdouble.le.trans hhi))
  have hrew : 41708 * (7 * a * (N - a)) = 291956 * (a * (N - a)) := by ring
  rw [hrew] at hfinal
  nlinarith
theorem card_le_mode1_mul_deg_poleDiv4Cap_of_G_eq_zero
    (M : Model) {Γ : Finset K}
    (F : Family M Γ)
    (hoh_lo : 0 ≤ M.overhead) (hoh_hi : M.overhead ≤ 5526)
    {L0 : Cap4} {C : Ideal Poly4}
    (hC : IsolatedCurve22J_7014 178305 (131071 + M.overhead.toNat) L0 C)
    (hG0 : Divisor.deg (RatFunc L) (FiberZ L (CurveK4 C hC))
      (diffDiv (RatFunc L) (FiberZ L (CurveK4 C hC))) = 0)
    (Γ_C : Finset K) (hΓ_sub : Γ_C ⊆ Γ)
    (v_of : K → Place (RatFunc L) (FiberX L (CurveK4 C hC)))
    (hv_z : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
        (evalFX hC (MvPolynomial.X (3 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (RatFunc.C (algebraMap K L (M.label γ)))) < 1)
    (hv_Y : ∀ γ ∈ Γ_C,
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
        (evalFX hC (MvPolynomial.X (0 : Fin 4)) -
          algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
            (algebraMap (Polynomial L) (RatFunc L) (liftPoly (F.scalar γ)))) < 1) :
    (Γ_C.card : ℚ) ≤
      (89 / 10 : ℚ) * (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) : ℚ) := by
  let Yk : FiberX L (CurveK4 C hC) := evalFX hC (MvPolynomial.X (0 : Fin 4))
  have hYk_ne : Yk ≠ 0 := fun h0 =>
    hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
      rw [← ker_evalFX hC, RingHom.mem_ker, Polynomial.aeval_X]; exact h0)
  have hY_in_S : Finsupp.single (0 : Fin 4) 1 ∈ Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0 := by
    have := hC.cap_pos; simp [Support4Cap]; omega
  have hpoleY_le : poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk ≤ poleDiv4Cap hC := fun v => by
    rw [poleDivElem_apply hYk_ne v, poleDiv4Cap, poleDivOfSet_apply]
    have hm := (Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr hY_in_S
    have hsup := Finset.le_sup (f := fun m' =>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
    have hX0 : MvPolynomial.monomial (Finsupp.single (0 : Fin 4) 1) (1 : BaseField) =
        MvPolynomial.X 0 := rfl
    rw [hX0] at hsup
    have hsupZ : (((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat : ℕ) : ℤ) ≤
        _ := Int.ofNat_le.mpr hsup
    omega
  have ha_pos_z : 1 ≤ Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :=
    one_le_deg_poleDiv4Cap hC
  let a : ℕ := (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC)).toNat
  have ha_cast : (a : ℤ) = Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC) :=
    Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  have hdegY_le_a : Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
      (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk) ≤ (a : ℤ) := by
    rw [ha_cast]; exact Divisor.deg_mono _ _ hpoleY_le
  let z_of : K → L := fun γ => algebraMap K L (M.label γ)
  have hz_inj : Set.InjOn z_of Γ_C := fun γ₁ _ γ₂ _ h => by
    have hlbl : M.label γ₁ = M.label γ₂ := (algebraMap K L).injective h
    unfold Model.label at hlbl
    exact sub_left_inj.mp hlbl
  let s_of : K → L[X] := fun γ => liftPoly (F.scalar γ)
  have hs_inj : Set.InjOn s_of Γ_C := fun γ₁ hγ₁ γ₂ hγ₂ h =>
    F.distinct (hΓ_sub hγ₁) (hΓ_sub hγ₂)
      (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective h)
  have hs_deg : ∀ γ ∈ Γ_C, (s_of γ).natDegree ≤ 136597 := fun γ hγ => by
    dsimp only [s_of, liftPoly]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
    rcases (F.mark γ (hΓ_sub hγ)).scalar_degree with h0 | hle
    · rw [h0, Polynomial.natDegree_zero]; omega
    · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
      omega
  let nodeL : P1.I → L := fun i => algebraMap K L (P1.node i)
  have hnode_inj : Function.Injective nodeL :=
    (algebraMap K L).injective.comp P1.node.injective
  let wordL : P1.I → L := fun i => algebraMap K L (M.word i)
  have hagree : ∀ γ ∈ Γ_C,
      178305 ≤ (Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i).card := by
    intro γ hγ
    let B := (F.mark γ (hΓ_sub hγ)).bad
    have hsub : B.support ⊆
        Finset.univ.filter fun i : P1.I => (s_of γ).eval (nodeL i) = wordL i := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      dsimp only [s_of, liftPoly, nodeL, wordL]
      rw [Polynomial.eval_map_apply, (F.mark γ (hΓ_sub hγ)).scalar_hits i hi]
    exact le_trans B.agreement (Finset.card_le_card hsub)
  have hdich : ∀ i : P1.I,
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card ≤ a ∨
      (Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card ≤ a := by
    intro i
    have hv_z' : ∀ γ ∈ Γ_C,
        Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) (v_of γ)
          (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) RatFunc.X -
            algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (RatFunc.C (z_of γ))) < 1 :=
      fun γ hγ => by rw [← evalFX_X3 hC]; exact hv_z γ hγ
    rcases zero_vert_diff_node_dichotomy (CurveK4.tame_K0 C hC) hG0 Yk hYk_ne
        Γ_C z_of hz_inj s_of v_of hv_z' hv_Y (nodeL i) (wordL i) with h1 | h2
    · left
      have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) = wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h1 hdegY_le_a
      omega
    · right
      have : ((Γ_C.filter fun γ => (s_of γ).eval (nodeL i) ≠ wordL i).card : ℤ) ≤ (a : ℤ) :=
        le_trans h2 hdegY_le_a
      omega
  have hlt : Γ_C.card < 7 * a :=
    double_count_lt_seven_mul_7014 Γ_C s_of hs_inj hs_deg nodeL hnode_inj wordL hagree a ha_pos
      hdich
  rw [← ha_cast]
  have hq : (Γ_C.card : ℚ) ≤ 7 * (a : ℚ) := by
    have hnat : Γ_C.card ≤ 7 * a := le_of_lt hlt
    exact_mod_cast hnat
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  push_cast
  linarith
end
end Quartz72.Curve
end
