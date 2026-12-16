import ProximityPrize.SubmissionLower.Basis91
import ProximityPrize.SubmissionLower.Far6978Rescue
import ProximityPrize.SubmissionLower.MiddleInitial6990

/-!
Persistent curve and fixed-mark tariffs specialized to the second window.
The proper-cut pricing is adapted from gunjoh001's Apache-2.0 submission
8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.WideRows6990
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Shape Jet jetAt)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (Ambient ODE fixedAt toJet)
open K1_14_2_2 (Active RowCaps ODECaps dot weight sectionDegree)
open P1_7_4 (ODEGuard)
open P1_7_4_3 (mix)
open Lower6960.Far6978RescueGeometry
  (Model Family OnMark FixedWord CurveTariffAt curveUnitAt curve_tariff_at
   RateOKAt rated_curve_count_at fixedFeeAt fixed_count_at proper_cut curveMarks mem_curveMarks)
open _root_.Band78A1.Early80 (Vec dom dom_dot dot_dom normalFee)
open WideData (Ext)
open scoped Classical

abbrev endpoint : ℕ := 133690
abbrev densityCeil : ℕ := 195215
abbrev siteCeil : ℕ := 3

private theorem endpoint_ratios :
    Lower6960.Far6978RescueGeometry.density * (endpoint : ℚ) ≤ densityCeil ∧
    Lower6960.Far6978RescueGeometry.siteRatio endpoint ≤ siteCeil := by decide +kernel

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
  {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

theorem fixed_word_at (F : Family M Γ) (hi : M.overhead.toNat ≤ 2619) {T : Finset K}
    (subset : T ⊆ Γ) : FixedWord M.word T F.scalar endpoint where
  distinct := F.distinct.mono subset
  degree := by
    intro z hz
    rcases (F.mark z (subset hz)).scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar z).natDegree : ℤ) ≤ 131071 + M.overhead at bound
      change (F.scalar z).natDegree ≤ 133690
      omega
  hits := by
    intro z hz
    let b := F.mark z (subset hz)
    exact ⟨b.bad.support,b.bad.agreement,b.scalar_hits⟩

theorem curve_tariff6990 (F : Family M Γ) (hi : M.overhead.toNat ≤ 2619) :
    CurveTariffAt F (curveUnitAt endpoint) :=
  curve_tariff_at F (by decide) (by decide) (fun _ => fixed_word_at F hi)

def unitUpper (g : ℕ) : ℕ := (2*g-1)*(1+2*densityCeil)+siteCeil

private theorem unit_upper (g : ℕ) (pos : 0 < g) :
    curveUnitAt endpoint g ≤ (unitUpper g : ℚ) := by
  have nonneg : (0 : ℚ) ≤ 2*(g : ℚ)-1 := by
    have g1 : (1 : ℚ) ≤ g := by exact_mod_cast pos
    linarith
  have d := endpoint_ratios.1
  have m := endpoint_ratios.2
  have mul := mul_le_mul_of_nonneg_left
    (show 1+2*Lower6960.Far6978RescueGeometry.density*(endpoint : ℚ) ≤
      1+2*(densityCeil : ℚ) by linarith only [d]) nonneg
  unfold unitUpper
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2*g)]
  exact add_le_add mul m

def rateCheck (a h : ℕ) : Prop :=
  p+1 ≤ 81*a ∧ ∀ g : Fin 80, (p+1-a*(g.val+1))*unitUpper (g.val+1) ≤ h*(p+1)

instance (a h : ℕ) : Decidable (rateCheck a h) := by unfold rateCheck; infer_instance

theorem rate_sound {a h : ℕ} (cert : rateCheck a h) :
    RateOKAt (curveUnitAt endpoint) (a : ℚ) (h : ℚ) := by
  have qpos : (0 : ℚ) < ((p+1 : ℕ) : ℚ) := by positivity
  refine ⟨(div_le_iff₀ (by norm_num : (0 : ℚ) < 81)).mpr (by
    have e := cert.1
    rw [Nat.mul_comm] at e
    exact_mod_cast e),Nat.cast_nonneg _,?_⟩
  intro g pos cap
  by_cases hg : a*g ≤ p+1
  · have hcheck := cert.2 ⟨g-1,by omega⟩
    have e : g-1+1 = g := by omega
    change (p+1-a*(g-1+1))*unitUpper (g-1+1) ≤ h*(p+1) at hcheck
    rw [e] at hcheck
    have nonneg : 0 ≤ 1 - (a : ℚ)*g/((p+1 : ℕ) : ℚ) := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ qpos).mpr (by rw [one_mul]; exact_mod_cast hg)
    rw [max_eq_right nonneg]
    refine (mul_le_mul_of_nonneg_left (unit_upper g pos) nonneg).trans ?_
    have hq : (↑(p+1-a*g : ℕ) : ℚ)*(unitUpper g : ℚ) ≤ (h : ℚ)*((p+1 : ℕ) : ℚ) := by
      exact_mod_cast hcheck
    rw [Nat.cast_sub hg, Nat.cast_mul] at hq
    calc
      (1 - (a : ℚ)*g/((p+1 : ℕ) : ℚ))*(unitUpper g : ℚ) =
          (((p+1 : ℕ) : ℚ)-(a : ℚ)*g)*(unitUpper g : ℚ)/((p+1 : ℕ) : ℚ) := by
        field_simp [qpos.ne'] <;> ring
      _ ≤ _ := (div_le_iff₀ qpos).mpr hq
  · have le : (1 : ℚ) ≤ (a : ℚ)*g/((p+1 : ℕ) : ℚ) := by
      apply (le_div_iff₀ qpos).mpr
      rw [one_mul]
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hg))
    rw [max_eq_left (sub_nonpos.mpr le),zero_mul]
    positivity

structure RatedAt (s : Shape) (cap W : Vec) (a h : ℕ) : Prop where
  rate : RateOKAt (curveUnitAt endpoint) (a : ℚ) (h : ℚ)
  small : a < p
  deg : dot (weight s 0) cap ≤ a
  pay : dom (normalFee s a h) W

def ratedCheck (s : Shape) (cap W : Vec) (a h : ℕ) : Bool :=
  _root_.Band78A1.Early80.ratedCheck s cap W a h

theorem rated_sound {s : Shape} {cap W : Vec} {a h : ℕ}
    (rate : rateCheck a h) (check : ratedCheck s cap W a h = true) : RatedAt s cap W a h := by
  simp only [ratedCheck,_root_.Band78A1.Early80.ratedCheck,Bool.and_eq_true,Nat.ble_eq,
    _root_.Band78A1.Early80.d4_eq] at check
  exact ⟨rate_sound rate, Nat.lt_succ_of_le check.1.1, check.1.2, _root_.Band78A1.Early80.le4_ok check.2⟩

def Rows.atParent (R : Rows F Crt) (J : Ideal Ambient) : Finset K :=
  R.marks.filter (OnMark F J)

theorem Rows.rate_pay (R : Rows F Crt) {J : Ideal Ambient} {s : Shape} {cap W : Vec} {a h : ℕ}
    (valid : RatedAt s cap W a h) (hi : M.overhead.toNat ≤ 2619)
    (act : Active J) (fit : dom (sectionDegree J) cap)
    (jb : s.J ≤ s.B)
    (cut : ∃ C : Jet, RowCaps C s ∧ toJet C ∉ J ∧
      ∀ z ∈ R.marks, OnMark F J z → jetAt C (M.label z) (F.scalar z) = 0) :
    (R.atParent J).card ≤ dot W (sectionDegree J) := by
  obtain ⟨P,pc,proper,zero⟩ := cut
  let G : Family M (R.atParent J) :=
    ⟨F.scalar,fun z hz => F.mark z (mem_filter.mp (mem_filter.mp hz).1).1,
      F.distinct.mono ((filter_subset _ _).trans (filter_subset _ _))⟩
  obtain ⟨C,cost,cover⟩ := proper_cut G s jb act pc proper
    (fun z hz => zero z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
  have deg := (cost 0).trans ((dot_dom fit _).trans valid.deg)
  have cnt := rated_curve_count_at R.family (curve_tariff6990 R.family hi) valid.rate C
    ((Nat.cast_le (α := ℚ)).mpr deg) (min_le_left ..) (deg.trans_lt valid.small)
  have c : (curveMarks R.family C).card ≤ a*C.cost 0 + h*C.cost 1 + C.cost 0 := by exact_mod_cast cnt
  have sub : R.atParent J ⊆ C.direct ∪ curveMarks R.family C := by
    intro z mem
    rcases cover z mem (mem_filter.mp mem).2 with direct | ⟨Q,hQ,on⟩
    · exact mem_union_left _ direct
    · exact mem_union_right _ (mem_curveMarks (mem_filter.mp mem).1 hQ on)
  apply le_trans _ (dom_dot valid.pay _)
  have eq : dot (normalFee s a h) (sectionDegree J) =
      dot (weight s 2) (sectionDegree J) +
      (a * dot (weight s 0) (sectionDegree J) + h * dot (weight s 1) (sectionDegree J) +
        dot (weight s 0) (sectionDegree J)) := by
    simp only [dot,normalFee,add_mul,sum_add_distrib,mul_assoc,one_mul,← Finset.mul_sum]
    <;> ring
  rw [eq]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (cost 2) (c.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ (cost 0)) (Nat.mul_le_mul_left _ (cost 1))) (cost 0)))))

def fixedTotal (B : ℕ) := siteCeil + 2*densityCeil*(B-1)
def fixedTop (B J : ℕ) := min (fixedTotal B) (densityCeil*(2*J-1))
def fixedPrice (B J : ℕ) := (B-J)*fixedTop B J + J*fixedTotal B + B^2

theorem fixed_price_upper (B J : ℕ) :
    fixedFeeAt endpoint B J ≤ fixedPrice B J := by
  open Lower6960.Far6978RescueGeometry (persistentTotal persistentTop) in
  have hA : persistentTotal endpoint B ≤ (fixedTotal B : ℚ) := by
    unfold persistentTotal fixedTotal
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have h := mul_le_mul_of_nonneg_right endpoint_ratios.1 (Nat.cast_nonneg (B-1))
    apply add_le_add endpoint_ratios.2
    simp only [mul_assoc] at h ⊢
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  open Lower6960.Far6978RescueGeometry (persistentTotal persistentTop) in
  have hV : persistentTop endpoint B J ≤ (fixedTop B J : ℚ) := by
    unfold persistentTop fixedTop
    rw [Nat.cast_min,Nat.cast_mul]
    exact min_le_min hA (mul_le_mul_of_nonneg_right endpoint_ratios.1 (Nat.cast_nonneg _))
  open Lower6960.Far6978RescueGeometry (persistentTotal persistentTop) in
  have h : mix B J (persistentTotal endpoint B) (persistentTop endpoint B J) ≤
      ((B-J)*fixedTop B J + J*fixedTotal B : ℕ) := by
    unfold mix
    push_cast only [Nat.cast_add,Nat.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _))
  unfold fixedFeeAt fixedPrice
  apply Nat.add_le_add_right
  have ceil := Rat.ceil_le_iff.mpr (by exact_mod_cast h :
    mix B J _ _ ≤ (((B-J)*fixedTop B J + J*fixedTotal B : ℕ) : ℤ))
  simpa only [Int.toNat_natCast] using Int.toNat_le_toNat ceil

theorem fixed_count6990 (F : Family M Γ) (hi : M.overhead.toNat ≤ 2619)
    {B J : ℕ} (guard : ODEGuard B J) (G : ODE) (caps : ODECaps G B J) {T : Finset K}
    (sub : T ⊆ Γ) (roots : ∀ z ∈ T, fixedAt G (F.scalar z) = 0) :
    T.card ≤ fixedPrice B J :=
  (fixed_count_at (fixed_word_at F hi sub) (by decide) (by decide) guard G caps roots).trans
    (fixed_price_upper B J)

#print axioms rate_sound
#print axioms Rows.rate_pay
#print axioms fixed_count6990

end
end Koala6978.Band78A1.WideRows6990
