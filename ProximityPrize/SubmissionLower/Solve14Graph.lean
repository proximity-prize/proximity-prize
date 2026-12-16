import ProximityPrize.SubmissionLower.Solve14Dimension
import ProximityPrize.SubmissionLower.Solve14Sites
import ProximityPrize.SubmissionLower.Critical02

/-!
# Charging the regular part of the actual factor

Use the same numerator at order 133500 for all three branches. The
only section data requested here are for invariant components. All
cuts, orders and proper site equations on noninvariant components are
constructed from the row and its marked points.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Solve14
noncomputable section
open Finset
open scoped Classical
open P1 (K I)
open K1_13 (Row extend atJet)
open K1_13_6 (GenericField)
open Part23 (five Upper delta)
open Proof04 (chartSlices deg idx rowMap)
open Crit02 (lambda)
open Part19 (Messages6979)
open Koala6978.Jet4.AlgGeo (cycleWeight)

variable {w:I → K} {s:Scalar} {Δ Γ T:Labels} {u:Three} {F:Row 4}
  {P Q:Ideal Five} {x y z:Five}
  {hb:2 ≤ deg (rowMap F)} {hj:3 ≤ idx (rowMap F)}

theorem Through.onRow {a:K} (h:Through s F u a) :
    atJet F (extend (s a)) = 0:=by
  apply (lifted_mem _ _ _).mp
  exact h.1 (Proof04.le_sat _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))

theorem chart_shift {p b j:ℕ} {hb:2 ≤ b} {hj:3 ≤ j}
    (h:x ∈ (chartSlices GenericField hb hj).space p) :
    Crit02.Shift (chartSlices GenericField hb hj) x p:=
  five.shift_box h p le_rfl

theorem graph_equations {b j:ℕ} (hm:Messages6979 w Δ s)
    (hb:2 ≤ b) (hj:3 ≤ j) (fit:FlowFit F b j) (hp:P.IsPrime)
    (inc: ∀ a ∈ Δ,atJet F (extend (s a)) = 0 ∧ openCoord F ∉ point s a)
    (strict: ∀ a ∈ Δ,P < point s a) :
    Crit02.Equations (chartSlices GenericField hb hj) (point s) P w s Δ 1:=by
  let V:=chartSlices GenericField hb hj
  have unit (p:ℕ):Crit02.Shift V 1 p:=
    fun i y hy => by rw [one_mul]; exact V.mono (Nat.le_add_right _ _) hy
  constructor
  · intro small
    rcases Δ.eq_empty_or_nonempty with h | ⟨a,ha⟩
    · exact ⟨1,hp.one_notMem,unit _,by simp [h]⟩
    obtain ⟨i,hi⟩:=proper_coordinate (strict a ha)
    have hc:MvPolynomial.C (pts s a i) ∈ V.space 4:=by
      apply five.mem_box.mpr
      intro j
      change MvPolynomial.weightedTotalDegree _ (MvPolynomial.C _:Five) ≤ _
      rw [MvPolynomial.weightedTotalDegree_C]
      exact Nat.zero_le _
    have hx:MvPolynomial.X i ∈ V.space 4:=coordinate_mem hb hj (by decide)
      (Nat.le_of_lt_succ i.isLt)
    refine ⟨_,hi,chart_shift (hb:=hb) (hj:=hj) ((V.space 4).sub_mem hx hc),?_⟩
    intro b hb'
    rw [card_le_one.mp small b hb' a ha]
    change MvPolynomial.eval (pts s a) _ = 0
    simp
  · intro i miss
    rw [Nat.mul_one]
    obtain ⟨a,ha,hmiss⟩:=miss
    by_cases h:1 < Δ.card
    · obtain ⟨q,hq,he⟩:=site hm hb hj fit (fun a ha => (inc a ha).1)
        (fun a ha => (inc a ha).2) h i
      exact ⟨q,fun hq' => hmiss ((he a ha).mp ((strict a ha).le hq')),
        chart_shift (hb:=hb) (hj:=hj) hq,
        fun b hb' => (he b (mem_filter.mp hb').1).mpr (mem_filter.mp hb').2⟩
    refine ⟨1,hp.one_notMem,unit _,?_⟩
    intro b hb'
    obtain ⟨h₁,h₂⟩:=mem_filter.mp hb'
    rw [card_le_one.mp (le_of_not_gt h) b h₁ a ha] at h₂
    exact (hmiss h₂).elim

theorem graph_double {b j:ℕ} (hm:Messages6979 w Δ s) (geo:GraphBase F)
    (hb:2 ≤ b) (hj:3 ≤ j) (fit:FlowFit F b j)
    (inc: ∀ a ∈ Δ,atJet F (extend (s a)) = 0 ∧ openCoord F ∉ point s a)
    (hx:x ∉ graph F)
    (hp: (face F x).IsMinimalPrime P) (le: ∀ a ∈ Δ,P ≤ point s a) :
    Crit02.DoubleSites (chartSlices GenericField hb hj) (point s) w s P Δ:=by
  let V:=chartSlices GenericField hb hj
  have base:=graph_equations hm hb hj fit hp.isPrime inc (fun a ha =>
    face_lt hp (inc a ha).2 (le a ha))
  have step {N:Labels} (sub:N ⊆ Δ) {p:ℕ}
      (h:Crit02.Equation V (point s) P N p):Crit02.DoubleSite V (point s) w s P N p:=by
    obtain ⟨y,hy,he,here⟩:=h
    refine ⟨y,hy,he,here,?_⟩
    intro C hC L hL _ through
    have hs:=hL.trans sub
    exact graph_equations (hm.mono hs) hb hj fit hC.isPrime (fun a ha => inc a (hs ha))
      (fun a ha => curve_lt geo hx hp (inc a (hs ha)).2 hy hC (through a ha))
  refine ⟨fun small => step (Subset.refl Δ) (base.1 small),?_⟩
  intro i hi
  have h:=base.2 i hi
  rw [Nat.mul_one] at h
  exact step (filter_subset _ _) h

/-- The three continuation clauses are confined to the stable branch.
The base case concerns the whole graph. The other two use common
surfaces and the curves of the contracted pair below the remaining marks. -/
structure Continued (w:I → K) (s:Scalar) (Δ:Labels) (F:Row 4)
    (hb:2 ≤ deg (rowMap F)) (hj:3 ≤ idx (rowMap F))
    (A:Prefix F (chartSlices GenericField hb hj) s Δ):Prop where
  all:A.row 0 ∈ graph F →
    Crit02.Solid w s Δ (133500^2 * delta (chartSlices GenericField hb hj) (graph F) 3)
  faces:A.row 0 ∉ graph F →
    ∀ P,(face F (A.row 0)).IsMinimalPrime P → openCoord F ∉ P →
    common (A.system 5625) P → Stable A.D P →
    ∀ L ⊆ first s Δ F (A.row 0) (A.system 5625),L.Nonempty →
      (∀ a ∈ L,P ≤ point s a) →
      Crit02.SurfaceSections w s L (133500 * delta (chartSlices GenericField hb hj) P 2)
  curves:A.row 0 ∉ graph F →
    let T:=Δ \ first s Δ F (A.row 0) (A.system 5625)
    ∀ z ∈ A.system 5625,CutsFaces s T F (A.row 0) z →
      ∀ P,(restricted s T F (A.row 0) z).IsMinimalPrime P → openCoord F ∉ P →
        common (A.system 12525) P → Stable A.D P →
        ∀ L ⊆ middle s T F (A.system 12525),L.Nonempty → (∀ a ∈ L,P ≤ point s a) →
          Crit02.CurveSections w s L (delta (chartSlices GenericField hb hj) P 1)

section Payment
variable (hm:Messages6979 w Δ s) (geo:Geometry F u hb hj)
  (inc: ∀ a ∈ Δ,Through s F u a)
  (A:Prefix F (chartSlices GenericField hb hj) s Δ)
  (cont:Continued w s Δ F hb hj A)

include hm geo inc cont in
theorem charge_faces (hx:A.row 0 ∉ graph F) :
    ((first s Δ F (A.row 0) (A.system 5625)).card:ℝ) ≤
      lambda^2/5626 * (133500 * Proof04.Z (deg (rowMap F)) (idx (rowMap F))):=by
  let L:=first s Δ F (A.row 0) (A.system 5625)
  have hL:L ⊆ Δ:=filter_subset _ _
  have hb' :=first_upper geo hx (chart_shift (hb:=hb) (hj:=hj) (A.fits 0))
  refine Crit02.pay_first (hm.mono hL) (one_chart hb hj) ((Crit02.inj5 hm).mono hL)
    (fun a _ => point_prime s a) hb' (u:=openCoord F) (select:=common (A.system 5625))
    (fun _ ha => (mem_filter.mp ha).2) (fun a ha => (inc a (hL ha)).2.1) ?_
  intro P hp ho hc N sub ne onP
  by_cases st:Stable A.D P
  · exact Or.inl (cont.faces hx P hp ho hc st N sub ne onP)
  exact Or.inr ⟨A.face_length hp hc st,graph_double (hm.mono (sub.trans hL)) geo.base
    hb hj (fit_self hb hj)
    (fun a ha => ⟨(inc a (hL (sub ha))).onRow,(inc a (hL (sub ha))).2.1⟩) hx hp onP⟩

include hm geo inc cont in
theorem charge_curves (hx:A.row 0 ∉ graph F) :
    let T:=Δ \ first s Δ F (A.row 0) (A.system 5625)
    ((middle s T F (A.system 12525)).card:ℝ) ≤
      lambda/6901 * (139125 * (133500 * Proof04.Z (deg (rowMap F)) (idx (rowMap F)))):=by
  intro T
  let V:=chartSlices GenericField hb hj
  let x:=A.row 0
  let N:=middle s T F (A.system 12525)
  have hT:T ⊆ Δ:=sdiff_subset
  have hN:N ⊆ T:=filter_subset _ _
  have hd (a:K) (ha:a ∈ T):= (inc a (hT ha)).2.1
  obtain ⟨z,hz,hcut⟩:=avoid_faces s Δ F x (A.system 5625)
  have on (a:K) (ha:a ∈ T):pairCut F x z ≤ point s a:=
    sup_le ((raw_le F x).trans (sup_le (inc a (hT ha)).1
      ((Ideal.span_singleton_le_iff_mem _).mpr (A.hit 0 a (hT ha)))))
      ((Ideal.span_singleton_le_iff_mem _).mpr (A.hits_system (hT ha) 5625 z hz))
  have hu:=middle_upper geo hx (chart_shift (hb:=hb) (hj:=hj) (A.fits 0))
    hcut ((A.tests 5625).cost z hz) hd on
  have cover (a:K) (ha:a ∈ N):=
    middle_cover geo hx hcut (A.entry (by decide:0 ≤ 12525))
      (A.nested (by decide:5625 ≤ 12525) hz) hd ha
  refine Crit02.cycle_pay hu (point s) (openCoord F) (common (A.system 12525))
    cover (fun a ha => hd a (hN ha)) (show 0 ≤ lambda/6901 by
      exact div_nonneg Crit02.lambda_pos.le (by norm_num)) ?_
  intro P hp ho hc L sub ne onP
  have hs:L ⊆ Δ:=sub.trans (hN.trans hT)
  have ul:=hu.of_le hp.le
  rw [← mul_assoc]
  by_cases st:Stable A.D P
  · have h:=cont.curves hx z hz hcut P hp ho hc st L sub ne onP
    have pay:=Crit02.pay_integral (Join03.occupancy hm) hs h.1 h.2
    refine pay.trans (mul_le_mul_of_nonneg_right ?_ ul.delta_nonneg)
    have hw: (1:ℝ) ≤ cycleWeight (restricted s T F x z) P:=by
      exact_mod_cast Crit02.weight_pos V hp
    unfold lambda
    linarith only [hw]
  have hh:6901 ≤ cycleWeight (restricted s T F x z) P:=by
    obtain ⟨a,ha⟩:=ne
    exact A.curve_length (hN (sub ha)) (onP a ha) hz hp ho hc st
  have eq:=graph_equations (hm.mono hs) hb hj (fit_self hb hj) hp.isPrime
    (fun a ha => ⟨(inc a (hs ha)).onRow,(inc a (hs ha)).2.1⟩)
    (fun a ha => restricted_lt hp (hN (sub ha)) (onP a ha))
  have tests:=Crit02.equations_tests (one_chart hb hj) hp.isPrime ul
    (fun a _ => point_prime s a) onP (r:=fun _ => 1) (fun _ _ => le_rfl) eq
  have pay: (L.card:ℝ) ≤ lambda*delta V P 1:=by
    simpa only [sum_const,smul_eq_mul,mul_one,Nat.cast_one,one_mul] using
      Crit02.pay_curve (hm.mono hs) (one_chart hb hj) hp.isPrime ul
        ((Crit02.inj5 hm).mono hs) (fun a _ => point_prime s a) onP (by decide:0 < 1) tests
  refine pay.trans (mul_le_mul_of_nonneg_right ?_ ul.delta_nonneg)
  have hw: (6901:ℝ) ≤ cycleWeight (restricted s T F x z) P:=by exact_mod_cast hh
  unfold lambda
  linarith only [hw]

/-- Graph incidences priced with the section used by the residual test. -/
private def graphPriceAt (b j : ℕ) : ℝ :=
  max (8 * (133500 : ℝ) ^ 2 * Proof04.Z b j)
    (Proof04.R₀At b j (Proof04.sectionCap b j) * 139125 * 146025 +
      (lambda ^ 2 / 5626 + lambda / 6901 * 139125) * (133500 * Proof04.Z b j))

include hm geo inc cont in
theorem graph_card :
    (Δ.card:ℝ) ≤ graphPriceAt (deg (rowMap F)) (idx (rowMap F)):=by
  by_cases hx:A.row 0 ∈ graph F
  · apply le_max_of_le_left
    have h:=Crit02.pay_solid (Join03.occupancy hm) (Subset.refl Δ) (cont.all hx)
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left geo.graphUpper.delta_le (by norm_num))
  apply le_max_of_le_right
  let L:=first s Δ F (A.row 0) (A.system 5625)
  let T:=Δ \ L
  let N:=middle s T F (A.system 12525)
  have hL:L ⊆ Δ:=filter_subset _ _
  have hT:T ⊆ Δ:=sdiff_subset
  have hN:N ⊆ T:=filter_subset _ _
  have hR:T \ N ⊆ Δ:=sdiff_subset.trans hT
  have h₁:=charge_faces hm geo inc A cont hx
  have h₂:=charge_curves hm geo inc A cont hx
  have h₃:=pay_residual (hm.mono hR) geo (fun a ha => inc a (hR ha))
    (residual_after geo hx (A.entry (by decide:0 ≤ 5625)) (A.system 12525) s Δ)
    ((A.tests 5625).mono hR) ((A.tests 12525).mono hR)
  rw [Crit02.splitCard hL,Crit02.splitCard hN]
  exact (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq (by ring)

end Payment

end
end Koala6979.Solve14
