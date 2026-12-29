-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.RevisedNorth055
set_option linter.all false

set_option Elab.async false
-- Source module RevisedNorth065
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzScheme -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
structure Exact (A : I → Frame) (P : Panel) (q : I → ℕ) : Prop where
  vanish : ∀ i, xVar^(q i) ∣ (A i).shift P
  exactOrder : ∀ i, ¬ xVar^(q i+1) ∣ (A i).shift P
structure Scheme where
  B : ℕ
  w : ℕ
  need : I → ℕ
namespace Scheme
variable (p : Scheme)
def regular : Prop := 4 ≤ p.B ∧ 1 ≤ p.w
def fullFee := ∑ i, area p.B p.w (p.need i)
def subFee (q : I → ℕ) := ∑ i, area (p.B-4) (p.w-1) (p.need i-q i)
end Scheme
variable {B w S h m n : ℕ} {P Q : Panel}
theorem strip_product₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hl : 4 ≤ B)
    (hw : 1 ≤ w) (hq : Q ∈ strip (B-4) (w-1) (S-degreeOf 3 P-B+(B-4)))
    (hs : degreeOf 3 P + B ≤ S) : P*Q ∈ strip B w S := by
  by_cases hn : Q = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₃⟩ := strip_caps hq hn
  exact strip_of ((weightedTotalDegree_mul_le ..).trans
      (show jdeg P+jdeg Q ≤ B by omega))
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable (A : Frame)
abbrev Small₄ (P : Panel) (B w S m n : ℕ) :=
  Local (B-4) (w-1) (S-degreeOf 3 P-B) (m-n)
def multiplier₄ (P : Panel) (B w S m n : ℕ) : (Small₄ P B w S m n → L) →ₗ[L] Panel :=
  mix A.restore
theorem multiplier₄_room (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hl : 4 ≤ B)
    (hw : 1 ≤ w) (f : Small₄ P B w S m n → L) :
    P*A.multiplier₄ P B w S m n f ∈ strip B w S := by
  rw [multiplier₄,mix_apply,Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  have hi := i.hk
  exact Submodule.smul_mem _ _ (strip_product₄ hu hv hl hw
    (A.reverse.move_strip i.base_mem) (by omega))
theorem multiplier₄_test (h : xVar^n ∣ A.shift P) (hn : ¬xVar^(n+1) ∣ A.shift P)
    {f : Small₄ P B w S m n → L}
    (hz : trim m (A.shift (P*A.multiplier₄ P B w S m n f)) = 0) : f = 0 := by
  rw [map_mul,trim_zero] at hz
  have hd := divide_product h hn hz
  simp only [multiplier₄,mix_apply,map_sum,map_smul,A.shift_restore] at hd
  exact funext (Slot.out_test hd)
end Frame
open Module
namespace Scheme
variable (p : Scheme) (P : Panel) (A : I → Frame) (q : I → ℕ) (S : ℕ)
abbrev Extra := (i : I) → Frame.Small₄ P p.B p.w S (p.need i) (q i) → L
abbrev Report := (i : I) → hub p.B p.w (S+p.B) (p.need i)
theorem extra_rank : finrank L (p.Extra P q S) = (S-degreeOf 3 P-p.B)*p.subFee q := by
  rw [finrank_pi_fintype,subFee,mul_sum]
  exact sum_congr rfl fun i _ => (finrank_pi L).trans (Slot.local_card ..)
theorem report_rank : finrank L (p.Report S) ≤ (S+p.B)*p.fullFee := by
  let _ : ∀ i : I, Module.Free L (hub p.B p.w (S+p.B) (p.need i)) := fun _ => by infer_instance
  rw [finrank_pi_fintype,fullFee,mul_sum]
  exact sum_le_sum fun i _ => hub_rank ..
end Scheme
end Pressure
end Quartz72
end
end

/- QuartzOrderFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {d : Exp} {A : I → Frame} {q : I → ℕ} {f : Polynomial L} {z : L}
namespace Frame
variable (A : Frame)
theorem boundary_order₄ {n : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hq : xVar^(n+1) ∣ A.shift P) (hd : d ∈ (A.move P).support) (hx : d 2 = 0) :
    n ≤ d 0 + d 1 ∧ (d 1 = 1 → n ≤ d 0) ∧ d 0 + d 1 ≤ 4 ∧ d 1 ≤ 1 := by
  have hs := (A.move_slope P).trans hv.le
  rw [A.shift_scale] at hq
  obtain ⟨h₀,h₁⟩ := scale_bottom hs hq hd
  rw [hx,zero_add] at h₀ h₁
  exact ⟨h₀,h₁,(jdeg_index hd).trans ((A.move_jdeg P).trans hu),degreeOf_le_iff.mp hs _ hd⟩
theorem order_cap₄ (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1) :
    ¬xVar^6 ∣ A.shift P := by
  intro hh
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have h := A.boundary_order₄ (n := 5) hu hv hh hd hx
  omega
end Frame
theorem exists_profile₄ (A : I → Frame) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) : ∃ q : I → ℕ, (∀ i, q i ≤ 5) ∧ Exact A P q := by
  have hh (i : I) : ∃ n, ¬xVar^(n+1) ∣ (A i).shift P := ⟨5,(A i).order_cap₄ hi hu hv⟩
  refine ⟨fun i => Nat.find (hh i),fun i => Nat.find_min' (hh i) ((A i).order_cap₄ hi hu hv),?_,
    fun i => Nat.find_spec (hh i)⟩
  intro i
  cases he : Nat.find (hh i) with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n => exact not_not.mp (Nat.find_min (hh i) (show n < Nat.find (hh i) by omega))
theorem tip_cap₄ (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (tip P) ≠ 0)
    (hx : degreeOf 0 (slope P) ≤ 2) (hv : degreeOf 1 P ≤ 1) :
    cnt q 3 ≤ ht P - 3*d₀ := by
  have hz : jdeg (tip P) = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine jdeg_le.mpr fun d hd => ?_
    change d ∈ (pderiv 0 (pderiv 0 (slope P))).support at hd
    have ht : d + Finsupp.single 0 1 + Finsupp.single 0 1 ∈ (slope P).support :=
      derivative_index (i := 0) (derivative_index (i := 0) hd)
    have h₀ := degreeOf_le_iff.mp hx _ ht
    have h₁ := degreeOf_le_iff.mp (slope_low hv).le _ ht
    simp at h₀ h₁
    omega
  refine le_trans ?_ (tip_ht P)
  unfold cnt
  rw [Finset.card_filter]
  apply degree_floor ha hf hn
  intro i
  split
  · rename_i hi
    exact (A i).contact_fixed ((A i).tip_dvd₃ hv
      ((pow_dvd_pow _ hi).trans (hh.vanish i))) hz
  · rw [pow_zero]
    exact one_dvd _
end Pressure
end Quartz72
end
end

/- QuartzGateFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Scheme
variable (p : Scheme) (P : Panel) (A : I → Frame) (q : I → ℕ) (S h : ℕ)
abbrev Grid := (box p.B p.w S h) × (p.Extra P q S)
def adjust (i : I) : p.Grid P q S h →ₗ[L] Panel :=
  ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
    (LinearMap.mulLeft L P).comp
      (((A i).multiplier₄ P p.B p.w S (p.need i) (q i)).comp
        ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate (i : I) : p.Grid P q S h →ₗ[L] Panel ⧸ curtain (p.need i) :=
  (trim _).comp ((A i).shift.toLinearMap.comp (p.adjust P A q S h i))
theorem gate_value (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x =
      trim (p.need i) ((A i).shift
        (x.1.val-P*(A i).multiplier₄ P p.B p.w S (p.need i) (q i) (x.2 i))) := rfl
variable {p P q A S h}
theorem gate_room (hp : p.regular) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x ∈ hub p.B p.w (S+p.B) (p.need i) := by
  rw [gate_value]
  exact (A i).shift_room (Submodule.sub_mem _ (box_strip x.1.property)
    ((A i).multiplier₄_room hu hv hp.1 hp.2 (x.2 i))) _
def gridMap (hp : p.regular) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (A : I → Frame)
    (q : I → ℕ) (S h : ℕ) : p.Grid P q S h →ₗ[L] p.Report S :=
  LinearMap.pi fun i => (p.gate P A q S h i).codRestrict _ (gate_room hp hu hv i)
theorem gate_zero {hp : p.regular} {hu : jdeg P ≤ 4} {hv : degreeOf 1 P ≤ 1}
    {x : p.Grid P q S h} (hx : gridMap hp hu hv A q S h x = 0) (i : I) :
    p.gate P A q S h i x = 0 := congrArg Subtype.val (congrFun hx i)
theorem gate_test (hh : Exact A P q) {hp : p.regular} {hu : jdeg P ≤ 4}
    {hv : degreeOf 1 P ≤ 1} (f : p.Extra P q S)
    (hx : gridMap hp hu hv A q S h (0,f) = 0) : f = 0 := by
  funext i
  have he := gate_zero hx i
  rw [gate_value] at he
  apply (A i).multiplier₄_test (hh.vanish i) (hh.exactOrder i)
  simpa only [Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Scheme
open Module
variable {P Q : Panel} {B w S h E : ℕ} {p : Scheme} {A : I → Frame} {q : I → ℕ}
instance (p : Scheme) (S : ℕ) : Module.Finite L (p.Report S) := by
  unfold Scheme.Report
  infer_instance
instance (P : Panel) (p : Scheme) (q : I → ℕ) (S : ℕ) : Module.Finite L (p.Extra P q S) := by
  unfold Scheme.Extra
  infer_instance
theorem fit_rank₄ (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
      finrank L (p.Report S) < S*layers p.B p.w h + finrank L (p.Extra P q S) := by
  rw [hu,hv,p.extra_rank]
  exact lt_of_le_of_lt (Nat.add_le_add_left (p.report_rank S) _) hc
theorem fit_grid₄ (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q : box p.B p.w S h, ∃ f : p.Extra P q S,
      Scheme.gridMap hp hu.le hv.le A q S h (Q,f) = 0 ∧ ¬P ∣ Q.val :=
  escape (B := p.B) (w := p.w) (S := S) (h := h)
    (M := p.Extra P q S) (N := p.Report S) (Scheme.gridMap hp hu.le hv.le A q S h) hn
    (Scheme.gate_test hh (hp := hp) (hu := hu.le) (hv := hv.le)) (fit_rank₄ hu hv hc)
theorem quartic_ht (hu : jdeg P = 4) : 4*d₀ ≤ ht P := by
  by_contra! he
  have hx : jdeg P ≤ 3 := by
    refine jdeg_le.mpr fun d hd => ?_
    have hm := height_index hd
    unfold grade at hm
    unfold d₀ at *
    omega
  omega
def trained₄ (A : I → Frame) (q : I → ℕ) (p : Scheme) (P Q : Panel) : Prop :=
  ∀ i, ∃ M : Panel, xVar^(p.need i) ∣ (A i).shift (Q-P*M)
theorem train₄ (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q ∈ box p.B p.w S h, ¬P ∣ Q ∧ trained₄ A q p P Q := by
  obtain ⟨Q,f,hf,hnd⟩ := fit_grid₄ hp hn hu hv hh hc
  refine ⟨Q,Q.property,hnd,fun i => ?_⟩
  have hz := Scheme.gate_zero (x := (Q,f)) (hp := hp) (hu := hu.le) (hv := hv.le) hf i
  rw [Scheme.gate_value,trim_zero] at hz
  exact ⟨(A i).multiplier₄ P p.B p.w S (p.need i) (q i) (f i),hz⟩
end Pressure
end Quartz72
end
end

/- QuartzReach -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {p : Scheme} {B w h S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
theorem cancel_degree₄ (hu : jdeg P ≤ 4) (hj : jdeg Q ≤ B) (hw : degreeOf 1 Q ≤ w) :
    degreeOf 0 (cancel P Q w) ≤ B+3*w := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  have h₀ := (bias_degree (i := 0) (by decide) P).trans ((degree0 P).trans hu)
  have h₁ := (slope_deg P).trans (show jdeg P-1 ≤ 3 by omega)
  refine (term_degree h₀ h₁ w d _).trans ?_
  have hc := jdeg_le.mp hj d hd
  have he := degreeOf_le_iff.mp hw d hd
  simp [uVar,zVar,xVar,degreeOf_X]
  omega
def Scheme.credit (p : Scheme) (A : I → Frame) (F : Polynomial L) (z : L) : ℕ :=
  ∑ i, if (A i).hit F z then p.need i else 0
theorem trained₄.zero (ht : trained₄ A q p P Q)
    (ha : Function.Injective fun i => (A i).α)
    {F : Polynomial L} {z : L} (hf : F.natDegree ≤ d₀) (he : sample F z P = 0)
    (hx : Pressure.ht Q < p.credit A F z) : sample F z Q = 0 := by
  by_contra hn
  apply hx.not_ge
  apply degree_floor ha hf hn
  intro i
  split
  · rename_i hh
    obtain ⟨M,hM⟩ := ht i
    have hh' := (A i).contact_at hh hM
    rwa [map_sub,map_mul,he,zero_mul,sub_zero] at hh'
  · rw [pow_zero]; exact one_dvd _
theorem GridData.reach (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hz : Solves f Γ P)
    (he : degreeOf 3 P ≤ E) (hp : p.regular) (hd : p.B+3*p.w ≤ 448)
    (ht : ∀ z ∈ Γ, h ≤ p.credit A (f z) (label z))
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-Pressure.ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    let n := p.B+3*p.w
    let c := S+p.w*E+n
    10000*Γ.card ≤ 10000*n + 10000*c + 89000*(n-1)*c := by
  obtain ⟨Q,hQ,hnd,hq⟩ := train₄ hp hi.ne_zero hu hv hh hc
  have hne : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hx⟩ := box_caps hQ hne
  have he' := (cancel_seed P h₁).trans (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ he))
  have hn : 2 ≤ p.B+3*p.w := by have := hp.1; omega
  refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
    (cancel_degree₄ hu.le h₀ h₁) he' hn hd ?_
  intro z h
  exact cancel_zero h₁ (hz z h)
    (hq.zero hg.injective (hg.degree z h) (hz z h) (hx.trans_le (ht z h)))
end Pressure
end Quartz72
end
end

/- QuartzEdgeFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Frame
variable (A : Frame) {P : Panel} {d : Exp} {f : Polynomial L} {z : L}
theorem boundary_quartic (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hq : xVar^5 ∣ A.shift P) (hd : d ∈ (A.move P).support) (hx : d 2 = 0) :
    d 0 = 4 ∧ d 1 = 0 := by
  have hh := A.boundary_order₄ (n := 4) hu hv hq hd hx
  omega
theorem edge_ne₄ (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hq : xVar^5 ∣ A.shift P) : A.edge P ≠ 0 := by
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have hb := A.boundary_quartic hu hv hq hd hx
  have hc : (A.edge P).coeff (d 3) = (A.move P).coeff d := by
    have hh : d ∈ A.layer P := mem_filter.mpr ⟨hd,hx⟩
    rw [edge,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hh,
      Polynomial.coeff_monomial_same]
    intro e he hne
    obtain ⟨he,hy⟩ := mem_filter.mp he
    have hg := A.boundary_quartic hu hv hq he hy
    apply Polynomial.coeff_monomial_of_ne
    intro heq
    apply hne
    ext i
    fin_cases i
    · exact hg.1.trans hb.1.symm
    · exact hg.2.trans hb.2.symm
    · exact hy.trans hx.symm
    · exact heq.symm
  intro hz
  rw [hz,Polynomial.coeff_zero] at hc
  exact mem_support_iff.mp hd hc.symm
theorem edge_eval₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1) (hq : xVar^5 ∣ A.shift P)
    (u v z : L) : eval ![u,v,0,z] (A.move P) = u^4 * (A.edge P).eval z := by
  rw [eval_eq',edge,layer,Polynomial.eval_finsetSum,mul_sum,Finset.sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [Fin.prod_univ_four]
  by_cases hx : d 2 = 0
  · obtain ⟨h₀,h₁⟩ := A.boundary_quartic hu hv hq hd hx
    simp [h₀,h₁,hx,Polynomial.eval_monomial]
    ring
  · simp [hx,zero_pow hx]
theorem edge_miss₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1) (hq : xVar^5 ∣ A.shift P)
    (hf : sample f z P = 0) (hh : ¬A.hit f z) : (A.edge P).eval z = 0 := by
  have he := A.read_sample P f z
  rw [hf,Polynomial.eval_zero,reader,A.edge_eval₄ hu hv hq] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hh))
end Frame
end Pressure
end Quartz72
end
end

/- QuartzLossFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
theorem charge_select {ι β : Type} [Fintype ι] (Γ : Finset β)
    (q : ι → ℕ) (R : β → ι → Prop) [∀ z, DecidablePred (R z)] [∀ i, DecidablePred fun z => R z i]
    {m E : ℕ} (hb : ∀ i, (Γ.filter fun z => R z i).card ≤ if 5 ≤ q i then E else 0) :
    (m+1)*(Γ.filter fun z => m < (univ.filter (R z)).card).card ≤ (univ.filter fun i => 5 ≤ q i).card * E := by
  let S := Γ.filter fun z => m < (univ.filter (R z)).card
  calc
    _ = ∑ _ ∈ S, (m+1) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ z ∈ S, (univ.filter (R z)).card :=
      sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ Γ, (univ.filter (R z)).card :=
      sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ i, (Γ.filter fun z => R z i).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ i : ι, if 5 ≤ q i then E else 0 := sum_le_sum fun i _ => hb i
    _ = _ := by rw [← sum_filter,sum_const,smul_eq_mul]
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
    {Γ : Finset K} {E : ℕ}
variable {μ m u : ℕ}
def lost₄ (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :=
  (univ.filter fun i => 5 ≤ q i ∧ ¬(A i).hit f z).card
def bad₄ (μ : ℕ) (A : I → Frame) (q : I → ℕ) (f : K → Polynomial L) (Γ : Finset K) :=
  Γ.filter fun z => μ < lost₄ A (f z) (label z) q
theorem bad₄_price (hh : Exact A P q) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (he : degreeOf 3 P + 4 ≤ E)
    (hf : ∀ z ∈ Γ, sample (f z) (label z) P = 0) :
    (μ+1)*(bad₄ μ A q f Γ).card ≤ cnt q 5 * E := by
  let R (z : K) (i : I) := 5 ≤ q i ∧ ¬(A i).hit (f z) (label z)
  have hbound (i : I) : (Γ.filter fun z => R z i).card ≤ if 5 ≤ q i then E else 0 := by
    by_cases hq : 5 ≤ q i
    · rw [ite_eq_left hq]
      have hc := (pow_dvd_pow _ hq).trans (hh.vanish i)
      refine le_trans (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
        ((A i).edge_ne₄ hi hu hv hc) label.injective.injOn ?_)
        (((A i).edge_degree P).trans ((Nat.add_le_add_left hu _).trans he))
      intro z hz
      obtain ⟨hz,_,hm⟩ := mem_filter.mp hz
      exact (A i).edge_miss₄ hu hv hc (hf z hz) hm
    · simp [R,hq]
  exact charge_select Γ q R hbound
def boost (q : I → ℕ) (B w m u : ℕ) : Scheme :=
  ⟨B,w,fun i => m + if 5 ≤ q i then u else 0⟩
theorem gain_generic {ι : Type} [Fintype ι] (h : ι → Prop) [DecidablePred h] (q : ι → ℕ)
    (m u : ℕ) :
    m * (univ.filter h).card + u*(univ.filter fun i => 5 ≤ q i).card =
      (∑ i, if h i then m + if 5 ≤ q i then u else 0 else 0) +
        u*(univ.filter fun i => 5 ≤ q i ∧ ¬h i).card := by
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : h i <;> by_cases hq : 5 ≤ q i <;> simp [hi,hq]
theorem gain_arith {x y z a b c : ℕ} (hh : x+y = z+a) (he : b ≤ x) (hc : a ≤ c)
    (hd : a ≤ y) : b + (y-c) ≤ z := by omega
theorem gain_abstract {ι : Type} [Fintype ι] (h : ι → Prop) [DecidablePred h] (q : ι → ℕ)
    (hs : target ≤ (univ.filter h).card)
    (hl : (univ.filter fun i => 5 ≤ q i ∧ ¬h i).card ≤ μ) (m u : ℕ) :
    m*target + u*((univ.filter fun i => 5 ≤ q i).card-μ) ≤
      (∑ i, if h i then m + if 5 ≤ q i then u else 0 else 0) := by
  have hh := gain_generic h q m u
  have he := Nat.mul_le_mul_left m hs
  have hc := Nat.mul_le_mul_left u hl
  rw [Nat.mul_sub]
  have hd := Nat.mul_le_mul_left u
    (card_le_card (show (univ.filter fun i => 5 ≤ q i ∧ ¬h i) ⊆
      (univ.filter fun i => 5 ≤ q i) from
      fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩))
  exact gain_arith hh he hc hd
theorem gain_floor {f : Polynomial L} {z : L} (hs : target ≤ score A f z)
    (hl : lost₄ A f z q ≤ μ) (B w m u : ℕ) :
    m*target + u*(cnt q 5-μ) ≤ (boost q B w m u).credit A f z :=
  gain_abstract (fun i => (A i).hit f z) q hs hl _ _
end Pressure
end Quartz72
end
end

/- QuartzTipFive -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : Polynomial L} {z : L} {μ : ℕ}
theorem Frame.tip_dvd₅ (A : Frame) (hv : degreeOf 1 P ≤ 1) (hq : xVar^5 ∣ A.shift P) :
    xVar^2 ∣ A.shift (tip P) := by
  have hh := divide_partial (i := 1) (by decide) hq
  rw [shift_slope] at hh
  have hu := divide_partial (i := 0) (by decide) (divide_x (n := 4) hh)
  rw [shift_shape,flat hv,map_zero,add_zero] at hu
  have ht := divide_partial (i := 0) (by decide) (divide_x (n := 3) hu)
  have hm : pderiv 1 (pderiv 0 (pderiv 1 P)) = 0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
      ((degreeOf_pderiv_le ..).trans (slope_low hv).le))
  rw [shift_shape,hm,map_zero,add_zero] at ht
  exact divide_x ht
def strength₄ (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) (i : I) :=
  if (A i).hit f z then (if 3 ≤ q i then 1 else 0) + (if 5 ≤ q i then 1 else 0) else 0
theorem strength₄_generic {ι : Type} [Fintype ι] (q : ι → ℕ) (h : ι → Prop)
    [DecidablePred h] :
    (univ.filter fun i => 3 ≤ q i).card + (univ.filter fun i => 5 ≤ q i).card +
    (univ.filter h).card ≤
    (∑ i, if h i then (if 3 ≤ q i then 1 else 0) + (if 5 ≤ q i then 1 else 0) else 0) +
    Fintype.card ι + (univ.filter fun i => 5 ≤ q i ∧ ¬h i).card := by
  have ht : Fintype.card ι = (∑ _ : ι, 1 : ℕ) := by rw [sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,Finset.card_filter,ht,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : h i <;>
    simp only [hi,not_true_eq_false,not_false_eq_true,and_false,and_true,↓reduceIte] <;>
    split_ifs <;> omega
theorem strength₄_sum (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :
    cnt q 3 + cnt q 5 + score A f z ≤ (∑ i, strength₄ A f z q i) + sites + lost₄ A f z q := by
  have he := strength₄_generic q (fun i => (A i).hit f z)
  rw [IRSProfile.card_index] at he
  exact he
theorem tip_cap₅ (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (tip P) ≠ 0)
    (hv : degreeOf 1 P ≤ 1) (hs : target ≤ score A f z) (hl : lost₄ A f z q ≤ μ) :
    cnt q 3 + cnt q 5 ≤ 214900 + μ + (ht P - 4*d₀) := by
  have hu : ∑ i, strength₄ A f z q i ≤ ht (tip P) := by
    apply degree_floor ha hf hn
    intro i
    by_cases hi : (A i).hit f z
    · refine (A i).contact_at hi ?_
      rw [strength₄,ite_eq_left hi]
      by_cases h₄ : 5 ≤ q i
      · rw [ite_eq_left (show 3 ≤ q i by omega),ite_eq_left h₄]
        exact (A i).tip_dvd₅ hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
      · rw [ite_eq_right h₄,add_zero]
        split
        · rename_i h₂
          exact (A i).tip_dvd₃ hv ((pow_dvd_pow _ h₂).trans (hh.vanish i))
        · rw [pow_zero]; exact one_dvd _
    · rw [strength₄,ite_eq_right hi,pow_zero]; exact one_dvd _
  have he := strength₄_sum A f z q
  have hm := hu.trans (tip_ht P)
  unfold d₀ sites target at *
  omega
end Pressure
end Quartz72
end
end

/- QuartzCrown -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def crown (P : Panel) := pderiv 0 (tip P)
variable {P : Panel}
theorem crown_fixed (hu : jdeg P ≤ 4) : jdeg (crown P) = 0 := by
  have ht := tip_deg P
  exact Nat.eq_zero_of_le_zero ((jdeg_partial 0 (.inl rfl) (tip P)).trans (by omega))
theorem crown_ht (P : Panel) : ht (crown P) ≤ ht P - 4*d₀ := by
  have ht := tip_ht P
  exact (ht_partial 0 (.inl rfl) (tip P)).trans (by unfold d₀ at *; omega)
theorem crown_ne (hb : degreeOf 0 (slope P) = 3) : crown P ≠ 0 := by
  have hh : ∃ d ∈ (slope P).support, d 0 = 3 := by
    by_contra! hn
    have hc : degreeOf 0 (slope P) ≤ 2 := by
      refine degreeOf_le_iff.mpr fun d hd => ?_
      have he := hn d hd
      have hz := le_degreeOf_of_mem_support 0 hd
      omega
    omega
  obtain ⟨d,hd,h₀⟩ := hh
  let e := vector 0 (d 1) (d 2) (d 3)
  have he : e + Finsupp.single 0 1 + Finsupp.single 0 1 + Finsupp.single 0 1 = d := by
    ext i
    fin_cases i <;> simp [e,h₀]
  have h₂ : (2 : L) ≠ 0 := by
    change ((2 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  have h₃ : (3 : L) ≠ 0 := by
    change ((3 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  intro hz
  have hc : (pderiv 0 (pderiv 0 (pderiv 0 (slope P)))).coeff e = 0 := by
    change (crown P).coeff e = 0
    rw [hz]; rfl
  rw [coeff_pderiv,coeff_pderiv,coeff_pderiv,he] at hc
  have hh : e 0 = 0 := rfl
  norm_num [hh] at hc
  exact mem_support_iff.mp hd ((hc.resolve_right h₂).resolve_right h₃)
namespace Frame
variable (A : Frame)
theorem shift₄ {P : Panel} (hv : pderiv 1 (pderiv 1 P) = 0) :
    pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 (A.shift P)))) =
      xVar^4 * A.shift (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 P)))) +
      4*xVar^3 * A.shift (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 1 P)))) := by
  have hx : pderiv 0 xVar = 0 := by simp [xVar,pderiv_X]
  have hh : pderiv 0 (3 : Panel) = 0 := by
    have hc : (MvPolynomial.C (3:L) : Panel) = 3 := map_ofNat _ _
    rw [← hc,pderiv_C]
  rw [A.shift₃ hv,map_add,pderiv_mul,pderiv_pow,hx,pderiv_mul,pderiv_mul,pderiv_pow,hx,hh,
    shift_shape,shift_shape,pderiv_comm 1 0 (pderiv 0 (pderiv 0 P)),
    pderiv_comm 1 0 (pderiv 0 P),pderiv_comm 1 0 P,
    pderiv_comm 1 0 (pderiv 0 (pderiv 1 P)),pderiv_comm 1 0 (pderiv 1 P),hv,
    map_zero,map_zero,map_zero]
  ring
theorem crown_dvd (hv : degreeOf 1 P ≤ 1) (hq : xVar^4 ∣ A.shift P) :
    xVar^1 ∣ A.shift (crown P) := by
  have hh := divide_partial (i := 0) (by decide) (divide_partial (i := 0) (by decide)
    (divide_partial (i := 0) (by decide) (divide_partial (i := 0) (by decide) hq)))
  rw [A.shift₄ (flat hv)] at hh
  have hu := (dvd_add_right (dvd_mul_right _ _)).mp hh
  rw [mul_comm (4 : Panel),mul_assoc] at hu
  have hc : (4 : L) ≠ 0 := by
    change ((4 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  refine divide_constant _ hc ?_
  rw [show (MvPolynomial.C (4:L) : Panel) = 4 from map_ofNat _ _]
  exact divide_cancel (m := 3) hu
end Frame
theorem crown_cap {A : I → Frame} {q : I → ℕ} {f : Polynomial L} {z : L}
    (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (crown P) ≠ 0)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) :
    cnt q 4 ≤ ht P - 4*d₀ := by
  refine le_trans ?_ (crown_ht P)
  unfold cnt
  rw [Finset.card_filter]
  apply degree_floor ha hf hn
  intro i
  split
  · rename_i hi
    exact (A i).contact_fixed ((A i).crown_dvd hv
      ((pow_dvd_pow _ hi).trans (hh.vanish i))) (crown_fixed hu)
  · rw [pow_zero]
    exact one_dvd _
end Pressure
end Quartz72
end
end

/- QuartzAxisTri -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {A : Frame}
theorem sample_affine (hu : degreeOf 0 P ≤ 1) (hv : degreeOf 1 P = 0)
    (f : Polynomial L) (z : L) :
    sample f z P = sample 0 z P + f * sample 0 z (pderiv 0 P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
  have h₁ := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
  rw [pderiv_monomial,sample,sample,insert_monomial,insert_monomial,insert_monomial]
  rcases show d 0 = 0 ∨ d 0 = 1 by omega with e|e <;> simp [e,h₁]
  ring
theorem tip_low (hv : degreeOf 1 P ≤ 1) : degreeOf 1 (tip P) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans
    ((degreeOf_pderiv_le ..).trans (slope_low hv).le))
theorem tip_affine (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (f : Polynomial L) (z : L) :
    sample f z (tip P) = sample 0 z (tip P) + f * sample 0 z (crown P) :=
  sample_affine ((degree0 _).trans ((tip_deg P).trans (by omega))) (tip_low hv) _ _
def triangleRow (P : Panel) (u : L → Polynomial L) (a b c : L) : Polynomial L :=
  Polynomial.C (b-c) * (sample (u a) a (tip P) * sample 0 b (crown P) * sample 0 c (crown P))
def triangle (P : Panel) (a b c : L) : Polynomial L :=
  triangleRow P 0 a b c + triangleRow P 0 b c a + triangleRow P 0 c a b
theorem triangle_change (A : Frame) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (a b c : L) :
    triangle P a b c = triangleRow P (Polynomial.C ∘ A.c) a b c +
      triangleRow P (Polynomial.C ∘ A.c) b c a + triangleRow P (Polynomial.C ∘ A.c) c a b := by
  simp only [triangle,triangleRow,Function.comp_apply,Pi.zero_apply ]
  rw [tip_affine hu hv (Polynomial.C _),tip_affine hu hv (Polynomial.C _),
    tip_affine hu hv (Polynomial.C _)]
  simp only [Frame.c,map_sub,map_add,map_mul]
  ring
theorem triangle_row_degree (P : Panel) (a b c : L) :
    (triangleRow P 0 a b c).natDegree ≤ d₀+3*(ht P-4*d₀) := by
  refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
  refine (Nat.add_le_add (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (sample_degree (f := 0) (by simp) a _) (sample_degree (f := 0) (by simp) b _)))
    (sample_degree (f := 0) (by simp) c _)).trans ?_
  have hc := crown_ht P
  have ht := tip_ht P
  unfold d₀ at *
  omega
theorem triangle_degree (P : Panel) (a b c : L) :
    (triangle P a b c).natDegree ≤ d₀+3*(ht P-4*d₀) :=
  Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le (triangle_row_degree ..)
      (triangle_row_degree ..)) (triangle_row_degree ..)
end Pressure
end Quartz72
end
end

/- QuartzAxisCount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {A : I → Frame} {q : I → ℕ}
def tripleOrder (n : ℕ) := ((if 3 ≤ n then 1 else 0) + (if 5 ≤ n then 1 else 0)) +
  (if 4 ≤ n then 1 else 0) + (if 4 ≤ n then 1 else 0)
theorem Frame.triangle_local (A : Frame) {n : ℕ} (hq : xVar^n ∣ A.shift P)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (a b c : L) :
    (Polynomial.X - Polynomial.C A.α)^(tripleOrder n) ∣
      triangleRow P (Polynomial.C ∘ A.c) a b c := by
  have h₁ : xVar^((if 3 ≤ n then 1 else 0) + (if 5 ≤ n then 1 else 0)) ∣ A.shift (tip P) := by
    by_cases hh : 5 ≤ n
    · rw [ite_eq_left (show 3 ≤ n by omega),ite_eq_left hh]
      exact A.tip_dvd₅ hv ((pow_dvd_pow _ hh).trans hq)
    rw [ite_eq_right hh,add_zero]
    split
    · rename_i ht
      exact A.tip_dvd₃ hv ((pow_dvd_pow _ ht).trans hq)
    · rw [pow_zero]; exact one_dvd _
  have h₂ : xVar^(if 4 ≤ n then 1 else 0) ∣ A.shift (crown P) := by
    split
    · rename_i ht
      exact A.crown_dvd hv ((pow_dvd_pow _ ht).trans hq)
    · rw [pow_zero]; exact one_dvd _
  rw [tripleOrder,pow_add,pow_add]
  refine dvd_mul_of_dvd_right (mul_dvd_mul (mul_dvd_mul ?_ ?_) ?_) _
  · exact A.contact_at Polynomial.eval_C h₁
  · exact A.contact_fixed h₂ (crown_fixed hu)
  · exact A.contact_fixed h₂ (crown_fixed hu)
theorem triangle_sum (q : I → ℕ) :
    ∑ i, tripleOrder (q i) = cnt q 3 + cnt q 5 + cnt q 4 + cnt q 4 := by
  unfold tripleOrder cnt
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  simp only [Finset.card_filter]
theorem divisibility_bound {R : Polynomial L} (ha : Function.Injective fun i => (A i).α)
    (hn : R ≠ 0) (m : I → ℕ)
    (hm : ∀ i, (Polynomial.X - Polynomial.C (A i).α)^(m i) ∣ R) :
    ∑ i, m i ≤ R.natDegree := by
  let b (i : I) := (Polynomial.X - Polynomial.C (A i).α)^m i
  have hd : (∏ i, b i) ∣ R :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
  have hd' := Polynomial.natDegree_le_of_dvd hd hn
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)] at hd'
  simpa only [b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hd'
theorem triangle_bound (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) {a b c : L}
    (hn : triangle P a b c ≠ 0) :
    cnt q 3 + cnt q 5 + cnt q 4 + cnt q 4 ≤ d₀+3*(ht P-4*d₀) := by
  rw [← triangle_sum]
  refine (divisibility_bound ha hn _ ?_).trans (triangle_degree ..)
  intro i
  rw [triangle_change (A i) hu hv]
  have ht := (A i).triangle_local (hh.vanish i) hu hv
  exact dvd_add (dvd_add (ht ..) (ht ..)) (ht ..)
end Pressure
end Quartz72
end
end

/- QuartzWideNumbers -/
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
def depth : ℕ := 76*target
theorem area_large : area 103 25 76 = 56901 := by decide +kernel
theorem area₂ : area 99 24 74 = 52075 := by decide +kernel
theorem area₃ : area 99 24 73 = 50525 := by decide +kernel
theorem area₄ : area 99 24 72 = 49000 := by decide +kernel
theorem area₅ : area 99 24 71 = 47500 := by decide +kernel
theorem depth_large : layers 103 25 depth = 14328426684 := by decide +kernel
theorem depth_small : layers 99 24 (depth-4*d₀) = 12742270250 := by decide +kernel
theorem cols_small : cols 97 24 = 2150 := by decide +kernel
end Wide
end Pressure
end Quartz72
end
end

/- QuartzWideShape -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
def plan : Scheme := ⟨103,25,fun _ => 76⟩
theorem slide {B w L x : ℕ} (h : x + d₀*B ≤ L) :
    layers B w (L-x) + cols B w*x = layers B w L := by
  rw [layers,layers,cols,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← Nat.left_distrib]
  have hu : i ≤ B := Nat.le_of_lt_succ (mem_range.mp hi)
  have hd := Nat.mul_le_mul_left d₀ hu
  exact congrArg (fun r => (min i w + 1)*r) (by omega : L-x-d₀*i+x = L-d₀*i)
theorem depth_linear {x : ℕ} (hx : x ≤ 268700) :
    layers 99 24 (depth-(4*d₀+x)) + 2156*x ≤ 12742270250 := by
  have he := slide (B := 97) (w := 24) (L := depth-4*d₀)
    (x := x) (by unfold depth target d₀;omega)
  rw [cols_small,Nat.sub_sub] at he
  rw [← depth_small]
  have cut (y : ℕ) : layers 99 24 y = layers 97 24 y +
      25*(y-d₀*98) + 25*(y-d₀*99) := by
    unfold layers
    rw [sum_range_succ,sum_range_succ]
    rfl
  rw [cut,cut (depth-4*d₀)]
  unfold depth target d₀ at *
  omega
end Wide
end Pressure
end Quartz72
end
end

/- QuartzAxisLayer -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {B w L₀ e x y H : ℕ}
theorem linear (h : d₀*B ≤ L₀) :
    layers B w L₀ + d₀*weights B w = cols B w * L₀ := by
  rw [layers,cols,weights,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (Nat.mul_le_mul_left d₀ (show i ≤ B from
    Nat.le_of_lt_succ (mem_range.mp hi))).trans h
  rw [← Nat.mul_assoc d₀, Nat.mul_comm (d₀*i),← Nat.left_distrib,Nat.sub_add_cancel hi']
theorem strip (h : d₀*B ≤ L₀) (he : e ≤ d₀) :
    layers B w (L₀-e) + cols B w*e ≤ layers B w L₀ + (w+1)*e := by
  cases B with
  | zero =>
    simp only [layers,cols,zero_add,sum_range_one,min_eq_left (Nat.zero_le _),Nat.mul_zero,
      Nat.sub_zero,Nat.one_mul]
    exact Nat.add_le_add (Nat.sub_le ..) (Nat.le_mul_of_pos_left e (Nat.succ_pos _))
  | succ B =>
    have hs := Wide.slide (w := w) (B := B) (x := e) (L := L₀)
      (by rw [Nat.mul_succ] at h; omega)
    have hb := Nat.mul_le_mul_right e (Nat.add_le_add_right (min_le_right (B+1) w) 1)
    have hl := Nat.mul_le_mul_left (min (B+1) w + 1)
      (Nat.sub_le_sub_right (Nat.sub_le L₀ e) (d₀*(B+1)))
    unfold layers cols at *
    rw [sum_range_succ _ (B+1),sum_range_succ _ (B+1),sum_range_succ _ (B+1),Nat.add_mul _ _ e]
    omega
theorem cut (hb : 4 ≤ B) (hw : 1 ≤ w) (hd : d₀*B+x ≤ L₀) (hy : y ≤ d₀)
    (hh : 4*d₀+x+y ≤ H) :
    layers (B-4) (w-1) (L₀-H) + d₀*weights (B-4) (w-1) +
        cols (B-4) (w-1)*(4*d₀+x+y) ≤ cols (B-4) (w-1)*L₀ + w*y := by
  have hh' : 4*d₀+x ≤ L₀ := by unfold d₀ at *; omega
  have hd' : d₀*(B-4) ≤ L₀-(4*d₀+x) := by
    rw [Nat.mul_sub]
    unfold d₀ at *
    omega
  have h₁ := strip (w := w-1) hd' hy
  have h₂ := linear (w := w-1) hd'
  have h₃ : layers (B-4) (w-1) (L₀-H) ≤ layers (B-4) (w-1) (L₀-(4*d₀+x)-y) := by
    rw [Nat.sub_sub]
    exact layers_mono (Nat.sub_le_sub_left hh _)
  have he : cols (B-4) (w-1)*(L₀-(4*d₀+x)) + cols (B-4) (w-1)*(4*d₀+x) =
      cols (B-4) (w-1)*L₀ := by rw [← Nat.left_distrib,Nat.sub_add_cancel hh']
  rw [Nat.sub_add_cancel hw] at h₁
  rw [Nat.mul_add _ _ y]
  omega
end Axis
end Pressure
end Quartz72
end
end
end

-- Source module RevisedSky066
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzAxisPlate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
structure Plate where
  B : ℕ
  w : ℕ
  m : ℕ
  u : ℕ
  s : ℕ
  μ : ℕ
  lo : ℕ
  hi : ℕ
  C : ℕ
  H : ℕ
  c : ℕ
  t : ℕ
  f : ℕ
  e : ℕ
  F : ℕ
  v : ℕ
  y : ℕ
  p : ℕ
namespace Plate
variable (d : Plate)
def plan (q : I → ℕ) := boost q d.B d.w d.m d.u
def depth (k : ℕ) := d.m*target + d.u*(k-d.μ)
def jet := d.B + 3*d.w
def dropped := (d.hi + d.μ)/(d.μ+1)
def total (k : ℕ) := sites*d.f + k*d.e
def small (k : ℕ) := sites*d.F + k*d.p
def Safe : Prop :=
  4 ≤ d.B ∧ d.B ≤ 200 ∧ 1 ≤ d.w ∧ 1 ≤ d.s ∧ 5 ≤ d.u ∧ d.jet ≤ 448 ∧
  d.f+d.e+d.F+d.p ≤ 10000000 ∧
  (10000+89000*(d.jet-1))*(d.s+d.w)+10000*d.dropped ≤ 10000*391970
def Match : Prop :=
  cols d.B d.w = d.C ∧ weights d.B d.w = d.H ∧
  cols (d.B-4) (d.w-1) = d.c ∧ weights (d.B-4) (d.w-1) = d.t ∧
  area d.B d.w d.m = d.f ∧ area d.B d.w (d.m+d.u) = d.f+d.e ∧
  area (d.B-4) (d.w-1) (d.m-2) = d.F ∧
  area (d.B-4) (d.w-1) (d.m-3) + d.v = d.F ∧
  area (d.B-4) (d.w-1) (d.m-4) + d.v + d.y = d.F ∧
  area (d.B-4) (d.w-1) (d.m+d.u-5) + d.v + d.y = d.F+d.p
def Budget (r a b k x δ h : ℕ) : Prop :=
  d.s*(d.total k + d₀*d.H) + r*(d.c*h + d.w*(2*δ+(d₀*d.B+x-h)) + a*d.v + b*d.y) + 1000000 ≤
  d.s*(d.C*h) + r*(d.small k + d₀*d.t + d.c*(4*d₀+x+δ))
def Valid : Prop :=
  ∀ (a b k x δ h : ℕ),
    d.lo ≤ k → k ≤ d.hi → a ≤ sites → a+k ≤ 214900+d.μ+x →
    b ≤ x+δ → a+k+2*b ≤ d₀+3*x+2*δ → x ≤ 131073+k →
    (δ = 0 ∨ x = 131073+k) → d.m*target+d.u*k ≤ h+d.u*d.μ →
    d₀*d.B ≤ h ∧ d₀*d.B+x ≤ h+d₀ ∧ d.Budget d.s a b k x δ h ∧ d.Budget (d.s-1) a b k x δ h
theorem fee_at (hm : d.Match) (i : ℕ) :
    area d.B d.w (d.m + if 5 ≤ i then d.u else 0) = d.f + if 5 ≤ i then d.e else 0 := by
  split
  · exact hm.2.2.2.2.2.1
  · simp only [Nat.add_zero,hm.2.2.2.2.1]
theorem sub_at (hm : d.Match) {i : ℕ} (hi : i ≤ 5) :
    d.F + (if 5 ≤ i then d.p else 0) ≤
      area (d.B-4) (d.w-1) (d.m + (if 5 ≤ i then d.u else 0) - i) +
      (if 3 ≤ i then d.v else 0) + (if 4 ≤ i then d.y else 0) := by
  obtain ⟨_,_,_,_,_,_,h₂,h₃,h₄,h₅⟩ := hm
  by_cases h : i ≤ 2
  · simp only [ite_eq_right (show ¬5 ≤ i by omega),
      ite_eq_right (show ¬3 ≤ i by omega),ite_eq_right (show ¬4 ≤ i by omega),
      Nat.add_zero,← h₂]
    exact Plan.area_mono (Nat.sub_le_sub_left h _)
  rcases show i = 3 ∨ i = 4 ∨ i = 5 by omega with rfl|rfl|rfl
  · simpa using h₃.ge
  · simpa using h₄.ge
  · simpa using h₅.ge
theorem max_at (hs : d.Safe) (hm : d.Match) {i : ℕ} (hi : i ≤ 5) :
    area d.B d.w (d.m + if 5 ≤ i then d.u else 0) +
      area (d.B-4) (d.w-1) (d.m + (if 5 ≤ i then d.u else 0) - i) ≤ 10000000 := by
  have hu := hs.2.2.2.2.1
  have hb := hs.2.2.2.2.2.2.1
  have hh := hm.2.2.2.2.2.2.2.2.2
  rw [d.fee_at hm]
  have hd : d.m + (if 5 ≤ i then d.u else 0) - i ≤ d.m + d.u - 5 := by
    split <;> omega
  have ht := Plan.area_mono (B := d.B-4) (w := d.w-1) hd
  exact (Nat.add_le_add (show d.f + (if 5 ≤ i then d.e else 0) ≤ d.f+d.e by split <;> omega) ht).trans (by omega)
end Plate
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisFee -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Plate
variable (d : Plate)
theorem fee (hm : d.Match) (q : I → ℕ) :
    (d.plan q).fullFee = d.total (cnt q 5) := by
  simp only [Scheme.fullFee,plan,boost,d.fee_at hm,sum_add_distrib,
    ← sum_filter,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
  rfl
theorem sum_abstract {ι : Type} [Fintype ι] (f g : ι → ℕ) {M : ℕ}
    (h : ∀ i, f i + g i ≤ M) : (∑ i, f i) + (∑ i, g i) ≤ Fintype.card ι*M := by
  rw [← sum_add_distrib]
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_const,smul_eq_mul,card_univ]
theorem sum_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = 262144) (hs : d.Safe) (hm : d.Match) {q : ι → ℕ} (hq : ∀ i, q i ≤ 5) :
    (∑ i, area d.B d.w (d.m + if 5 ≤ q i then d.u else 0)) +
    (∑ i, area (d.B-4) (d.w-1) (d.m + (if 5 ≤ q i then d.u else 0) - q i)) ≤
      262144 * 10000000 := by
  rw [← hi]
  exact sum_abstract _ _ (fun i => d.max_at hs hm (hq i))
theorem sum_bound (hs : d.Safe) (hm : d.Match) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    (d.plan q).fullFee + (d.plan q).subFee q ≤ 262144*10000000 := by
  simp only [Scheme.fullFee,Scheme.subFee,plan,boost]
  exact d.sum_generic (by rw [IRSProfile.card_index]) hs hm hq
theorem fee_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = sites) (hm : d.Match) {q : ι → ℕ}
    (hq : ∀ i, q i ≤ 5) :
    sites*d.F + (univ.filter fun i => 5 ≤ q i).card * d.p ≤
      (∑ i, area (d.B-4) (d.w-1) (d.m + (if 5 ≤ q i then d.u else 0) - q i)) +
      (univ.filter fun i => 3 ≤ q i).card * d.v +
      (univ.filter fun i => 4 ≤ q i).card * d.y := by
  have hh := sum_le_sum (s := univ) fun i _ => d.sub_at hm (hq i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ] at hh
  rw [hi] at hh
  exact hh
theorem fee_small (hm : d.Match) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    d.small (cnt q 5) ≤ (d.plan q).subFee q + cnt q 3*d.v + cnt q 4*d.y := by
  simp only [small,cnt,Scheme.subFee,plan,boost]
  exact d.fee_generic (by rw [IRSProfile.card_index]) hm hq
theorem trim {a b k H μ : ℕ} (ha : a ≤ sites) (hb : b ≤ sites)
    (hc : a+k ≤ 214900+μ+H) (hd : a+k+b+b ≤ d₀+3*H) (hf : b ≤ H) :
    ∃ x δ : ℕ, x+δ ≤ H ∧ δ ≤ d₀ ∧
      a+k ≤ 214900+μ+x ∧ b ≤ x+δ ∧ a+k+2*b ≤ d₀+3*x+2*δ ∧ x ≤ 131073+k ∧
      (δ = 0 ∨ x = 131073+k) := by
  unfold sites d₀ at *
  by_cases he : H ≤ 131073+k
  · exact ⟨H,0,by omega⟩
  · exact ⟨131073+k,b-(131073+k),by omega⟩
end Plate
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisCheck -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Plate
variable (d : Plate)
namespace Relax
theorem layer_floor (b w h : ℕ) :
    cols b w*h ≤ layers b w h + d₀*weights b w := by
  rw [layers,cols,weights,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),← Nat.left_distrib]
  exact Nat.mul_le_mul_left _ (by omega)
theorem column_exact {i h H : ℕ} (w : ℕ) (hh : d₀*i + H ≤ h) :
    (min i w + 1)*(h-H-d₀*i) + d₀*(i*(min i w + 1)) + (min i w + 1)*H =
      (min i w + 1)*h := by
  rw [← Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),← Nat.left_distrib,← Nat.left_distrib]
  congr 1
  omega
theorem column_top (b w h H : ℕ) :
    (min b w+1)*(h-H-d₀*b) + d₀*(b*(min b w+1)) + (min b w+1)*H ≤
      (min b w+1)*h + (w+1)*(d₀*b+H-h) := by
  rw [← Nat.mul_assoc d₀,Nat.mul_comm (d₀*b),← Nat.left_distrib,← Nat.left_distrib]
  have he : h-H-d₀*b + d₀*b + H = h+(d₀*b+H-h) := by omega
  rw [he,mul_add]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_right b w) _)) _
theorem layer_ceiling_one {b w h H : ℕ} (hh : d₀*b + H ≤ h+d₀) :
    layers b w (h-H) + d₀*weights b w + cols b w*H ≤
      cols b w*h + (w+1)*(d₀*b+H-h) := by
  rw [layers,cols,weights,mul_sum,sum_mul,sum_mul,
    ← sum_add_distrib,← sum_add_distrib,sum_range_succ,sum_range_succ]
  conv_rhs => rw [add_assoc]
  refine Nat.add_le_add (le_of_eq (sum_congr rfl fun i hi => column_exact w ?_))
    (column_top ..)
  have hi' := Nat.mul_le_mul_left d₀ (mem_range.mp hi)
  rw [Nat.mul_succ] at hi'
  omega
/-- A second terminal column can be short when the requested height is small.
Its exact deficit is the excess of the first deficit over one degree step. -/
theorem layer_ceiling {b w h H : ℕ} (hh : d₀*b + H ≤ h+d₀+d₀) :
    layers b w (h-H) + d₀*weights b w + cols b w*H ≤
      cols b w*h + (w+1)*((d₀*b+H-h)+(d₀*b+H-h-d₀)) := by
  cases b with
  | zero =>
    have ht := column_top 0 w h H
    have ha := Nat.zero_le ((w+1)*(d₀*0+H-h-d₀))
    simp only [layers,cols,weights,sum_range_succ,sum_range_zero,zero_add]
    linarith only [ht,ha]
  | succ b =>
    have hc : d₀*b + H ≤ h+d₀ := by
      rw [Nat.mul_succ] at hh
      omega
    have hl := layer_ceiling_one (w:=w) hc
    have ht := column_top (b+1) w h H
    have hs : d₀*(b+1)+H-h-d₀ = d₀*b+H-h := by
      rw [Nat.mul_succ]
      omega
    rw [hs]
    simp only [layers,cols,weights,sum_range_succ] at hl ⊢
    linarith only [hl,ht]
theorem layers_cut {b w h x H : ℕ} (hb : 4 ≤ b) (hw : 1 ≤ w)
    (hh : d₀*b+x ≤ h+d₀+d₀) (hx : 4*d₀+x ≤ H) :
    layers (b-4) (w-1) (h-H) + d₀*weights (b-4) (w-1) +
      cols (b-4) (w-1)*(4*d₀+x) ≤
        cols (b-4) (w-1)*h + w*((d₀*b+x-h)+(d₀*b+x-h-d₀)) := by
  have he : d₀*(b-4)+(4*d₀+x) = d₀*b+x := by
    rw [← add_assoc,Nat.mul_comm 4,← Nat.mul_add,Nat.sub_add_cancel hb]
  have hl := layer_ceiling (w := w-1) (show d₀*(b-4)+(4*d₀+x) ≤ h+d₀+d₀ by rwa [he])
  rw [Nat.sub_add_cancel hw,he] at hl
  exact (Nat.add_le_add_right (Nat.add_le_add_right
    (layers_mono (Nat.sub_le_sub_left hx _)) _) _).trans hl
end Relax
theorem interior (hs : d.Safe) (hm : d.Match)
    {q : I → ℕ} (hq : ∀ i, q i ≤ 5) {H x δ h r : ℕ}
    (hd0 : d₀*d.B ≤ h) (hd : d₀*d.B+x ≤ h+d₀) (hy : δ ≤ d₀) (hh : 4*d₀+x+δ ≤ H)
    (hb : d.Budget r (cnt q 3) (cnt q 4) (cnt q 5) x δ h) :
    d.s*(d.plan q).fullFee + r*layers (d.B-4) (d.w-1) (h-H) + 1000000 ≤
    d.s*layers d.B d.w h + r*(d.plan q).subFee q := by
  have hcut := Relax.layers_cut hs.1 hs.2.2.1
    (show d₀*d.B+(x+δ) ≤ h+d₀+d₀ by omega) (show 4*d₀+(x+δ) ≤ H by omega)
  have hoff : (d₀*d.B+(x+δ)-h)+(d₀*d.B+(x+δ)-h-d₀) ≤ 2*δ+(d₀*d.B+x-h) := by omega
  have hc := hcut.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d.w hoff) _)
  rw [← Nat.add_assoc (4*d₀) x δ] at hc
  rw [hm.2.2.1,hm.2.2.2.1] at hc
  have hl := linear (w := d.w) hd0
  rw [hm.1,hm.2.1] at hl
  have hm' := d.fee_small hm hq
  rw [d.fee hm]
  unfold Budget at hb
  linarith only [hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
    congrArg (d.s * ·) hl]
theorem combine {s E e L M F G B : ℕ} (hs : 1 ≤ s) (hE : 2130706434 ≤ E)
    (he : e ≤ E) (hb : B ≤ 200) (hf : F+G ≤ 262144*10000000)
    (h₀ : s*F + s*M + 1000000 ≤ s*L + s*G)
    (h₁ : s*F + (s-1)*M + 1000000 ≤ s*L + (s-1)*G) :
    (s*E-e)*M + (s*E+B)*F < s*E*L + (s*E-e-B)*G := by
  have h₂ : e ≤ s*E := he.trans (Nat.le_mul_of_pos_left E hs)
  have h₃ : (s*E-e)*G ≤ (s*E-e-B)*G + B*G := by
    rw [Nat.sub_mul (s*E-e) B G]
    omega
  have h₄ : B*(F+G) < 1000000*E :=
    (Nat.mul_le_mul hb hf).trans_lt (by omega)
  have h₅ := Nat.mul_le_mul_left (E-e) h₀
  have h₆ := Nat.mul_le_mul_left e h₁
  zify [hs,h₂,he] at h₅ h₆ h₃ h₄ ⊢
  linarith only [h₃,h₄,h₅,h₆]
theorem rate {E n s w m D R : ℕ} (hE : 2130706434 ≤ E) (hn : n ≤ 448)
    (hc : (10000+89000*(n-1))*(s+w)+10000*m ≤ 10000*391970)
    (hd : D ≤ m*E)
    (hr : 10000*R ≤ 10000*n + 10000*(s*E+w*E+n) + 89000*(n-1)*(s*E+w*E+n)) :
    D+R ≤ 391972*E := by
  have hl := Nat.mul_le_mul_right E hc
  have hx := Nat.mul_le_mul
    (show 10000+89000*(n-1) ≤ 10000+89000*450 by omega) hn
  linarith only [hl,hr,hx,hn,hd,hE]
theorem rebate (a b : ℕ) : a ≤ a-b+b := by omega
theorem budget {q : I → ℕ} {E e H : ℕ} (hs : d.Safe) (hm : d.Match) (hv : d.Valid)
    (hq : ∀ i, q i ≤ 5) (hl : d.lo ≤ cnt q 5) (hh : cnt q 5 ≤ d.hi)
    (hE : 2130706434 ≤ E) (he : e ≤ E) (hH : 4*d₀ ≤ H)
    (hc : cnt q 3+cnt q 5 ≤ 214900+d.μ+(H-4*d₀))
    (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(H-4*d₀))
    (hb : cnt q 4 ≤ H-4*d₀) :
    let h := d.depth (cnt q 5)
    (d.s*E-e)*layers (d.B-4) (d.w-1) (h-H) + (d.s*E+d.B)*(d.plan q).fullFee <
      d.s*E*layers d.B d.w h + (d.s*E-e-d.B)*(d.plan q).subFee q := by
  obtain ⟨x,δ,hx,hδ,hh₁,hh₂,hh₃,hh₄,hh₅⟩ := trim (cnt_le ..) (cnt_le ..) hc ha hb
  have hh' : 4*d₀+x+δ ≤ H := by omega
  have he' : d.m*target+d.u*cnt q 5 ≤ d.depth (cnt q 5)+d.u*d.μ := by
    unfold depth
    rw [Nat.mul_sub,Nat.add_assoc]
    exact Nat.add_le_add_left (rebate _ _) _
  obtain ⟨hd0,hd,h₁,h₂⟩ := hv _ _ _ _ _ _ hl hh (cnt_le ..) hh₁ hh₂ hh₃ hh₄ hh₅ he'
  exact combine hs.2.2.2.1 hE he hs.2.1 (d.sum_bound hs hm hq)
    (d.interior hs hm hq hd0 hd hδ hh' h₁) (d.interior hs hm hq hd0 hd hδ hh' h₂)
end Plate
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Plate
variable (d : Plate) {A : I → Frame} {P : Panel} {q : I → ℕ}
  {f : K → Polynomial L} {Γ : Finset K} {E : ℕ}
theorem gap {k : ℕ} (hk : k ≤ d.hi) : k ≤ (d.μ+1)*d.dropped := by
  have hh := Nat.div_add_mod (d.hi + d.μ) (d.μ+1)
  have ht : (d.hi+d.μ) % (d.μ+1) < d.μ+1 := Nat.mod_lt (d.hi+d.μ) (Nat.succ_pos d.μ)
  unfold dropped
  omega
theorem discard (hh : Exact A P q) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (he : degreeOf 3 P + 4 ≤ E)
    (hf : Solves f Γ P) (hk : cnt q 5 ≤ d.hi) :
    (bad₄ d.μ A q f Γ).card ≤ d.dropped*E := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d.μ)
  rw [← Nat.mul_assoc]
  exact (bad₄_price hh hi hu hv he hf).trans (Nat.mul_le_mul_right E (d.gap hk))
theorem simple (hs : d.Safe) {D : ℕ} (hd : D ≤ d.dropped*E) (hE : 2130706434 ≤ E)
    (hg : GridData A f Γ) (hn : P ≠ 0) (hv : degreeOf 1 P = 0)
    (hu : jdeg P ≤ 2) (he : degreeOf 3 P ≤ E) (hf : Solves f Γ P) :
    D + Γ.card ≤ 391972*E := by
  refine rate hE hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hd ?_
  have hn' : 2 ≤ d.jet := by
    have := hs.1
    unfold jet
    omega
  have hw : E ≤ d.s*E + d.w*E :=
    (Nat.le_mul_of_pos_left _ hs.2.2.2.1).trans (Nat.le_add_right ..)
  have hc := hg.values (Subset.refl _) hn hv ((degree0 _).trans hu) he
    (by decide) (by decide) hf
  exact hc.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hn')
    (Nat.mul_le_mul_left _ (Nat.add_le_add hw hn'))) (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hn' _)) (Nat.add_le_add hw hn')))
theorem retained (hs : d.Safe) (hm : d.Match) (hv' : d.Valid)
    (hq : ∀ i, q i ≤ 5) (hl : d.lo ≤ cnt q 5) (hk : cnt q 5 ≤ d.hi)
    (hE : 2130706434 ≤ E) (he : degreeOf 3 P + 4 ≤ E)
    (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (hf : Solves f Γ P) (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(ht P-4*d₀))
    (ht : ∀ z ∈ Γ, lost₄ A (f z) (label z) q ≤ d.μ)
    {D : ℕ} (hd : D ≤ d.dropped*E) :
    D + Γ.card ≤ 391972*E := by
  have hs' : degreeOf 3 (tip P) ≤ E :=
    (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega)))
  by_cases h₁ : Solves f Γ (crown P)
  · exact d.simple hs hd hE hg (crown_ne hb)
      (Nat.eq_zero_of_le_zero ((degree1 _).trans (crown_fixed hu.le).le))
      ((crown_fixed hu.le).le.trans (by decide)) ((degreeOf_pderiv_le ..).trans hs') h₁
  by_cases h₂ : Solves f Γ (tip P)
  · have hn : tip P ≠ 0 := fun hz => crown_ne hb (by rw [crown,hz,map_zero])
    exact d.simple hs hd hE hg hn (tip_low hv.le)
      ((tip_deg P).trans (by omega)) hs' h₂
  unfold Solves at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨z,hz,h₁⟩ := h₁
  obtain ⟨y,hy,h₂⟩ := h₂
  have hc := tip_cap₅ hh hg.injective (hg.degree y hy) h₂ hv.le (hg.hits y hy) (ht y hy)
  have hl' := crown_cap hh hg.injective (hg.degree z hz) h₁ hu.le hv.le
  have hm' := d.budget hs hm hv' hq hl hk hE (show degreeOf 3 P ≤ E by omega)
    (quartic_ht hu) hc ha hl'
  apply rate hE hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hd
  exact hg.reach hi hu hv hh hf (by omega : degreeOf 3 P ≤ E)
    (p := d.plan q) ⟨hs.1,hs.2.2.1⟩ hs.2.2.2.2.2.1
    (fun z hz => gain_floor (hg.hits z hz) (ht z hz) d.B d.w d.m d.u) hm'
theorem price (hs : d.Safe) (hm : d.Match) (hv' : d.Valid)
    (hq : ∀ i, q i ≤ 5) (hl : d.lo ≤ cnt q 5) (hk : cnt q 5 ≤ d.hi)
    (hE : 2130706434 ≤ E) (he : degreeOf 3 P + 4 ≤ E)
    (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (hf : Solves f Γ P) (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(ht P-4*d₀)) :
    Γ.card ≤ 391972*E := by
  let Δ := Γ.filter fun z => ¬d.μ < lost₄ A (f z) (label z) q
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have ht : ∀ z ∈ Δ, lost₄ A (f z) (label z) q ≤ d.μ :=
    fun _ hz => le_of_not_gt (mem_filter.mp hz).2
  have hc := d.retained hs hm hv' hq hl hk hE he (hg.mono hΔ) hh hi hu hv hb
    (fun z hz => hf z (hΔ hz)) ha ht (d.discard hh hi hu.le hv he hf hk)
  have hsize : (bad₄ d.μ A q f Γ).card + Δ.card = Γ.card := card_filter_add_card_filter_not _
  exact hsize ▸ hc
end Plate
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisNumOne -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelOne : Plate := ⟨119,34,88,60,166,1,0,325,3605,243355,3383,220796,98382,191825,91470,2359,2327,176211⟩
theorem panelOne_safe : panelOne.Safe := by unfold Plate.Safe; decide +kernel
theorem panelOne_match : panelOne.Match := by unfold Plate.Match; decide +kernel
theorem panelOne_valid : panelOne.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelOne]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
def panelMiddle : Plate := ⟨118,33,87,212,170,0,325,1350,3485,232730,3267,210859,93873,715412,87172,2275,2243,666985⟩
theorem panelMiddle_safe : panelMiddle.Safe := by unfold Plate.Safe; decide +kernel
theorem panelMiddle_match : panelMiddle.Match := by unfold Plate.Match; decide +kernel
theorem panelMiddle_valid : panelMiddle.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelMiddle]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisNumTwo -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelTwo : Plate := ⟨92,27,67,200,191,0,1350,6500,2226,116508,2052,102807,45387,432447,41298,1402,1376,396297⟩
theorem panelTwo_safe : panelTwo.Safe := by unfold Plate.Safe; decide +kernel
theorem panelTwo_match : panelTwo.Match := by unfold Plate.Match; decide +kernel
theorem panelTwo_valid : panelTwo.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelTwo]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisNumThree -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelThree : Plate := ⟨117,29,81,196,157,4,6500,18500,3105,203030,2900,183135,72950,584105,67280,1885,1856,542126⟩
theorem panelThree_safe : panelThree.Safe := by unfold Plate.Safe; decide +kernel
theorem panelThree_match : panelThree.Match := by unfold Plate.Match; decide +kernel
theorem panelThree_valid : panelThree.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelThree]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisNumFour -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelFour : Plate := ⟨147,34,93,168,117,6,18500,47000,4585,374185,4335,344080,111335,711165,103802,2533,2499,666910⟩
theorem panelFour_safe : panelFour.Safe := by unfold Plate.Safe; decide +kernel
theorem panelFour_match : panelFour.Match := by unfold Plate.Match; decide +kernel
theorem panelFour_valid : panelFour.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelFour]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisNumFive -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelFive : Plate := ⟨75,19,44,54,240,6,47000,262144,1330,55860,1197,47595,13910,60570,12084,627,608,52877⟩
theorem panelFive_safe : panelFive.Safe := by unfold Plate.Safe; decide +kernel
theorem panelFive_match : panelFive.Match := by unfold Plate.Match; decide +kernel
theorem panelFive_valid : panelFive.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelFive]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz72
end
end


/- QuartzAxisFinish -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
theorem choose {k : ℕ} (hk : k ≤ sites) :
    ∃ d : Plate, d.Safe ∧ d.Match ∧ d.Valid ∧ d.lo ≤ k ∧ k ≤ d.hi := by
  by_cases hp : k ≤ 325
  · exact ⟨panelOne,panelOne_safe,panelOne_match,panelOne_valid,
    (show 0 ≤ k by omega),hp⟩
  by_cases h0 : k ≤ 1350
  · exact ⟨panelMiddle,panelMiddle_safe,panelMiddle_match,panelMiddle_valid,
    (show 325 ≤ k by omega),h0⟩
  by_cases h1 : k ≤ 6500
  · exact ⟨panelTwo,panelTwo_safe,panelTwo_match,panelTwo_valid,
    (show 1350 ≤ k by omega),h1⟩
  by_cases h2 : k ≤ 18500
  · exact ⟨panelThree,panelThree_safe,panelThree_match,panelThree_valid,
    (show 6500 ≤ k by omega),h2⟩
  by_cases h3 : k ≤ 47000
  · exact ⟨panelFour,panelFour_safe,panelFour_match,panelFour_valid,
    (show 18500 ≤ k by omega),h3⟩
  exact ⟨panelFive,panelFive_safe,panelFive_match,panelFive_valid,
    (show 47000 ≤ k by omega),hk⟩
end Axis
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
  {Γ : Finset K} {E : ℕ}
theorem GridData.ordered (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hf : Solves f Γ P) (hq : ∀ i, q i ≤ 5) (hh : Exact A P q)
    (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(ht P-4*d₀)) :
    Γ.card ≤ 391972*E := by
  obtain ⟨d,hs,hm,hy,hl,hk⟩ := Axis.choose (cnt_le q 5)
  exact d.price hs hm hy hq hl hk hE he hg hh hi hu hv hb hf ha
theorem GridData.nonaffine (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hf : Solves f Γ P) {a b c : L} (hn : triangle P a b c ≠ 0) :
    Γ.card ≤ 391972*E := by
  obtain ⟨q,hq,hh⟩ := exists_profile₄ A hi hu.le hv
  exact hg.ordered hi hu hv hb he hE hf hq hh (triangle_bound hh hg.injective hu.le hv.le hn)
end Pressure
end Quartz72
end
end

/- QuartzAxisSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
abbrev Spot (e : ℕ) := Fin 7 × Fin (e+1)
variable {e : ℕ}
section Algebra
variable {R : Type} [CommRing R]
def jets (u v : R) : Fin 7 → R := ![1,u,u^2,v,u*v,u^3,u^4]
def entry (e : ℕ) (u v z : R) (i : Spot e) := z^(i.2 : ℕ) * jets u v i.1
def coef (P : Spot e → R) (z : R) (i : Fin 7) := ∑ k : Fin (e+1), P (i,k) * z^(k:ℕ)
def value7 (P : Spot e → R) (u v z : R) :=
  coef P z 0 + coef P z 1 * u + coef P z 2 * u^2 + coef P z 3 * v + coef P z 4 * (u*v) + coef P z 5 * u^3 + coef P z 6 * u^4
theorem entry_eq (P : Spot e → R) (u v z : R) :
    ∑ i, P i * entry e u v z i = value7 P u v z := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 7) :
      (∑ k, P (i,k) * entry e u v z (i,k)) = coef P z i * jets u v i := by
    simp only [entry,coef,sum_mul,mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_six]
  change coef P z 0 * 1 + _ + _ + _ + _ + _ + _ = _
  rw [mul_one]
  rfl
theorem entry_map {S : Type} [CommRing S] (j : R →+* S) (u v z : R) (i : Spot e) :
    j (entry e u v z i) = entry e (j u) (j v) (j z) i := by
  have h (a : Fin 7) : j (jets u v a) = jets (j u) (j v) a := by
    fin_cases a <;> simp [jets]
  rw [entry,entry,map_mul,map_pow,h]
def center (P : Spot e → R) (y : R) (i : Spot e) :=
  ![P (0,i.2) + P (1,i.2)*y + P (2,i.2)*y^2 + P (5,i.2)*y^3 + P (6,i.2)*y^4,
    P (1,i.2) + 2*P (2,i.2)*y + 3*P (5,i.2)*y^2 + 4*P (6,i.2)*y^3, P (2,i.2) + 3*P (5,i.2)*y + 6*P (6,i.2)*y^2,
    P (3,i.2) + P (4,i.2)*y,P (4,i.2),P (5,i.2)+4*P (6,i.2)*y,P (6,i.2)] i.1
theorem center_ne {P : Spot e → R} (hn : P ≠ 0) (y : R) : center P y ≠ 0 := by
  intro hz
  apply hn
  funext i
  obtain ⟨a,k⟩ := i
  have h₆ : P (6,k) = 0 := congrFun hz (6,k)
  have h₅ : P (5,k) + 4*P (6,k)*y = 0 := congrFun hz (5,k)
  simp only [h₆,mul_zero,zero_mul,add_zero] at h₅
  have h₂ : P (2,k) + 3*P (5,k)*y + 6*P (6,k)*y^2 = 0 := congrFun hz (2,k)
  simp only [h₅,h₆,mul_zero,zero_mul,add_zero] at h₂
  have h₄ : P (4,k) = 0 := congrFun hz (4,k)
  have h₁ : P (1,k) + 2*P (2,k)*y + 3*P (5,k)*y^2 + 4*P (6,k)*y^3 = 0 := congrFun hz (1,k)
  have h₃ : P (3,k) + P (4,k)*y = 0 := congrFun hz (3,k)
  simp only [h₂,h₄,h₅,h₆,mul_zero,zero_mul,add_zero] at h₁ h₃
  have h₀ : P (0,k) + P (1,k)*y + P (2,k)*y^2 + P (5,k)*y^3 + P (6,k)*y^4 = 0 := congrFun hz (0,k)
  simp only [h₁,h₂,h₅,h₆,zero_mul,add_zero] at h₀
  fin_cases a
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
theorem center_eq (P : Spot e → R) (y u v z : R) :
    value7 (center P y) (u-y) v z = value7 P u v z := by
  have h₀ : coef (center P y) z 0 = coef P z 0 + coef P z 1*y + coef P z 2*y^2 + coef P z 5*y^3 + coef P z 6*y^4 := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (0,i) + P (1,i)*y + P (2,i)*y^2 + P (5,i)*y^3 + P (6,i)*y^4) * z^(i:ℕ) = _
    ring
  have h₁ : coef (center P y) z 1 = coef P z 1 + 2*coef P z 2*y + 3*coef P z 5*y^2 + 4*coef P z 6*y^3 := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (1,i) + 2*P (2,i)*y + 3*P (5,i)*y^2 + 4*P (6,i)*y^3) * z^(i:ℕ) = _
    ring
  have h₃ : coef (center P y) z 3 = coef P z 3 + coef P z 4*y := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (3,i) + P (4,i)*y) * z^(i:ℕ) = _
    ring
  have h₂ : coef (center P y) z 2 = coef P z 2 + 3*coef P z 5*y + 6*coef P z 6*y^2 := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (2,i) + 3*P (5,i)*y + 6*P (6,i)*y^2) * z^(i:ℕ) = _
    ring
  have h₅ : coef (center P y) z 5 = coef P z 5 + 4*coef P z 6*y := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (5,i) + 4*P (6,i)*y) * z^(i:ℕ) = _
    ring
  have h₆ : coef (center P y) z 6 = coef P z 6 := rfl
  have h₄ : coef (center P y) z 4 = coef P z 4 := rfl
  rw [value7,value7,h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  ring
end Algebra
theorem produce_primitive {κ : Type} (x y : L)
    (f : κ → Polynomial L) (a : κ → L) (P : Spot e → XField)
    (hn : P ≠ 0) (h : ∀ z, value7 P
      (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0) :
    ∃ Q : Spot e → Polynomial L, (∃ i, (Q i).eval x ≠ 0) ∧
    ∀ z, value7 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0 := by
  let M (z : κ) := entry e (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z))
  let P' := center P (RatFunc.C y)
  have hv (z : κ) : ∑ j, P' j * algebraMap (Polynomial L) XField (M z j) = 0 := by
    simp only [M,P',entry_map,map_sub,RatFunc.algebraMap_C]
    rw [entry_eq,center_eq]
    exact h z
  obtain ⟨Q,hQ,hw⟩ := normalize M x P' (center_ne hn _) hv
  refine ⟨Q,hQ,fun z => ?_⟩
  rw [← entry_eq]
  exact hw z
end Seven
end Sheet
end Quartz72
end
end

/- QuartzCastSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
def jetsPair : Fin 7 → ℕ × ℕ := ![(0,0),(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)]
def jetsSmall : Finset (ℕ × ℕ) := {(0,0),(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)}
variable {e : ℕ} {H : Law}
theorem jetsSmall_index (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) :
    ∀ d ∈ H.support, jetIndex d ∈ jetsSmall := by
  intro d hd
  have h₀ := (jet_index hd).trans hx
  have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv
  have ht : d 1 = 1 → d 0 ≤ 1 := by
    intro he
    let m := d - Finsupp.single 1 1
    have hh : m + Finsupp.single 1 1 = d := by
      ext j
      by_cases hj : j = 1
      · subst j
        simp [m,he]
      · simp [m,hj]
    have hₘ : m ∈ (pderiv 1 H).support := by
      rw [MvPolynomial.mem_support_iff,coeff_pderiv,hh]
      simpa [m,he] using MvPolynomial.mem_support_iff.mp hd
    have hk := (le_degreeOf_of_mem_support 0 hₘ).trans hl
    simpa [m] using hk
  simp only [jetsSmall,jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
theorem jetsSmall_exists (d : ℕ × ℕ) (hd : d ∈ jetsSmall) : ∃ i : Fin 7, jetsPair i = d := by
  simp only [jetsSmall,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
def entries (e : ℕ) (H : Law) (j : Spot e) :=
  (slice H (jetsPair j.1).1 (jetsPair j.1).2).coeff j.2
theorem entries_ne (hn : H ≠ 0) (hm : degreeOf 2 H < p) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hl hv d hd)
  have hh := slice_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem entries_coef (he : seedDegree H ≤ e) (i : Fin 7) (z : K) :
    coef (entries e H) (seed z) i = atom H (jetsPair i).1 (jetsPair i).2 z := by
  rw [atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((slice_degree ..).trans he)),
    ← Fin.sum_univ_eq_sum_range]
  rfl
theorem entries_eval (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1)
    (u v : XField) (z : K) : value7 (entries e H) u v (seed z) =
    eval ![u,v,seed z,seed (σ z)] H := by
  rw [value7,eval_slices _ (jetsSmall_index hx hl hv)]
  simp only [entries_coef he,jetsSmall,sum_insert (by decide : (0,0) ∉
    ({(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,0) ∉ ({(2,0),(0,1),(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (2,0) ∉ ({(0,1),(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (0,1) ∉ ({(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,1) ∉ ({(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (3,0) ∉ ({(4,0)} : Finset (ℕ × ℕ))),sum_singleton]
  change atom H 0 0 z + atom H 1 0 z * u + atom H 2 0 z * u^2 +
    atom H 0 1 z * v + atom H 1 1 z * (u*v) + atom H 3 0 z * u^3 + atom H 4 0 z * u^4 = _
  unfold atom
  ring
theorem entries_apply (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1)
    {g : Decoders} {z : K} (hz : eval (point g z) H = 0) :
    value7 (entries e H) (algebraMap (Polynomial L) XField (liftPoly (g z)))
      (algebraMap (Polynomial L) XField (liftPoly (g z)).derivative)
      (RatFunc.C (algebraMap K L z)) = 0 := by
  change value7 (entries e H) _ _ (seed z) = 0
  have hh : (liftPoly (g z)).derivative = liftPoly (g z).derivative := Polynomial.derivative_map ..
  rw [entries_eval he hx hl hv,hh]
  exact hz
end Seven
end Sheet
end Quartz72
end
end

/- QuartzRelay -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
structure Relay (e : ℕ) where
  base : Station 2 3 e
  pair : Wall
  nz : pair.coeff 0 ≠ 0
  band : Band 0 5 (2*e) pair
namespace Relay
variable (A : Relay e)
def covers (f : Polynomial L) (z : L) : Prop :=
  A.base.covers f z ∧ (A.base.slope = false → f.eval A.base.x ≠ A.base.y →
    Polynomial.X^2 ∣ pour (Polynomial.taylor A.base.x f) z A.pair)
def charge (m v j : ℕ) := if A.base.slope then 2*(m-j)
  else m+v-j + 3*((v-j)%2) + 5*((v-j)/2)
def block (m v j : ℕ) : Wall :=
  if A.base.slope then Polynomial.C (A.base.G ^ (m-j))
  else Polynomial.C (offset A.base.y) ^ (m+v-j) *
    Polynomial.C A.base.G ^ ((v-j)%2) * A.pair ^ ((v-j)/2)
theorem block_ne (m v j : ℕ) : (A.block m v j).coeff 0 ≠ 0 := by
  unfold block
  split
  · rw [Polynomial.coeff_C_zero]; exact pow_ne_zero _ A.base.nz
  · simp only [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_C]
    have hb : A.pair.eval 0 ≠ 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact A.nz
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (offset_ne A.base.y))
      (pow_ne_zero _ A.base.nz)) (pow_ne_zero _ hb)
theorem block_band (m v j : ℕ) :
    Band 0 (A.charge m v j) (A.base.power m v j * e) (A.block m v j) := by
  have hd := A.base.dx
  unfold charge block Station.power
  split
  · rename_i ht
    rw [ite_eq_left ht] at hd
    exact Band.C ((degreeOf_pow_le ..).trans
      ((Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_comm _ _)))
      ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.base.dz))
  · rename_i ht
    rw [ite_eq_right ht] at hd
    have hb := (((Band.C (s := 0) (offset_deg₀ A.base.y) (offset_deg₁ A.base.y)).pow
      (m+v-j)).mul ((Band.C hd A.base.dz).pow ((v-j)%2))).mul (A.band.pow ((v-j)/2))
    refine hb.mono (by omega) ?_
    have he := Nat.mod_add_div (v-j) 2
    rw [zero_mul,zero_add, Nat.mul_comm 2 e, Nat.mul_assoc, ← Nat.left_distrib, he, Nat.mul_comm]
def clause (B C D h m v j : ℕ) : Clause (Series B C D h) where
  width := A.base.width B j
  height := C+1
  cols := A.base.width B j - A.charge m v j
  rows := C+1 - A.base.power m v j*e
  factor := (A.block m v j).coeff 0
  ne := A.block_ne m v j
  horizontal := by have := (A.block_band m v j 0).1; omega
  vertical := by have := (A.block_band m v j 0).2; omega
  lhs := row A.base.x A.base.base j
  shape := (A.base.clause B C D h m v j).shape
def bill (B C D h m v : ℕ) :=
  ∑ j : Fin (A.base.orders m v), (A.clause B C D h m v j).cost
end Relay
end Sheet
end Quartz72
end
end

/- QuartzTranslated -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Seven
variable {b : ℕ}
def translated (P : Mat b e) (y : L) : Row :=
  ∑ ij : Fin (b+1) × Fin (e+1),
    MvPolynomial.C (P ij.1 ij.2) * offset y ^ (ij.1:ℕ) * MvPolynomial.X 1 ^ (ij.2:ℕ)
theorem translated_degree (P : Mat b e) (y : L) :
    degreeOf 0 (translated P y) ≤ b ∧ degreeOf 1 (translated P y) ≤ e := by
  have ht (j : Fin 2) (i : Fin (b+1)) (k : Fin (e+1)) :
      degreeOf j (MvPolynomial.C (P i k) * offset y ^ (i:ℕ) * MvPolynomial.X 1 ^ (k:ℕ)) ≤
        (i:ℕ)*degreeOf j (offset y) + (k:ℕ)*degreeOf j (MvPolynomial.X 1 : Row) := by
    refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
    refine (degreeOf_mul_le ..).trans ?_
    rw [degreeOf_C,zero_add]
    exact degreeOf_pow_le ..
  constructor
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
    rintro ⟨i,k⟩ _
    refine (ht 0 i k).trans ?_
    rw [degreeOf_X_of_ne (by decide),mul_zero,add_zero]
    exact (Nat.mul_le_mul_left _ (offset_deg₀ y)).trans
      (by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt)
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
    rintro ⟨i,k⟩ _
    refine (ht 1 i k).trans ?_
    rw [Nat.eq_zero_of_le_zero (offset_deg₁ y),mul_zero,zero_add,degreeOf_X_self,mul_one]
    exact Nat.le_of_lt_succ k.isLt
theorem translated_ne {P : Mat b e} (hp : P ≠ 0) (y : L) : translated P y ≠ 0 := by
  let T : Row →ₐ[L] Row := bind₁ ![MvPolynomial.X 0 + MvPolynomial.C y, MvPolynomial.X 1]
  have he : T (translated P y) = poly P := by
    have ho : T (offset y) = MvPolynomial.X 0 := by
      simp [T,offset]
    have hx : T (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [T]
    have hc (a : L) : T (MvPolynomial.C a) = MvPolynomial.C a := bind₁_C_right ..
    rw [translated,poly,map_sum]
    refine sum_congr rfl fun ij _ => ?_
    rw [map_mul,map_mul,hc,map_pow,ho,map_pow,hx,C_mul_X_pow_eq_monomial,
      X_pow_eq_monomial,monomial_mul_monomial,mul_one]
    have eq : Finsupp.single (0 : Fin 2) (ij.1:ℕ) + Finsupp.single 1 (ij.2:ℕ) =
        powers ((ij.1:ℕ),(ij.2:ℕ)) := by
      ext i
      fin_cases i <;> simp
    rw [eq]
  intro hz
  rw [hz,map_zero] at he
  exact poly_ne hp he.symm
theorem translated_fall (P : Mat b e) (y z : L) (u : Polynomial L) :
    fall u z (translated P y) = ∑ i : Fin (b+1),
      Polynomial.C (atZ (P i) z) * (u - Polynomial.C y)^(i:ℕ) := by
  have ho : fall u z (offset y) = u - Polynomial.C y := by
    rw [offset,map_sub,fall,eval₂Hom_X',eval₂Hom_C]
    rfl
  have hx : fall u z (MvPolynomial.X 1) = Polynomial.C z := by
    rw [fall,eval₂Hom_X']
    rfl
  have hc (a : L) : fall u z (MvPolynomial.C a) = Polynomial.C a := eval₂Hom_C ..
  rw [translated,map_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [atZ,map_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul,hc,map_pow,ho,map_pow,hx,map_mul,map_pow,mul_right_comm]
theorem translated_eval (P : Mat b e) (y z u : L) :
    eval ![u,z] (translated P y) = form P (u-y) z := by
  rw [translated,map_sum,Fintype.sum_prod_type,form]
  refine sum_congr rfl fun i _ => ?_
  rw [atZ,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul,map_pow,offset,map_sub,eval_X,eval_C]
  exact mul_right_comm _ _ _
end Seven
end Sheet
end Quartz72
end
end

/- QuartzLocalSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
variable {e : ℕ}
def sp (Q : Spot e → Polynomial L) (x : L) (i : Fin 7) : Vec e :=
  fun k => (Q (i,k)).eval x
def spD (Q : Spot e → Polynomial L) (x : L) (i : Fin 7) : Vec e :=
  fun k => (Q (i,k)).derivative.eval x
theorem coef_sp (Q : Spot e → Polynomial L) (x z : L) (i : Fin 7) :
    (coef Q (Polynomial.C z) i).eval x = atZ (sp Q x i) z := by
  rw [coef,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem coef_spD (Q : Spot e → Polynomial L) (x z : L) (i : Fin 7) :
    (coef Q (Polynomial.C z) i).derivative.eval x = atZ (spD Q x i) z := by
  rw [coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
    Polynomial.eval_mul,Polynomial.eval_C]
  rfl
variable {Q : Spot e → Polynomial L} {f : Polynomial L} {x y z : L}
theorem hit₀ (hh : f.eval x = y)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z = 0 := by
  have ha : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  rw [form2,atZ_zero,zero_mul,add_zero]
  simpa only [value7,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),
    coef_sp] using ha
theorem hit₁ (hh : f.eval x = y) (hd : sp Q x 3 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] (f.derivative.eval x) z = 0 := by
  have ha : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x = 0 := by
    rw [he,map_zero,Polynomial.eval_zero]
  rw [form2,atZ_add]
  simp only [value7,show ∀ a : Polynomial L, a^4 = a^3 * a from fun a => pow_succ a 3,
    show ∀ a : Polynomial L, a^3 = a^2 * a from fun a => pow_succ a 2,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
    hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,coef_spD,coef_sp,hd,atZ_zero] at ha
  linear_combination ha
def core (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (sp Q x 1) z + atZ (sp Q x 2) z*u + atZ (sp Q x 5) z*u^2 + atZ (sp Q x 6) z*u^3
def tangentCore (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (sp Q x 2) z + 2*atZ (sp Q x 5) z*u + 3*atZ (sp Q x 6) z*u^2
def drift (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (spD Q x 1) z + atZ (spD Q x 2) z*u + atZ (spD Q x 5) z*u^2 + atZ (spD Q x 6) z*u^3
def incl (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (spD Q x 3) z + atZ (spD Q x 4) z*u
theorem miss₀ (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0) (hd : sp Q x 3 = 0)
    (hr : sp Q x 4 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    core Q x z (f.eval x-y) = 0 := by
  have hv : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  simp only [value7,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,coef_sp,ha,hd,hr,atZ_zero,zero_mul,zero_add,add_zero] at hv
  apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
  rw [mul_zero]
  unfold core
  linear_combination hv
theorem miss₁ (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0) (hd : sp Q x 3 = 0)
    (hr : sp Q x 4 = 0) (ha' : spD Q x 0 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    (incl Q x z (f.eval x-y) + (f.eval x-y) * tangentCore Q x z (f.eval x-y)) *
      f.derivative.eval x + (f.eval x-y)*drift Q x z (f.eval x-y) = 0 := by
  have h₀ := miss₀ hh ha hd hr he
  have h₁ : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x = 0 := by
    rw [he,map_zero,Polynomial.eval_zero]
  simp only [value7,show ∀ a : Polynomial L, a^4 = a^3 * a from fun a => pow_succ a 3,
    show ∀ a : Polynomial L, a^3 = a^2 * a from fun a => pow_succ a 2,pow_two,map_add,
    Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,sub_zero,mul_zero,
    zero_mul,add_zero,zero_add,coef_spD,coef_sp,ha',hd,hr,atZ_zero] at h₁
  unfold core at h₀
  unfold incl tangentCore drift
  linear_combination h₁ - f.derivative.eval x * h₀
end Seven
end Sheet
end Quartz72
end
end

/- QuartzDim -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Seven
variable (Q : Spot e → Polynomial L) (x y z : L)
def residual : Mat 3 e := ![sp Q x 1,sp Q x 2,sp Q x 5,sp Q x 6]
def reduced : Mat 2 e := ![sp Q x 2,sp Q x 5,sp Q x 6]
def trim : Mat 2 e :=
  ![0 - (3:L) • sp Q x 1,0 - (2:L) • sp Q x 2,0 - sp Q x 5]
def direction : Mat 2 e :=
  ![spD Q x 3 - (3:L) • sp Q x 1,spD Q x 4 - (2:L) • sp Q x 2,0 - sp Q x 5]
def increment : Mat 3 e := ![spD Q x 1,spD Q x 2,spD Q x 5,spD Q x 6]
theorem form3 (a b c d : Vec e) (u : L) :
    form (b := 3) ![a,b,c,d] u z = atZ a z + atZ b z*u + atZ c z*u^2 + atZ d z*u^3 := by
  rw [form,Fin.sum_univ_four]
  change atZ a z * u^0 + atZ b z*u^1 + atZ c z*u^2 + atZ d z*u^3 = _
  rw [pow_zero,mul_one,pow_one]
theorem residual_form (u : L) : form (residual Q x) u z = core Q x z u :=
  form3 z _ _ _ _ _
theorem increment_form (u : L) : form (increment Q x) u z = drift Q x z u :=
  form3 z _ _ _ _ _
theorem direction_form (u : L) :
    form (direction Q x) u z = incl Q x z u + u*tangentCore Q x z u - 3*core Q x z u := by
  rw [direction,form2,atZ_sub,atZ_sub,atZ_sub,atZ_zero,atZ_smul,atZ_smul]
  unfold incl tangentCore core
  ring
theorem trim_form (u : L) :
    form (trim Q x) u z = u*tangentCore Q x z u - 3*core Q x z u := by
  rw [trim,form2,atZ_sub,atZ_sub,atZ_sub,atZ_zero,atZ_smul,atZ_smul]
  unfold tangentCore core
  ring
theorem direction_ne (hne : sp Q x 1 ≠ 0) (he : sp Q x 1 + spD Q x 3 = 0) :
    direction Q x ≠ 0 := by
  have hc : (4 : L) ≠ 0 := by
    change ((4 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  intro hz
  have hh : spD Q x 3 - (3:L) • sp Q x 1 = 0 := congrFun hz 0
  apply hne
  funext i
  have h₀ : sp Q x 1 i + spD Q x 3 i = 0 := congrFun he i
  have h₁ : spD Q x 3 i - 3 * sp Q x 1 i = 0 := congrFun hh i
  exact (mul_eq_zero.mp (show (4:L) * sp Q x 1 i = 0 by linear_combination h₀ - h₁)).resolve_left hc
theorem derivative_form (u : Polynomial L) :
    (fall u z (translated (residual Q x) y)).derivative.eval 0 =
      u.derivative.eval 0 * tangentCore Q x z (u.eval 0-y) := by
  rw [translated_fall,Fin.sum_univ_four]
  change (Polynomial.C (atZ (sp Q x 1) z) * (u - Polynomial.C y)^0 +
    Polynomial.C (atZ (sp Q x 2) z) * (u - Polynomial.C y)^1 +
    Polynomial.C (atZ (sp Q x 5) z) * (u - Polynomial.C y)^2 +
    Polynomial.C (atZ (sp Q x 6) z) * (u - Polynomial.C y)^3).derivative.eval 0 = _
  simp only [pow_zero,pow_one,pow_succ _ 2,pow_two,mul_one,map_add,Polynomial.derivative_mul,
    map_sub,Polynomial.derivative_C,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_C,sub_zero,mul_zero,zero_mul,add_zero,zero_add]
  unfold tangentCore
  ring
end Seven
end Sheet
end Quartz72
end
end

/- QuartzRemainder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Seven
variable (Q : Spot e → Polynomial L) (x y z : L)
def second : Wall :=
  Polynomial.C (translated (direction Q x) y * translated (residual Q x) y)
  + Polynomial.X * Polynomial.C (translated (increment Q x) y * translated (trim Q x) y)
theorem second_band : Band 0 5 (2*e) (second Q x y) := by
  have h₁ := translated_degree (direction Q x) y
  have h₂ := translated_degree (residual Q x) y
  have h₃ := translated_degree (increment Q x) y
  have h₄ := translated_degree (trim Q x) y
  have hx : Band 0 0 0 Polynomial.X := by
    intro j
    rw [Polynomial.coeff_X]
    split <;> simp
  have hh (R S : Row) (a b : ℕ) (hr : degreeOf 0 R ≤ a ∧ degreeOf 1 R ≤ e)
      (hs : degreeOf 0 S ≤ b ∧ degreeOf 1 S ≤ e) (hab : a+b = 5) :
      Band 0 5 (2*e) (Polynomial.C (R*S)) :=
    Band.C ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.1 hs.1).trans_eq hab))
      ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.2 hs.2).trans_eq (two_mul e).symm))
  exact (hh _ _ _ _ h₁ h₂ rfl).add ((hx.mul (hh _ _ _ _ h₃ h₄ rfl)).mono
    (by omega) (by omega))
theorem second_ne (hne : sp Q x 1 ≠ 0) (he : sp Q x 1 + spD Q x 3 = 0) :
    (second Q x y).coeff 0 ≠ 0 := by
  have hr : residual Q x ≠ 0 := fun hz => hne (congrFun hz 0)
  rw [second,Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_mul_zero,add_zero]
  exact mul_ne_zero (translated_ne (direction_ne Q x hne he) y) (translated_ne hr y)
theorem double_root {p : Polynomial L} (h₀ : p.eval 0 = 0)
    (h₁ : p.derivative.eval 0 = 0) : Polynomial.X^2 ∣ p := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  interval_cases j
  · exact (Polynomial.coeff_zero_eq_eval_zero _).trans h₀
  · simpa using (Polynomial.taylor_coeff_one 0 p).trans h₁
theorem second_equations (u : Polynomial L)
    (hc : core Q x z (u.eval 0-y) = 0)
    (hd : (incl Q x z (u.eval 0-y) + (u.eval 0-y) * tangentCore Q x z (u.eval 0-y)) *
      u.derivative.eval 0 + (u.eval 0-y)*drift Q x z (u.eval 0-y) = 0) :
    Polynomial.X^2 ∣ pour u z (second Q x y) := by
  rw [second,map_add,map_mul (pour u z),pour_X,pour_C,pour_C,map_mul (fall u z),map_mul (fall u z)]
  apply double_root
  · rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,
      fall_base _ _ (translated (residual Q x) y),translated_eval,residual_form,hc,
      mul_zero,zero_mul,zero_add]
  · simp only [map_add,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero,
      fall_base,translated_eval,residual_form,hc,mul_zero,zero_add,derivative_form,
      direction_form,increment_form,trim_form,sub_zero]
    linear_combination tangentCore Q x z (u.eval 0-y) * hd
theorem second_miss {f : Polynomial L} (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0)
    (hd : sp Q x 3 = 0) (hr : sp Q x 4 = 0) (ha' : spD Q x 0 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    Polynomial.X^2 ∣ pour (Polynomial.taylor x f) z (second Q x y) := by
  apply second_equations
  · rw [taylor_0]
    exact miss₀ hh ha hd hr he
  · have he' : (Polynomial.taylor x f).derivative.eval 0 = f.derivative.eval x := by
      rw [←Polynomial.taylor_coeff_one,←Polynomial.taylor_coeff_one]
      simp
    rw [taylor_0,he']
    exact miss₁ hh ha hd hr ha' he
end Seven
end Sheet
end Quartz72
end
end

/- QuartzChooseSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
variable {e : ℕ} {κ : Type}
def Allowed (f : κ → Polynomial L) (a : κ → L) (x y : L) (e : ℕ) : Prop :=
  ∃ A : Relay e, A.base.x = x ∧ A.base.y = y ∧ ∀ z, A.covers (f z) (a z)
variable {f : κ → Polynomial L} {a : κ → L} {x y : L}
theorem of_slope {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x = y → form P ((f z).derivative.eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨⟨x,y,true,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,1,
    by simp,?_⟩,rfl,rfl,?_⟩
  · intro j
    rw [Polynomial.coeff_one]
    split <;> simp
  · intro z
    refine ⟨?_,fun he => by contradiction⟩
    intro hz
    change eval ![(f z).derivative.eval x,a z] (poly P) = 0
    rw [poly_eval]
    exact hh z hz
theorem of_value {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x ≠ y → form P ((f z).eval x-y) (a z) = 0) :
    Allowed f a x y e := by
  let G := translated P y
  have hb : Band 0 2 e (Polynomial.C G) :=
    Band.C (translated_degree P y).1 (translated_degree P y).2
  have hn' : G ≠ 0 := translated_ne hn y
  have hd₀ : degreeOf 0 G ≤ 3 := (translated_degree P y).1.trans (by decide)
  refine ⟨⟨⟨x,y,false,G,hn',hd₀,(translated_degree P y).2⟩,(Polynomial.C G)^2,?_,
    (hb.pow 2).mono (by decide) (by omega)⟩,rfl,rfl,?_⟩
  · rw [←map_pow,Polynomial.coeff_C_zero]
    exact pow_ne_zero _ hn'
  · intro z
    have he (hz : (f z).eval x ≠ y) : eval ![(f z).eval x,a z] G = 0 := by
      unfold G
      rw [translated_eval]
      exact hh z hz
    refine ⟨he,?_⟩
    intro _ hz
    change Polynomial.X^2 ∣ pour (Polynomial.taylor x (f z)) (a z) ((Polynomial.C G)^2)
    rw [map_pow,pour_C]
    exact pow_dvd_pow_of_dvd (fall_dvd (by rw [taylor_0]; exact he hz)) _
theorem allowed_of_primitive {Q : Spot e → Polynomial L}
    (hn : ∃ i, (Q i).eval x ≠ 0)
    (hq : ∀ z, value7 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0) :
    Allowed f a x y e := by
  by_contra hall
  have h₀ : (![sp Q x 0,sp Q x 3,0] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₀ hz (hq z))
  have ha : sp Q x 0 = 0 := congrFun h₀ 0
  have hd : sp Q x 3 = 0 := congrFun h₀ 1
  have h₁ : (![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₁ hz hd (hq z))
  have hr : sp Q x 4 = 0 := congrFun h₁ 2
  have ha' : spD Q x 0 = 0 := congrFun h₁ 0
  have hb : sp Q x 1 + spD Q x 3 = 0 := congrFun h₁ 1
  by_cases hne : sp Q x 1 = 0
  · have hn' : reduced Q x ≠ 0 := by
      intro he
      have h₂ : sp Q x 2 = 0 := congrFun he 0
      have h₅ : sp Q x 5 = 0 := congrFun he 1
      have h₆ : sp Q x 6 = 0 := congrFun he 2
      obtain ⟨⟨i,j⟩,hh⟩ := hn
      apply hh
      fin_cases i
      · exact congrFun ha j
      · exact congrFun hne j
      · exact congrFun h₂ j
      · exact congrFun hd j
      · exact congrFun hr j
      · exact congrFun h₅ j
      · exact congrFun h₆ j
    apply hall
    apply of_value hn'
    intro z hz
    have h₀ := miss₀ hz ha hd hr (hq z)
    rw [core,hne,atZ_zero] at h₀
    rw [reduced,form2]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
    rw [mul_zero]
    linear_combination h₀
  · apply hall
    have hn' : residual Q x ≠ 0 := fun he => hne (congrFun he 0)
    refine ⟨⟨⟨x,y,false,translated (residual Q x) y,translated_ne hn' y,
      (translated_degree _ _).1,(translated_degree _ _).2⟩,second Q x y,
      second_ne Q x y hne hb,second_band Q x y⟩,rfl,rfl,?_⟩
    intro z
    refine ⟨?_,fun _ hz => second_miss Q x y (a z) hz ha hd hr ha' (hq z)⟩
    intro hz
    change eval ![(f z).eval x,a z] (translated (residual Q x) y) = 0
    rw [translated_eval,residual_form]
    exact miss₀ hz ha hd hr (hq z)
theorem allowed_of_value7 {P : Spot e → XField} (hn : P ≠ 0)
    (hp : ∀ z, value7 P (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0)
    (x y : L) : Allowed f a x y e := by
  obtain ⟨Q,hu,hw⟩ := produce_primitive x y f a P hn hp
  exact allowed_of_primitive hu hw
end Seven
end Sheet
end Quartz72
end
end
end

-- Source module RevisedSky067
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzMatrix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Relay
variable (A : Relay e)
abbrev steps (m v : ℕ) := Fin (A.base.orders m v)
abbrev column (B C m v : ℕ) (j : ℕ) :=
  ↥(rect (A.base.width B j - A.charge m v j) (C+1-A.base.power m v j * e))
abbrev filling (B C m v : ℕ) := (j : A.steps m v) → A.column B C m v j
abbrev slots (B C m v : ℕ) := (j : A.steps m v) → ↥(rect (A.base.width B j) (C+1))
def entry (m v j k : ℕ) : Row :=
  (Polynomial.X^k * A.block m v k).coeff j
theorem entry_le (m v : ℕ) {j k : ℕ} (hk : j < k) : A.entry m v j k = 0 := by
  rw [entry, Polynomial.coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt hk)]
theorem entry_diag (m v j : ℕ) : A.entry m v j j ≠ 0 := by
  rw [entry, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  exact A.block_ne m v j
theorem entry_room (j k : ℕ) (p : A.column B C m v k) :
    A.entry m v j k * p.val ∈ rect (A.base.width B j) (C+1) := by
  rcases lt_or_ge j k with hh|hh
  · rw [A.entry_le _ _ hh,zero_mul]
    exact Submodule.zero_mem _
  rw [entry, Polynomial.coeff_X_pow_mul',ite_eq_left hh]
  have hw : A.base.width B k ≤ A.base.width B j := by
    unfold Station.width
    split <;> omega
  have hb := A.block_band m v k (j-k)
  exact rect_mul p.property (by omega) (by omega)
def vector (b : A.filling B C m v) (j : A.steps m v) : Row :=
  ∑ k : A.steps m v, A.entry m v j k * (b k).val
theorem vector_room (b : A.filling B C m v) (j : A.steps m v) :
    A.vector b j ∈ rect (A.base.width B j) (C+1) :=
  Submodule.sum_mem _ (fun k _ => A.entry_room j k (b k))
theorem vector_ne (b : A.filling B C m v) (hb : ∀ j, A.vector b j = 0) : b = 0 := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply Subtype.ext
    have hz := hb i
    rw [vector, Finset.sum_eq_single i] at hz
    · exact (mul_eq_zero.mp hz).resolve_left (A.entry_diag _ _ _)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h₁|h₁
      · have hz' : (b k).val = 0 := congrArg Subtype.val (ih k h₁)
        rw [hz',mul_zero]
      · rw [A.entry_le _ _ h₁,zero_mul]
    · exact fun hh => (hh (mem_univ i)).elim
def operator (B C D h m v : ℕ) : Series B C D h × A.filling B C m v →ₗ[L] A.slots B C m v where
  toFun p j := ⟨row A.base.x A.base.base j p.1 - A.vector p.2 j,
    Submodule.sub_mem _ ((A.base.clause B C D h m v j).shape p.1) (A.vector_room p.2 j)⟩
  map_add' p q := by
    ext j : 1
    apply Subtype.ext
    simp only [vector, Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
      map_add,mul_add,sum_add_distrib]
    abel
  map_smul' a p := by
    ext j : 1
    apply Subtype.ext
    simp only [vector,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      map_smul, RingHom.id_apply,smul_sub,mul_smul_comm,smul_sum]
def polynomial (b : A.filling B C m v) : Wall :=
  ∑ k : A.steps m v, Polynomial.X^(k:ℕ) * A.block m v k * Polynomial.C (b k).val
theorem polynomial_coeff (b : A.filling B C m v) (j : A.steps m v) :
    (A.polynomial b).coeff j = A.vector b j := by
  rw [polynomial,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_mul_C,vector,entry]
theorem room (B C D h m v : ℕ) :
    finrank L (A.slots B C m v) ≤ A.bill B C D h m v + finrank L (A.filling B C m v) := by
  rw [finrank_pi_fintype,finrank_pi_fintype,bill,← sum_add_distrib]
  simp only [column,rect_finrank,Clause.cost,clause]
  exact sum_le_sum fun i _ => by omega
end Relay
end Sheet
end Quartz72
end
end

/- QuartzCombine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Relay
variable {ι : Type} [Fintype ι] {W : Type} [AddCommGroup W] [Module L W] [Module.Finite L W]
variable (A : ι → Relay e)
abbrev packing (B C m v : ℕ) := (i : ι) → (A i).filling B C m v
abbrev slice (B C m v : ℕ) := (i : ι) → (A i).slots B C m v
def combine (B C D h m v : ℕ) :
    Series B C D h × packing A B C m v →ₗ[L] slice A B C m v :=
  LinearMap.pi fun i => ((A i).operator B C D h m v).comp
    ((LinearMap.fst L _ _).prod ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def satisfies (S : Relay e) (m v : ℕ) (Q : Series B C D h) :=
  ∃ b : S.filling B C m v, Polynomial.X ^ S.base.orders m v ∣
    site S.base.x S.base.base Q - S.polynomial b
theorem choose (m v : ℕ) (P : Series B C D h →ₗ[L] W)
    (hc : (∑ i, (A i).bill B C D h m v) + finrank L W < finrank L (Series B C D h)) :
    ∃ Q : Series B C D h, Q ≠ 0 ∧ P Q = 0 ∧ ∀ i, (A i).satisfies m v Q := by
  let F := P.comp (LinearMap.fst L _ (packing A B C m v))
  let M := (combine A B C D h m v).prod F
  have hd : finrank L (slice A B C m v × W) <
      finrank L (Series B C D h × packing A B C m v) := by
    rw [finrank_prod,finrank_prod,finrank_pi_fintype]
    conv_rhs => rhs; rw [finrank_pi_fintype]
    refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
    rw [add_right_comm (∑ i, (A i).bill B C D h m v),← sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_sum fun i _ => (A i).room B C D h m v) _
  obtain ⟨⟨Q,b⟩,hab,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M) hd)
  have ha := congrArg Prod.fst (LinearMap.mem_ker.mp hab)
  have he (i : ι) (j : (A i).steps m v) :
      row (A i).base.x (A i).base.base j Q = (A i).vector (b i) j := by
    exact sub_eq_zero.mp (congrArg Subtype.val (congrFun (congrFun ha i) j))
  refine ⟨Q,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),?_⟩
  · intro hQ
    apply hn
    refine Prod.ext hQ ?_
    funext i
    exact (A i).vector_ne (b i) fun j => by rw [←he, hQ,map_zero]
  · intro i
    refine ⟨b i,Polynomial.X_pow_dvd_iff.mpr ?_⟩
    intro j hj
    rw [Polynomial.coeff_sub,sub_eq_zero]
    exact (he i ⟨j,hj⟩).trans ((A i).polynomial_coeff (b i) ⟨j,hj⟩).symm
end Relay
end Sheet
end Quartz72
end
end

/- QuartzRecover -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Relay
variable {A : Relay e} {Q : Series B C D h} {f : Polynomial L} {z : L}
theorem recover (hq : A.satisfies m v Q) (u : Polynomial L)
    (hu : pour u z A.base.base = Polynomial.taylor A.base.x f)
    (d : ℕ) (hd : d ≤ A.base.orders m v)
    (hw : ∀ k, Polynomial.X^(d-k) ∣ pour u z (A.block m v k)) :
    (Polynomial.X - Polynomial.C A.base.x)^d ∣ read Q f z := by
  obtain ⟨b,hb⟩ := hq
  have ht := map_dvd (pour u z) hb
  rw [map_pow,pour_X,map_sub,pour_site Q u f z _ _ hu] at ht
  have ht' : Polynomial.X^d ∣ pour u z (A.polynomial b) := by
    rw [polynomial,map_sum]
    refine Finset.dvd_sum fun k _ => ?_
    rw [map_mul,map_mul,map_pow,pour_X]
    apply dvd_mul_of_dvd_left
    have hp := mul_dvd_mul (dvd_refl ((Polynomial.X : Polynomial L)^(k:ℕ))) (hw k)
    rw [←pow_add] at hp
    exact (pow_dvd_pow _ (by omega : d ≤ (k:ℕ) + (d - (k:ℕ)))).trans hp
  exact remove_taylor ((dvd_sub_left ht').mp ((pow_dvd_pow _ hd).trans ht))
theorem slope_hit (hs : A.base.slope = true) (ht : A.covers f z)
    (hq : A.satisfies m v Q) (hh : f.eval A.base.x = A.base.y) :
    (Polynomial.X - Polynomial.C A.base.x)^m ∣ read Q f z := by
  obtain ⟨u,hu,hv⟩ := taylor_slope hh
  have hp : pour u z A.base.base = Polynomial.taylor A.base.x f := by
    rw [Station.base,ite_eq_left hs,pour_tangent]
    exact hu
  have hc : Polynomial.X ∣ fall u z A.base.G := by
    apply fall_dvd
    rw [hv]
    have he := ht.1
    rw [Station.covers,ite_eq_left hs] at he
    exact he hh
  refine recover hq u hp m (Nat.le_add_right _ _) ?_
  intro k
  rw [block,ite_eq_left hs,pour_C,map_pow]
  exact pow_dvd_pow_of_dvd hc _
theorem value_hit (hs : A.base.slope = false) (hq : A.satisfies m v Q)
    (hh : f.eval A.base.x = A.base.y) (z : L) :
    (Polynomial.X - Polynomial.C A.base.x)^(m+v) ∣ read Q f z := by
  let u := Polynomial.taylor A.base.x f
  have hp : pour u z A.base.base = Polynomial.taylor A.base.x f := by
    simp only [Station.base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
  have hc : Polynomial.X ∣ fall u z (offset A.base.y) := by
    apply fall_dvd
    rw [offset,map_sub,eval_X,eval_C]
    change u.eval 0 - A.base.y = 0
    exact sub_eq_zero.mpr ((taylor_0 _ _).trans hh)
  refine recover hq u hp (m+v) (by simp [Station.orders,Station.extra,hs]) ?_
  intro k
  simp only [block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,pour_C]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _) _
theorem value_miss (hs : A.base.slope = false) (ht : A.covers f z)
    (hq : A.satisfies m v Q) (hh : f.eval A.base.x ≠ A.base.y) :
    (Polynomial.X - Polynomial.C A.base.x)^v ∣ read Q f z := by
  let u := Polynomial.taylor A.base.x f
  have hp : pour u z A.base.base = Polynomial.taylor A.base.x f := by
    simp only [Station.base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
  have hc : Polynomial.X ∣ fall u z A.base.G := by
    apply fall_dvd
    rw [show u.eval 0 = f.eval A.base.x from taylor_0 ..]
    have he := ht.1
    simp only [Station.covers,hs,Bool.false_eq_true,ite_false] at he
    exact he hh
  refine recover hq u hp v (by simp [Station.orders,Station.extra,hs]) ?_
  intro k
  simp only [block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,pour_C]
  rw [mul_assoc]
  apply dvd_mul_of_dvd_right
  have hd := mul_dvd_mul (pow_dvd_pow_of_dvd hc ((v-k)%2))
    (pow_dvd_pow_of_dvd (ht.2 hs hh) ((v-k)/2))
  rw [←pow_mul,←pow_add,Nat.mod_add_div] at hd
  exact hd
theorem vanish (ht : A.covers f z) (hq : A.satisfies m v Q) :
    (Polynomial.X - Polynomial.C A.base.x)^(A.base.contact m v f) ∣ read Q f z := by
  unfold Station.contact Station.extra
  cases hs : A.base.slope <;> by_cases hh : f.eval A.base.x = A.base.y
  · simpa only [hh,ite_true,Bool.false_eq_true,ite_false] using value_hit hs hq hh z
  · simpa only [hh,ite_false,zero_add,Bool.false_eq_true] using value_miss hs ht hq hh
  · simpa only [hh,ite_true,add_zero] using slope_hit hs ht hq hh
  · simp [hh]
end Relay
end Sheet
end Quartz72
end
end

/- QuartzDouble -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Relay
variable {w₁ w₂ : ℕ} {ι : Type} [Fintype ι]
abbrev grid (A : ι → Relay e) : ι → Station 2 3 e := fun i => (A i).base
theorem read_poles {Q : Series B C D h} {P : Pole w₁} {R : Pole w₂}
    (A : ι → Relay e) (ha : Function.Injective fun i => (A i).base.x)
    (hp : avoids P (grid A)) (hr : avoids R (grid A)) (hpr : IsCoprime P.divisor R.divisor)
    (f : Polynomial L) (z : L) (hf : f.natDegree ≤ D)
    (hw : ∀ i, (A i).covers f z) (hs : ∀ i, (A i).satisfies m v Q)
    (hw₁ : P.works f z) (hw₂ : R.works f z)
    (hx : P.project B C D h Q = 0) (hy : R.project B C D h Q = 0)
    (hc : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + ∑ i, (A i).base.contact m v f) :
    read Q f z = 0 := by
  let j (i : ι) := (A i).base.contact m v f
  let b (i : ι) := (Polynomial.X - Polynomial.C (A i).base.x)^j i
  have hd : (∏ i, b i) ∣ read Q f z :=
    Fintype.prod_dvd_of_coprime (fun i k hik =>
      (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i => Relay.vanish (hw i) (hs i))
  have he : (∏ i, b i).natDegree = ∑ i, (A i).base.contact m v f := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp only [b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  have h₀ : P.divisor ^ B * R.divisor ^ B ∣ read Q f z :=
    hpr.pow.mul_dvd (P.read_dvd hx hw₁) (R.read_dvd hy hw₂)
  have h₁ := ((coprime_grid (B := B) hp j).mul_left
    (coprime_grid (B := B) hr j)).mul_dvd h₀ hd
  by_contra hn
  have hb : ∏ i, b i ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
  have h₂ := Polynomial.natDegree_le_of_dvd h₁ hn
  change (P.divisor ^ B * R.divisor ^ B * ∏ i, b i).natDegree ≤ _ at h₂
  rw [Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
    Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
  exact (hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (read_degree Q z hf))
theorem interpolation_poles (P : Pole w₁) (R : Pole w₂)
    (A : ι → Relay e) (ha : Function.Injective fun i => (A i).base.x)
    (hp : avoids P (grid A)) (hr : avoids R (grid A)) (hpr : IsCoprime P.divisor R.divisor)
    (B C D m v a h : ℕ)
    (hh : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + (a*m + residue (grid A)*v))
    (hd : (∑ i, (A i).bill B C D h m v) +
      (Pole.size B C w₁ P.divisor.natDegree + Pole.size B C w₂ R.divisor.natDegree) <
      finrank L (Series B C D h)) :
    ∃ H : Law, H ≠ 0 ∧ H.degreeOf 0 ≤ B ∧ H.degreeOf 1 = 0 ∧ H.degreeOf 2 = 0 ∧
      H.degreeOf 3 ≤ C ∧ ∀ (g : Decoders) (z : K),
        let f := liftPoly (g z)
        let l := algebraMap K L z
        f.natDegree ≤ D → a ≤ score (grid A) f → (∀ i, (A i).covers f l) →
        P.works f l → R.works f l → eval (Curve.scalarPoint g z) H = 0 := by
  let M := (P.project B C D h).prod (R.project B C D h)
  rw [← P.project_dim,← R.project_dim,← finrank_prod] at hd
  obtain ⟨Q,hQ,hM,hs⟩ := Relay.choose A m v M hd
  obtain ⟨h₀,h₁,h₂,h₃⟩ := law_degree Q
  refine ⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
  intro g z f l hf hh' hw hw₁ hw₂
  rw [law_eval,read_poles A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
    (congrArg Prod.snd hM),map_zero]
  have hs' := contact_total (grid A) f m v
  unfold grid at hs'
  rw [hs']
  exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end Relay
end Sheet
end Quartz72
end
end

/- QuartzDebit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Relay
open Station (orders extra width power)
variable (A : Relay e)
def fee₀ (B m v : ℕ) :=
  ∑ j ∈ range (A.base.orders m v), (A.base.width B j - (A.base.width B j - A.charge m v j))
def fee₁ (B m v : ℕ) :=
  ∑ j ∈ range (A.base.orders m v), (A.base.width B j - A.charge m v j) * A.base.power m v j
theorem bill_le (B C D h m v : ℕ) :
    A.bill B C D h m v ≤ A.fee₀ B m v * (C+1) + A.fee₁ B m v * e := by
  unfold bill fee₀ fee₁
  rw [sum_mul,sum_mul,← sum_add_distrib,← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun j _ => cost_estimate (A.base.width B j) (C+1)
    (A.charge m v j) (A.base.power m v j) e
theorem finrank_lower115 (C D h : ℕ) :
    (C+1) * (116*h) ≤ finrank L (Series 115 C D h) + (C+1) * (D*6670) := by
  rw [dimension,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hs : (∑ j : Fin (115+1), (j:ℕ)) = 6670 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j)]
    decide
  have h₀ := sum_le_sum (s := (univ : Finset (Fin (115+1))))
    (fun j _ => (show h ≤ h-D*(j:ℕ)+D*(j:ℕ) by omega))
  rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
  exact h₀
theorem size115 (C w n : ℕ) :
    Pole.size 115 C w n = (C+1)*6670*n + w*513590*n := by
  have h₁ : (∑ i ∈ range 116, (115-i)) = 6670 := by decide
  have h₂ : (∑ i ∈ range 116, (115-i)^2) = 513590 := by decide
  calc
    _ = ∑ i ∈ range 116, ((C+1)*(115-i)*n + w*(115-i)^2*n) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,h₁,h₂]
end Relay
end Sheet
end Quartz72
end
end

/- QuartzAffineFlex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Relay
open Station (orders extra width power)
theorem flex_bill (A : Relay e) (D h : ℕ) :
    A.bill 115 (218*e) D h 65 14 ≤
      1452*(218*e+1) + 5313*e + (if A.base.slope ≠ true then 426797*e+1974 else 0) := by
  refine (A.bill_le ..).trans ?_
  cases hs : A.base.slope
  · have h₀ : A.fee₀ 115 65 14 = 3426 := by
      simp only [fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
      decide
    have h₁ : A.fee₁ 115 65 14 = 1778 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
      decide
    rw [h₀,h₁,ite_eq_left (by decide)]
    omega
  · have h₀ : A.fee₀ 115 65 14 = 1452 := by
      simp only [fee₀,orders,extra,width,charge,hs,ite_true]
      decide
    have h₁ : A.fee₁ 115 65 14 = 5313 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,ite_true]
      decide
    rw [h₀,h₁,ite_eq_right (by decide),add_zero]
theorem flex_slack {e b D f : ℕ} (he : 2130706434 ≤ e) (hb : 1004 ≤ b)
    (hd : D ≤ 131071 + b) (hf : f ≤ 262144) :
    262144*(1452*(218*e+1)+5313*e) + f*(426797*e+1974) +
      (Pole.size 115 (218*e) 1 b + Pole.size 115 (218*e) p b) + (218*e+1)*(D*6670) <
      (218*e+1)*(116*(115*b+115*b+(178315*65+f*14))) := by
  rw [size115,size115]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hfe := Nat.mul_le_mul_right e hf
  have hbe := Nat.mul_le_mul_left (b-1004) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 2130706434 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*2130706434 + 1004*e ≤ b*e + 1004*2130706434 := by omega
  linarith only [hd,hde,hf,hfe,hprod,he,hb]
def budgetHeight (b f : ℕ) := 115*b+115*b+(178315*65+f*14)
theorem flex_budget (A : I → Relay e) {b D : ℕ} (he : 2130706434 ≤ e)
    (hb : 1004 ≤ b) (hd : D ≤ 131071 + b) :
    (∑ i, (A i).bill 115 (218*e) D (budgetHeight b (residue (grid A))) 65 14) +
      (Pole.size 115 (218*e) 1 b + Pole.size 115 (218*e) p b) <
      finrank L (Series 115 (218*e) D (budgetHeight b (residue (grid A)))) := by
  have hw : residue (grid A) ≤ 262144 := by
    unfold residue
    exact (card_filter_le _ _).trans (by rw [card_univ,IRSProfile.card_index])
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    flex_bill (A i) _ _) _) ?_
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,sum_const,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((flex_slack he hb hd hw).trans_le (finrank_lower115 ..))
end Relay
end Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Sheet
variable {e : ℕ}
theorem Input.flex_station (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Relay e) (he : 2130706434 ≤ e)
    (hx : ∀ i, (A i).base.x = anchor i) (hy : ∀ i, (A i).base.y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 222130*e+96 := by
  have hinj : Function.Injective (fun i => (A i).base.x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 1004 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P (Relay.grid A) := fun i => by rw [hx]; exact hu i
  have hr : avoids R (Relay.grid A) := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := Relay.budgetHeight B.natDegree (residue (Relay.grid A))
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := Relay.interpolation_poles P R A hinj hp hr hpr 115 (218*e) D 65 14
    178315 L₀ (by rw [hP,hR]; exact le_rfl)
    (by rw [hP,hR]; exact Relay.flex_budget A he hb (Nat.sub_le ..))
  have he' : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz'
    obtain ⟨hw₁,hw₂⟩ := hz z (hΓ hz')
    apply hh g z _ _ (hw z hz') hw₁ hw₂
    · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz')
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he'
  omega
open Sheet.Seven
theorem Input.quartic_flex (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} {e : ℕ} (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1)
    (hm : degreeOf 2 H < p) (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1)
    (he : seedDegree H ≤ e) (he₀ : 2130706434 ≤ e)
    (hc : Counts g Γ H) : Γ.card ≤ 222130*e+96 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Seven.Allowed f l (anchor i) (symbol r i) e := by
    exact Seven.allowed_of_value7 (f := f) (a := l) (Seven.entries_ne hn hm he hx hl hv)
      (fun z => Seven.entries_apply he hx hl hv (hc z z.property)) _ _
  unfold Seven.Allowed at ht
  choose A hx hy hw using ht
  exact h.flex_station hΓ A he₀ hx hy fun z hz i => hw i ⟨z,hz⟩
end Quartz72
end
end

/- QuartzWeakFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet Sheet.Seven
variable {P : Panel} {H : Law} {d : Exp} {E i j : ℕ}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem entries_four_ne (hn : H ≠ 0) (hm : degreeOf 3 H = 0) (he : seedDegree H ≤ E)
    (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) :
    Seven.entries E H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := Seven.jetsSmall_exists _ (Seven.jetsSmall_index hx hl hv d hd)
  have hh := slice_low_ne hm hd
  let Q := slice H (d 0) (d 1)
  have ht : Q.natDegree < E+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : Seven.entries E H (i,⟨Q.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [Seven.entries,hi,jetIndex] at hv'
  exact hv'
theorem weak_four (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1) (hm : degreeOf 3 H = 0)
    (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1)
    (he : seedDegree H ≤ E) (hE : 2130706434 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 222130*E+96 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Seven.Allowed f l (anchor i) (symbol r i) E := by
    exact Seven.allowed_of_value7 (f := f) (a := l) (entries_four_ne hn hm he hx hl hv)
      (fun z => Seven.entries_apply he hx hl hv (hc z z.property)) _ _
  unfold Seven.Allowed at ht
  choose A hx hy hw using ht
  exact h.flex_station hΓ A hE hx hy fun z hz i => hw i ⟨z,hz⟩
theorem raw_weak_four (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hx : jdeg P ≤ 4) (ht : Thin P)
    (he : degreeOf 3 P ≤ E) (hE : 2130706434 ≤ E)
    (hf : Solves (raw g) Γ P) : Γ.card ≤ 222130*E+96 :=
  weak_four h hΓ (place_ne hn) ((place_deg₁ P).trans hv) (place_deg₃ P)
    ((place_jdeg P).trans hx) (place_slope ht) ((place_seed P).trans he) hE (place_count hf)
variable {J : Switch} {f : Decoders}
theorem Transfer.weak_four (ht : Transfer J f g t) (h : Input r g t B V F a w)
    (hE : 2130706434 ≤ E) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P = 1) (hu : jdeg P ≤ 4)
    (hl : degreeOf 0 (slope P) ≤ 1) (he : degreeOf 3 P + 4 ≤ E)
    (hf : Solves (raw f) Γ P) : Γ.card ≤ 222130*E+96 := by
  have hb := ht.toBase
  have hc := hb.base_linear
  have hd : degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P) ≤ E :=
    (hb.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
      ((Nat.add_le_add_left hu _).trans he)
  exact raw_weak_four h hΓ (hb.lift_ne hn le_rfl) ((hc.slope _ P).trans hv.le)
    ((hc.jet _ P).trans hu) (hc.thin _ (thin_of hv.le hl)) hd hE (ht.back hΓ hf)
end Pressure
end Quartz72
end
end

/- QuartzFan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {H : Law} {d : Exp} {n : ℕ}
def Fan (P : Panel) (n : ℕ) := ∀ d ∈ P.support, d 1 = 0 ∨ d 0 + d 1 ≤ n+1
theorem label_fan (hv : degreeOf 1 H ≤ 1) (hl : degreeOf 0 (pderiv 1 H) ≤ n)
    (hhd : d ∈ (pack H).support) : d 1 = 0 ∨ d 0 + d 1 ≤ n+1 := by
  obtain ⟨d,hd,rfl⟩ := reindex_index (H := H) (f := packExp) hhd
  rw [packExp0,packExp1]
  have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv
  have ht : d 1 = 1 → d 0 ≤ n := by
    intro he
    let m := d - Finsupp.single 1 1
    have hh : m + Finsupp.single 1 1 = d := by
      ext j
      by_cases hj : j = 1
      · subst j
        simp [m,he]
      · simp [m,hj]
    have hₘ : m ∈ (pderiv 1 H).support := by
      rw [MvPolynomial.mem_support_iff,coeff_pderiv,hh]
      simpa [m,he] using MvPolynomial.mem_support_iff.mp hd
    have hk := (le_degreeOf_of_mem_support 0 hₘ).trans hl
    simpa [m] using hk
  omega
theorem clear_fan (hv : degreeOf 1 H ≤ 1) (hl : degreeOf 0 (pderiv 1 H) ≤ n)
    (v : Exp → Polynomial L) : Fan (clearLaw (pack H) v) n := by
  intro d hd
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  have he' (i : Fin 4) (hi : i ≠ 2) : d i ≤ e i := by
    refine (le_degreeOf_of_mem_support i hm).trans ((degreeOf_mul_le ..).trans ?_)
    rw [xp_deg hi,zero_add,degreeOf_monomial_eq _ _ one_ne_zero]
  rcases label_fan hv hl he with hs|hs
  · exact Or.inl (Nat.eq_zero_of_le_zero ((he' 1 (by decide)).trans hs.le))
  · exact Or.inr ((Nat.add_le_add (he' 0 (by decide)) (he' 1 (by decide))).trans hs)
theorem Fan.slope_degree (hp : Fan P n) : degreeOf 0 (slope P) ≤ n := by
  refine degreeOf_le_iff.mpr fun d hd => ?_
  have ht := hp (d + Finsupp.single 1 1) (derivative_index (i := 1) hd)
  simp at ht
  omega
theorem Fan.divide (hp : Fan (P*Q) n) (hv : degreeOf 1 Q = 0)
    (hq : Q ≠ 0) : degreeOf 0 (slope P) ≤ n := by
  have hh := hp.slope_degree
  have he : slope (P*Q) = slope P * Q := by
    rw [slope,slope,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero hv,mul_zero,add_zero]
  rw [he] at hh
  by_cases hz : slope P = 0
  · simp [hz]
  rw [degreeOf_mul_eq hz hq] at hh
  omega
namespace Map2
variable {M : Map2}
theorem Linear.fan (h : M.Linear) (k : ℕ) (hp : Fan P n) : Fan (M.lift k P) n := by
  intro d hd
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  rcases hp e he with hh|hh
  · exact Or.inl (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans
      ((h.mono_slope ..).trans hh.le)))
  · exact Or.inr ((jdeg_index hm).trans ((h.mono_jet ..).trans hh))
end Map2
theorem clear_chosen (H : Law) (hc : degreeOf 2 H = 0) :
    ∃ (v : Exp → Polynomial L) (b : XField), b ≠ 0 ∧ embed (clearLaw H v) = MvPolynomial.C b * H := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Polynomial L)) H.support (fun d => H.coeff d)
  have hu (d : Exp) : ∃ u : Polynomial L, d ∈ H.support →
      algebraMap (Polynomial L) XField u = algebraMap (Polynomial L) XField b.val * H.coeff d := by
    by_cases hd : d ∈ H.support
    · have hm : ∃ u : Polynomial L, algebraMap (Polynomial L) XField u =
          algebraMap (Polynomial L) XField b.val * H.coeff d := by
        rw [← Algebra.smul_def]
        exact hb d hd
      obtain ⟨u,h⟩ := hm
      exact ⟨u,fun _ => h⟩
    · exact ⟨0,fun h => (hd h).elim⟩
  choose v hv using hu
  exact ⟨v,_,(map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr
    (nonZeroDivisors.ne_zero b.property),embed_clear hc hv⟩
end Pressure
end Quartz72
end
end

/- QuartzFanShift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {H : Law} {J : Switch} {f : Decoders} {E n : ℕ}
theorem raw_quartic (hn : H ≠ 0) (hm : degreeOf 2 H < p)
    (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H ≤ 1)
    (hl : degreeOf 0 (pderiv 1 H) ≤ n) (he : seedDegree H ≤ E)
    (hc : Counts g Γ H) :
    ∃ P : Panel, P ≠ 0 ∧ jdeg P ≤ 4 ∧ degreeOf 1 P ≤ 1 ∧ Fan P n ∧
      degreeOf 3 P ≤ E ∧ Solves (raw g) Γ P := by
  obtain ⟨v,b,hb,h₀⟩ := clear_chosen (pack H) (pack_degree2 H)
  let P := clearLaw (pack H) v
  have hp : P ≠ 0 := by
    intro hz
    change embed P = _ at h₀
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hn) h₀.symm
  refine ⟨P,hp,(clear_jdeg _ _).trans ((pack_jdeg H).trans hx),
    (clear_deg (by decide) _ _).trans ((pack_degree1 H).trans hv),clear_fan hv hl _,
    (clear_deg (by decide) _ _).trans ((pack_degree3 H).trans he),?_⟩
  intro z hz
  apply RatFunc.algebraMap_injective L
  change embed P = _ at h₀
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem Transfer.shift₄ (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hu : jdeg P ≤ 4) (hl : Fan P n) (hz : degreeOf 3 P + 9 ≤ E)
    (hf : Solves (raw g) Γ P) :
    ∃ Q : Panel, Q ≠ 0 ∧ jdeg Q ≤ 4 ∧ degreeOf 1 Q ≤ 1 ∧ Fan Q n ∧ degreeOf 3 Q + 4 ≤ E ∧
      Solves (raw f) Γ Q := by
  let Q := J.rev.map2.lift 5 P
  have hx : jdeg P + degreeOf 1 P ≤ 5 := by omega
  have he := ht.toBase.revBase
  have hs : degreeOf 3 Q ≤ degreeOf 3 P + 5 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,he.lift_ne hn hx,(he.base_linear.jet _ _).trans hu,
    (he.base_linear.slope _ _).trans hv,he.base_linear.fan _ hl,by omega,?_⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  exact (he.fit_spec hh).zero hx (hf z hz)
end Pressure
end Quartz72
end
end

/- QuartzBundle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
structure Bundle (e : ℕ) where
  base : Station 2 3 e
  plain : base.slope = false
  cap : ℕ
  block₀ : ℕ → Wall
  span : ℕ → ℕ
  seedCost : ℕ → ℕ
  nz : ∀ k, (block₀ k).coeff 0 ≠ 0
  band : ∀ k, Band 0 (span k) (seedCost k*e) (block₀ k)
namespace Bundle
variable (A : Bundle e)
def covers (f : Polynomial L) (z : L) : Prop :=
  f.eval A.base.x ≠ A.base.y → ∀ k, k ≤ A.cap →
    Polynomial.X^k ∣ pour (Polynomial.taylor A.base.x f) z (A.block₀ k)
def orders (m : ℕ) := m + A.cap
def term (m : ℕ) (f : Polynomial L) := (if f.eval A.base.x = A.base.y then m else 0) + A.cap
def charge (m j : ℕ) := m+A.cap-j + A.span (A.cap-j)
def power (_m j : ℕ) := A.seedCost (A.cap-j)
def block (m j : ℕ) : Wall :=
  Polynomial.C (offset A.base.y) ^ (m+A.cap-j) * A.block₀ (A.cap-j)
theorem block_ne (m j : ℕ) : (A.block m j).coeff 0 ≠ 0 := by
  have hn := A.nz (A.cap-j)
  rw [Polynomial.coeff_zero_eq_eval_zero] at hn
  rw [block,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C]
  exact mul_ne_zero (pow_ne_zero _ (offset_ne A.base.y)) hn
theorem block_band (m j : ℕ) :
    Band 0 (A.charge m j) (A.power m j * e) (A.block m j) := by
  have hb := ((Band.C (s := 0) (offset_deg₀ A.base.y) (offset_deg₁ A.base.y)).pow
      (m+A.cap-j)).mul (A.band (A.cap-j))
  refine hb.mono (by unfold charge; omega) ?_
  rw [zero_mul,zero_add]
  exact le_rfl
def clause (B C D h m j : ℕ) : Clause (Series B C D h) where
  width := A.base.width B j
  height := C+1
  cols := A.base.width B j - A.charge m j
  rows := C+1 - A.power m j*e
  factor := (A.block m j).coeff 0
  ne := A.block_ne m j
  horizontal := by have := (A.block_band m j 0).1; omega
  vertical := by have := (A.block_band m j 0).2; omega
  lhs := row A.base.x A.base.base j
  shape := (A.base.clause B C D h m A.cap j).shape
def bill (B C D h m : ℕ) :=
  ∑ j : Fin (A.orders m), (A.clause B C D h m j).cost
abbrev steps (m : ℕ) := Fin (A.orders m)
abbrev column (B C m : ℕ) (j : ℕ) :=
  ↥(rect (A.base.width B j - A.charge m j) (C+1-A.power m j * e))
abbrev filling (B C m : ℕ) := (j : A.steps m) → A.column B C m j
abbrev slots (B C m : ℕ) := (j : A.steps m) → ↥(rect (A.base.width B j) (C+1))
def entry (m j k : ℕ) : Row :=
  (Polynomial.X^k * A.block m k).coeff j
theorem entry_le (m : ℕ) {j k : ℕ} (hk : j < k) : A.entry m j k = 0 := by
  rw [entry, Polynomial.coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt hk)]
theorem entry_diag (m j : ℕ) : A.entry m j j ≠ 0 := by
  rw [entry, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  exact A.block_ne m j
theorem entry_room (j k : ℕ) (p : A.column B C m k) :
    A.entry m j k * p.val ∈ rect (A.base.width B j) (C+1) := by
  rcases lt_or_ge j k with hh|hh
  · rw [A.entry_le _ hh,zero_mul]
    exact Submodule.zero_mem _
  rw [entry, Polynomial.coeff_X_pow_mul',ite_eq_left hh]
  have hw : A.base.width B k ≤ A.base.width B j := by
    unfold Station.width
    split <;> omega
  have hb := A.block_band m k (j-k)
  exact rect_mul p.property (by omega) (by omega)
def vector (b : A.filling B C m) (j : A.steps m) : Row :=
  ∑ k : A.steps m, A.entry m j k * (b k).val
theorem vector_room (b : A.filling B C m) (j : A.steps m) :
    A.vector b j ∈ rect (A.base.width B j) (C+1) :=
  Submodule.sum_mem _ (fun k _ => A.entry_room j k (b k))
theorem vector_ne (b : A.filling B C m) (hb : ∀ j, A.vector b j = 0) : b = 0 := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply Subtype.ext
    have hz := hb i
    rw [vector, Finset.sum_eq_single i] at hz
    · exact (mul_eq_zero.mp hz).resolve_left (A.entry_diag _ _)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h₁|h₁
      · have hz' : (b k).val = 0 := congrArg Subtype.val (ih k h₁)
        rw [hz',mul_zero]
      · rw [A.entry_le _ h₁,zero_mul]
    · exact fun hh => (hh (mem_univ i)).elim
def operator (B C D h m : ℕ) : Series B C D h × A.filling B C m →ₗ[L] A.slots B C m where
  toFun p j := ⟨row A.base.x A.base.base j p.1 - A.vector p.2 j,
    Submodule.sub_mem _ ((A.base.clause B C D h m A.cap j).shape p.1) (A.vector_room p.2 j)⟩
  map_add' p q := by
    ext j : 1
    apply Subtype.ext
    simp only [vector, Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
      map_add,mul_add,sum_add_distrib]
    abel
  map_smul' a p := by
    ext j : 1
    apply Subtype.ext
    simp only [vector,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      map_smul, RingHom.id_apply,smul_sub,mul_smul_comm,smul_sum]
def polynomial (b : A.filling B C m) : Wall :=
  ∑ k : A.steps m, Polynomial.X^(k:ℕ) * A.block m k * Polynomial.C (b k).val
theorem polynomial_coeff (b : A.filling B C m) (j : A.steps m) :
    (A.polynomial b).coeff j = A.vector b j := by
  rw [polynomial,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_mul_C,vector,entry]
theorem room (B C D h m : ℕ) :
    finrank L (A.slots B C m) ≤ A.bill B C D h m + finrank L (A.filling B C m) := by
  rw [finrank_pi_fintype,finrank_pi_fintype,bill,← sum_add_distrib]
  simp only [column,rect_finrank,Clause.cost,clause]
  exact sum_le_sum fun i _ => by omega
end Bundle
end Sheet
end Quartz72
end
end

/- QuartzBundleRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Bundle
variable {ι : Type} [Fintype ι] {W : Type} [AddCommGroup W] [Module L W] [Module.Finite L W]
variable (A : ι → Bundle e)
abbrev packing (B C m : ℕ) := (i : ι) → (A i).filling B C m
abbrev slice (B C m : ℕ) := (i : ι) → (A i).slots B C m
def combine (B C D h m : ℕ) :
    Series B C D h × packing A B C m →ₗ[L] slice A B C m :=
  LinearMap.pi fun i => ((A i).operator B C D h m).comp
    ((LinearMap.fst L _ _).prod ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def satisfies (S : Bundle e) (m : ℕ) (Q : Series B C D h) :=
  ∃ b : S.filling B C m, Polynomial.X ^ S.orders m ∣
    site S.base.x S.base.base Q - S.polynomial b
theorem choose (m : ℕ) (P : Series B C D h →ₗ[L] W)
    (hc : (∑ i, (A i).bill B C D h m) + finrank L W < finrank L (Series B C D h)) :
    ∃ Q : Series B C D h, Q ≠ 0 ∧ P Q = 0 ∧ ∀ i, (A i).satisfies m Q := by
  let F := P.comp (LinearMap.fst L _ (packing A B C m))
  let M := (combine A B C D h m).prod F
  have hd : finrank L (slice A B C m × W) <
      finrank L (Series B C D h × packing A B C m) := by
    rw [finrank_prod,finrank_prod,finrank_pi_fintype]
    conv_rhs => rhs; rw [finrank_pi_fintype]
    refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
    rw [add_right_comm (∑ i, (A i).bill B C D h m),← sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_sum fun i _ => (A i).room B C D h m) _
  obtain ⟨⟨Q,b⟩,hab,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M) hd)
  have ha := congrArg Prod.fst (LinearMap.mem_ker.mp hab)
  have he (i : ι) (j : (A i).steps m) :
      row (A i).base.x (A i).base.base j Q = (A i).vector (b i) j := by
    exact sub_eq_zero.mp (congrArg Subtype.val (congrFun (congrFun ha i) j))
  refine ⟨Q,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),?_⟩
  · intro hQ
    apply hn
    refine Prod.ext hQ ?_
    funext i
    exact (A i).vector_ne (b i) fun j => by rw [←he, hQ,map_zero]
  · intro i
    refine ⟨b i,Polynomial.X_pow_dvd_iff.mpr ?_⟩
    intro j hj
    rw [Polynomial.coeff_sub,sub_eq_zero]
    exact (he i ⟨j,hj⟩).trans ((A i).polynomial_coeff (b i) ⟨j,hj⟩).symm
end Bundle
namespace Bundle
variable {A : Bundle e} {Q : Series B C D h} {f : Polynomial L} {z : L}
theorem recover (hq : A.satisfies m Q) (u : Polynomial L)
    (hu : pour u z A.base.base = Polynomial.taylor A.base.x f)
    (d : ℕ) (hd : d ≤ A.orders m)
    (hw : ∀ k, Polynomial.X^(d-k) ∣ pour u z (A.block m k)) :
    (Polynomial.X - Polynomial.C A.base.x)^d ∣ read Q f z := by
  obtain ⟨b,hb⟩ := hq
  have ht := map_dvd (pour u z) hb
  rw [map_pow,pour_X,map_sub,pour_site Q u f z _ _ hu] at ht
  have ht' : Polynomial.X^d ∣ pour u z (A.polynomial b) := by
    rw [polynomial,map_sum]
    refine Finset.dvd_sum fun k _ => ?_
    rw [map_mul,map_mul,map_pow,pour_X]
    apply dvd_mul_of_dvd_left
    have hp := mul_dvd_mul (dvd_refl ((Polynomial.X : Polynomial L)^(k:ℕ))) (hw k)
    rw [←pow_add] at hp
    exact (pow_dvd_pow _ (by omega : d ≤ (k:ℕ) + (d - (k:ℕ)))).trans hp
  exact remove_taylor ((dvd_sub_left ht').mp ((pow_dvd_pow _ hd).trans ht))
theorem value_hit (hs : A.base.slope = false) (hq : A.satisfies m Q)
    (hh : f.eval A.base.x = A.base.y) (z : L) :
    (Polynomial.X - Polynomial.C A.base.x)^(m+A.cap) ∣ read Q f z := by
  let u := Polynomial.taylor A.base.x f
  have hp : pour u z A.base.base = Polynomial.taylor A.base.x f := by
    simp only [Station.base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
  have hc : Polynomial.X ∣ fall u z (offset A.base.y) := by
    apply fall_dvd
    rw [offset,map_sub,eval_X,eval_C]
    change u.eval 0 - A.base.y = 0
    exact sub_eq_zero.mpr ((taylor_0 _ _).trans hh)
  refine recover hq u hp (m+A.cap) le_rfl ?_
  intro k
  simp only [block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,pour_C]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _
theorem vanish (ht : A.covers f z) (hq : A.satisfies m Q) :
    (Polynomial.X - Polynomial.C A.base.x)^(A.term m f) ∣ read Q f z := by
  unfold term
  split
  · exact value_hit A.plain hq ‹_› z
  · rename_i he
    rw [zero_add]
    have hp : pour (Polynomial.taylor A.base.x f) z A.base.base = Polynomial.taylor A.base.x f := by
      simp only [Station.base,A.plain,Bool.false_eq_true,ite_false,pour_axis]
    refine recover hq _ hp _ (Nat.le_add_left ..) ?_
    intro k
    rw [block,map_mul]
    exact dvd_mul_of_dvd_right (ht he _ (Nat.sub_le ..)) _
end Bundle
end Sheet
end Quartz72
end
end

/- QuartzBundlePost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m e : ℕ}
namespace Bundle
variable {w₁ w₂ : ℕ} {ι : Type} [Fintype ι]
abbrev grid (A : ι → Bundle e) : ι → Station 2 3 e := fun i => (A i).base
theorem read_poles {Q : Series B C D h} {P : Pole w₁} {R : Pole w₂}
    (A : ι → Bundle e) (ha : Function.Injective fun i => (A i).base.x)
    (hp : avoids P (grid A)) (hr : avoids R (grid A)) (hpr : IsCoprime P.divisor R.divisor)
    (f : Polynomial L) (z : L) (hf : f.natDegree ≤ D)
    (hw : ∀ i, (A i).covers f z) (hs : ∀ i, (A i).satisfies m Q)
    (hw₁ : P.works f z) (hw₂ : R.works f z)
    (hx : P.project B C D h Q = 0) (hy : R.project B C D h Q = 0)
    (hc : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + ∑ i, (A i).term m f) :
    read Q f z = 0 := by
  let j (i : ι) := (A i).term m f
  let b (i : ι) := (Polynomial.X - Polynomial.C (A i).base.x)^j i
  have hd : (∏ i, b i) ∣ read Q f z :=
    Fintype.prod_dvd_of_coprime (fun i k hik =>
      (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i => Bundle.vanish (hw i) (hs i))
  have he : (∏ i, b i).natDegree = ∑ i, (A i).term m f := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp only [b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  have h₀ : P.divisor ^ B * R.divisor ^ B ∣ read Q f z :=
    hpr.pow.mul_dvd (P.read_dvd hx hw₁) (R.read_dvd hy hw₂)
  have h₁ := ((coprime_grid (B := B) hp j).mul_left
    (coprime_grid (B := B) hr j)).mul_dvd h₀ hd
  by_contra hn
  have hb : ∏ i, b i ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
  have h₂ := Polynomial.natDegree_le_of_dvd h₁ hn
  change (P.divisor ^ B * R.divisor ^ B * ∏ i, b i).natDegree ≤ _ at h₂
  rw [Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
    Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
  exact (hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (read_degree Q z hf))
theorem interpolation_poles (P : Pole w₁) (R : Pole w₂)
    (A : ι → Bundle e) (ha : Function.Injective fun i => (A i).base.x)
    (hp : avoids P (grid A)) (hr : avoids R (grid A)) (hpr : IsCoprime P.divisor R.divisor)
    (B C D m a h : ℕ)
    (hh : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + (a*m + (∑ i, (A i).cap)))
    (hd : (∑ i, (A i).bill B C D h m) +
      (Pole.size B C w₁ P.divisor.natDegree + Pole.size B C w₂ R.divisor.natDegree) <
      finrank L (Series B C D h)) :
    ∃ H : Law, H ≠ 0 ∧ H.degreeOf 0 ≤ B ∧ H.degreeOf 1 = 0 ∧ H.degreeOf 2 = 0 ∧
      H.degreeOf 3 ≤ C ∧ ∀ (g : Decoders) (z : K),
        let f := liftPoly (g z)
        let l := algebraMap K L z
        f.natDegree ≤ D → a ≤ score (grid A) f → (∀ i, (A i).covers f l) →
        P.works f l → R.works f l → eval (Curve.scalarPoint g z) H = 0 := by
  let M := (P.project B C D h).prod (R.project B C D h)
  rw [← P.project_dim,← R.project_dim,← finrank_prod] at hd
  obtain ⟨Q,hQ,hM,hs⟩ := Bundle.choose A m M hd
  obtain ⟨h₀,h₁,h₂,h₃⟩ := law_degree Q
  refine ⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
  intro g z f l hf hh' hw hw₁ hw₂
  rw [law_eval,read_poles A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
    (congrArg Prod.snd hM),map_zero]
  simp only [term,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end Bundle
end Sheet
end Quartz72
end
end

/- QuartzBundleCost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Bundle
variable (A : Bundle e)
def fee₀ (B m : ℕ) :=
  ∑ j ∈ range (A.orders m), (A.base.width B j - (A.base.width B j - A.charge m j))
def fee₁ (B m : ℕ) :=
  ∑ j ∈ range (A.orders m), (A.base.width B j - A.charge m j) * A.power m j
theorem bill_le (B C D h m : ℕ) :
    A.bill B C D h m ≤ A.fee₀ B m * (C+1) + A.fee₁ B m * e := by
  unfold bill fee₀ fee₁
  rw [sum_mul,sum_mul,← sum_add_distrib,← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun j _ => cost_estimate (A.base.width B j) (C+1)
    (A.charge m j) (A.power m j) e
theorem finrank_lower74 (C D h : ℕ) :
    (C+1) * (75*h) ≤ finrank L (Series 74 C D h) + (C+1) * (D*2775) := by
  rw [dimension,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hs : (∑ j : Fin (74+1), (j:ℕ)) = 2775 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j)]
    decide
  have h₀ := sum_le_sum (s := (univ : Finset (Fin (74+1))))
    (fun j _ => (show h ≤ h-D*(j:ℕ)+D*(j:ℕ) by omega))
  rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
  exact h₀
theorem size74 (C w n : ℕ) :
    Pole.size 74 C w n = (C+1)*2775*n + w*137825*n := by
  have h₁ : (∑ i ∈ range 75, (74-i)) = 2775 := by decide
  have h₂ : (∑ i ∈ range 75, (74-i)^2) = 137825 := by decide
  calc
    _ = ∑ i ∈ range 75, ((C+1)*(74-i)*n + w*(74-i)^2*n) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,h₁,h₂]
def bonus (d : ℕ) := if 4 ≤ d then 24 else if 3 ≤ d then 10 else 0
def spanAt (d k : ℕ) :=
  if 4 ≤ d then k/3 + (if k%3 = 0 then 0 else 1) else 2*k
def powerAt (d k : ℕ) :=
  if 4 ≤ d then 6*(k/3) + (if k%3 = 2 then 3 else k%3) else k
structure Fits (d : ℕ) : Prop where
  cap : A.cap = bonus d
  span : A.span = spanAt d
  power : A.seedCost = powerAt d
theorem local_bill (d : ℕ) (hf : A.Fits d) (D h : ℕ) :
    A.bill 74 (400*e) D h 42 ≤
      903*(400*e+1) + (if 3 ≤ d then 585*(400*e+1)+660*e else 0) +
        (if 4 ≤ d then 831*(400*e+1)+5620*e else 0) := by
  refine (A.bill_le ..).trans ?_
  have hf₀ : A.fee₀ 74 42 = if 4 ≤ d then 2319 else if 3 ≤ d then 1488 else 903 := by
    simp only [fee₀,orders,Station.width,A.plain,Bool.false_eq_true,ite_false,
      charge,hf.cap,hf.span,bonus,spanAt]
    by_cases h4 : 4 ≤ d
    · simp only [h4,ite_true]; decide
    by_cases h3 : 3 ≤ d <;> simp only [h4,h3,ite_false,ite_true] <;> decide
  have hf₁ : A.fee₁ 74 42 = if 4 ≤ d then 6280 else if 3 ≤ d then 660 else 0 := by
    simp only [fee₁,orders,Station.width,A.plain,Bool.false_eq_true,ite_false,
      charge,power,hf.cap,hf.span,hf.power,bonus,spanAt,powerAt]
    by_cases h4 : 4 ≤ d
    · simp only [h4,ite_true]; decide
    by_cases h3 : 3 ≤ d <;> simp only [h4,h3,ite_false,ite_true] <;> decide
  rw [hf₀,hf₁]
  split_ifs <;> omega
end Bundle
end Sheet
end Quartz72
end
end

/- QuartzBundleTest -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Bundle
variable {x y : L} {S : Polynomial L → L → Prop} {n d a k b : ℕ}
def Possible (x y : L) (e d : ℕ) (S : Polynomial L → L → Prop) : Prop :=
  ∃ A : Bundle e, A.base.x = x ∧ A.base.y = y ∧ A.Fits d ∧
    ∀ f z, S f z → A.covers f z
structure Test (x y : L) (S : Polynomial L → L → Prop) (n d b : ℕ) where
  w : Wall
  nz : w.coeff 0 ≠ 0
  bd : Band 0 d b w
  check : ∀ f z, S f z → f.eval x ≠ y →
    Polynomial.X^n ∣ pour (Polynomial.taylor x f) z w
namespace Test
def weaken (t : Test x y S n d b) {d' b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    Test x y S n d' b' := ⟨t.w,t.nz,t.bd.mono hd hb,t.check⟩
def unit : Test x y S 0 0 0 where
  w := Polynomial.C 1
  nz := by simp
  bd := Band.C (by simp) (by simp)
  check := by intro f z _ _; rw [pow_zero]; exact one_dvd _
def pow (t : Test x y S n d b) (k : ℕ) : Test x y S (n*k) (d*k) (b*k) where
  w := t.w ^ k
  nz := by
    have hz := t.nz
    rw [Polynomial.coeff_zero_eq_eval_zero] at hz
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow]
    exact pow_ne_zero _ hz
  bd := t.bd.pow k
  check := by
    intro f z h hm
    rw [map_pow,pow_mul]
    exact pow_dvd_pow_of_dvd (t.check f z h hm) _
def mul {m u v : ℕ} (t : Test x y S n d b) (t' : Test x y S m u v) :
    Test x y S (n+m) (d+u) (b+v) where
  w := t.w*t'.w
  nz := by
    have hz := t.nz
    have hz' := t'.nz
    rw [Polynomial.coeff_zero_eq_eval_zero] at hz hz'
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul]
    exact mul_ne_zero hz hz'
  bd := t.bd.mul t'.bd
  check := by
    intro f z h hm
    rw [map_mul,pow_add]
    exact mul_dvd_mul (t.check f z h hm) (t'.check f z h hm)
end Test
theorem possible (T : ∀ k, Nonempty (Test x y S k (spanAt d k) (powerAt d k*e))) :
    Possible x y e d S := by
  let W (k : ℕ) := Classical.choice (T k)
  let base : Station 2 3 e := ⟨x,y,false,1,one_ne_zero,by simp,by simp⟩
  refine ⟨⟨base,rfl,bonus d,fun k => (W k).w,spanAt d,powerAt d,
    fun k => (W k).nz,fun k => (W k).bd⟩,rfl,rfl,⟨rfl,rfl,rfl⟩,?_⟩
  intro f z hf hm k hk
  have hc := (W k).check f z hf hm
  exact hc
theorem possible_low (hx : d ≤ 2) : Possible x y e d S := by
  let base : Station 2 3 e := ⟨x,y,false,1,one_ne_zero,by simp,by simp⟩
  refine ⟨⟨base,rfl,bonus d,fun _ => Polynomial.C 1,spanAt d,powerAt d,
    fun k => by simp, fun k => Band.C (by simp) (by simp)⟩,rfl,rfl,⟨rfl,rfl,rfl⟩,?_⟩
  intro f z hf hm k hk
  change k ≤ bonus d at hk
  have hb : bonus d = 0 := by unfold bonus; split_ifs <;> omega
  rw [show k = 0 by omega,pow_zero]
  exact one_dvd _
theorem possible_three (t : Test x y S 1 2 e) : Possible x y e 3 S := by
  apply possible
  intro k
  have he := t.pow k
  rw [one_mul,Nat.mul_comm e k] at he
  exact ⟨he⟩
theorem possible_four (t : Test x y S 1 1 e) (u : Test x y S 2 1 (3*e))
    (v : Test x y S 3 1 (6*e)) : Possible x y e 4 S := by
  apply possible
  intro k
  have tr : Nonempty (Test x y S (k%3) (if k%3 = 0 then 0 else 1)
      ((if k%3 = 2 then 3 else k%3)*e)) := by
    rcases show k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 by omega with h|h|h
    · simpa only [h,ite_true,zero_mul,show ¬ (0:ℕ)=2 by decide,ite_false] using
        (⟨Test.unit⟩ : Nonempty (Test x y S 0 0 0))
    · simpa [h] using (⟨t⟩ : Nonempty (Test x y S 1 1 e))
    · simpa [h] using (⟨u⟩ : Nonempty (Test x y S 2 1 (3*e)))
  obtain ⟨w⟩ := tr
  have ht := (v.pow (k/3)).mul w
  rw [Nat.div_add_mod,one_mul,mul_assoc,Nat.mul_comm e (k/3),
      ← mul_assoc,← Nat.add_mul] at ht
  exact ⟨ht⟩
end Bundle
end Sheet
end Quartz72
end
end
end

-- Source module RevisedSky068
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzStamp -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
def tint : Polynomial L →+* Row := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
def dye : Polynomial L →+* Wall := Polynomial.C.comp tint
theorem tint_C (a : L) : tint (Polynomial.C a) = MvPolynomial.C a := Polynomial.eval₂_C ..
theorem tint_X : tint Polynomial.X = MvPolynomial.X 1 := Polynomial.eval₂_X ..
theorem tint_ne {P : Polynomial L} (hn : P ≠ 0) : tint P ≠ 0 := by
  let E : Row →+* Polynomial L := MvPolynomial.eval₂Hom Polynomial.C ![0,Polynomial.X]
  have he : E.comp tint = RingHom.id (Polynomial L) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,tint_C,RingHom.id_apply]
      exact MvPolynomial.eval₂Hom_C ..
    · rw [RingHom.comp_apply,tint_X,RingHom.id_apply]
      exact MvPolynomial.eval₂Hom_X' ..
  intro hz
  apply hn
  rw [← RingHom.id_apply (α := Polynomial L) P,← he,RingHom.comp_apply,hz,map_zero]
theorem tint_degree (P : Polynomial L) (i : Fin 2) :
    degreeOf i (tint P) ≤ P.natDegree * degreeOf i (MvPolynomial.X 1 : Row) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  rw [map_mul,tint_C,map_pow,tint_X]
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  exact (degreeOf_pow_le ..).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hd)))
theorem tint_zero (P : Polynomial L) : degreeOf 0 (tint P) = 0 := by
  have h := tint_degree P 0
  rw [degreeOf_X_of_ne (by decide),mul_zero] at h
  exact Nat.eq_zero_of_le_zero h
theorem dye_band {P : Polynomial L} {n : ℕ} (hd : P.natDegree ≤ n) :
    Band 0 0 n (dye P) := by
  have h := tint_degree P 1
  rw [degreeOf_X_self,mul_one] at h
  exact Band.C (tint_zero P).le (h.trans hd)
theorem dye_coeff (P : Polynomial L) : (dye P).coeff 0 = tint P := Polynomial.coeff_C_zero
theorem dye_read (P u : Polynomial L) (z : L) :
    pour u z (dye P) = Polynomial.C (P.eval z) := by
  rw [dye,RingHom.comp_apply,pour_C]
  have he : (fall u z).comp tint = Polynomial.C.comp (Polynomial.evalRingHom z) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,tint_C,RingHom.comp_apply,Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
      exact MvPolynomial.eval₂Hom_C ..
    · rw [RingHom.comp_apply,tint_X,RingHom.comp_apply,Polynomial.coe_evalRingHom,
        Polynomial.eval_X]
      exact MvPolynomial.eval₂Hom_X' ..
  exact DFunLike.congr_fun he P
theorem time_band : Band 0 0 0 Polynomial.X := by
  intro j
  rw [Polynomial.coeff_X]
  split <;> simp
end Stamp
end Sheet
end Quartz72
end
end

/- QuartzRigidData -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open K1_14 (L liftPoly)
open scoped Classical Polynomial
namespace Rigid
open Polynomial
structure Data (R : Type) where
  k : R
  l : R
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  h : R
namespace Data
variable {R S : Type} [CommRing R] [CommRing S]
def map (φ : R →+* S) (D : Data R) : Data S :=
  ⟨φ D.k,φ D.l,φ D.a,φ D.b,φ D.c,φ D.d,φ D.e,φ D.f,φ D.g,φ D.h⟩
def alpha (D : Data R) := D.a*D.l^2 - D.c*D.k*D.l - D.d*D.k^2
def beta (D : Data R) :=
  5*D.alpha^2 + 2*(-D.a*D.l^2 + (D.b+3*D.c)*D.k*D.l+4*D.d*D.k^2)*D.alpha +
    4*D.k*D.l*(D.e*D.l^3 + D.f*D.k*D.l^2 + D.g*D.k^2*D.l + D.h*D.k^3)
def lower (D : Data R) (u : R) := u^3*(D.l*u-D.k)
def first (D : Data R) (u v : R) := -D.a*u^2 + D.c*u^3 + D.d*u^4 + D.k*u^2*v
def next (D : Data R) (u v : R) :=
  D.e*u + D.f*u^2 + D.g*u^3 + D.h*u^4 + (D.a*u+D.b*u^2)*v
def residual (D : Data R) (t u v : R) := D.lower u+t*D.first u v+t^2*D.next u v
def one (D : Data R) (U M : R) := D.l*U-D.k*M
def two (D : Data R) (T U M : R) := 2*D.k*D.l*D.one U M-T*D.alpha*M
def three (D : Data R) (T U M : R) := 6*D.k^2*D.l*D.two T U M+T^2*D.beta*M
theorem map_alpha (φ : R →+* S) (D : Data R) : φ D.alpha = (D.map φ).alpha := by
  simp only [alpha,map,map_sub,map_mul,map_pow]
theorem map_beta (φ : R →+* S) (D : Data R) : φ D.beta = (D.map φ).beta := by
  simp only [beta,map_alpha,map,map_add,map_mul,map_pow,map_neg,map_ofNat]
theorem map_one (φ : R →+* S) (D : Data R) (U M : R) :
    φ (D.one U M) = (D.map φ).one (φ U) (φ M) := by
  simp only [one,map,map_sub,map_mul]
theorem map_two (φ : R →+* S) (D : Data R) (T U M : R) :
    φ (D.two T U M) = (D.map φ).two (φ T) (φ U) (φ M) := by
  simp only [two,map_alpha,map_one,map,map_sub,map_mul,map_ofNat]
theorem map_three (φ : R →+* S) (D : Data R) (T U M : R) :
    φ (D.three T U M) = (D.map φ).three (φ T) (φ U) (φ M) := by
  simp only [three,map_beta,map_two,map,map_add,map_mul,map_pow,map_ofNat]
end Data
end Rigid
end Quartz72
end
end

/- QuartzStampBand -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
open Rigid
variable {P Q : Wall} {u w n : ℕ}
theorem Band.sub (hp : Band 0 u v P) (hq : Band 0 u v Q) : Band 0 u v (P-Q) := by
  intro j
  rw [Polynomial.coeff_sub]
  exact ⟨(degreeOf_sub_le ..).trans (max_le (hp j).1 (hq j).1),
    (degreeOf_sub_le ..).trans (max_le (hp j).2 (hq j).2)⟩
theorem Band.neg (hp : Band 0 u v P) : Band 0 u v (-P) := by
  intro j
  rw [Polynomial.coeff_neg,degreeOf_neg,degreeOf_neg]
  exact hp _
theorem Band.numeral (n : ℕ) : Band 0 0 0 (n : Wall) := by
  rw [← map_natCast Polynomial.C,← map_natCast (MvPolynomial.C : L →+* Row)]
  exact Band.C (by rw [degreeOf_C]) (by rw [degreeOf_C])
namespace Stamp
structure Sized (D : Data Wall) (n : ℕ) : Prop where
  k : Band 0 0 n D.k
  l : Band 0 0 n D.l
  a : Band 0 0 n D.a
  b : Band 0 0 n D.b
  c : Band 0 0 n D.c
  d : Band 0 0 n D.d
  e : Band 0 0 n D.e
  f : Band 0 0 n D.f
  g : Band 0 0 n D.g
  h : Band 0 0 n D.h
variable {D : Data Wall}
theorem Sized.alpha (hd : Sized D n) : Band 0 0 (3*n) D.alpha := by
  refine Band.sub (Band.sub ?_ ?_) ?_
  · exact (hd.a.mul (hd.l.pow 2)).mono le_rfl (by omega)
  · exact ((hd.c.mul hd.k).mul hd.l).mono le_rfl (by omega)
  · exact (hd.d.mul (hd.k.pow 2)).mono le_rfl (by omega)
theorem Sized.beta (hd : Sized D n) : Band 0 0 (6*n) D.beta := by
  have h₂ : Band 0 0 0 (2 : Wall) := Band.numeral 2
  have h₃ : Band 0 0 0 (3 : Wall) := Band.numeral 3
  have h₄ : Band 0 0 0 (4 : Wall) := Band.numeral 4
  have h₅ : Band 0 0 0 (5 : Wall) := Band.numeral 5
  have hs : Band 0 0 (3*n)
      (-D.a*D.l^2+(D.b+3*D.c)*D.k*D.l+4*D.d*D.k^2) := by
    refine Band.add (Band.add ?_ ?_) ?_
    · exact (hd.a.neg.mul (hd.l.pow 2)).mono le_rfl (by omega)
    · exact (((hd.b.add ((h₃.mul hd.c).mono le_rfl (by omega))).mul hd.k).mul hd.l).mono
        le_rfl (by omega)
    · exact ((h₄.mul hd.d).mul (hd.k.pow 2)).mono le_rfl (by omega)
  have ht : Band 0 0 (4*n)
      (D.e*D.l^3 + D.f*D.k*D.l^2 + D.g*D.k^2*D.l + D.h*D.k^3) := by
    refine Band.add (Band.add (Band.add ?_ ?_) ?_) ?_
    · exact (hd.e.mul (hd.l.pow 3)).mono le_rfl (by omega)
    · exact ((hd.f.mul hd.k).mul (hd.l.pow 2)).mono le_rfl (by omega)
    · exact ((hd.g.mul (hd.k.pow 2)).mul hd.l).mono le_rfl (by omega)
    · exact (hd.h.mul (hd.k.pow 3)).mono le_rfl (by omega)
  refine Band.add (Band.add ?_ ?_) ?_
  · exact (h₅.mul (hd.alpha.pow 2)).mono le_rfl (by omega)
  · exact ((h₂.mul hs).mul hd.alpha).mono le_rfl (by omega)
  · exact (((h₄.mul hd.k).mul hd.l).mul ht).mono le_rfl (by omega)
variable {U M : Wall}
theorem Sized.one (hd : Sized D n) (hy : Band 0 1 1 U) (hm : Band 0 0 0 M) :
    Band 0 1 (n+2) (D.one U M) :=
  ((hd.l.mul hy).mono (by decide) (by omega)).sub ((hd.k.mul hm).mono (by decide) (by omega))
theorem Sized.two (hd : Sized D n) (hy : Band 0 1 1 U) (hm : Band 0 0 0 M) :
    Band 0 1 (3*(n+2)) (D.two Polynomial.X U M) := by
  have h₂ : Band 0 0 0 (2 : Wall) := Band.numeral 2
  exact ((((h₂.mul hd.k).mul hd.l).mul (hd.one hy hm)).mono (by decide) (by omega)).sub
    (((time_band.mul hd.alpha).mul hm).mono (by decide) (by omega))
theorem Sized.three (hd : Sized D n) (hy : Band 0 1 1 U) (hm : Band 0 0 0 M) :
    Band 0 1 (6*(n+2)) (D.three Polynomial.X U M) := by
  have h₆ : Band 0 0 0 (6 : Wall) := Band.numeral 6
  exact ((((h₆.mul (hd.k.pow 2)).mul hd.l).mul (hd.two hy hm)).mono (by decide) (by omega)).add
    ((((time_band.pow 2).mul hd.beta).mul hm).mono (by decide) (by omega))
end Stamp
end Sheet
end Quartz72
end
end

/- QuartzStampForce -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
open Rigid
structure Ground (U M : Wall) : Prop where
  up : Band 0 1 1 U
  down : Band 0 0 0 M
  level : degreeOf 0 (U.eval 0) = 1
  nz : M.eval 0 ≠ 0
variable {U M : Wall}
theorem Ground.top (h : Ground U M) : U.eval 0 ≠ 0 := by
  intro he
  have ht := h.level
  rw [he,degreeOf_zero] at ht
  exact Nat.zero_ne_one ht
theorem Ground.bottom (h : Ground U M) : degreeOf 0 (M.eval 0) = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact Nat.eq_zero_of_le_zero (h.down 0).1
theorem Ground.one_ne (h : Ground U M) {a b : Polynomial L} (hn : a ≠ 0 ∨ b ≠ 0) :
    tint b*U.eval 0-tint a*M.eval 0 ≠ 0 := by
  intro he
  have ht := sub_eq_zero.mp he
  by_cases hb : b = 0
  · rw [hb,map_zero,zero_mul] at ht
    exact mul_ne_zero (tint_ne (hn.resolve_right (not_not.mpr hb))) h.nz ht.symm
  have hu := congrArg (degreeOf 0) ht
  rw [degreeOf_mul_eq (tint_ne hb) h.top,tint_zero,h.level] at hu
  have hv := degreeOf_mul_le 0 (tint a) (M.eval 0)
  rw [tint_zero,h.bottom] at hv
  omega
def quad {R : Type} [CommRing R] (a b c U M : R) := c*U^2 + (b*U*M+a*M^2)
theorem Ground.quad_ne (h : Ground U M) {a b c : Polynomial L}
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    quad (tint a) (tint b) (tint c) (U.eval 0) (M.eval 0) ≠ 0 := by
  have h₀ : degreeOf 0 (tint a*M.eval 0^2) ≤ 0 := by
    refine (degreeOf_mul_le ..).trans ?_
    rw [tint_zero,degreeOf_pow_eq _ _ _ h.nz,h.bottom]
  unfold quad
  by_cases hc : c = 0
  · rw [hc,map_zero,zero_mul,zero_add]
    by_cases hb : b = 0
    · rw [hb,map_zero,zero_mul,zero_mul,zero_add]
      exact mul_ne_zero (tint_ne (by tauto : a ≠ 0)) (pow_ne_zero _ h.nz)
    have h₁ : degreeOf 0 (tint b*U.eval 0*M.eval 0) = 1 := by
      rw [degreeOf_mul_eq (mul_ne_zero (tint_ne hb) h.top) h.nz,
        degreeOf_mul_eq (tint_ne hb) h.top,h.bottom,h.level,tint_zero]
    intro hz
    have he := degreeOf_add_eq_of_degreeOf_lt (h₀.trans_lt (show 0 < degreeOf 0 (tint b*U.eval 0*M.eval 0) by rw [h₁]; decide))
    rw [hz,degreeOf_zero,h₁] at he
    exact Nat.zero_ne_one he
  have h₁ : degreeOf 0 (tint b*U.eval 0*M.eval 0) ≤ 1 := by
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_mul_le ..) le_rfl).trans ?_)
    rw [tint_zero,h.level,h.bottom]
  have h₂ : degreeOf 0 (tint c*U.eval 0^2) = 2 := by
    rw [degreeOf_mul_eq (tint_ne hc) (pow_ne_zero _ h.top),degreeOf_pow_eq _ _ _ h.top,
      tint_zero,h.level]
  intro hz
  have h₃ : degreeOf 0 (tint b*U.eval 0*M.eval 0+tint a*M.eval 0^2) ≤ 1 :=
    (degreeOf_add_le ..).trans (max_le h₁ (h₀.trans (by decide)))
  have he := degreeOf_add_eq_of_degreeOf_lt (h₃.trans_lt (show 1 < degreeOf 0 (tint c*U.eval 0^2) by rw [h₂]; decide))
  rw [hz,degreeOf_zero,h₂] at he
  exact (by decide : (0 : ℕ) ≠ 2) he
end Stamp
end Sheet
end Quartz72
end
end

/- QuartzRigid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open K1_14 (L liftPoly)
open scoped Classical
namespace Rigid
open Polynomial
theorem double_nz : (2 : L) ≠ 0 := by
  change ((2 : ℕ) : L) ≠ 0
  rw [Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
theorem six_nz : (6 : L) ≠ 0 := by
  change ((6 : ℕ) : L) ≠ 0
  rw [Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
theorem deriv₁ (u : Polynomial L) : u.derivative.eval 0 = u.coeff 1 := by
  rw [← coeff_zero_eq_eval_zero,coeff_derivative]
  simp
theorem deriv₂ (u : Polynomial L) : u.derivative.derivative.eval 0 = u.coeff 2 * 2 := by
  rw [deriv₁,coeff_derivative]
  norm_num
theorem cut₃ {u v w : Polynomial L} (hn : Polynomial.X^3 ∣ u + Polynomial.X*v + Polynomial.X^2*w) :
    u.eval 0 = 0 ∧ u.derivative.eval 0 + v.eval 0 = 0 ∧
      u.derivative.derivative.eval 0 + 2*v.derivative.eval 0 + 2*w.eval 0 = 0 := by
  have h₀ := X_pow_dvd_iff.mp hn 0 (by decide)
  have h₁ := X_pow_dvd_iff.mp hn 1 (by decide)
  have h₂ := X_pow_dvd_iff.mp hn 2 (by decide)
  rw [pow_two,mul_assoc Polynomial.X] at h₀ h₁ h₂
  simp only [coeff_add,coeff_X_mul,coeff_X_mul_zero,add_zero] at h₀ h₁ h₂
  rw [deriv₂,deriv₁,deriv₁,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero]
  refine ⟨?_,h₁,?_⟩
  · simpa using h₀
  · linear_combination 2*h₂
theorem join₃ {u : Polynomial L} (h₀ : u.eval 0 = 0) (h₁ : u.derivative.eval 0 = 0)
    (h₂ : u.derivative.derivative.eval 0 = 0) : Polynomial.X^3 ∣ u := by
  rw [ X_pow_dvd_iff]
  intro j hj
  interval_cases j
  · exact (coeff_zero_eq_eval_zero _).trans h₀
  · exact (deriv₁ _).symm.trans h₁
  · rw [deriv₂] at h₂
    exact (mul_eq_zero.mp h₂).resolve_right double_nz
end Rigid
end Quartz72
end
end

/- QuartzRigidJet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open K1_14 (L liftPoly)
open scoped Classical
namespace Rigid
open Polynomial
namespace Data
variable (D : Data L) (u : Polynomial L)
structure Step (D : Data L) (y w v : L) : Prop where
  root : D.l*y = D.k
  slope : 2*D.k*w - D.a + D.c*y + D.d*y^2 = 0
  second : 3*D.k*y*v + 10*D.k*w^2 + 2*(-D.a+(D.b+3*D.c)*y+4*D.d*y^2)*w +
    2*(D.e + D.f*y + D.g*y^2 + D.h*y^3) = 0
theorem firstJet (hy : u.eval 0 ≠ 0) (hs : D.l * u.eval 0 = D.k)
    (h : ((D.map C).lower u).derivative.eval 0 + ((D.map C).first u u.derivative).eval 0 = 0) :
    2*D.k*u.derivative.eval 0 - D.a + D.c*u.eval 0 + D.d*(u.eval 0)^2 = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  rw [mul_zero]
  simp only [lower,first,map,pow_succ,pow_zero,derivative_mul,derivative_C,
    map_sub,eval_mul,eval_add,eval_sub,eval_neg,eval_C,eval_zero,one_mul,
    zero_mul,zero_add] at h
  rw [← hs] at h ⊢
  linear_combination h
theorem secondJet (hy : u.eval 0 ≠ 0) (hs : D.l * u.eval 0 = D.k)
    (h : ((D.map C).lower u).derivative.derivative.eval 0 +
       2*((D.map C).first u u.derivative).derivative.eval 0 +
       2*((D.map C).next u u.derivative).eval 0 = 0) :
    3*D.k*u.eval 0*u.derivative.derivative.eval 0 + 10*D.k*(u.derivative.eval 0)^2 +
    2*(-D.a+(D.b+3*D.c)*u.eval 0+4*D.d*(u.eval 0)^2)*u.derivative.eval 0 +
    2*(D.e + D.f*u.eval 0 + D.g*(u.eval 0)^2 + D.h*(u.eval 0)^3) = 0 := by
  apply mul_left_cancel₀ hy
  rw [mul_zero]
  simp only [lower,first,next,map,pow_succ,pow_zero,derivative_mul,derivative_C,
    _root_.map_add,_root_.map_zero,_root_.map_sub,_root_.map_neg,eval_mul,eval_add,eval_sub,eval_neg,eval_C,eval_zero,
    one_mul,zero_mul,zero_add] at h
  rw [← hs] at h ⊢
  linear_combination h
theorem extract (hy : u.eval 0 ≠ 0)
    (h : Polynomial.X^3 ∣ (D.map C).residual Polynomial.X u u.derivative) :
    D.Step (u.eval 0) (u.derivative.eval 0) (u.derivative.derivative.eval 0) := by
  obtain ⟨h₀,h₁,h₂⟩ := cut₃ h
  simp only [lower,map,eval_mul,eval_pow,eval_sub,eval_C] at h₀
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ hy))
  exact ⟨hs,D.firstJet u hy hs h₁,D.secondJet u hy hs h₂⟩
variable {D} {y w v : L}
theorem Step.alpha_eq (hs : D.Step y w v) : D.alpha = 2*D.k*D.l^2*w := by
  have h := hs.slope
  rw [alpha,← hs.root]
  rw [← hs.root] at h
  linear_combination - D.l^2*h
theorem Step.beta_eq (hs : D.Step y w v) :
    12*D.k^3*D.l^3*v + 2*D.beta = 0 := by
  have h := hs.second
  rw [beta,hs.alpha_eq,← hs.root]
  rw [← hs.root] at h
  linear_combination 4*(D.l*y)*D.l^4*h
end Data
end Rigid
end Quartz72
end
end

/- QuartzRigidTest -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open K1_14 (L liftPoly)
open scoped Classical
namespace Rigid
open Polynomial
namespace Data
variable {D : Data L} {u : Polynomial L}
theorem join₂ {p : Polynomial L} (h₀ : p.eval 0 = 0) (h₁ : p.derivative.eval 0 = 0) :
    Polynomial.X^2 ∣ p := by
  rw [ X_pow_dvd_iff]
  intro j hj
  interval_cases j
  · exact (coeff_zero_eq_eval_zero _).trans h₀
  · exact (deriv₁ _).symm.trans h₁
def TrueAt (D : Data L) (u : Polynomial L) :=
  D.Step (u.eval 0) (u.derivative.eval 0) (u.derivative.derivative.eval 0)
theorem TrueAt.first (h : D.TrueAt u) : Polynomial.X ∣ (D.map C).one u 1 := by
  rw [ X_dvd_iff,coeff_zero_eq_eval_zero]
  simp only [one,map,eval_sub,eval_mul,eval_C,eval_one,mul_one]
  exact sub_eq_zero.mpr (Step.root h)
theorem TrueAt.second (h : D.TrueAt u) : Polynomial.X^2 ∣ (D.map C).two Polynomial.X u 1 := by
  apply join₂
  · simp only [two,one,map,eval_sub,eval_mul,eval_C,eval_one,mul_one,
      eval_X,Step.root h,sub_self,mul_zero,zero_mul]
  · rw [two,← map_alpha]
    simp only [one,map,map_sub,derivative_mul,derivative_one,derivative_X,derivative_C,
      derivative_ofNat,eval_sub,eval_mul,eval_C,eval_zero,eval_one,eval_ofNat,
      mul_zero,zero_mul,one_mul,mul_one,zero_add,add_zero,sub_zero]
    rw [Step.alpha_eq h]
    ring
theorem TrueAt.third (h : D.TrueAt u) : Polynomial.X^3 ∣ (D.map C).three Polynomial.X u 1 := by
  let t := (D.map C).two Polynomial.X u 1
  have h₀ : t.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact X_pow_dvd_iff.mp h.second 0 (by decide)
  have h₁ : t.derivative.eval 0 = 0 := by
    rw [deriv₁]
    exact X_pow_dvd_iff.mp h.second 1 (by decide)
  have h₂ : t.derivative.derivative.eval 0 = 2*D.k*D.l^2*u.derivative.derivative.eval 0 := by
    unfold t
    rw [two,← map_alpha]
    simp only [one,map,map_sub,map_add,map_zero,derivative_mul,derivative_one,derivative_X,
      derivative_C,derivative_ofNat,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero,
      eval_mul,eval_C,eval_ofNat]
    ring
  rw [three,← map_beta]
  change Polynomial.X^3 ∣ 6*C D.k^2*C D.l*t+Polynomial.X^2*C D.beta*1
  apply join₃
  · simp [h₀]
  · simp [derivative_mul,h₀,h₁,pow_two]
  · simp only [pow_two,map_add,map_zero,derivative_mul,derivative_one,derivative_X,
      derivative_C,derivative_ofNat,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,
      eval_add,eval_mul,eval_C,eval_one,eval_ofNat,h₂]
    linear_combination Step.beta_eq h
theorem TrueAt.measures (h : D.TrueAt u) (M : Polynomial L) :
    Polynomial.X^1 ∣ (D.map C).one (M*u) M ∧ Polynomial.X^2 ∣ (D.map C).two Polynomial.X (M*u) M ∧
      Polynomial.X^3 ∣ (D.map C).three Polynomial.X (M*u) M := by
  refine ⟨?_,?_,?_⟩
  · rw [pow_one,show (D.map C).one (M*u) M = M*(D.map C).one u 1 by unfold one; ring]
    exact dvd_mul_of_dvd_right h.first _
  · rw [show (D.map C).two Polynomial.X (M*u) M = M*(D.map C).two Polynomial.X u 1 by unfold two one; ring]
    exact dvd_mul_of_dvd_right h.second _
  · rw [show (D.map C).three Polynomial.X (M*u) M = M*(D.map C).three Polynomial.X u 1 by unfold three two one; ring]
    exact dvd_mul_of_dvd_right h.third _
end Data
end Rigid
end Quartz72
end
end

/- QuartzApex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
theorem vector_ext {a b c t i j k r : ℕ} :
    vector a b c t = vector i j k r ↔ a = i ∧ b = j ∧ c = k ∧ t = r := by
  constructor
  · intro h
    exact ⟨DFunLike.congr_fun h 0,DFunLike.congr_fun h 1,
      DFunLike.congr_fun h 2,DFunLike.congr_fun h 3⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl
theorem vector_repr (d : Exp) : d = vector (d 0) (d 1) (d 2) (d 3) := by
  ext i
  fin_cases i <;> rfl
namespace Apex
variable {u x z i j k r : ℕ} {P : Panel} {d : Exp}
theorem scale₀ (a : L) :
    scale (monomial (vector u 0 x z) a) = monomial (vector u 0 (x+u) z) a := by
  simp only [monomial4,map_mul,map_pow,scale_C,scale_u,scale_x,scale_z,map_one,
    vector₀,vector₁,vector₂,vector₃,pow_zero,pow_add,mul_pow]
  ring
theorem scale₁ (a : L) :
    scale (monomial (vector u 1 x z) a) =
      monomial (vector (u+1) 0 (x+u) z) a + monomial (vector u 1 (x+u+1) z) a := by
  simp only [monomial4,map_mul,map_pow,scale_C,scale_u,scale_v,scale_x,scale_z,
    vector₀,vector₁,vector₂,vector₃,pow_zero,pow_add,pow_one,mul_pow]
  ring
theorem cvec (a b c t i j k r : ℕ) (e : L) :
    (monomial (vector a b c t) e).coeff (vector i j k r) =
      if a = i ∧ b = j ∧ c = k ∧ t = r then e else 0 := by
  rw [coeff_monomial]
  split_ifs <;> first | rfl | simp_all only [vector_ext,not_true_eq_false]
theorem leading_one (hd : d 1 ≤ 1) (a : L) (i r : ℕ) :
    (scale (monomial d a)).coeff (vector (i+1) 0 i r) =
      (monomial d a).coeff (vector i 1 0 r) := by
  rw [vector_repr d]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
  · rw [h,scale₀,cvec,cvec]
    rw [ite_eq_right (show ¬(d 0 = i+1 ∧ 0=0 ∧ d 2+d 0=i ∧ d 3=r) by
      rintro ⟨h₀,_,h₂,_⟩; omega), ite_eq_right (show ¬(d 0=i ∧ 0=1 ∧ d 2=0 ∧ d 3=r) from fun hc => Nat.zero_ne_one hc.2.1)]
  · rw [h,scale₁,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cvec,cvec,cvec]
    have he : (d 0+1=i+1 ∧ 0=0 ∧ d 2+d 0=i ∧ d 3=r) ↔
        (d 0=i ∧ 1=1 ∧ d 2=0 ∧ d 3=r) := by
      constructor <;> rintro ⟨ha,_,hb,hc⟩ <;> exact ⟨by omega,rfl,by omega,hc⟩
    rw [ite_eq_right (show ¬(d 0=i+1 ∧ 1=0 ∧ d 2+d 0+1=i ∧ d 3=r)
        from fun hc => Nat.one_ne_zero hc.2.1),add_zero]
    split
    · rename_i hc; rw [ite_eq_left (he.mp hc)]
    · rename_i hc; rw [ite_eq_right (mt he.mpr hc)]
theorem border_one (hd : d 1 ≤ 1) (a : L) (i k r : ℕ) :
    (scale (monomial d a)).coeff (vector (i+1) 0 (k+i+1) r) =
      (monomial d a).coeff (vector (i+1) 0 k r) + (monomial d a).coeff (vector i 1 (k+1) r) := by
  rw [vector_repr d]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
  · rw [h,scale₀,cvec,cvec,cvec]
    have he : (d 0=i+1 ∧ 0=0 ∧ d 2+d 0=k+i+1 ∧ d 3=r) ↔
        (d 0=i+1 ∧ 0=0 ∧ d 2=k ∧ d 3=r) := by
      constructor <;> rintro ⟨ha,_,hb,hc⟩ <;> exact ⟨ha,rfl,by omega,hc⟩
    rw [ite_eq_right (show ¬(d 0=i ∧ 0=1 ∧ d 2=k+1 ∧ d 3=r)
        from fun hc => Nat.zero_ne_one hc.2.1),add_zero]
    split
    · rename_i hc; rw [ite_eq_left (he.mp hc)]
    · rename_i hc; rw [ite_eq_right (mt he.mpr hc)]
  · rw [h,scale₁,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cvec,cvec,cvec,cvec]
    have he : (d 0+1=i+1 ∧ 0=0 ∧ d 2+d 0=k+i+1 ∧ d 3=r) ↔
        (d 0=i ∧ 1=1 ∧ d 2=k+1 ∧ d 3=r) := by
      constructor <;> rintro ⟨ha,_,hb,hc⟩ <;> exact ⟨by omega,rfl,by omega,hc⟩
    rw [ite_eq_right (show ¬(d 0=i+1 ∧ 1=0 ∧ d 2+d 0+1=k+i+1 ∧ d 3=r)
        from fun hc => Nat.one_ne_zero hc.2.1),add_zero,
      ite_eq_right (show ¬(d 0=i+1 ∧ 1=0 ∧ d 2=k ∧ d 3=r)
        from fun hc => Nat.one_ne_zero hc.2.1),zero_add]
    split
    · rename_i hc; rw [ite_eq_left (he.mp hc)]
    · rename_i hc; rw [ite_eq_right (mt he.mpr hc)]
theorem lead (hv : degreeOf 1 P ≤ 1) (hq : xVar^(i+1) ∣ scale P) (r : ℕ) :
    P.coeff (vector i 1 0 r) = 0 := by
  have h : (scale P).coeff (vector (i+1) 0 i r) = 0 := by
    by_contra hn
    exact (Nat.not_succ_le_self i) (divide_iff.mp hq _ (mem_support_iff.mpr hn))
  refine Eq.trans ?_ h
  rw [P.as_sum,map_sum,coeff_sum,coeff_sum]
  exact sum_congr rfl fun d hd => (leading_one (degreeOf_le_iff.mp hv _ hd) _ _ _).symm
theorem border (hv : degreeOf 1 P ≤ 1) (hq : xVar^(k+i+2) ∣ scale P) (r : ℕ) :
    P.coeff (vector (i+1) 0 k r) + P.coeff (vector i 1 (k+1) r) = 0 := by
  have h : (scale P).coeff (vector (i+1) 0 (k+i+1) r) = 0 := by
    by_contra hn
    exact (Nat.not_succ_le_self _) (divide_iff.mp hq _ (mem_support_iff.mpr hn))
  refine Eq.trans ?_ h
  rw [P.as_sum,map_sum,coeff_sum,coeff_sum,coeff_sum,← sum_add_distrib]
  exact sum_congr rfl fun d hd => (border_one (degreeOf_le_iff.mp hv _ hd) _ _ _ _).symm
end Apex
end Pressure
end Quartz72
end
end

/- QuartzApexPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
def face (P : Panel) (i j k : ℕ) : Polynomial L :=
  ∑ t ∈ range (degreeOf 3 P+1), Polynomial.monomial t (P.coeff (vector i j k t))
theorem face_degree (P : Panel) (i j k : ℕ) : (face P i j k).natDegree ≤ degreeOf 3 P := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp ht))
theorem face_coeff (P : Panel) (i j k t : ℕ) :
    (face P i j k).coeff t = P.coeff (vector i j k t) := by
  rw [face,Polynomial.finsetSum_coeff,sum_eq_single t,Polynomial.coeff_monomial_same]
  · intro b _ hb
    exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hb)
  · intro he
    rw [Polynomial.coeff_monomial_same]
    by_contra hn
    have hd : t ≤ degreeOf 3 P := le_degreeOf_of_mem_support 3 (mem_support_iff.mpr hn)
    exact he (mem_range.mpr (Nat.lt_succ_of_le hd))
theorem face_ne (hd : d ∈ P.support) : face P (d 0) (d 1) (d 2) ≠ 0 := by
  intro hh
  have he := face_coeff P (d 0) (d 1) (d 2) (d 3)
  rw [hh,Polynomial.coeff_zero,← vector_repr] at he
  exact mem_support_iff.mp hd he.symm
theorem face_zero (he : ∀ d ∈ P.support, d 0 = i → d 1 = j → d 2 = k → False) :
    face P i j k = 0 := by
  ext t
  rw [face_coeff,Polynomial.coeff_zero]
  by_contra hn
  exact he _ (mem_support_iff.mpr hn) rfl rfl rfl
theorem lead_face (hv : degreeOf 1 P ≤ 1) (hq : xVar^(i+1) ∣ scale P) :
    face P i 1 0 = 0 := by
  ext t
  rw [face_coeff,Polynomial.coeff_zero]
  exact lead hv hq _
theorem border_face (hv : degreeOf 1 P ≤ 1) (hq : xVar^(k+i+2) ∣ scale P) :
    face P (i+1) 0 k = -face P i 1 (k+1) := by
  apply eq_neg_of_add_eq_zero_left
  ext t
  rw [Polynomial.coeff_add,face_coeff,face_coeff,Polynomial.coeff_zero]
  exact border hv hq _
def film (P : Panel) (n : ℕ) :=
  ∑ i ∈ range 5, ∑ j ∈ range 2, ∑ k ∈ range n,
    ∑ t ∈ range (degreeOf 3 P+1), monomial (vector i j k t) (P.coeff (vector i j k t))
theorem film_coeff (P : Panel) (n i j k t : ℕ) :
    (film P n).coeff (vector i j k t) =
      if i < 5 ∧ j < 2 ∧ k < n ∧ t < degreeOf 3 P+1 then P.coeff (vector i j k t) else 0 := by
  simp only [film,coeff_sum,cvec,ite_and,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_range]
theorem truncate (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (n : ℕ) :
    xVar^n ∣ P-film P n := by
  refine divide_iff.mpr fun d hd => ?_
  by_contra! hk
  have h := mem_support_iff.mp hd
  rw [coeff_sub,vector_repr d,film_coeff] at h
  split at h
  · exact h (sub_self _)
  · rename_i he
    rw [sub_zero,← vector_repr] at h
    have hd' := mem_support_iff.mpr h
    have h₀ := jdeg_le.mp hu d hd'
    have h₁ := degreeOf_le_iff.mp hv d hd'
    have h₂ := le_degreeOf_of_mem_support 3 hd'
    omega
theorem film_insert (P : Panel) (n : ℕ) (u v : Polynomial L) (z : L) :
    insert u v z (film P n) = ∑ i ∈ range 5, ∑ j ∈ range 2, ∑ k ∈ range n,
      Polynomial.C ((face P i j k).eval z) * (u^i * v^j * Polynomial.X^k) := by
  simp only [film,map_sum,insert_monomial,vector₀,vector₁,vector₂,vector₃,
    face,Polynomial.eval_finsetSum,Polynomial.eval_monomial,map_mul,map_pow,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun t _ => ?_
  ring
end Apex
end Pressure
end Quartz72
end
end

/- QuartzApexContact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
theorem slope_index (hd : d ∈ P.support) (hh : d 1 = 1) :
    d 0 ≤ degreeOf 0 (slope P) := by
  let m := d - Finsupp.single 1 1
  have hm : m + Finsupp.single 1 1 = d := by
    ext i
    by_cases hi : i = 1
    · subst i; simp [m,hh]
    · simp [m,hi]
  have hm' : m ∈ (slope P).support := by
    rw [slope,mem_support_iff,coeff_pderiv,hm]
    simpa [m,hh] using mem_support_iff.mp hd
  simpa [m] using le_degreeOf_of_mem_support 0 hm'
theorem slope_move (A : Frame) (P : Panel) : slope (A.move P) = A.move (slope P) := by
  unfold slope
  induction P using MvPolynomial.induction_on with
  | C a => rw [A.move_C,pderiv_C,map_zero]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X P i hp =>
    have hu : pderiv 1 (A.move (MvPolynomial.X i)) = A.move (pderiv 1 (MvPolynomial.X i)) := by
      fin_cases i <;> simp [Frame.move_X,Frame.center,uVar,vVar,xVar,zVar,pderiv_X]
    rw [map_mul,pderiv_mul,pderiv_mul,hp,hu,map_add,map_mul,map_mul]
theorem slope_bound (A : Frame) (hv : degreeOf 1 P ≤ 1) (hb : degreeOf 0 (slope P) ≤ 2) :
    degreeOf 0 (slope (A.move P)) ≤ 2 := by
  rw [slope_move]
  refine (degree0 _).trans ((A.move_jdeg _).trans (jdeg_le.mpr fun d hd => ?_))
  have h₀ := degreeOf_le_iff.mp hb d hd
  have h₁ := degreeOf_le_iff.mp (slope_low hv).le d hd
  omega
theorem apex_order (A : Frame) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ 2) :
    ¬ xVar^5 ∣ A.shift P := by
  intro hq
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have hd' := A.boundary_order₄ (n := 4) hu hv hq hd hx
  have h₀ : d 0 = 4 := by omega
  have h₁ : d 1 = 0 := by omega
  have hs := (A.move_slope P).trans hv.le
  have hz : face (A.move P) 3 1 1 = 0 := by
    refine face_zero fun j hj hj₀ hj₁ _ => ?_
    have hn := (slope_index hj hj₁).trans (slope_bound A hv.le hb)
    omega
  rw [A.shift_scale] at hq
  have ht := border_face (k := 0) (i := 3) hs hq
  rw [hz,neg_zero] at ht
  exact face_ne hd (by rw [h₀,h₁,hx]; exact ht)
theorem vanish_high (hv : degreeOf 1 P ≤ 1) (hq : xVar^(r+1) ∣ scale P)
    (hl : i+k < r) : face P i j k = 0 := by
  refine face_zero fun d hd hd₀ hd₁ hd₂ => ?_
  have hs := scale_bottom hv hq hd
  have hh := degreeOf_le_iff.mp hv _ hd
  omega
theorem vanish_slope (hb : degreeOf 0 (slope P) ≤ 2) (hl : 2 < i) :
    face P i 1 k = 0 := by
  refine face_zero fun d hd hd₀ hd₁ _ => ?_
  exact hl.not_ge (hd₀ ▸ (slope_index hd hd₁).trans hb)
end Apex
end Pressure
end Quartz72
end
end

/- QuartzApexLocal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
structure LocalData (P : Panel) (n : ℕ) : Prop where
  jet : jdeg P ≤ 4
  slope : degreeOf 1 P ≤ 1
  low : degreeOf 0 (Pressure.slope P) ≤ 2
  visible : ∃ d ∈ P.support, d 2 = 0
  order : xVar^n ∣ scale P
variable {n : ℕ}
theorem localData (A : Frame) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ 2) (hq : xVar^n ∣ A.shift P) :
    LocalData (A.move P) n := by
  rw [A.shift_scale] at hq
  exact ⟨(A.move_jdeg P).trans hu,(A.move_slope P).trans hv.le,slope_bound A hv.le hb,
    A.boundary hi hv,hq⟩
theorem three_level (h : LocalData P 3) (hd : d ∈ P.support) (hx : d 2 = 0) :
    d 1 = 0 ∧ 2 ≤ d 0 ∧ d 0 ≤ 4 := by
  have h₀ := jdeg_le.mp h.jet _ hd
  have h₁ := degreeOf_le_iff.mp h.slope _ hd
  have ht := scale_bottom (n := 2) h.slope h.order hd
  have hv : d 1 ≠ 1 := by
    intro hv
    have ha := (slope_index hd hv).trans h.low
    have hb : d 0 = 2 := by omega
    exact face_ne hd (by rw [hb,hv,hx]; exact lead_face (i := 2) h.slope h.order)
  omega
theorem three_ne (h : LocalData P 3) :
    face P 2 0 0 ≠ 0 ∨ face P 3 0 0 ≠ 0 ∨ face P 4 0 0 ≠ 0 := by
  obtain ⟨d,hd,hx⟩ := h.visible
  obtain ⟨hv,h₀,h₁⟩ := three_level h hd hx
  have hn := face_ne hd
  rw [hv,hx] at hn
  rcases show d 0 = 2 ∨ d 0 = 3 ∨ d 0 = 4 by omega with he|he|he
  · exact Or.inl (he ▸ hn)
  · exact Or.inr (Or.inl (he ▸ hn))
  · exact Or.inr (Or.inr (he ▸ hn))
theorem four_ne (h : LocalData P 4) :
    face P 2 1 1 ≠ 0 ∨ face P 4 0 0 ≠ 0 := by
  have h' : LocalData P 3 := {h with order := (pow_dvd_pow _ (by decide : 3 ≤ 4)).trans h.order}
  have he := border_face (i := 2) (k := 0) h.slope h.order
  have hh := three_ne h'
  rw [vanish_high (r := 3) (i := 2) (k := 0) (j := 0) h.slope h.order (by decide),
    he,neg_ne_zero] at hh
  exact hh.resolve_left (fun hh => hh rfl)
theorem equation {u v : Polynomial L} {z : L} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hs : insert u v z P = 0) (n : ℕ) :
    Polynomial.X^n ∣ ∑ i ∈ range 5, ∑ j ∈ range 2, ∑ k ∈ range n,
      Polynomial.C ((face P i j k).eval z) * (u^i * v^j * Polynomial.X^k) := by
  have hx := map_dvd (insert u v z) (truncate hu hv n)
  rw [map_pow,insert_X,map_sub,hs,zero_sub,dvd_neg] at hx
  rwa [film_insert] at hx
end Apex
end Pressure
end Quartz72
end
end

/- QuartzApexRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
open Rigid
variable {U : Polynomial L} {z : L}
theorem three_read (h : LocalData P 3) (hs : sample U z P = 0) (hy : U.eval 0 ≠ 0) :
    (face P 2 0 0).eval z + (face P 3 0 0).eval z*U.eval 0 +
      (face P 4 0 0).eval z*(U.eval 0)^2 = 0 := by
  have h000 : face P 0 0 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h010 : face P 0 1 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h100 : face P 1 0 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h110 : face P 1 1 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h210 : face P 2 1 0 = 0 := lead_face (i := 2) h.slope h.order
  have h310 : face P 3 1 0 = 0 := vanish_slope h.low (by decide)
  have h410 : face P 4 1 0 = 0 := vanish_slope h.low (by decide)
  have he := equation h.jet h.slope hs 1
  rw [pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero] at he
  simp only [sum_range_succ,range_zero,sum_empty,h000,h010,h100,h110,h210,h310,h410,Polynomial.eval_zero,
    map_zero,pow_zero,pow_one,one_mul,mul_one,zero_mul,add_zero,zero_add,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  rw [mul_zero]
  linear_combination he
def table (P : Panel) : Data (Polynomial L) :=
  ⟨face P 2 1 1, face P 4 0 0, face P 1 1 2, face P 2 1 2,
    face P 3 0 1, face P 4 0 1, face P 1 0 2, face P 2 0 2,
    face P 3 0 2, face P 4 0 2⟩
theorem four_read (h : LocalData P 4) (hs : sample U z P = 0) :
    Polynomial.X^3 ∣ (((table P).map (Polynomial.evalRingHom z)).map Polynomial.C).residual
      Polynomial.X U U.derivative := by
  have h000 : face P 0 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h001 : face P 0 0 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h002 : face P 0 0 2 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h010 : face P 0 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h011 : face P 0 1 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h012 : face P 0 1 2 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h100 : face P 1 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h101 : face P 1 0 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h110 : face P 1 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h111 : face P 1 1 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h200 : face P 2 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h210 : face P 2 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h310 : face P 3 1 0 = 0 := vanish_slope h.low (by decide)
  have h311 : face P 3 1 1 = 0 := vanish_slope h.low (by decide)
  have h312 : face P 3 1 2 = 0 := vanish_slope h.low (by decide)
  have h410 : face P 4 1 0 = 0 := vanish_slope h.low (by decide)
  have h411 : face P 4 1 1 = 0 := vanish_slope h.low (by decide)
  have h412 : face P 4 1 2 = 0 := vanish_slope h.low (by decide)
  have h300 := border_face (i := 2) (k := 0) h.slope h.order
  have h201 := border_face (i := 1) (k := 1) h.slope h.order
  have he := equation h.jet h.slope hs 3
  simp only [sum_range_succ,range_zero,sum_empty,h000,h001,h002,h010,h011,h012,h100,h101,h110,h111,h200,h210,h310,h311,h312,h410,h411,h412,h300,h201,
    Polynomial.eval_zero,map_zero,pow_zero,pow_one,one_mul,mul_one,zero_mul,add_zero,zero_add,
    Polynomial.eval_neg,map_neg] at he
  refine he.trans (dvd_of_eq ?_)
  simp only [Data.residual,Data.next,Data.first,Data.lower,Data.map,table,
    Polynomial.coe_evalRingHom]
  ring
end Apex
end Pressure
end Quartz72
end
end

/- QuartzStampSolve -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
open Rigid Pressure Pressure.Apex Bundle
variable {x y : L} {S : Polynomial L → L → Prop} {P : Panel} {U M : Wall} {n : ℕ}
def Samples (P : Panel) (x y : L) (U M : Wall) (S : Polynomial L → L → Prop) : Prop :=
  ∀ f z, S f z → f.eval x ≠ y → ∃ u : Polynomial L, u.eval 0 ≠ 0 ∧ sample u z P = 0 ∧
    pour (Polynomial.taylor x f) z U = pour (Polynomial.taylor x f) z M * u
theorem observe (D : Data (Polynomial L)) (u : Polynomial L) (z : L) :
    (D.map dye).map (pour u z) = (D.map (Polynomial.evalRingHom z)).map Polynomial.C := by
  simp only [Data.map,dye_read,Polynomial.coe_evalRingHom]
theorem hidden {R : Polynomial L} (hn : R ≠ 0) (hd : R.natDegree ≤ n)
    (hs : ∀ f z, S f z → f.eval x ≠ y → R.eval z = 0) :
    Possible x y (n+2) 4 S := by
  let t : Test x y S 1 0 n := ⟨dye R,by rw [dye_coeff]; exact tint_ne hn,
    dye_band hd,by
      intro f z hf hm
      rw [dye_read R,hs f z hf hm,map_zero]
      exact dvd_zero _⟩
  exact possible_four (t.weaken (by decide) (by omega))
    ((t.pow 2).weaken (by decide) (by omega))
    ((t.pow 3).weaken (by decide) (by omega))
theorem local_three (h : LocalData P 3) (hh : Samples P x y U M S)
    (hu : Ground U M) (he : degreeOf 3 P ≤ n) : Possible x y (n+2) 3 S := by
  let a := face P 2 0 0
  let b := face P 3 0 0
  let c := face P 4 0 0
  refine possible_three ⟨quad (dye a) (dye b) (dye c) U M,?_,?_,?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero,quad]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero,dye_coeff]
    simp only [Polynomial.coeff_zero_eq_eval_zero]
    exact hu.quad_ne (three_ne h)
  · have ha := dye_band ((face_degree P 2 0 0).trans he)
    have hb := dye_band ((face_degree P 3 0 0).trans he)
    have hc := dye_band ((face_degree P 4 0 0).trans he)
    refine Band.add ?_ (Band.add ?_ ?_)
    · exact (hc.mul (hu.up.pow 2)).mono (by decide) (by omega)
    · exact ((hb.mul hu.up).mul hu.down).mono (by decide) (by omega)
    · exact (ha.mul (hu.down.pow 2)).mono (by decide) (by omega)
  · intro f z hf hm
    obtain ⟨u,hy,hs,hp⟩ := hh f z hf hm
    have ht := three_read h hs hy
    rw [pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    simp only [quad,map_add,map_mul,map_pow,dye_read,hp,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,a,b,c]
    linear_combination ((pour (Polynomial.taylor x f) z M).eval 0)^2*ht
theorem table_size (he : degreeOf 3 P ≤ n) : Sized ((table P).map dye) n := by
  constructor <;> exact dye_band ((face_degree P _ _ _).trans he)
end Stamp
end Sheet
end Quartz72
end
end

/- QuartzStampFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
open Rigid Pressure Pressure.Apex Bundle
variable {x y : L} {S : Polynomial L → L → Prop} {P : Panel} {U M : Wall} {n : ℕ}
variable {D : Data (Polynomial L)}
theorem dye_value (R : Polynomial L) : (dye R).eval 0 = tint R := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,dye_coeff]
theorem Ground.nonempty (hu : Ground U M) (hk : D.k ≠ 0) (hl : D.l ≠ 0) :
    let T := D.map dye
    (T.one U M).coeff 0 ≠ 0 ∧ (T.two Polynomial.X U M).coeff 0 ≠ 0 ∧
      (T.three Polynomial.X U M).coeff 0 ≠ 0 := by
  let T := D.map dye
  have h₂ : (2 : Row) ≠ 0 := by
    rw [← map_ofNat (MvPolynomial.C : L →+* Row) 2]
    exact MvPolynomial.C_ne_zero.mpr double_nz
  have h₆ : (6 : Row) ≠ 0 := by
    rw [← map_ofNat (MvPolynomial.C : L →+* Row) 6]
    exact MvPolynomial.C_ne_zero.mpr six_nz
  have hn : (T.one U M).eval 0 ≠ 0 := by
    rw [Data.one,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul]
    rw [show T.l.eval 0 = tint D.l from dye_value _,show T.k.eval 0 = tint D.k from dye_value _]
    exact hu.one_ne (a := D.k) (b := D.l) (.inr hl)
  have hk' : T.k.eval 0 ≠ 0 := by rw [show T.k.eval 0 = tint D.k from dye_value _]; exact tint_ne hk
  have hl' : T.l.eval 0 ≠ 0 := by rw [show T.l.eval 0 = tint D.l from dye_value _]; exact tint_ne hl
  have hn' : (T.two Polynomial.X U M).eval 0 ≠ 0 := by
    simp only [Data.two,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
      zero_mul,sub_zero,Polynomial.eval_ofNat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ hk') hl') hn
  simp only [Polynomial.coeff_zero_eq_eval_zero]
  refine ⟨hn,hn',?_⟩
  simp only [Data.three,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_ofNat,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₆ (pow_ne_zero _ hk')) hl') hn'
theorem local_four (h : LocalData P 4) (hh : Samples P x y U M S)
    (hu : Ground U M) (he : degreeOf 3 P ≤ n) : Possible x y (n+2) 4 S := by
  let D := table P
  have hd : D.k ≠ 0 ∨ D.l ≠ 0 := four_ne h
  by_cases hk : D.k = 0
  · refine hidden (hd.resolve_left (not_not.mpr hk)) ((face_degree P _ _ _).trans he) ?_
    intro f z hf hm
    obtain ⟨u,hy,hs,_⟩ := hh f z hf hm
    have ht := Data.extract _ u hy (four_read h hs)
    have hw : D.l.eval z * u.eval 0 = D.k.eval z := ht.root
    rw [hk,Polynomial.eval_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_right hy
  by_cases hl : D.l = 0
  · refine hidden hk ((face_degree P _ _ _).trans he) ?_
    intro f z hf hm
    obtain ⟨u,hy,hs,_⟩ := hh f z hf hm
    have ht := Data.extract _ u hy (four_read h hs)
    have hw : D.l.eval z * u.eval 0 = D.k.eval z := ht.root
    rw [hl,Polynomial.eval_zero,zero_mul] at hw
    exact hw.symm
  let T := D.map dye
  have ht : Sized T n := table_size he
  obtain ⟨hn₁,hn₂,hn₃⟩ := hu.nonempty hk hl
  have read (f : Polynomial L) (z : L) (hf : S f z) (hm : f.eval x ≠ y) :
      let ρ := pour (Polynomial.taylor x f) z
      Polynomial.X^1 ∣ ρ (T.one U M) ∧
      Polynomial.X^2 ∣ ρ (T.two Polynomial.X U M) ∧
      Polynomial.X^3 ∣ ρ (T.three Polynomial.X U M) := by
    obtain ⟨u,hy,hs,hp⟩ := hh f z hf hm
    have hw : (D.map (Polynomial.evalRingHom z)).TrueAt u := Data.extract _ u hy (four_read h hs)
    dsimp only
    rw [Data.map_one,Data.map_two,Data.map_three,hp,pour_X]
    unfold T
    rw [observe]
    exact hw.measures _
  exact possible_four
    ⟨T.one U M,hn₁,ht.one hu.up hu.down,fun f z hf hm => (read f z hf hm).1⟩
    ⟨T.two Polynomial.X U M,hn₂,ht.two hu.up hu.down,fun f z hf hm => (read f z hf hm).2.1⟩
    ⟨T.three Polynomial.X U M,hn₃,ht.three hu.up hu.down,fun f z hf hm => (read f z hf hm).2.2⟩
end Stamp
end Sheet
end Quartz72
end
end

/- QuartzGerm -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
namespace Germ
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {A : Frame}
def post (A : Frame) (P : Polynomial K) : Wall :=
  (Polynomial.taylor A.α (Sheet.lift P)).map MvPolynomial.C
def fixed (c : L) : Wall := Polynomial.C (MvPolynomial.C c)
def prefixF (A : Frame) (F : Decoders) : Wall :=
  post A (F 0) + Sheet.label*post A (F 1-F 0)
def prefixR (A : Frame) (B V : Polynomial K) (w : K) : Wall :=
  (Sheet.label - fixed (label w))*post A (V%B) -
    post A B*(fixed A.c₀ + fixed A.c₁ * Sheet.label)
def head (A : Frame) (B V : Polynomial K) (F : Decoders) (w : K) :=
  prefixF A F * axis + prefixR A B V w
theorem post_band (A : Frame) (P : Polynomial K) : Band 0 0 0 (post A P) :=
  scalar_band _ _
theorem fixed_band (c : L) : Band 0 0 0 (fixed c) :=
  Band.C (by simp) (by simp)
theorem prefixF_band (A : Frame) (F : Decoders) : Band 0 0 1 (prefixF A F) := by
  exact ((post_band _ _).mono le_rfl (by decide)).add
    (((label_band (s := 0)).mul (post_band _ _)).mono le_rfl le_rfl)
theorem prefixR_band (A : Frame) (B V : Polynomial K) (w : K) :
    Band 0 0 1 (prefixR A B V w) := by
  have hc (c : L) := (fixed_band c).mono le_rfl (by decide : 0 ≤ 1)
  exact ((label_band.sub (hc _)).mul (post_band _ _)).sub
    (((post_band _ _).mul ((hc _).add (((fixed_band _).mul label_band).mono le_rfl
      (by decide)))).mono le_rfl (by decide))
theorem head_band (A : Frame) (B V : Polynomial K) (F : Decoders) (w : K) :
    Band 0 1 1 (head A B V F w) := by
  exact (((prefixF_band _ _).mul axis_band).mono (by decide) le_rfl).add
    ((prefixR_band _ _ _ _).mono (by decide) le_rfl)
theorem pour_post (A : Frame) (P : Polynomial K) (u : Polynomial L) (z : L) :
    pour u z (post A P) = Polynomial.taylor A.α (Sheet.lift P) := pour_scalar ..
theorem pour_fixed (c : L) (u : Polynomial L) (z : L) :
    pour u z (fixed c) = Polynomial.C c := by
  rw [fixed,pour_C,fall,eval₂Hom_C]
theorem pour_prefixF (A : Frame) (h : Input r g t B V F a w) (u : Polynomial L) (z : K) :
    pour u (label z) (prefixF A F) = Polynomial.taylor A.α (Sheet.lift (F z)) := by
  rw [prefixF,map_add,map_mul,pour_label,pour_post,pour_post]
  conv_rhs => rw [h.affine z,map_add,map_mul,lift_C,map_add,
    Polynomial.taylor_mul,Polynomial.taylor_C]
theorem pour_head (A : Frame) (h : Input r g t B V F a w)
    (ho : Output B V F g f w t) (hz : z ∈ t) :
    pour (Polynomial.taylor A.α (raw g z)) (label z) (head A B V F w) =
      pour (Polynomial.taylor A.α (raw g z)) (label z) (post A B) *
        (Polynomial.taylor A.α (raw f z) - Polynomial.C (A.c (label z))) := by
  rw [head,map_add,map_mul,pour_axis,pour_prefixF A h,prefixR]
  simp only [map_sub,map_add,map_mul,pour_label,pour_fixed,pour_post,Frame.c]
  have he := congrArg (fun G => Polynomial.taylor A.α (Sheet.lift G)) (ho z hz)
  rw [map_mul Sheet.lift,map_add Sheet.lift,map_mul Sheet.lift,map_mul Sheet.lift,lift_C,
    Polynomial.taylor_mul,map_add,
    Polynomial.taylor_mul,Polynomial.taylor_mul,Polynomial.taylor_C,map_sub,map_sub] at he
  change _ = _ * (Polynomial.taylor A.α (Sheet.lift (f z)) - _)
  rw [mul_sub,he]
  change _ * Polynomial.taylor A.α (Sheet.lift (g z)) + _ = _
  unfold label
  ring
end Germ
end Pressure
end Quartz72
end
end

/- QuartzGermFit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
namespace Germ
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {A : Frame}
theorem base_eval (T : Wall) (u : Polynomial L) (z : L) :
    (pour u z T).eval 0 = eval ![u.eval 0,z] (T.eval 0) := by
  induction T using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add,Polynomial.eval_add,Polynomial.eval_add,map_add,hP,hQ]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pour_X,pour_C,
      Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,fall_base]
    cases n with
    | zero => simp
    | succ n => simp
theorem post_nz (h : Input r g t B V F a w) (i : I) :
    (post (frame r B V F w i) B).eval 0 ≠ 0 := by
  intro hz
  have he := base_eval (post (frame r B V F w i) B) 0 0
  rw [hz,map_zero,pour_post,taylor_0] at he
  exact lift_clean h.sites i he
theorem prefixF_nz (h : Input r g t B V F a w) (i : I) :
    (prefixF (frame r B V F w i) F).eval 0 ≠ 0 := by
  intro hz
  have he := base_eval (prefixF (frame r B V F w i) F) 0 (label w)
  rw [hz,map_zero,pour_prefixF _ h,taylor_0] at he
  exact lift_clean (h.safe w h.anchor) i he
theorem first_level {T : Wall} (ht : Band 0 0 1 T) : degreeOf 0 (T.eval 0) = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact Nat.eq_zero_of_le_zero (ht 0).1
theorem ground (h : Input r g t B V F a w) (i : I) :
    let A := frame r B V F w i
    Stamp.Ground (head A B V F w) (post A B) := by
  let A := frame r B V F w i
  refine ⟨head_band A B V F w,post_band A B,?_,post_nz h i⟩
  have ht : degreeOf 0 ((prefixF A F).eval 0 * MvPolynomial.X 0) = 1 := by
    rw [degreeOf_mul_eq (prefixF_nz h i) (X_ne_zero _),first_level (prefixF_band A F),
      degreeOf_X_self]
  have hb : degreeOf 0 ((prefixR A B V w).eval 0) < degreeOf 0 ((prefixF A F).eval 0 *
      MvPolynomial.X 0) := by rw [ht,first_level (prefixR_band A B V w)]; decide
  rw [head,Polynomial.eval_add,Polynomial.eval_mul,axis,Polynomial.eval_C]
  exact (degreeOf_add_eq_of_degreeOf_lt hb).trans ht
def delta (A : Frame) (u : Polynomial L) (z : L) :=
  Polynomial.taylor A.α u - Polynomial.C (A.c z)
theorem moved (A : Frame) (u : Polynomial L) (z : L) (P : Panel) :
    sample (delta A u z) z (A.move P) = Polynomial.taylor A.α (sample u z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [A.move_C,sample,insert_C,sample,insert_C,Polynomial.taylor_C]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X P i hp =>
    rw [map_mul,map_mul,map_mul,Polynomial.taylor_mul,hp]
    congr 1
    fin_cases i
    · change sample _ _ (A.move uVar) = Polynomial.taylor _ (sample _ _ uVar)
      rw [A.move_u,map_add,sample,sample,insert_U,A.insert_center,insert_U,delta,sub_add_cancel]
    · change sample _ _ (A.move vVar) = Polynomial.taylor _ (sample _ _ vVar)
      rw [A.move_v,sample,sample,insert_V,insert_V,delta,map_sub,Polynomial.derivative_C,
        sub_zero,Polynomial.taylor_derivative]
    · change sample _ _ (A.move xVar) = Polynomial.taylor _ (sample _ _ xVar)
      rw [A.move_x,map_add,sample,sample,insert_X,insert_C,insert_X,Polynomial.taylor_X]
    · change sample _ _ (A.move zVar) = Polynomial.taylor _ (sample _ _ zVar)
      rw [A.move_z,sample,sample,insert_Z,insert_Z,Polynomial.taylor_C]
end Germ
end Pressure
end Quartz72
end
end
end

-- Source module RevisedSky069
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzBundleBudget -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Bundle
open Pressure (cnt)
theorem slack {e b D n r : ℕ} (he : 10653532170 ≤ e) (hb : 1004 ≤ b)
    (hd : D ≤ 131071+b)
    (hc : 11890000000 ≤ 53790*n + 66650*r) :
    262144*(903*(400*e+1)) + n*(585*(400*e+1)+660*e) + r*(831*(400*e+1)+5620*e) +
      (Pole.size 74 (400*e) 1 b + Pole.size 74 (400*e) p b) + (400*e+1)*(D*2775) <
      (400*e+1)*(75*(74*b+74*b+(178315*42+(10*n+14*r)))) := by
  rw [size74,size74]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hce := Nat.mul_le_mul_right e hc
  have hbe := Nat.mul_le_mul_left (b-1004) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 10653532170 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*10653532170 + 1004*e ≤ b*e + 1004*10653532170 := by omega
  linarith only [hd,hde,hc,hce,hprod,he,hb,Nat.zero_le n,Nat.zero_le r,Nat.zero_le (r*e),Nat.zero_le (n*e)]
def height (b : ℕ) (q : I → ℕ) := 74*b+74*b+(178315*42+(10*cnt q 3+14*cnt q 4))
theorem sum_cap (A : I → Bundle e) {q : I → ℕ} (hf : ∀ i, (A i).Fits (q i)) :
    (∑ i, (A i).cap) = 10*cnt q 3+14*cnt q 4 := by
  have hu (i : I) : (A i).cap =
      (if 3 ≤ q i then 10 else 0) + (if 4 ≤ q i then 14 else 0) := by
    rw [(hf i).cap,bonus]
    split_ifs <;> omega
  simp_rw [hu]
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,Nat.mul_comm _ 10,Nat.mul_comm _ 14]
  rfl
theorem budget (A : I → Bundle e) {q : I → ℕ} (hf : ∀ i, (A i).Fits (q i))
    {b D : ℕ} (he : 10653532170 ≤ e) (hb : 1004 ≤ b) (hd : D ≤ 131071+b)
    (hc : 11890000000 ≤ 53790*cnt q 3+66650*cnt q 4) :
    (∑ i, (A i).bill 74 (400*e) D (height b q) 42) +
      (Pole.size 74 (400*e) 1 b + Pole.size 74 (400*e) p b) <
      finrank L (Series 74 (400*e) D (height b q)) := by
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    local_bill (A i) (q i) (hf i) _ _) _) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((slack he hb hd hc).trans_le (finrank_lower74 ..))
end Bundle
end Sheet
open Sheet
open Pressure (cnt)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {e : ℕ}
theorem Input.bundle_station (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Bundle e) (he : 10653532170 ≤ e) {q : I → ℕ}
    (hf : ∀ i, (A i).Fits (q i))
    (hc : 11890000000 ≤ 53790*cnt q 3+66650*cnt q 4)
    (hx : ∀ i, (A i).base.x = anchor i) (hy : ∀ i, (A i).base.y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 260280*e+74 := by
  have hinj : Function.Injective (fun i => (A i).base.x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 1004 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P (Bundle.grid A) := fun i => by rw [hx]; exact hu i
  have hr : avoids R (Bundle.grid A) := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := Bundle.height B.natDegree q
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := Bundle.interpolation_poles P R A hinj hp hr hpr 74 (400*e) D 42
    178315 L₀ (by rw [hP,hR,Bundle.sum_cap A hf]; exact le_rfl)
    (by rw [hP,hR]; exact Bundle.budget A hf he hb (Nat.sub_le ..) hc)
  have he' : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz'
    obtain ⟨hw₁,hw₂⟩ := hz z (hΓ hz')
    apply hh g z _ _ (hw z hz') hw₁ hw₂
    · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz')
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he'
  omega
end Quartz72
end
end

/- QuartzBundleFlex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Bundle
open Pressure (cnt)
theorem flex_slack {e b D n r : ℕ} (he : 2130706434 ≤ e) (hb : 1004 ≤ b)
    (hd : D ≤ 131071+b)
    (hc : 11994000000 ≤ 53790*n + 66650*r) :
    262144*(903*(400*e+1)) + n*(585*(400*e+1)+660*e) + r*(831*(400*e+1)+5620*e) +
      (Pole.size 74 (400*e) 1 b + Pole.size 74 (400*e) p b) + (400*e+1)*(D*2775) <
      (400*e+1)*(75*(74*b+74*b+(178315*42+(10*n+14*r)))) := by
  rw [size74,size74]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hce := Nat.mul_le_mul_right e hc
  have hbe := Nat.mul_le_mul_left (b-1004) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 2130706434 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*2130706434 + 1004*e ≤ b*e + 1004*2130706434 := by omega
  linarith only [hd,hde,hc,hce,hprod,he,hb,Nat.zero_le n,Nat.zero_le r,Nat.zero_le (r*e),Nat.zero_le (n*e)]
theorem flex_budget (A : I → Bundle e) {q : I → ℕ} (hf : ∀ i, (A i).Fits (q i))
    {b D : ℕ} (he : 2130706434 ≤ e) (hb : 1004 ≤ b) (hd : D ≤ 131071+b)
    (hc : 11994000000 ≤ 53790*cnt q 3+66650*cnt q 4) :
    (∑ i, (A i).bill 74 (400*e) D (height b q) 42) +
      (Pole.size 74 (400*e) 1 b + Pole.size 74 (400*e) p b) <
      finrank L (Series 74 (400*e) D (height b q)) := by
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    local_bill (A i) (q i) (hf i) _ _) _) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((flex_slack he hb hd hc).trans_le (finrank_lower74 ..))
end Bundle
end Sheet
open Sheet
open Pressure (cnt)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {e : ℕ}
theorem Input.bundle_flex (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Bundle e) (he : 2130706434 ≤ e) {q : I → ℕ}
    (hf : ∀ i, (A i).Fits (q i))
    (hc : 11994000000 ≤ 53790*cnt q 3+66650*cnt q 4)
    (hx : ∀ i, (A i).base.x = anchor i) (hy : ∀ i, (A i).base.y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 260280*e+74 := by
  have hinj : Function.Injective (fun i => (A i).base.x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 1004 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P (Bundle.grid A) := fun i => by rw [hx]; exact hu i
  have hr : avoids R (Bundle.grid A) := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := Bundle.height B.natDegree q
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := Bundle.interpolation_poles P R A hinj hp hr hpr 74 (400*e) D 42
    178315 L₀ (by rw [hP,hR,Bundle.sum_cap A hf]; exact le_rfl)
    (by rw [hP,hR]; exact Bundle.flex_budget A hf he hb (Nat.sub_le ..) hc)
  have he' : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz'
    obtain ⟨hw₁,hw₂⟩ := hz z (hΓ hz')
    apply hh g z _ _ (hw z hz') hw₁ hw₂
    · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz')
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he'
  omega
end Quartz72
end
end

/- QuartzGermBundle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
namespace Germ
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {A : Frame}
theorem delta_ne (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hz : z ∈ t) (i : I) (hm : (raw g z).eval (anchor i) ≠ symbol r i) :
    (delta (frame r B V F w i) (raw f z) (label z)).eval 0 ≠ 0 := by
  intro he
  rw [delta,Polynomial.eval_sub,Polynomial.eval_C,taylor_0,sub_eq_zero] at he
  let u := P1.node i
  have hs : B.eval u ≠ 0 := h.sites i
  have hf : (F z).eval u ≠ 0 := h.safe z hz i
  change ((f z).map label).eval (label u) =
    label (((F 0).eval u * r i - w*(V%B).eval u)/B.eval u) +
      label (((F 1 - F 0).eval u * r i + (V%B).eval u)/B.eval u)*label z at he
  rw [Polynomial.eval_map_apply,← map_mul,← map_add] at he
  have he' := label.injective he
  rw [div_mul_eq_mul_div,← add_div,eq_div_iff hs] at he'
  have hb := congrArg (Polynomial.eval u) (ho z hz)
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
    Polynomial.eval_C] at hb
  apply hm
  change ((g z).map label).eval (label u) = label (r i)
  rw [Polynomial.eval_map_apply]
  apply congrArg label
  apply mul_left_cancel₀ hf
  have hm' : (F z).eval u * r i =
      (F 0).eval u * r i + z*(F 1 - F 0).eval u * r i := by
    rw [h.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,add_mul]
  rw [hm']
  linear_combination he' - hb
def selected (g : Decoders) (Γ : Finset K) (u : Polynomial L) (x : L) : Prop :=
  ∃ z ∈ Γ, u = raw g z ∧ x = label z
variable {P : Panel} {q : I → ℕ} {E : ℕ}
theorem sample_match (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hp : Solves (raw f) Γ P) (i : I) :
    let A := frame r B V F w i
    Stamp.Samples (A.move P) (anchor i) (symbol r i) (head A B V F w)
      (post A B) (selected g Γ) := by
  let A := frame r B V F w i
  dsimp only
  rintro _ _ ⟨z,hz,rfl,rfl⟩ hm
  refine ⟨delta A (raw f z) (label z),delta_ne ho h (hΓ hz) i hm,?_,pour_head A h ho (hΓ hz)⟩
  rw [moved,hp z hz,map_zero]
theorem possible (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hp : Solves (raw f) Γ P) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ 2)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact (frame r B V F w) P q) (i : I) :
    Bundle.Possible (anchor i) (symbol r i) (E+2) (q i) (selected g Γ) := by
  let A := frame r B V F w i
  have ht : q i ≤ 4 := by
    by_contra! hh'
    exact Apex.apex_order A hi hu.le hv hb ((pow_dvd_pow _ hh').trans (hh.vanish i))
  have hw : degreeOf 3 (A.move P) ≤ E := (A.move_seed P).trans (by omega)
  have hg := sample_match ho h hΓ hp i
  have hq := hh.vanish i
  rcases show q i ≤ 2 ∨ q i = 3 ∨ q i = 4 by omega with hlo|h3|h4
  · exact Bundle.possible_low hlo
  · rw [h3] at hq ⊢
    exact Stamp.local_three (Apex.localData A hi hu.le hv hb hq) hg (ground h i) hw
  · rw [h4] at hq ⊢
    exact Stamp.local_four (Apex.localData A hi hu.le hv hb hq) hg (ground h i) hw
theorem apply_bundle (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hp : Solves (raw f) Γ P) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ 2)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hh : Exact (frame r B V F w) P q)
    (hc : 11994000000 ≤ 53790*cnt q 3+66650*cnt q 4) :
    Γ.card ≤ 260280*(E+2)+74 := by
  have ht := possible ho h hΓ hp hi hu hv hb he hh
  unfold Bundle.Possible at ht
  choose A hx hy hf hw using ht
  exact h.bundle_flex hΓ A (by omega) hf hc hx hy
    fun z hz i => hw i _ _ ⟨z,hz,rfl,rfl⟩
end Germ
end Pressure
end Quartz72
end
end

/- QuartzWideLocal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
theorem local_lower {d : ℕ} (hd : d ≤ 5) :
    52075 ≤ area 99 24 (76-d) + (if 3 ≤ d then 1550 else 0) +
      (if 4 ≤ d then 1525 else 0) + (if 5 ≤ d then 1500 else 0) := by
  by_cases hv : d ≤ 2
  · have h : area 99 24 74 ≤ area 99 24 (76-d) := Plan.area_mono (by omega)
    rw [area₂] at h
    exact h.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _))
  rcases show d = 3 ∨ d = 4 ∨ d = 5 by omega with rfl|rfl|rfl
  · rw [show 76-3 = 73 by decide,area₃]; decide
  · rw [show 76-4 = 72 by decide,area₄]; decide
  · rw [show 76-5 = 71 by decide,area₅]; decide
end Wide
end Pressure
end Quartz72
end
end

/- QuartzWideTotal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
theorem total_fee : plan.fullFee = 14916255744 := by
  simp only [Scheme.fullFee,plan,area_large,sum_const,card_univ,IRSProfile.card_index,
    smul_eq_mul]
end Wide
end Pressure
end Quartz72
end
end

/- QuartzWide -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
theorem small_abstract {ι : Type} [Fintype ι] (hi : Fintype.card ι = 262144)
    {q : ι → ℕ} (hq : ∀ i, q i ≤ 5) :
    13651148800 ≤ (∑ i, area 99 24 (76-q i)) +
      ((univ.filter fun i => 3 ≤ q i).card * 1550 + (univ.filter fun i => 4 ≤ q i).card * 1525 +
        (univ.filter fun i => 5 ≤ q i).card * 1500) := by
  have h := sum_le_sum (s := univ) fun i _ => local_lower (hq i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ,hi] at h
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact h
theorem small_fee {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    13651148800 ≤ plan.subFee q + (cnt q 3*1550+cnt q 4*1525+cnt q 5*1500) :=
  small_abstract (by rw [IRSProfile.card_index]) hq
end Wide
end Pressure
end Quartz72
end
end

/- QuartzWideBound -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
theorem comparison {E e u v : ℕ} (hE : 2130706434 ≤ E) (he : e ≤ E)
    (hb : u ≤ 12742270250) (hs : u + 592575000 ≤ v) :
    (189*E-e)*u + (189*E+103)*14916255744 <
    189*E*14328426684 + (189*E-e-103)*v := by
  have h := Nat.mul_le_mul_left (189*E-e-103) hs
  rw [Nat.mul_add,Nat.sub_mul] at h
  have h' := Nat.mul_le_mul_right 592575000
    (show 188*E-103 ≤ 189*E-e-103 by omega)
  rw [Nat.sub_mul] at h'
  omega
theorem bound {q : I → ℕ} {E e H : ℕ} (hE : 2130706434 ≤ E) (he : e ≤ E)
    (hq : ∀ i, q i ≤ 5) (hh : 4*d₀ ≤ H)
    (hc : cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
      204039*1476 + 2052*min (H-4*d₀) 268700) :
    (189*E-e)*layers (plan.B-4) (plan.w-1) (depth-H) + (189*E+plan.B)*plan.fullFee <
      189*E*layers plan.B plan.w depth + (189*E-e-plan.B)*plan.subFee q := by
  let x := min (H-4*d₀) 268700
  have hd := depth_linear (x := x) (min_le_right ..)
  have ht : layers 99 24 (depth-H) ≤ layers 99 24 (depth-(4*d₀+x)) :=
    layers_mono (Nat.sub_le_sub_left (by unfold x; omega) _)
  have ht' := small_fee hq
  have h₄ : cnt q 4 ≤ cnt q 3 := by
    unfold cnt
    apply card_le_card
    intro i hi
    simp only [mem_filter,mem_univ,true_and] at hi ⊢
    omega
  have h₅ : cnt q 5 ≤ cnt q 4 := by
    unfold cnt
    apply card_le_card
    intro i hi
    simp only [mem_filter,mem_univ,true_and] at hi ⊢
    omega
  change _ ≤ 204039*1476 + 2052*x at hc
  rw [total_fee,show plan.B = 103 by rfl,show plan.w = 25 by rfl,depth_large,
    show 103-4=99 by decide,show 25-1=24 by decide]
  exact comparison hE he (ht.trans (by omega)) (by omega)
theorem floor {A : I → Frame} {F : Polynomial L} {z : L} (hh : target ≤ score A F z) :
    depth ≤ plan.credit A F z := by
  change depth ≤ ∑ i, if (A i).hit F z then 76 else 0
  rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left 76 hh
end Wide
theorem GridData.wide {A : I → Frame} {f : K → Polynomial L} {Γ : Finset K}
    {E : ℕ} {P : Panel} {q : I → ℕ}
    (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hz : Solves f Γ P)
    (hE : 2130706434 ≤ E) (he : degreeOf 3 P ≤ E)
    (hq : ∀ i, q i ≤ 5)
    (hc : cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
      204039*1476 + 2052*min (ht P-4*d₀) 268700) :
    Γ.card ≤ 338085*E := by
  have h := hg.reach hi hu hv hh hz he (p := Wide.plan) (by exact ⟨by decide,by decide⟩)
    (by decide) (fun z hz => Wide.floor (hg.hits z hz))
    (Wide.bound hE he hq (quartic_ht hu) hc)
  change 10000*Γ.card ≤ 10000*178+10000*(189*E+25*E+178)+89000*177*(189*E+25*E+178) at h
  omega
end Pressure
end Quartz72
end
end

/- QuartzGermTight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
namespace Germ
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {A : Frame}
theorem offset {n₃ n₄ n₅ H : ℕ} (h₃ : n₃ ≤ sites) (h₄ : n₄ ≤ sites) (h₅ : n₅ = 0)
    (h₄₃ : n₄ ≤ n₃) (hh : n₃ ≤ H - 3*d₀) (ht : 4*d₀ ≤ H)
    (hc : ¬11994000000 ≤ 53790*n₃+66650*n₄) :
    n₃*1476+n₄*1452+n₅*1428 ≤ 204039*1476 + 2052*min (H-4*d₀) 268700 := by
  unfold sites at h₃ h₄
  unfold d₀ at *
  omega
theorem tight {P : Panel} {E : ℕ} (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hp : Solves (raw f) Γ P) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 2)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E) :
    Γ.card ≤ 338085*E := by
  obtain ⟨q,hq,hh⟩ := exists_profile₄ (frame r B V F w) hi hu.le hv
  by_cases hc : 11994000000 ≤ 53790*cnt q 3+66650*cnt q 4
  · have h₀ := apply_bundle ho h hΓ hp hi hu hv hb.le he hE hh hc
    omega
  by_cases h₁ : Solves (raw f) Γ (tip P)
  · have hm : degreeOf 1 (tip P) = 0 := Nat.eq_zero_of_le_zero
      ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans (slope_low hv.le).le))
    have hz : degreeOf 3 (tip P) ≤ E :=
      (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega)))
    have hl : degreeOf 0 (tip P) ≤ 2 := (degree0 _).trans ((tip_deg P).trans (by omega))
    have ht := hg.values (Subset.refl _) (tip_ne hb) hm hl hz le_rfl (by decide) h₁
    omega
  unfold Solves at h₁
  push Not at h₁
  obtain ⟨y,hy,h₁⟩ := h₁
  have ht := tip_cap₄ hh hg.injective (hg.degree y hy) h₁ hb.le hv.le
  have hm : cnt q 5 = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hh' => ?_)
    have hs : 5 ≤ q i := (mem_filter.mp hh').2
    exact Apex.apex_order _ hi hu.le hv hb.le ((pow_dvd_pow _ hs).trans (hh.vanish i))
  have h₄₃ : cnt q 4 ≤ cnt q 3 := by
    unfold cnt; apply card_le_card; intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega
  exact hg.wide hi hu hv hh hp hE (by omega) hq
    (offset (cnt_le _ _) (cnt_le _ _) hm h₄₃ ht (quartic_ht hu) hc)
end Germ
end Pressure
end Quartz72
end
end

/- QuartzFanBound -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {H : Law} {f : Decoders} {E n J : ℕ}
def Last (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K) (F : Decoders)
    (w : K) (E n J : ℕ) : Prop :=
  ∀ {f : Decoders} {Γ : Finset K} {P : Panel},
    Output B V F g f w t → Γ ⊆ t → GridData (frame r B V F w) (raw f) Γ →
    Solves (raw f) Γ P → Irreducible P → jdeg P = 4 → degreeOf 1 P = 1 →
    degreeOf 0 (slope P) = 3 → degreeOf 3 P + 4 ≤ E → 3 ≤ n →
    Γ.card ≤ J*E
theorem quartic_piece (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hp : Solves (raw f) Γ P) (hi : Irreducible P)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ n)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hJ : 338085 ≤ J) (hl : Last r g t B V F w E n J) :
    Γ.card ≤ J*E := by
  have ht := bank_transfer h ho
  have hj := Nat.mul_le_mul_right E hJ
  by_cases hu' : jdeg P ≤ 3
  · have hE' : 42614129160 ≤ 21*E := by omega
    have hc := hg.full hE' (fun hs => ht.weakPrices h hE' (hs.trans hΓ))
      hi.ne_zero hv.le hu' (by omega) hp
    omega
  have hu₄ : jdeg P = 4 := by omega
  by_cases hb₁ : degreeOf 0 (slope P) ≤ 1
  · have hc := ht.weak_four h hE hΓ hi.ne_zero hv hu hb₁ he hp
    omega
  by_cases hb₂ : degreeOf 0 (slope P) = 2
  · exact (Germ.tight ho h hΓ hg hp hi hu₄ hv hb₂ he hE).trans hj
  have hz : degreeOf 0 (slope P) ≤ jdeg P - 1 := slope_deg P
  exact hl ho hΓ hg hp hi hu₄ hv (by omega) he (by omega)
theorem quartic_grid (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hf : Solves (raw f) Γ P) (hn : P ≠ 0)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hb : Fan P n)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hJ : 338085 ≤ J) (hl : Last r g t B V F w E n J) :
    Γ.card ≤ (J+28)*E := by
  rw [Nat.add_mul]
  by_cases hz : degreeOf 1 P = 0
  · have hm : degreeOf 3 P ≤ E := by omega
    have hc := hg.values (Subset.refl _) hn hz ((degree0 P).trans hu) hm
      (by decide) (by decide) hf
    omega
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show degreeOf 1 P = 1 by omega)
  have hR := right_ne_zero_of_mul hn
  have hj : jdeg Q + jdeg R ≤ 4 := by
    rw [← show jdeg (Q*R) = jdeg Q + jdeg R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
    exact hu
  rw [degreeOf_mul_eq hi.ne_zero hR] at he hv
  have hzR : degreeOf 1 R = 0 := by omega
  let Δ := Γ.filter fun z => sample (raw f z) (label z) Q = 0
  let Ω := Γ.filter fun z => ¬sample (raw f z) (label z) Q = 0
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hΩ : Ω ⊆ Γ := filter_subset ..
  have hΔ' : Solves (raw f) Δ Q := fun _ hz => (mem_filter.mp hz).2
  have hΩ' : Solves (raw f) Ω R := by
    intro z hz
    have hs := hf z (hΩ hz)
    rw [map_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
  have hr := hg.values hΩ hR hzR ((degree0 R).trans (show jdeg R ≤ 4 by omega))
    (show degreeOf 3 R ≤ E by omega) (by decide) (by decide) hΩ'
  have hsize : Δ.card + Ω.card = Γ.card := card_filter_add_card_filter_not _
  have hc := quartic_piece ho h (hΔ.trans hΓ) (hg.mono hΔ) hΔ' hi (by omega) hQ
    (hb.divide hzR hR) (by omega) hE hJ hl
  omega
end Pressure
end Quartz72
end
end

/- QuartzAxisCenter -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
  {Γ : Finset K} {E : ℕ}
structure Centered (P : Panel) where
  D : Polynomial L
  N : L → Polynomial L
  nonzero : D ≠ 0
  degD : D.natDegree ≤ 2*(ht P-4*d₀)
  degN : ∀ z, (N z).natDegree ≤ d₀+2*(ht P-4*d₀)
  affine : ∀ z, N z = N 0 + Polynomial.C z * (N 1 - N 0)
  identity : ∀ z, D*sample 0 z (tip P) + N z*sample 0 z (crown P) = 0
theorem mk_center (htri : ∀ a b c, triangle P a b c = 0)
    {a b : L} (hab : a ≠ b) (ha : sample 0 a (crown P) ≠ 0)
    (hb : sample 0 b (crown P) ≠ 0) : Nonempty (Centered P) := by
  let U (z : L) := sample 0 z (tip P)
  let S (z : L) := sample 0 z (crown P)
  let D := Polynomial.C (b-a) * (S a*S b)
  let N (z : L) := Polynomial.C (z-b)*(U a*S b) + Polynomial.C (a-z)*(U b*S a)
  have hs (z : L) : (S z).natDegree ≤ ht P - 4*d₀ :=
    (sample_degree (f := 0) (by simp) z _).trans (crown_ht P)
  have hu (z : L) : (U z).natDegree ≤ ht P - 3*d₀ :=
    (sample_degree (f := 0) (by simp) z _).trans (tip_ht P)
  have hr (x y z : L) :
      (Polynomial.C x * (U y*S z)).natDegree ≤ d₀+2*(ht P-4*d₀) := by
    refine (Polynomial.natDegree_C_mul_le ..).trans
      ((Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hu y) (hs z))).trans ?_)
    unfold d₀
    omega
  refine ⟨⟨D,N,?_,?_,fun _ => Polynomial.natDegree_add_le_of_degree_le
    (hr ..) (hr ..),?_,?_⟩⟩
  · exact mul_ne_zero (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hab.symm)) (mul_ne_zero ha hb)
  · rw [two_mul]
    exact (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (hs a) (hs b)))
  · intro z
    simp only [N,map_sub,map_zero,map_one]
    ring
  · intro z
    have he := htri a b z
    change D*U z + N z*S z = 0
    unfold D N U S
    simp only [triangle,triangleRow,Pi.zero_apply,map_sub] at he ⊢
    linear_combination -he
theorem Centered.line (W : Centered P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (u : Polynomial L) (z : L) :
    W.D*sample u z (tip P) = (W.D*u-W.N z)*sample 0 z (crown P) := by
  rw [tip_affine hu hv]
  linear_combination W.identity z
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisReduce -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
  {Γ : Finset K} {E : ℕ}
theorem center_or_small (hg : GridData A f Γ) (hu : jdeg P ≤ 4)
    (hb : degreeOf 0 (slope P) = 3) (he : degreeOf 3 P + 4 ≤ E)
    (hE : 2130706434 ≤ E) (ht : ∀ a b c, triangle P a b c = 0) :
    Γ.card ≤ 11*E ∨ Nonempty (Centered P) := by
  let Δ := Γ.filter fun z => sample (f z) (label z) (crown P) = 0
  let Ω := Γ.filter fun z => ¬sample (f z) (label z) (crown P) = 0
  have hs : Δ ⊆ Γ := filter_subset ..
  have hsize : Δ.card + Ω.card = Γ.card := card_filter_add_card_filter_not _
  by_cases hm : 1 < Ω.card
  · obtain ⟨a,ha,b,hb',hab⟩ := Finset.one_lt_card.mp hm
    have hn (z : K) (hz : z ∈ Ω) : sample 0 (label z) (crown P) ≠ 0 := by
      rw [sample_fixed (crown_fixed hu) 0 (f z)]
      exact (mem_filter.mp hz).2
    exact Or.inr (mk_center ht (label.injective.ne hab) (hn a ha) (hn b hb'))
  have hz : degreeOf 3 (crown P) ≤ E := (degreeOf_pderiv_le ..).trans
    ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega))))
  have hc := hg.values hs (crown_ne hb)
    (Nat.eq_zero_of_le_zero ((degree1 _).trans (crown_fixed hu).le))
    ((degree0 _).trans ((crown_fixed hu).le.trans (show 0 ≤ 2 by decide))) hz
    (by decide) (by decide) (fun _ h => (mem_filter.mp h).2)
  left
  omega
open Sheet
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def CenterCase (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K)
    (F : Decoders) (w : K) (E : ℕ) : Prop :=
  ∀ {f : Decoders} {Γ : Finset K} {P : Panel} {q : I → ℕ},
    Output B V F g f w t → Γ ⊆ t → GridData (frame r B V F w) (raw f) Γ →
    Solves (raw f) Γ P → Irreducible P → jdeg P = 4 → degreeOf 1 P = 1 →
    degreeOf 0 (slope P) = 3 → degreeOf 3 P + 4 ≤ E →
    (∀ i, q i ≤ 5) → Exact (frame r B V F w) P q → Centered P →
    d₀+3*(ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4 →
    Γ.card ≤ 391972*E
theorem last_of_center (hE : 2130706434 ≤ E)
    (h : CenterCase r g t B V F w E) : Last r g t B V F w E 3 391972 := by
  intro f Γ P ho hΓ hg hp hi hu hv hb he _
  by_cases ht : ∀ a b c, triangle P a b c = 0
  · rcases center_or_small hg hu.le hb he hE ht with hc|hc
    · omega
    obtain ⟨C⟩ := hc
    obtain ⟨q,hq,hh⟩ := exists_profile₄ (frame r B V F w) hi hu.le hv
    rcases lt_or_ge (d₀+3*(Pressure.ht P-4*d₀))
        (cnt q 3+cnt q 5+cnt q 4+cnt q 4) with hl|hl
    · exact h ho hΓ hg hp hi hu hv hb he hq hh C hl
    · exact hg.ordered hi hu hv hb he hE hp hq hh hl
  · push Not at ht
    obtain ⟨a,b,c,ht⟩ := ht
    exact hg.nonaffine hi hu hv hb he hE hp ht
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisRoot -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {P : Panel} {z : L}
structure Root (P : Panel) (z : L) where
  Q : Polynomial L
  N : Polynomial L
  R : Polynomial L
  q_ne : Q ≠ 0
  r_ne : R ≠ 0
  primitive : IsRelPrime Q N
  lead : R*Q = sample 0 z (crown P)
  low : R*N = sample 0 z (tip P)
  degQ : R.natDegree + Q.natDegree ≤ ht P - 4*d₀
  degN : R.natDegree + N.natDegree ≤ d₀ + (ht P - 4*d₀)
theorem obtain_root (hs : sample 0 z (crown P) ≠ 0) : Nonempty (Root P z) := by
  obtain ⟨Q,N,R,hcop,hq,hn⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hs (sample 0 z (tip P))
  have hu := hs
  rw [← hq] at hu
  have hr := left_ne_zero_of_mul hu
  have hQ := right_ne_zero_of_mul hu
  have hd : R.natDegree + Q.natDegree ≤ ht P - 4*d₀ := by
    rw [← Polynomial.natDegree_mul hr hQ,hq]
    exact (sample_degree (f := 0) (by simp) z _).trans (crown_ht P)
  refine ⟨⟨Q,N,R,hQ,hr,hcop,hq,hn,hd,?_⟩⟩
  by_cases he : N = 0
  · rw [he,Polynomial.natDegree_zero]
    omega
  rw [← Polynomial.natDegree_mul hr he,hn]
  exact (sample_degree (f := 0) (by simp) z _).trans ((tip_ht P).trans
    (by unfold d₀; omega))
namespace Root
variable (W : Root P z) (A : Frame)
def adjust (u : Polynomial L) := W.N + W.Q*u
def Good := (W.adjust (Polynomial.C (A.c z))).eval A.α = 0
theorem line (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u : Polynomial L) :
    sample u z (tip P) = W.R*W.adjust u := by
  rw [tip_affine hu hv,← W.lead,← W.low,adjust]
  ring
theorem good_ne (hg : W.Good A) : W.Q.eval A.α ≠ 0 := by
  intro hh
  rw [Good,adjust,Polynomial.eval_add,Polynomial.eval_mul,hh,zero_mul,add_zero] at hg
  exact Polynomial.not_isUnit_X_sub_C _ (W.primitive (Polynomial.dvd_iff_isRoot.mpr hh)
    (Polynomial.dvd_iff_isRoot.mpr hg))
theorem cross {n : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^n ∣ A.shift (tip P)) :
    (Polynomial.X - Polynomial.C A.α)^n ∣ W.R*W.adjust (Polynomial.C (A.c z)) := by
  rw [← W.line hu hv]
  exact A.contact_at Polynomial.eval_C ht
theorem irregular {n : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^n ∣ A.shift (tip P)) (hg : ¬W.Good A) :
    (Polynomial.X - Polynomial.C A.α)^n ∣ W.R := by
  have hr := (Polynomial.irreducible_X_sub_C A.α).coprime_iff_not_dvd.mpr
    (show ¬ Polynomial.X - Polynomial.C A.α ∣ W.adjust (Polynomial.C (A.c z)) from
      fun hd => hg (Polynomial.dvd_iff_isRoot.mp hd))
  exact hr.pow_left.dvd_of_dvd_mul_right (W.cross A hu hv ht)
theorem trace₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^4 ∣ A.shift P) : Polynomial.X - Polynomial.C A.α ∣ W.R := by
  by_contra hh
  have hl := W.cross A hu hv (A.tip_dvd₃ hv ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans ht))
  have hc : (Polynomial.X - Polynomial.C A.α)^1 ∣ W.R*W.Q := by
    rw [W.lead]
    exact A.contact_fixed (A.crown_dvd hv ht) (crown_fixed hu)
  rw [pow_one] at hl hc
  have hr := (Polynomial.irreducible_X_sub_C A.α).coprime_iff_not_dvd.mpr hh
  have hq := hr.dvd_of_dvd_mul_left hc
  have ht' := hr.dvd_of_dvd_mul_left hl
  rw [adjust] at ht'
  have hn := (dvd_add_left (dvd_mul_of_dvd_left hq _)).mp ht'
  exact Polynomial.not_isUnit_X_sub_C _ (W.primitive hq hn)
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisMoment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
theorem cubic {Q : Panel} (hu : degreeOf 0 Q ≤ 3) (hv : degreeOf 1 Q = 0)
    (u : Polynomial L) (z : L) :
    6*sample u z Q = 6*sample 0 z Q + 6*u*sample 0 z (pderiv 0 Q) +
      3*u^2 * sample 0 z (pderiv 0 (pderiv 0 Q)) +
      u^3 * sample 0 z (pderiv 0 (pderiv 0 (pderiv 0 Q))) := by
  rw [Q.as_sum]
  simp only [map_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
  have h₁ := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
  simp only [pderiv_monomial,sample,insert_monomial]
  interval_cases he : d 0 <;> simp [he,h₁,map_ofNat] <;> ring
theorem quad {Q : Panel} (hu : degreeOf 0 Q ≤ 2) (hv : degreeOf 1 Q = 0)
    (u : Polynomial L) (z : L) :
    2*sample u z Q = 2*sample 0 z Q + 2*u*sample 0 z (pderiv 0 Q) +
      u^2 * sample 0 z (pderiv 0 (pderiv 0 Q)) := by
  rw [Q.as_sum]
  simp only [map_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
  have h₁ := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
  simp only [pderiv_monomial,sample,insert_monomial]
  interval_cases he : d 0 <;> simp [he,h₁,map_ofNat] <;> ring
def I₀ := 6 * W.Q^2 * sample 0 z (slope P) - 6 * W.Q * W.N * sample 0 z (mixed P) +
  2 * W.R * W.N^3
theorem cubic_eq (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u : Polynomial L) :
    6*sample u z (slope P) = 6*sample 0 z (slope P) +
      6*u*sample 0 z (mixed P) + 3*u^2*(W.R*W.N) + u^3*(W.R*W.Q) := by
  rw [W.low,W.lead]
  exact cubic ((slope_deg P).trans (by omega)) (slope_low hv) _ _
theorem moment_eq (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u : Polynomial L) :
    W.I₀ = W.Q^2*(6*sample u z (slope P)) - W.adjust u *
      (6*W.Q*sample 0 z (mixed P) + W.R*(W.adjust u^2 - 3*W.N^2)) := by
  rw [W.cubic_eq hu hv]
  unfold I₀ adjust
  ring
theorem mixed_eq (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u : Polynomial L) :
    2*sample u z (mixed P) = 2*sample 0 z (mixed P) +
      2*u*(W.R*W.N) + u^2*(W.R*W.Q) := by
  rw [W.low,W.lead]
  exact quad ((degree0 _).trans ((mixed_deg P).trans (by omega)))
    (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans (slope_low hv).le)) _ _
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisWeight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
def test := W.R^2*W.I₀
theorem test_ne (hi : W.I₀ ≠ 0) : W.test ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ W.r_ne) hi
theorem degree_test (hh : 4*d₀ ≤ ht P) :
    W.test.natDegree ≤ 3*d₀+3*(ht P-4*d₀) := by
  have ha : (sample 0 z (slope P)).natDegree ≤ ht P-d₀ :=
    (sample_degree (f := 0) (by simp) z _).trans (ht_partial 1 (.inr rfl) P)
  have hb : (sample 0 z (mixed P)).natDegree ≤ ht P-2*d₀ :=
    (sample_degree (f := 0) (by simp) z _).trans (mixed_ht P)
  have hd := W.degQ
  have he := W.degN
  have h₀ : W.I₀.natDegree ≤ 3*d₀+3*(ht P-4*d₀)-2*W.R.natDegree := by
    refine Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_
    · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        (Polynomial.natDegree_mul_le) ha |>.trans ?_)
      rw [Polynomial.natDegree_pow]
      have : (6 : Polynomial L).natDegree = 0 := by simp
      unfold d₀ at *
      omega
    · have hn : (6 * W.Q * W.N).natDegree ≤
          ((6 : Polynomial L).natDegree + W.Q.natDegree) + W.N.natDegree :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _)
      refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hn hb).trans ?_)
      have : (6 : Polynomial L).natDegree = 0 := by simp
      unfold d₀ at *
      omega
    · refine Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans ?_)
      rw [Polynomial.natDegree_pow]
      have : (2 : Polynomial L).natDegree = 0 := by simp
      unfold d₀ at *
      omega
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_pow]
  unfold d₀ at *
  omega
variable (A : Frame)
theorem right_lift {n : ℕ} (hg : W.Good A) (hn : 1 ≤ n) :
    ∃ u : Polynomial L, A.hit u z ∧
      (Polynomial.X - Polynomial.C A.α)^n ∣ W.adjust u := by
  let T := Polynomial.X - Polynomial.C A.α
  have hc : IsCoprime T W.Q := (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    fun hd => W.good_ne A hg (Polynomial.dvd_iff_isRoot.mp hd)
  have hh : IsCoprime (T^n) W.Q := hc.pow_left
  obtain ⟨a,b,hb⟩ := hh
  let u := -b*W.N
  have hd : T^n ∣ W.adjust u := by
    refine ⟨a*W.N,?_⟩
    unfold adjust u
    linear_combination -W.N*hb
  refine ⟨u,?_,hd⟩
  have hv : T ∣ W.adjust u := by
    exact (show T ∣ T^n from by simpa using pow_dvd_pow T hn).trans hd
  have he := Polynomial.dvd_iff_isRoot.mp hv
  have hnz := W.good_ne A hg
  rw [Good,adjust,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hg
  change (W.adjust u).eval A.α = 0 at he
  rw [adjust,Polynomial.eval_add,Polynomial.eval_mul] at he
  exact mul_left_cancel₀ hnz (add_left_cancel (he.trans hg.symm))
theorem contact {n : ℕ} (hg : W.Good A) (hn : 1 ≤ n)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (ht : xVar^(n+1) ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^n ∣ W.I₀ := by
  obtain ⟨u,hs,hd⟩ := W.right_lift A hg hn
  have hm := divide_partial (i := 1) (by decide) ht
  rw [Frame.shift_slope] at hm
  have hh : xVar^n ∣ A.shift (slope P) := divide_x hm
  rw [W.moment_eq hu hv u]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (A.contact_at hs hh) _) _) (dvd_mul_of_dvd_left hd _)
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisLocal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
variable (A : Frame)
theorem vertical (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^4 ∣ A.shift P) : Polynomial.X - Polynomial.C A.α ∣ W.I₀ := by
  let T := Polynomial.X - Polynomial.C A.α
  let u := Polynomial.C (A.c z)
  have hh : A.hit u z := Polynomial.eval_C
  have hr := W.trace₄ A hu hv hq
  have ht := divide_partial (i := 1) (by decide) hq
  rw [Frame.shift_slope] at ht
  have ha : T^1 ∣ sample u z (slope P) :=
    A.contact_at hh ((pow_dvd_pow _ (by decide : 1 ≤ 3)).trans (divide_x ht))
  have hb : T^1 ∣ sample u z (mixed P) :=
    A.contact_at hh ((pow_dvd_pow _ (by decide : 1 ≤ 2)).trans (A.mixed_dvd₄ hv hq))
  rw [pow_one] at ha hb
  have hc : T ∣ 2*sample 0 z (mixed P) := by
    have hd : T ∣ 2*sample u z (mixed P) := dvd_mul_of_dvd_right hb _
    rw [W.mixed_eq hu hv] at hd
    have h₁ := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr W.N) (2*u)
    have h₂ := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr W.Q) (u^2)
    exact (dvd_add_left h₁).mp ((dvd_add_left h₂).mp hd)
  have he : T ∣ 6*W.Q*sample 0 z (mixed P) := by
    rw [show 6*W.Q*sample 0 z (mixed P) = 3*W.Q*(2*sample 0 z (mixed P)) by ring]
    exact dvd_mul_of_dvd_right hc _
  rw [W.moment_eq hu hv u]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ha _) _)
    (dvd_mul_of_dvd_right (dvd_add he (dvd_mul_of_dvd_left hr _)) _)
theorem test₃ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^3 ∣ A.shift P) : (Polynomial.X - Polynomial.C A.α)^2 ∣ W.test := by
  by_cases hg : W.Good A
  · exact dvd_mul_of_dvd_right (W.contact A hg (by decide : 1 ≤ 2) hu hv hq) _
  · have hr := W.irregular A hu hv (A.tip_dvd₃ hv hq) hg
    rw [pow_one] at hr
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hr _) _
theorem test₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^4 ∣ A.shift P) : (Polynomial.X - Polynomial.C A.α)^3 ∣ W.test := by
  rw [pow_succ]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (W.trace₄ A hu hv hq) _) (W.vertical A hu hv hq)
theorem test₅ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^5 ∣ A.shift P) : (Polynomial.X - Polynomial.C A.α)^5 ∣ W.test := by
  have h₄ := (pow_dvd_pow _ (by decide : 4 ≤ 5)).trans hq
  by_cases hg : W.Good A
  · rw [show 5 = 2 + 3 by decide,pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (W.trace₄ A hu hv h₄) _)
      (W.contact A hg (by decide : 1 ≤ 3) hu hv h₄)
  · have hr := W.irregular A hu hv (A.tip_dvd₅ hv hq) hg
    rw [pow_succ,show 4 = 2*2 by decide,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hr _) (W.vertical A hu hv h₄)
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisIndex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
def units (n : ℕ) := (if 3 ≤ n then 2 else 0) + (if 4 ≤ n then 1 else 0) +
  (if 5 ≤ n then 2 else 0)
theorem unit_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, units (q i) = 2*(univ.filter fun i => 3 ≤ q i).card +
      (univ.filter fun i => 4 ≤ q i).card + 2*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [units,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 2]
theorem index {A : I → Frame} {q : I → ℕ}
    (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1) (hi : W.I₀ ≠ 0) :
    2*cnt q 3 + cnt q 4 + 2*cnt q 5 ≤ 3*d₀ + 3*(ht P-4*d₀) := by
  unfold cnt
  rw [← unit_sum]
  refine (divisibility_bound ha (W.test_ne hi) _ ?_).trans (W.degree_test (quartic_ht hu))
  intro i
  by_cases h₅ : 5 ≤ q i
  · have he : units (q i) = 5 := by unfold units; split_ifs <;> omega
    rw [he]
    exact W.test₅ (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.vanish i))
  by_cases h₄ : 4 ≤ q i
  · have he : units (q i) = 3 := by unfold units; split_ifs <;> omega
    rw [he]
    exact W.test₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
  by_cases h₃ : 3 ≤ q i
  · have he : units (q i) = 2 := by unfold units; split_ifs <;> omega
    rw [he]
    exact W.test₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.vanish i))
  · have he : units (q i) = 0 := by unfold units; split_ifs <;> omega
    rw [he,pow_zero]
    exact one_dvd _
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisPower -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
variable (A : Frame)
theorem identity (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u : Polynomial L) :
    W.I₀ = W.Q^2*(6*sample u z (slope P)) -
      (3*W.Q*W.adjust u)*(2*sample u z (mixed P)) + W.R*(2*W.adjust u^3) := by
  rw [W.cubic_eq hu hv,W.mixed_eq hu hv]
  unfold I₀ adjust
  ring
theorem slope_contact {n : ℕ} (ht : xVar^(n+1) ∣ A.shift P) :
    xVar^n ∣ A.shift (slope P) := by
  have hm := divide_partial (i := 1) (by decide) ht
  rw [Frame.shift_slope] at hm
  exact divide_x hm
theorem mixed_contact {n : ℕ} (hv : degreeOf 1 P ≤ 1) (ht : xVar^(n+1+1) ∣ A.shift P) :
    xVar^n ∣ A.shift (mixed P) := by
  have hu := divide_partial (i := 0) (by decide) (slope_contact A ht)
  change xVar^(n+1) ∣ pderiv 0 (A.shift (pderiv 1 P)) at hu
  rw [Frame.shift_shape,flat hv,map_zero,add_zero] at hu
  exact divide_x hu
theorem irregular_power {n : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^(n+1+1) ∣ A.shift P) (hg : ¬ W.Good A) (hi : W.I₀ = 0) :
    (Polynomial.X - Polynomial.C A.α)^n ∣ W.R := by
  let u := Polynomial.C (A.c z)
  let T := Polynomial.X - Polynomial.C A.α
  have hh : A.hit u z := Polynomial.eval_C
  have hs : T^n ∣ sample u z (slope P) :=
    A.contact_at hh ((pow_dvd_pow _ (Nat.le_succ n)).trans (slope_contact A ht))
  have hm : T^n ∣ sample u z (mixed P) := A.contact_at hh (mixed_contact A hv ht)
  have hr : T^n ∣ W.R*(2*W.adjust u^3) := by
    have hz := W.identity hu hv u
    rw [hi] at hz
    exact (dvd_add_right (dvd_sub
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _))).mp
        (show T^n ∣ _ from hz ▸ dvd_zero _)
  have hp : (2 : L) ≠ 0 := by
    change ((2 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  have hv' : (2 * W.adjust u^3).eval A.α ≠ 0 := by
    rw [Polynomial.eval_mul,Polynomial.eval_pow,
      ← show Polynomial.C (2:L) = 2 from map_ofNat _ _,Polynomial.eval_C]
    exact mul_ne_zero hp (pow_ne_zero _ hg)
  have hc : IsCoprime T (2 * W.adjust u^3) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      fun hd => hv' (Polynomial.dvd_iff_isRoot.mp hd)
  exact hc.pow_left.dvd_of_dvd_mul_right hr
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisErase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {P Q : Panel} {d : Exp} {e : ℕ}
def stem (P : Panel) := uVar*crown P - tip P
def project (P : Panel) : Map2 := ⟨crown P,stem P,0⟩
def erase (P Q : Panel) := (project P).lift 4 Q
theorem stem_fixed (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) : jdeg (stem P) = 0 := by
  have hc := crown_fixed hu
  have h₁ : degreeOf 1 (stem P) = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans
      (max_le ((degreeOf_mul_le ..).trans ?_) (tip_low hv).le))
    rw [uVar,degreeOf_X_of_ne (by decide),zero_add]
    exact (degree1 _).trans hc.le
  have h₀ : degreeOf 0 (stem P) ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
      ((degree0 _).trans ((tip_deg P).trans (by omega))))
    rw [uVar,degreeOf_X_self]
    have := (degree0 _).trans hc.le
    omega
  have hd : pderiv 0 (stem P) = 0 := by
    have he := pderiv_eq_zero_of_degreeOf_eq_zero
      (Nat.eq_zero_of_le_zero ((degree0 _).trans hc.le))
    rw [stem,map_sub,pderiv_mul,he]
    simp [crown,uVar]
  have hz : degreeOf 0 (stem P) = 0 := by
    by_contra hn
    have hn' : pderiv 0 (stem P) ≠ 0 := by
      apply pderiv_ne_zero_of_natCast_ne_zero
      rw [show degreeOf 0 (stem P) = 1 by omega,Nat.cast_one]
      exact one_ne_zero
    exact hn' hd
  apply Nat.eq_zero_of_le_zero
  refine jdeg_le.mpr fun d hd => ?_
  have h₀' := (le_degreeOf_of_mem_support 0 hd).trans hz.le
  have h₁' := (le_degreeOf_of_mem_support 1 hd).trans h₁.le
  omega
theorem erase_mono (P : Panel) (a : L) (hv : d 1 = 0) :
    (project P).mono 4 d a =
    MvPolynomial.C a*(stem P)^(d 0)*xVar^(d 2)*zVar^(d 3)*crown P^(4-d 0) := by
  simp only [Map2.mono,project,Pressure.index,hv,pow_zero,mul_one,mul_zero,Nat.add_zero]
theorem mono_divide (P : Panel) (a : L) (hv : d 1 = 0) (hu : d 0 ≤ 4) :
    tip P ∣ crown P^4*monomial d a - (project P).mono 4 d a := by
  have hp : tip P ∣ (uVar*crown P)^(d 0)-(stem P)^(d 0) := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
    rw [stem,sub_sub_cancel]
  have hm : crown P^4 = crown P^(d 0)*crown P^(4-d 0) := by
    rw [← pow_add,Nat.add_sub_of_le hu]
  rw [hm,monomial4,erase_mono _ _ hv,hv,pow_zero]
  convert dvd_mul_of_dvd_right hp
    (MvPolynomial.C a*xVar^(d 2)*zVar^(d 3)*crown P^(4-d 0)) using 1
  rw [mul_pow]
  ring
theorem erase_divide (P : Panel) (hu : degreeOf 0 Q ≤ 4) (hv : degreeOf 1 Q = 0) :
    tip P ∣ crown P^4 * Q - erase P Q := by
  unfold erase Map2.lift
  conv_rhs => lhs; rhs; rw [Q.as_sum]
  rw [mul_sum,← sum_sub_distrib]
  exact Finset.dvd_sum fun d hd => mono_divide P _
    (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)) (degreeOf_le_iff.mp hu _ hd)
theorem erase_fixed (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (Q : Panel) :
    jdeg (erase P Q) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine wt_sum _ _ _ fun d hd => (Map2.mono_wt ..).trans ?_
  have hs := stem_fixed hu hv
  have hc := crown_fixed hu
  unfold jdeg at hs hc
  simp [project,hs,hc]
  right
  change jdeg (0 : Panel) = 0
  rw [← map_zero (MvPolynomial.C : L →+* Panel),jdeg,weightedTotalDegree_C]
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisHeight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {P Q : Panel} {d : Exp} {e : ℕ}
theorem crown_seed (P : Panel) : degreeOf 3 (crown P) ≤ degreeOf 3 P :=
  (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans
    ((degreeOf_pderiv_le ..).trans (slope_seed P)))
theorem stem_seed (P : Panel) : degreeOf 3 (stem P) ≤ degreeOf 3 P := by
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
    ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans (slope_seed P))))
  rw [uVar,degreeOf_X_of_ne (by decide),zero_add]
  exact crown_seed P
theorem erase_seed (P : Panel) (hu : degreeOf 0 Q ≤ 4) (hv : degreeOf 1 Q = 0)
    (he : degreeOf 3 Q ≤ degreeOf 3 P) : degreeOf 3 (erase P Q) ≤ 5*degreeOf 3 P := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd =>
    (Map2.mono_deg _ 3 (by decide) ..).trans ?_)
  have hh := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
  simp only [project,Pressure.index,hh,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,ite_true]
  have h₁ := Nat.mul_le_mul_left (d 0) (stem_seed P)
  have h₂ := Nat.mul_le_mul_left (4-d 0) (crown_seed P)
  have h₃ := (le_degreeOf_of_mem_support 3 hd).trans he
  have h₄ := congrArg (· * degreeOf 3 P) (Nat.add_sub_of_le (degreeOf_le_iff.mp hu _ hd))
  rw [Nat.add_mul] at h₄
  omega
theorem stem_weight (P : Panel) : ht (stem P) ≤ d₀+(ht P-4*d₀) := by
  refine (wt_sub ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_) ?_)
  · rw [wt_var]
    exact Nat.add_le_add_left (crown_ht P) _
  · exact (tip_ht P).trans (by unfold d₀; omega)
theorem neg_weight (P : Panel) (hh : d₀ ≤ ht P) : ht (negBias P) ≤ ht P := by
  refine (wt_sub ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_) le_rfl)
  rw [wt_var]
  exact (Nat.add_le_add_left (ht_partial 1 (.inr rfl) P) d₀).trans
    (by rw [Nat.add_sub_of_le hh])
theorem erase_ht (P : Panel) (hu : degreeOf 0 Q ≤ 4) (hv : degreeOf 1 Q = 0)
    (hh : ht Q ≤ ht P) : ht (erase P Q) ≤ 4*d₀ + 5*(ht P-4*d₀) := by
  refine wt_sum _ _ _ fun d hd => (Map2.mono_wt ..).trans ?_
  have he := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
  simp only [project,Pressure.index,he,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
  have h₁ := Nat.mul_le_mul_left (d 0) (stem_weight P)
  have h₂ := Nat.mul_le_mul_left (4-d 0) (crown_ht P)
  have h₃ := (height_index hd).trans hh
  have h₄ := congrArg (· * (ht P-4*d₀)) (Nat.add_sub_of_le (degreeOf_le_iff.mp hu _ hd))
  rw [Nat.add_mul] at h₄
  rw [Nat.mul_add] at h₁
  rw [grade,he,add_zero,Nat.mul_comm d₀] at h₃
  change d 0*ht (stem P) + d 2*1 + d 3*0 + (4-d 0)*ht (crown P) ≤ _
  rw [Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  unfold d₀ at *
  omega
end Axis
end Pressure
end Quartz72
end
end
end
