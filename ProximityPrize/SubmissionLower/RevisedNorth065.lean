-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.RevisedNorth055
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
    cnt q 3 + cnt q 5 ≤ 214881 + μ + (ht P - 4*d₀) := by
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
theorem depth_large : layers 103 25 depth = 14331861960 := by decide +kernel
theorem depth_small : layers 99 24 (depth-4*d₀) = 12745447050 := by decide +kernel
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
    layers 99 24 (depth-(4*d₀+x)) + 2156*x ≤ 12745447050 := by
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
