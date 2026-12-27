-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky051
import ProximityPrize.SubmissionLower.TwiceNorth055
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisSlopeSmall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Slope
open MvPolynomial Flow
open Quartz71 (Law XField jetDegree Exp4 Counts Input seedDegree)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {G : Law} {F : R} {H : Raw}
variable {P : Ideal R} {c : Dual.Phase} {d h b : ℕ} {g : Decoders} {s : K} {Γ t : Finset K}
def QuarticPrice : Prop :=
  ∀ {r : I → K} {g : Decoders} {t : Finset K} {B V : Polynomial K} {F : Decoders}
    {a : ℕ} {w : K} {Γ : Finset K} {H : Law} {b : ℕ},
  Input r g t B V F a w → Γ ⊆ t → Irreducible H → jetDegree H = 4 →
  degreeOf 1 H = 1 → degreeOf 2 H ≤ 450000 → 0 < degreeOf 3 H → degreeOf 3 H ≤ b →
  b ≤ 30 → Counts g Γ H → Γ.card ≤ 342500*(p7000*b+(degreeOf 2 H+100))
theorem cubic (r : Radial.ValuePrice) (p : Packet g s t h) (hh : Tuning c h) (ht : Γ ⊆ t)
    (q : PlaneLaw P F d) (hy : planeY F = 1) (hx : planeX F ≤ 3)
    (ha : planeA F ≤ 450000) (hb : planeB F ≤ b) (hu : b ≤ 30) (hf : On g s P Γ) :
    Γ.card ≤ 9650*(p7000*max b 20+450010) := by
  rcases first_order r p hh ht q hy (hx.trans (by decide)) ha (hb.trans hu) hf with h|⟨G,l⟩
  · exact h.trans ((show 15000000000000 ≤ 9650*(p7000*20+450010) by decide).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right ..)) _)))
  obtain ⟨_,_,_,_,_,u,_⟩ := p.input hh.low hh.high
  refine u.general_cubic ht ((show 42614129160 ≤ p7000*20+450010 by decide).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right ..)) _)) l.irred.ne_zero
    (l.first.trans_lt (ha.trans_lt (by decide))) (l.width.trans_le hx) (l.slope.trans hy).le
    ?_ l.samples
  unfold seedDegree Soft.Twist.p p7000
  rw [l.first,l.second]
  omega
theorem wide_quartic (r : Radial.ValuePrice) (v : QuarticPrice) (p : Packet g s t h)
    (hh : Tuning c h) (ht : Γ ⊆ t) (q : PlaneLaw P F d)
    (hy : planeY F = 1) (hx : planeX F = 4) (ha : planeA F ≤ 450000)
    (hl : 1 ≤ planeB F) (hb : planeB F ≤ b) (hu : b ≤ 30) (hf : On g s P Γ) :
    Γ.card ≤ 342500*(p7000*b+(planeA F+100)) := by
  rcases first_order r p hh ht q hy (hx.trans_le (by decide)) (ha.trans (by decide))
      (hb.trans hu) hf with h|⟨G,l⟩
  · unfold p7000
    omega
  obtain ⟨_,_,_,_,_,u,_⟩ := p.input hh.low hh.high
  rw [←l.first]
  exact v u ht l.irred (l.width.trans hx) (l.slope.trans hy) (l.first.trans_le ha)
    (l.second.symm ▸ hl) (l.second.trans_le hb) hu l.samples
theorem quartic (r : Radial.ValuePrice) (v : QuarticPrice) (p : Packet g s t h)
    (hh : Tuning c h) (ht : Γ ⊆ t) (q : PlaneLaw P F d)
    (hy : planeY F = 1) (hx : planeX F = 4) (ha : planeA F ≤ 30000)
    (hl : 1 ≤ planeB F) (hb : planeB F ≤ b) (hu : b ≤ 30) (hf : On g s P Γ) :
    Γ.card ≤ 342500*(p7000*b+30100) := by
  have hh := wide_quartic r v p hh ht q hy hx (ha.trans (by decide)) hl hb hu hf
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
end Iris71.Geo.Slope
end
end

/- IrisSlopeRatio -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem PlaneLaw.linked_ratio (p : PlaneLaw P F d) (hp : Parent P false) :
    (planeA F:ℚ)*degreeI P = planeB F*degreeJ P := by
  obtain ⟨f,i,j,q⟩ := jet_law hp
  let U := boxSpace Atlas71.Physical.threeSlots Ω 1 1 (fun _ => 0)
  have hu : Good U := box_good ..
  have h₁ := q.first _ _ hu hu
  have h₂ := q.second _ _ hu hu
  have hc : jetCarry U = frame 1 1 := carry_box ..
  rw [hc,p.first] at h₁
  rw [hc,p.second] at h₂
  have hd : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.pos.ne'
  apply mul_left_cancel₀ hd
  rw [←mul_assoc,←mul_assoc (d:ℚ) (planeB F:ℚ),h₁,h₂,q.degreeI_eq,q.degreeJ_eq]
  ring
theorem Host.low_cap (q : Host c E P false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) : planeA F ≤ 450000 := by
  have h₁ := (q.scalar_support le_rfl hv p).2.1
  exact_mod_cast (h₁.trans (mul_le_mul_of_nonneg_left q.grades.J (by norm_num))).trans
    (show (300:ℚ)*1500 ≤ 450000 by norm_num)
end Iris71.Geo
end
end

/- IrisSlopeActive -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem Host.low_samples (q : Host c E P false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hx : planeX F ≤ 4) (hy : planeY F = 1) (hb : 1 ≤ planeB F)
    (hs : planeB F ≤ 20) (hm : planeX F = 4 → planeB F ≤ 5)
    (hd : z.N*Census.scale + debit z ≤ Γ.card)
    (r : Radial.ValuePrice) (v : Slope.QuarticPrice) :
    z.N ≤ val 364898893 := by
  by_cases hu : planeX F = 4
  · have hh := Slope.wide_quartic r v q.packet q.tuning q.sample p hy hu (q.low_cap hv p)
      hb (hm hu) (by decide) q.labels
    have hc := hd.trans (Nat.cast_le (α:=ℚ) |>.mpr hh)
    have hj := (q.scalar_support le_rfl hv p).2.1
    have hg := q.charged.degree
    have hh' := q.charged.front
    have hj' := q.charged.reverseHalf
    have hq := debit_linear q.charged
    norm_num [Census.scale,p7000] at hc
    norm_num [val,unit,Certificate.rat]
    have ha := Nat.cast_le (α:=ℚ) |>.mpr (q.low_cap hv p)
    have ha' : (planeA F : ℚ) ≤ 450000 := by exact_mod_cast q.low_cap hv p
    linarith only [hc,ha',hg,hh',hj',hq]
  have hh : Γ.card ≤ 3648988930000000 :=
    (Slope.cubic r q.packet q.tuning q.sample p hy (by omega) (q.low_cap hv p)
      hs (by decide) q.labels).trans (by decide)
  have hv' := q.number.trans (Nat.cast_le (α:=ℚ) |>.mpr hh)
  norm_num [Census.scale] at hv'
  norm_num [val,unit,Certificate.rat]
  linarith only [hv']
theorem Host.active_affine (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hx : planeX F ≤ 5) (hy : planeY F = 1) (hb : 1 ≤ planeB F)
    (hn : ParentProbe P F) (r : Radial.ValuePrice) (v : Slope.QuarticPrice) :
    Outcome c A₀ P z := by
  have hc {f : Family} {n k : ℕ} (h₀ : Classified f P) (hk : LowCase f n k) :
      z.N ≤ val n → val k*Dual.A*z.I ≤ Dual.B*z.R → Outcome c A₀ P z :=
    q.direct_low hd hv p hb (hx.trans (by decide)) hy hn h₀ hk
  have hl : z.N ≤ val (251*unit) := by rw [val_whole];exact q.charged.limit
  have hr : val 0*Dual.A*z.I ≤ Dual.B*z.R := by
    rw [val_zero,zero_mul,zero_mul]
    exact mul_nonneg Dual.B_pos.le q.charged.R_nn
  by_cases hu : 5 ≤ planeX F
  · exact hc (p.weak hy.ge hu hb) .medium hl hr
  have h₁ := hy.ge.trans p.xy
  by_cases ht : (1 ≤ planeX F ∧ 18 ≤ planeB F) ∨ (2 ≤ planeX F ∧ 14 ≤ planeB F) ∨
      (3 ≤ planeX F ∧ 10 ≤ planeB F) ∨ (4 ≤ planeX F ∧ 6 ≤ planeB F)
  · exact hc (p.front hy.ge ht) .front hl hr
  have h₂ : planeB F ≤ 20 := by omega
  exact hc (.inl rfl) .cheap (q.low_samples hv p (by omega) hy hb h₂
      (by intro;omega) hd r v) hr
theorem Host.active (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (r : Radial.ValuePrice) (v : Slope.QuarticPrice) :
    Outcome c A₀ P z := by
  by_cases hw : 2 ≤ planeY F ∨ (1 ≤ planeY F ∧ 6 ≤ planeX F) ∨ 11 ≤ planeX F
  · exact q.active_high hd hv p hb hw
  by_cases hy : planeY F = 0
  · exact q.scalar_short hd le_rfl hv p hy (by omega) r
  have hv' : planeY F = 1 := by omega
  rcases p.branch q.parent.prime (hv'.trans_lt (by decide)) with hn|⟨H,hn⟩
  · exact q.active_affine hd hv p (by omega) hv' hb hn r v
  exact q.low_graph hd hv p (by omega) hv' hb hn
end Iris71.Geo
end
end

/- IrisStillSeries -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
variable {H : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
def den (H : Raw) := pderiv 0 H ^ 2
def force (H : Raw) := pderiv 0 H * pderivX H
def loss (H : Raw) := 2*(pderiv 0 H*pderivX (pderiv 0 H) -
  pderivX H * pderiv 0 (pderiv 0 H))
def turn (H F : Raw) := den H * pderivX F - force H * pderiv 0 F
def num (H : Raw) : ℕ → Raw
  | 0 => v 0
  | i+1 => C (↑(i+1:ℕ):BaseField)⁻¹ *
      (turn H (num H i) - (i:Raw)*loss H*num H i)
theorem regular (H : Raw) : turn H (den H) = den H * loss H := by
  simp only [turn,den,sq,force,loss,pderivX_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem chain (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (F : Raw) :
    dX (eval x F) = eval x (pderivX F) + eval x (pderiv 0 F)*dX (x 0) := by
  rw [dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
  simp [hx 1 (by decide),hx 2 (by decide),hx 3 (by decide),hx 4 (by decide)]
theorem exact_eval (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x H = 0) (F : Raw) :
    eval x (turn H F) = eval x (den H)*dX (eval x F) := by
  have he := chain hx H
  rw [hz,dX_zero] at he
  rw [chain hx F]
  simp only [turn,den,force,map_sub,map_mul,map_pow]
  linear_combination eval x (pderiv 0 H)*eval x (pderiv 0 F)*he
theorem correct (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x H = 0)
    (hy : x 0 = ι y) (hb : eval x (den H) ≠ 0) (hi : i ≤ 136504) :
    eval x (num H i) = eval x (den H) ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x (loss H) = dX (eval x (den H)) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,← regular,exact_eval hx hz]
  induction i with
  | zero => rw [num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,exact_eval hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,Motor.hasse_step]
    apply mul_left_cancel₀ (Motor.succ_ne hi)
    rw [←mul_assoc,mul_inv_cancel₀ (Motor.succ_ne hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
end Iris71.Geo.Still
end
end

/- IrisStillBound -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling _root_.Twice.Atlas71
open Atlas71.Multi (support_partial)
local notation "v" => MvPolynomial.X
variable {F H : Raw} {d w i m : ℕ} {a b : Fin 2 → ℕ}
theorem x_bound (h : Bound F d w a) : Bound (pderivX F) d w a :=
  bound_iff.mpr fun _ he => bound_iff.mp h _ (support_pderivX_subset F he)
theorem u_bound (h : Bound F d w a) : Bound (pderiv 0 F) d w a := by
  apply bound_iff.mpr
  intro e he
  have hh := bound_iff.mp h _ (support_partial he)
  simp at hh
  omega
theorem pair_bound (h : Bound F d 0 a) (g : Bound H d 0 a) :
    Bound (F*H) (2*d) 0 (fun i => 2*a i) :=
  (h.mul g).mono (by omega) le_rfl (fun i => by omega)
theorem den_bound (h : Bound H d 0 a) :
    Bound (den H) (2*d) 0 (fun i => 2*a i) := by
  rw [den,pow_two]
  exact pair_bound (u_bound h) (u_bound h)
theorem loss_bound (h : Bound H d 0 a) :
    Bound (loss H) (2*d) 0 (fun i => 2*a i) :=
  ((pair_bound (u_bound h) (x_bound (u_bound h))).sub
    (pair_bound (x_bound h) (u_bound (u_bound h)))).two_mul
theorem num_bound (h : Bound H d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    Bound (num H n) ((5+n)*(2*d)) 0 (fun j => (5+n)*(2*a j)) := by
  induction n with
  | zero =>
    rw [num]
    apply bound_iff.mpr
    intro e he
    rw [support_X,mem_singleton] at he
    subst e
    simp
    omega
  | succ i ih =>
    have hh : Bound (force H) (2*d) 0 (fun i => 2*a i) :=
      pair_bound (u_bound h) (x_bound h)
    rw [num,turn,←add_assoc]
    simp only [Nat.add_mul (5+i) 1,one_mul]
    apply Bound.const_mul
    apply Bound.sub
    · apply Bound.sub
      · exact ((den_bound h).mul (x_bound ih)).mono (by omega) le_rfl (fun i => by omega)
      exact (hh.mul (u_bound ih)).mono (by omega) le_rfl (fun i => by omega)
    exact (((loss_bound h).nat_mul i).mul ih).mono (by omega) le_rfl (fun i => by omega)
theorem den_tile (h : Bound H d 0 a) :
    includeRaw (den H) ∈ tile slots (2*d) 0 (fun i => 2*a i) 1 := by
  simp only [tile,one_mul]
  exact bound_raw.mp (den_bound h)
theorem num_tile (h : Bound H d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    includeRaw (num H n) ∈ tile slots (2*d) 0 (fun i => 2*a i) (5+n) := by
  simp only [tile,mul_zero]
  exact bound_raw.mp (num_bound h hd n)
end Iris71.Geo.Still
end
end

/- IrisStillPair -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling _root_.Twice.Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {F H : Raw} {d a : ℕ} {U B : R} {G : ℕ → R}
def down : R →ₐ[Ω] PairRing := aeval ![v 1,0,0,v 0,0]
def up : PairRing →ₐ[Ω] R := rename Radial.scalarSlots
theorem down_X (i : Fin 5) : down (v i) = ![v 1,0,0,v 0,0] i := aeval_X ..
theorem down_up (p : PairRing) : down (up p) = p := by
  have he : down.comp up = AlgHom.id _ _ := by
    ext i
    rw [AlgHom.comp_apply,up,rename_X,down_X];fin_cases i <;> rfl
  exact DFunLike.congr_fun he p
def panel (d a : ℕ) : Submodule Ω PairRing :=
  carry down (tile slots (2*d) 0 (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2)
theorem panel_good (d a : ℕ) : Good (panel d a) := carry_good _ (box_good ..)
theorem descend_fit (q : Ruling.Fits (tile slots (2*d) 0
    (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2) U B G) :
    Ruling.Fits (panel d a) (down U) (down B) (fun i => down (G i)) := by
  intro f k hf
  let D := tile slots (2*d) 0 (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2
  have he : down.comp (aeval (R:=Ω) (inputs U B G)) =
      aeval (R:=Ω) (inputs (down U) (down B) (fun i => down (G i))) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rcases i with _|(_|i) <;> rfl
  change _ ∈ (D.map down.toLinearMap)^k
  rw [←he,AlgHom.comp_apply,←Submodule.map_pow]
  exact ⟨_,q hf,map_pow down _ _⟩
theorem panel_coord (hd : 1 ≤ d) (ha : 1 ≤ a) (i : Fin 2) :
    ∃ U : R, down U = v i ∧ U ∈ tile slots (2*d) 0
      (fun j => 2* (![a,0] : Fin 2 → ℕ) j) 2 := by
  refine ⟨v (Radial.scalarSlots i),?_,?_⟩
  · rw [down_X];fin_cases i <;> rfl
  rw [tile,boxSpace,mem_restrictSupport_iff]
  intro m hm
  rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
  subst m
  change (_:ℕ)+_+_ ≤ _ ∧ _+2*_ ≤ _ ∧ ∀ j : Fin 2, _ ≤ _
  fin_cases i <;> simp [Radial.scalarSlots,xSlot,seedSlot,slots,
    show (finSumFinEquiv : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (0:Fin 3))=(0:Fin 5) from rfl,
    show (finSumFinEquiv : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (1:Fin 3))=(1:Fin 5) from rfl,
    show (finSumFinEquiv : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inl (2:Fin 3))=(2:Fin 5) from rfl,
    show (finSumFinEquiv : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inr (0:Fin 2))=(3:Fin 5) from rfl,
    show (finSumFinEquiv : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (Sum.inr (1:Fin 2))=(4:Fin 5) from rfl] <;> omega
theorem coord_moves {J : Ideal PairRing} (hd : 0 < dim J) :
    ∃ i : Fin 2, ∀ y : Ω, v i - C y ∉ J := by
  by_contra! h
  choose b hb using h
  have hf : zeroLocus Ω J ⊆ {b} := by
    intro y hy
    apply Set.mem_singleton_iff.mpr
    ext i
    have hu := hy _ (hb i)
    rw [map_sub,aeval_X,aeval_C] at hu
    exact sub_eq_zero.mp hu
  exact hd.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero J).mp
    ((Set.finite_singleton _).subset hf))
theorem ladder (h : Bound H d 0 ![a,0]) (hd : 1 ≤ d) (ha : 1 ≤ a) :
    Ladder ⊥ (panel d a) (down (includeRaw (den H)))
      (fun i => down (includeRaw (num H i))) := by
  refine ⟨panel_good ..,?_⟩
  intro J _ _ hj
  obtain ⟨i,hi⟩ := coord_moves hj
  obtain ⟨U,he,hU⟩ := panel_coord hd ha i
  refine ⟨down U,by rw [he];exact hi,?_⟩
  exact descend_fit (fits_box (Nat.zero_le _) hU (den_tile h) (fun i _ => num_tile h hd i))
end Iris71.Geo.Still
end
end

/- AtlasRadSquare71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
def unitSquare : G (Fin 2) := fun _ => 1
theorem square_ample : Ample (cube Ω unitSquare) := by
  apply ample_coords (cube_good Ω _).1
  intro i
  apply (MvPolynomial.mem_restrictSupport_iff _).mpr
  intro m hm
  simp only [MvPolynomial.support_X,Finset.mem_coe,mem_singleton] at hm
  rw [hm]
  intro j
  simp [Finsupp.single_apply,unitSquare]
  split <;> decide
theorem cube_power (d : G (Fin 2)) (m : ℕ) : (cube Ω d)^m = cube Ω (m • d) := by
  induction m with
  | zero => rw [pow_zero,zero_smul,cube_zero]
  | succ m ih => rw [pow_succ,succ_nsmul,ih,cube_add]
theorem width_cube (d : G (Fin 2)) :
    col ⊥ (cube Ω d) = (d 0 + 1 : ℤ)*(d 1 + 1 : ℤ) := by
  have := (cube_good Ω d).2
  rw [col_bot,cube_rank,Fin.prod_univ_two]
  push_cast
  rfl
theorem mixed_cube (u v : G (Fin 2)) :
    mixed ⊥ [cube Ω u,cube Ω v] = (u 0:ℚ)*v 1+(u 1:ℚ)*v 0 := by
  let A : Fin 3 → S₂ := ![cube Ω unitSquare,cube Ω u,cube Ω v]
  have h (i : Fin 3) : Good (A i) := by fin_cases i <;> exact cube_good Ω _
  have hv : Valid A :=
    ⟨h,square_ample.inc (product_le (V:=A) (fun i => (h i).1) 0)⟩
  have hs : ∀ Z₀ ∈ [cube Ω u,cube Ω v], ∃ i, A i = Z₀ := by
    intro Z₀ hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  obtain ⟨l,hl⟩ := symbol_fixed hv hs (I:=⊥) (by simp [dim_zero_ideal])
  have he : piece A l = cube Ω (l 0 • unitSquare + l 1 • u + l 2 • v) := by
    rw [piece,Fin.prod_univ_three]
    change (cube Ω unitSquare)^(l 0) * (cube Ω u)^(l 1) * (cube Ω v)^(l 2) = _
    simp only [cube_add,cube_power]
  have ha := hl l le_rfl
  dsimp only at ha
  rw [he,moves_cons,moves_cons,moves_cons] at ha
  simp only [moves,← cube_add,width_cube,Pi.add_apply] at ha
  unfold mixed
  rw [← ha]
  push_cast
  ring
end Iris71.Geo.Radial
end
end

/- AtlasRadPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
open Ruling (probe probe_mass probe_order mass_zero)
variable {S : List (Ideal (MvPolynomial (Fin 2) Ω))}
variable {u v : G (Fin 2)} {r s : K → ℕ}
theorem plane_initial (x : Fin 2 → Ω) : (probe x).mass 2 ⊥ = 1 := by
  rw [probe_mass,Ideal.map_bot]
  exact local_bot (σ:=Fin 2) (K:=Ω) (n:=2) (Fintype.card_fin 2)
theorem many_points (hi : Set.InjOn X₀ (Δ:Set K))
    (hh : ∀ J ∈ S, J.IsPrime ∧ dim J = 0) :
    ∑ z ∈ Δ, (S.map ((probe (X₀ z)).mass 0)).sum ≤ (S.map (fun J => mixed J [])).sum := by
  induction S with
  | nil => simp
  | cons J S ih =>
    obtain ⟨hp,hd⟩ := hh J (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    exact add_le_add (mass_zero hp hd hi) (ih (fun _ hj => hh _ (List.mem_cons_of_mem _ hj)))
theorem box_intersection (hi : Set.InjOn X₀ (Δ:Set K))
    (hf : f ≠ 0) (hq : IsRelPrime f q) (hu : f ∈ cube Ω u) (hv : q ∈ cube Ω v)
    (hr : ∀ z ∈ Δ, f ∈ thick (X₀ z) (r z)) (hs : ∀ z ∈ Δ, q ∈ thick (X₀ z) (s z)) :
    ∑ z ∈ Δ, (r z:ℚ)*s z ≤ (u 0:ℚ)*v 1+(u 1:ℚ)*v 0 := by
  have hn : NZ (Ideal.span {f}) q := by
    intro y hy
    rw [Ideal.mem_span_singleton] at hy ⊢
    exact hq.dvd_of_dvd_mul_left hy
  have hd : dim (⊥ : Ideal W₂) ≤ 1+1 := by simp
  have hd₁ := (NZ.bot hf).cut_dim hd
  rw [bot_sup_eq] at hd₁
  have hd₂ := hn.cut_dim (n:=0) hd₁
  obtain ⟨S,hh⟩ := weighted_cycle _ hd₂
  have hi' := many_points (S:=S) hi (fun J hj => ⟨(hh.has J hj).1,(hh.has J hj).2.2⟩)
  rw [← mixed_cube]
  refine le_trans ?_ (hi'.trans ?_)
  · refine sum_le_sum fun z hz => ?_
    have hx := (probe (X₀ z)).cut_mass (probe_order (hr z hz)) hd ((NZ.bot hf).cut_dim hd)
    rw [plane_initial,mul_one,bot_sup_eq] at hx
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
      (((probe (X₀ z)).cut_mass (probe_order (hs z hz)) hd₁ hd₂).trans (hh.germs _))
  have hl : ProperList ([]:List S₂) := by simp [ProperList]
  rw [mixed_list]
  refine (Int.cast_le.mpr (hh.budget [] hl rfl)).trans ?_
  refine (hn.mixed_cut hl hd₁ (cube_good Ω v) hv).trans ?_
  have hm := (NZ.bot hf).mixed_cut (hl.cons (cube_good Ω v)) hd (cube_good Ω u) hu
  rwa [bot_sup_eq] at hm
end Iris71.Geo.Radial
end
end
end Twice
