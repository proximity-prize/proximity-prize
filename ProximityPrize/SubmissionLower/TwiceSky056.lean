-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky055
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisStillArea -/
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
variable {F H : Raw} {d a : ℕ} {f g : PairRing} {Γ : Finset K} {x : K → Fin 2 → Ω}
theorem panel_le (d a : ℕ) : panel d a ≤ cube Ω ![4*a,4*d] := by
  let D := tile slots (2*d) 0 (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2
  have he : D ≤ (cube Ω ![4*a,4*d]).comap down.toLinearMap := by
    unfold D tile boxSpace
    rw [restrictSupport_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    have h₀ : m 0+m 1+m 2 ≤ 2*(2*d) := hm.1
    have h₁ : m 1+2*m 2 ≤ 0 := hm.2.1
    have h₃ : m 3 ≤ 2*(2*a) := hm.2.2 0
    have h₄ : m 4 ≤ 2*(2*0) := hm.2.2 1
    change down (monomial m 1) ∈ cube Ω ![4*a,4*d]
    rw [five_term,show m 1 = 0 by omega,show m 2 = 0 by omega,show m 4 = 0 by omega]
    simp only [pow_zero,mul_one,map_mul,map_pow,down_X]
    change (v 1:PairRing)^(m 0)*v 0^(m 3) ∈ _
    rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
      monomial_mul_monomial,one_mul]
    apply (mem_restrictSupport_iff Ω).mpr
    intro n hn i
    rw [Finset.mem_coe,support_monomial,if_neg one_ne_zero,mem_singleton] at hn
    subst n
    fin_cases i <;> simp <;> omega
  exact Submodule.map_le_iff_le_comap.mpr he
theorem plane_box (ha : degreeOf 0 f ≤ a) (hd : degreeOf 1 f ≤ d) :
    f ∈ cube Ω ![a,d] := by
  apply (mem_restrictSupport_iff Ω).mpr
  intro m hm i
  fin_cases i
  · exact degreeOf_le_iff.mp ha _ hm
  exact degreeOf_le_iff.mp hd _ hm
theorem panel_area (hf : f ≠ 0) (ha : degreeOf 0 f ≤ a) (hd : degreeOf 1 f ≤ d) :
    mixed (Ideal.span {f}) [panel d a] ≤ 8*(a:ℚ)*d := by
  have hh : dim (⊥ : Ideal PairRing) ≤ 1+1 := by simp
  have hl : ProperList ([]:List (Submodule Ω PairRing)) := by simp [ProperList]
  have hu := (NZ.bot hf).mixed_cut (hl.cons (panel_good d a)) hh (cube_good Ω _)
    (plane_box ha hd)
  rw [bot_sup_eq] at hu
  have hv := mixed_mono (hl.cons (cube_good Ω ![a,d])) hh (panel_good d a)
    (cube_good Ω _) (panel_le d a)
  have hs := mixed_perm (I:=(⊥ : Ideal PairRing))
    ((hl.cons (panel_good d a)).cons (cube_good Ω ![a,d])) hh
    (List.Perm.swap (panel d a) (cube Ω ![a,d]) [])
  rw [hs] at hu
  apply (hu.trans hv).trans
  rw [Radial.mixed_cube]
  simp
  linarith
theorem intersection (hi : Set.InjOn x (Γ : Set K)) (hf : Prime f) (hg : ¬ f ∣ g)
    (ha : degreeOf 0 f ≤ a) (hd : degreeOf 1 f ≤ d)
    (ha' : degreeOf 0 g ≤ a) (hd' : degreeOf 1 g ≤ d)
    (hz : ∀ z ∈ Γ, aeval (x z) f = 0) (hu : ∀ z ∈ Γ, aeval (x z) g = 0) :
    (Γ.card:ℚ) ≤ 2*(a:ℚ)*d := by
  have h := Radial.box_intersection hi hf.ne_zero (hf.irreducible.isRelPrime_iff_not_dvd.mpr hg) (plane_box ha hd) (plane_box ha' hd')
    (r:=fun _ => 1) (s:=fun _ => 1) (fun z hm => thick_one.mpr (hz z hm))
    (fun z hm => thick_one.mpr (hu z hm))
  simp at h
  linarith only [h]
end Iris71.Geo.Still
end
end

/- IrisStillPoint -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling _root_.Twice.Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
local notation "v" => MvPolynomial.X
variable {F H : Raw} {d a : ℕ} {f : PairRing} {Γ : Finset K} {g : Decoders} {s z : K}
def pair (g : Decoders) (s z : K) : Fin 2 → Ω := point g s z ∘ Radial.scalarSlots
def short (g : Decoders) (s z : K) : Fin 5 → BaseField :=
  ![physicalPoint g s z 0,0,0,physicalPoint g s z 3,0]
theorem pair_inj (g : Decoders) (s : K) : Function.Injective (pair g s) := by
  intro x y he
  have hv : point g s x 3 = point g s y 3 := congrFun he 0
  rw [third,third] at hv
  exact label_injective (sub_left_inj.mp hv)
theorem short_zero (g : Decoders) (s z : K) :
    ∀ i : Fin 5, i ≠ 0 → dX (short g s z i) = 0 := by
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · exact dX_zero
  · exact dX_zero
  · exact dX_C (algebraMap K L (z-s))
  exact dX_zero
theorem pair_eval (g : Decoders) (s z : K) (f : PairRing) :
    aeval (point g s z) (up f) = aeval (pair g s z) f :=
  aeval_rename _ _ _
theorem down_eval (x : Fin 5 → BaseField) (H : Raw) :
    eval (((algebraMap BaseField Ω) ∘ x) ∘ Radial.scalarSlots) (down (includeRaw H)) =
      algebraMap BaseField Ω (eval ![x 0,0,0,x 3,0] H) := by
  have he : (aeval (((algebraMap BaseField Ω) ∘ x) ∘ Radial.scalarSlots)).comp down =
      aeval (R:=Ω) ((algebraMap BaseField Ω) ∘ ![x 0,0,0,x 3,0]) := by
    ext i : 1
    rw [AlgHom.comp_apply,down_X,aeval_X,Function.comp_apply]
    fin_cases i <;> simp [Radial.scalarSlots]
  rw [← aeval_eq_eval,← AlgHom.comp_apply,he,aeval_eq_eval,includeRaw,eval_map,eval₂_comp]
theorem short_eval (g : Decoders) (s z : K) (H : Raw) :
    eval (pair g s z) (down (includeRaw H)) =
      algebraMap BaseField Ω (eval (short g s z) H) :=
  down_eval (physicalPoint g s z) H
theorem senses (hz : ∀ z ∈ Γ, eval (pair g s z) (down (includeRaw H)) = 0)
    (hb : ∀ z ∈ Γ, eval (pair g s z) (down (includeRaw (den H))) ≠ 0) :
    Reads (pair g s) g Γ (down (includeRaw (den H))) (fun i => down (includeRaw (num H i))) 136504 := by
  intro z hm i hi
  have he := hz z hm
  have hn := hb z hm
  rw [short_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
  rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
  rw [short_eval,short_eval,correct (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
end Iris71.Geo.Still
end
end

/- AtlasQuillSeries71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open _root_.Twice.Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (chain)
def den (M : Raw) := M ^ 2
def force (M N : Raw) := M * N
def loss (M N : Raw) := 2*(M*pderivX M -
  N * pderiv 0 M)
def turn (M N F : Raw) := den M * pderivX F - force M N * pderiv 0 F
def num (M N : Raw) : ℕ → Raw
  | 0 => v 0
  | i+1 => C (↑(i+1:ℕ):BaseField)⁻¹ *
      (turn M N (num M N i) - (i:Raw)*loss M N*num M N i)
theorem regular (M N : Raw) : turn M N (den M) = den M * loss M N := by
  simp only [turn,den,sq,force,loss,pderivX_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem exact_eval (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x N + eval x M * dX (x 0) = 0) (F : Raw) :
    eval x (turn M N F) = eval x (den M)*dX (eval x F) := by
  rw [chain hx F]
  simp only [turn,den,force,map_sub,map_mul,map_pow]
  linear_combination -eval x M*eval x (pderiv 0 F)*hz
theorem correct (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x N + eval x M * dX (x 0) = 0)
    (hy : x 0 = ι y) (hb : eval x (den M) ≠ 0) (hi : i ≤ 136504) :
    eval x (num M N i) = eval x (den M) ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x (loss M N) = dX (eval x (den M)) := by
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
end Iris71.Geo.Quill
end
end

/- AtlasQuillBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open _root_.Twice.Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (u_bound x_bound pair_bound)
variable {d : ℕ} {a : Fin 2 → ℕ}
theorem den_bound (h : Bound M d 0 a) :
    Bound (den M) (2*d) 0 (fun i => 2*a i) := by
  rw [den,pow_two]
  exact pair_bound h h
theorem loss_bound (h : Bound M d 0 a) (k : Bound N d 0 a) :
    Bound (loss M N) (2*d) 0 (fun i => 2*a i) :=
  ((pair_bound h (x_bound h)).sub
    (pair_bound k (u_bound h))).two_mul
theorem num_bound (h : Bound M d 0 a) (k : Bound N d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    Bound (num M N n) ((5+n)*(2*d)) 0 (fun j => (5+n)*(2*a j)) := by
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
    have hh : Bound (force M N) (2*d) 0 (fun i => 2*a i) :=
      pair_bound h k
    rw [num,turn,←add_assoc]
    simp only [Nat.add_mul (5+i) 1,one_mul]
    apply Bound.const_mul
    apply Bound.sub
    · apply Bound.sub
      · exact ((den_bound h).mul (x_bound ih)).mono (by omega) le_rfl (fun i => by omega)
      exact (hh.mul (u_bound ih)).mono (by omega) le_rfl (fun i => by omega)
    exact (((loss_bound h k).nat_mul i).mul ih).mono (by omega) le_rfl (fun i => by omega)
theorem den_tile (h : Bound M d 0 a) :
    includeRaw (den M) ∈ tile slots (2*d) 0 (fun i => 2*a i) 1 := by
  simp only [tile,one_mul]
  exact bound_raw.mp (den_bound h)
theorem num_tile (h : Bound M d 0 a) (k : Bound N d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    includeRaw (num M N n) ∈ tile slots (2*d) 0 (fun i => 2*a i) (5+n) := by
  simp only [tile,mul_zero]
  exact bound_raw.mp (num_bound h k hd n)
end Iris71.Geo.Quill
end
end

/- AtlasQuillPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open _root_.Twice.Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (down panel panel_good coord_moves panel_coord descend_fit pair short short_zero short_eval)
variable {d a : ℕ}
theorem ladder (h : Bound M d 0 ![a,0]) (k : Bound N d 0 ![a,0]) (hd : 1 ≤ d) (ha : 1 ≤ a) :
    Ladder ⊥ (panel d a) (down (includeRaw (den M)))
      (fun i => down (includeRaw (num M N i))) := by
  refine ⟨panel_good ..,?_⟩
  intro J _ _ hj
  obtain ⟨i,hi⟩ := coord_moves hj
  obtain ⟨U,he,hU⟩ := panel_coord hd ha i
  refine ⟨down U,by rw [he];exact hi,?_⟩
  exact descend_fit (fits_box (Nat.zero_le _) hU (den_tile h) (fun i _ => num_tile h k hd i))
theorem senses (hz : ∀ z ∈ Γ, eval (short g s z) N + eval (short g s z) M * dX (short g s z 0) = 0)
    (hb : ∀ z ∈ Γ, eval (Still.pair g s z) (down (includeRaw (den M))) ≠ 0) :
    Reads (Still.pair g s) g Γ (down (includeRaw (den M))) (fun i => down (includeRaw (num M N i))) 136504 := by
  intro z hm i hi
  have he := hz z hm
  have hn := hb z hm
  rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
  rw [short_eval,short_eval,correct (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
end Iris71.Geo.Quill
end
end

/- AtlasQuillCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open _root_.Twice.Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (down panel panel_good panel_le short short_eval)
theorem panel_cost :
    mixed (⊥ : Ideal PairRing) [panel 5 325,panel 5 325] ≤ 52000 := by
  have hh : dim (⊥ : Ideal PairRing) ≤ 1+1 := by simp
  have hl : ProperList ([]:List (Submodule Ω PairRing)) := by simp [ProperList]
  have hp := panel_good 5 325
  have hc := cube_good Ω ![4*325,4*5]
  refine (mixed_mono (hl.cons hp) hh hp hc (panel_le 5 325)).trans ?_
  rw [mixed_perm (I:=(⊥ : Ideal PairRing)) ((hl.cons hp).cons hc) hh
    (List.Perm.swap (panel 5 325) (cube Ω ![4*325,4*5]) [])]
  refine (mixed_mono (hl.cons hc) hh hp hc (panel_le 5 325)).trans ?_
  rw [Radial.mixed_cube]
  norm_num
theorem cost (pk : Geo.Packet g s Γ h) (hh : h ≤ 5433) (hs : Δ ⊆ Γ)
    (hm : Bound M 5 0 ![325,0]) (hn : Bound N 5 0 ![325,0])
    (hz : ∀ z ∈ Δ, eval (short g 0 z) N + eval (short g 0 z) M * dX (short g 0 z 0) = 0)
    (hb : ∀ z ∈ Δ, eval (short g 0 z) M ≠ 0) :
    Δ.card ≤ 224100000000000 := by
  have hd : ∀ z ∈ Δ, eval (Still.pair g 0 z) (down (includeRaw (den M))) ≠ 0 := by
    intro z he
    rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective,den,map_pow]
    exact pow_ne_zero _ (hb z he)
  have h₁ := (ladder hm hn (by decide) (by decide)).total pk hh hs (senses hz hd)
    hd (Still.pair_inj g 0).injOn (J:=⊥) (by infer_instance) le_rfl (n:=2)
    (by simp) (fun z _ => by simp)
  change (Δ.card:ℚ) ≤ 65611^2 * mixed ⊥ [panel 5 325,panel 5 325] at h₁
  have hu : (Δ.card:ℚ) ≤ 224100000000000 := by linarith only [h₁,panel_cost]
  exact_mod_cast hu
end Iris71.Geo.Quill
end
end

/- AtlasQuillTransport71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open _root_.Twice.Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz71 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
def bring (G : Law) : Raw :=
  rename planeVar (MvPolynomial.map Slope.coeffEquiv.toRingHom G)
theorem bring_raw (G : Law) : includeRaw (bring G) = Slope.embed G := by
  rw [bring,includeRaw,map_rename,MvPolynomial.map_map]
  rfl
theorem bring_eval (g : Decoders) (z : K) (G : Law) :
    eval (physicalPoint g 0 z) (bring G) = Slope.coeffEquiv (eval (Quartz71.point g z) G) := by
  have h : Slope.moveSeeds 0 = 0 := by
    funext i
    fin_cases i <;> simp [Slope.moveSeeds,Quartz71.seed]
  apply (algebraMap BaseField Ω).injective
  rw [←raw_eval,bring_raw,Slope.embed_apply,aeval_rename,Slope.embed_at,h,sub_zero,
    aeval_eq_eval,eval_map,←eval₂_comp]
  rfl
theorem bring_degree (G : Law) (i : Fin 4) :
    degreeOf (planeVar i) (bring G) = degreeOf i G := by
  rw [bring,degreeOf_rename_of_injective planeVar_inj,degreeOf_eq_sup,
    support_map_of_injective _ Slope.coeffEquiv.injective,←degreeOf_eq_sup]
theorem bring_free (G : Law) : degreeOf 2 (bring G) = 0 := by
  unfold bring
  by_contra h
  obtain ⟨i,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  exact Fin.succAbove_ne _ _ he
theorem bring_bound (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 0)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G = 0) :
    Bound (bring G) 5 0 ![325,0] := by
  apply bound_iff.mpr
  intro e he
  have h₀ : e 0 ≤ 5 := (le_degreeOf_of_mem_support (planeVar 0) he).trans ((bring_degree G 0).le.trans hu)
  have h₁ : e 1 ≤ 0 := (le_degreeOf_of_mem_support (planeVar 1) he).trans ((bring_degree G 1).le.trans hv.le)
  have h₂ : e 2 ≤ 0 := (le_degreeOf_of_mem_support 2 he).trans (bring_free G).le
  have h₃ : e 3 ≤ 325 := (le_degreeOf_of_mem_support (planeVar 2) he).trans ((bring_degree G 2).le.trans ha)
  have h₄ : e 4 ≤ 0 := (le_degreeOf_of_mem_support (planeVar 3) he).trans ((bring_degree G 3).le.trans hb.le)
  exact ⟨by omega,by omega,h₃,h₄⟩
theorem bring_at (x : Fin 5 → BaseField) (hv : degreeOf 1 G = 0) (hb : degreeOf 3 G = 0) :
    eval ![x 0,0,0,x 3,0] (bring G) = eval x (bring G) := by
  refine eval₂Hom_congr' rfl ?_ rfl
  intro i hi _
  have h := mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · rfl
  · exact (h ((bring_degree G 1).trans hv)).elim
  · exact (h (bring_free G)).elim
  · rfl
  · exact (h ((bring_degree G 3).trans hb)).elim
theorem bring_short (g : Decoders) (z : K) (hv : degreeOf 1 G = 0) (hb : degreeOf 3 G = 0) :
    eval (short g 0 z) (bring G) = Slope.coeffEquiv (eval (Quartz71.point g z) G) := by
  rw [←bring_eval]
  exact bring_at (physicalPoint g 0 z) hv hb
end Iris71.Geo.Quill
end
end

/- AtlasQuillSlope71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open _root_.Twice.Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz71 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
def slopeQ (G : Law) := pderiv 1 G
def biasQ (G : Law) := G - v 1 * slopeQ G
theorem slope_low (hv : degreeOf 1 G ≤ 1) : degreeOf 1 (slopeQ G) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 G).trans (by omega))
theorem slope_ne (hv : degreeOf 1 G = 1) : slopeQ G ≠ 0 := by
  apply pderiv_ne_zero_of_natCast_ne_zero
  rw [hv,Nat.cast_one]
  exact one_ne_zero
theorem slope_cap (j : Fin 4) (G : Law) : degreeOf j (slopeQ G) ≤ degreeOf j G :=
  degreeOf_pderiv_le ..
theorem bias_low (hv : degreeOf 1 G ≤ 1) : degreeOf 1 (biasQ G) = 0 := by
  have he : degreeOf 1 (biasQ G) ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le hv ((degreeOf_mul_le ..).trans ?_))
    rw [slope_low hv,degreeOf_X_self]
  by_contra hn
  apply slope_ne (show degreeOf 1 (biasQ G) = 1 by omega)
  rw [slopeQ,biasQ,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (slope_low hv)]
  simp [slopeQ]
theorem bias_cap (hj : j ≠ 1) (G : Law) : degreeOf j (biasQ G) ≤ degreeOf j G := by
  refine (degreeOf_sub_le ..).trans (max_le le_rfl ((degreeOf_mul_le ..).trans ?_))
  rw [degreeOf_X_of_ne hj,zero_add]
  exact degreeOf_pderiv_le ..
theorem speed (g : Decoders) (z : K) :
    dX (short g 0 z 0) = Slope.coeffEquiv (Quartz71.point g z 1) := by
  apply (algebraMap BaseField Ω).injective
  have h₁ := congrFun (Slope.embed_at g 0 z) 1
  change point g 0 z 1 = Slope.coeffIn (Quartz71.point g z 1 - 0) at h₁
  rw [sub_zero] at h₁
  change algebraMap BaseField Ω (dX (ι (liftPoly (g z)))) = Slope.coeffIn (Quartz71.point g z 1)
  rw [dX_algebraMap]
  exact h₁
theorem solve (hv : degreeOf 1 G = 1) (hb : degreeOf 3 G = 0)
    (hz : eval (Quartz71.point g z) G = 0) :
    eval (short g 0 z) (bring (biasQ G)) + eval (short g 0 z) (bring (slopeQ G)) *
      dX (short g 0 z 0) = 0 := by
  rw [bring_short g z (bias_low hv.le) (Nat.eq_zero_of_le_zero
      ((bias_cap (show (3:Fin 4) ≠ 1 by decide) G).trans hb.le)),
    bring_short g z (slope_low hv.le) (Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)),
    speed,biasQ,map_sub,hz,map_mul,eval_X,map_sub,map_zero,map_mul]
  ring
end Iris71.Geo.Quill
end
end

/- AtlasQuillSplit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open _root_.Twice.Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz71 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
variable {r : I → K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
theorem capture (hv : degreeOf 1 G = 1) :
    ∃ H : Law, H ∣ G ∧ Irreducible H ∧ degreeOf 1 H = 1 := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at hv
  | h₂ c hc =>
    obtain ⟨q,_,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hc
    rw [he,degreeOf_C] at hv
    contradiction
  | h₃ f q hf hq ih =>
    rw [degreeOf_mul_eq hq.ne_zero hf] at hv
    by_cases he : degreeOf 1 q = 1
    · exact ⟨q,dvd_mul_right ..,hq.irreducible,he⟩
    obtain ⟨H,hd,hi,hv⟩ := ih (by omega)
    exact ⟨H,hd.trans (dvd_mul_left ..),hi,hv⟩
theorem scalar (q : Input r g Γ B₁ V₁ J a s) (hs : Δ ⊆ Γ) (hn : G ≠ 0)
    (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 0)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G ≤ 7) (hc : Counts g Δ G) :
    Δ.card ≤ 550000000000 := by
  have he : Quartz71.seedDegree G ≤ 14914945356 := by
    unfold Quartz71.seedDegree Soft.Twist.p
    omega
  have ht := q.value_small hs hn hu hv (ha.trans_lt (by decide)) he (by decide) (by decide) hc
  omega
theorem active (q : Input r g Γ B₁ V₁ J a s) (pk : Geo.Packet g s Γ h) (hh : h ≤ 5433)
    (hs : Δ ⊆ Γ) (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 1)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G = 0) (hc : Counts g Δ G) :
    Δ.card ≤ 225000000000000 := by
  let A := Δ.filter (fun z => eval (Quartz71.point g z) (slopeQ G) = 0)
  let U := Δ.filter (fun z => ¬ eval (Quartz71.point g z) (slopeQ G) = 0)
  have hm : degreeOf 3 (slopeQ G) = 0 := Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)
  have ht : A.card ≤ 550000000000 :=
    scalar q ((filter_subset ..).trans hs) (slope_ne hv) ((slope_cap 0 G).trans hu) (slope_low hv.le)
      ((slope_cap 2 G).trans ha) (hm.le.trans (by decide)) (fun _ hz => (mem_filter.mp hz).2)
  have hU : U.card ≤ 224100000000000 := by
    refine cost pk hh ((filter_subset ..).trans hs)
      (bring_bound ((slope_cap 0 G).trans hu) (slope_low hv.le) ((slope_cap 2 G).trans ha) hm)
      (bring_bound ((bias_cap (by decide) G).trans hu) (bias_low hv.le) ((bias_cap (by decide) G).trans ha)
        (Nat.eq_zero_of_le_zero ((bias_cap (by decide) G).trans hb.le)))
      (fun z hz => solve hv hb (hc z (mem_filter.mp hz).1)) ?_
    intro z hz
    rw [bring_short g z (slope_low hv.le) hm,map_ne_zero_iff _ Slope.coeffEquiv.injective]
    exact (mem_filter.mp hz).2
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  omega
end Iris71.Geo.Quill
end
end

/- AtlasFold71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical
variable {σ ι K : Type} [Field K] [Fintype σ] [Fintype ι] (E : (Fin 3 ⊕ ι) ≃ σ)
variable {D w m : ℕ} {A : ι → ℕ}
def foldWord (x y z : ℕ) (a : ι → ℕ) :=
  if z ≤ x then (true,packExp E x y z a) else (false,packExp E z y x a)
def foldMap (e : box E D w A) :
    Bool × ↥(box E (D+1) (2*((D+1)/2)) A) := by
  let a := fun i => e.val (seedSlot E i)
  let x := e.val (xSlot E 0)
  let y := e.val (xSlot E 1)
  let z := e.val (xSlot E 2)
  have hh : x+y+z ≤ D := e.property.1
  have hs : ∀ i, a i ≤ A i := e.property.2.2
  by_cases h : z ≤ x
  · exact ⟨true,packExp E x y z a,by
      simp only [box,Set.mem_ofPred_eq,pack_jet,pack_seed]
      change x+y+z ≤ D+1 ∧ y+2*z ≤ _ ∧ ∀ i, a i ≤ A i
      exact ⟨by omega, by omega,hs⟩⟩
  exact ⟨false,packExp E z y x a,by
    simp only [box,Set.mem_ofPred_eq,pack_jet,pack_seed]
    change z+y+x ≤ D+1 ∧ y+2*x ≤ _ ∧ ∀ i, a i ≤ A i
    exact ⟨by omega, by omega,hs⟩⟩
def unfoldWord (b : Bool × ↥(box E (D+1) (2*((D+1)/2)) A)) : σ →₀ ℕ :=
  let v := b.2.val
  if b.1 then v else packExp E (v (xSlot E 2)) (v (xSlot E 1)) (v (xSlot E 0))
    (fun i => v (seedSlot E i))
theorem unfold_fold (e : box E D w A) : unfoldWord E (foldMap E e) = e.val := by
  apply exp_ext E
  · intro i
    unfold foldMap
    dsimp only
    split <;> fin_cases i <;> simp [unfoldWord]
  intro i
  unfold foldMap
  dsimp only
  split <;> simp [unfoldWord]
def jetSlots (D w : ℕ) : ℕ :=
  let j := (w+1)/2
  let k := (D+1)/2
  if 2*j ≤ D then (j+1)^2*(D-j+1) else 2*(k+1)^2*(D+1-k+1)
theorem fold_rank (K : Type) [Field K] (D w : ℕ) (A : ι → ℕ) :
    finrank K (boxSpace E K D w A) ≤ jetSlots D w * ∏ i, (A i+1) := by
  let j := (w+1)/2
  let k := (D+1)/2
  change _ ≤ (if 2*j ≤ D then (j+1)^2*(D-j+1) else 2*(k+1)^2*(D+1-k+1)) * _
  split
  next h =>
    rw [← box_rank_one (K:=K) E h]
    have := finite_boxSpace E K h A
    apply Submodule.finrank_mono
    apply restrictSupport_mono
    exact fun e he => ⟨he.1,he.2.1.trans (by unfold j;omega),he.2.2⟩
  next =>
    have hk : 2*k ≤ D+1 := by unfold k;omega
    letI := Fintype.ofEquiv _ (boxEquiv E hk A).symm
    have hinj : Function.Injective (foldMap E (D:=D) (w:=w) (A:=A)) := by
      intro a b hab
      have hh := congrArg (unfoldWord E) hab
      rw [unfold_fold,unfold_fold] at hh
      exact Subtype.ext hh
    letI := Fintype.ofInjective _ hinj
    have hh := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_prod,Fintype.card_bool,box_card E hk] at hh
    unfold boxSpace
    rw [finrank_eq_card_basis (basisRestrictSupport K _)]
    simpa only [mul_assoc] using hh
end Atlas71.Multi
end
end

/- AtlasBin71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
def Heavy (H : R) (u v α β : ℕ) : Prop :=
  u ≤ wt (jetF slots) H ∧ v ≤ wt (idxF slots) H ∧
  α ≤ wt (seedF slots 0) H ∧ β ≤ wt (seedF slots 1) H
def fits (u v α β n : ℕ) :=
  n*u ≤ 88021 ∧ n*v ≤ 28892 ∧ n*α ≤ 3611999 ∧ n*β ≤ 277199
instance (u v α β n : ℕ) : Decidable (fits u v α β n) := by unfold fits;infer_instance
def room (u v α β n : ℕ) : ℕ :=
  jetSlots (88021-n*u) (28892-n*v) * ((3611999-n*α+1)*(277199-n*β+1))
theorem Heavy.lower (hh : Heavy H u v α β) (hn : H ≠ 0) (n : ℕ) :
    n*u ≤ wt (jetF slots) (H^n) ∧ n*v ≤ wt (idxF slots) (H^n) ∧
    ∀ i, n*(![α,β] i) ≤ wt (seedF slots i) (H^n) := by
  rw [wt_pow (jetF_add slots) hn,wt_pow (idxF_add slots) hn]
  refine ⟨Nat.mul_le_mul_left _ hh.1,Nat.mul_le_mul_left _ hh.2.1,?_⟩
  intro i
  rw [wt_pow (seedF_add slots i) hn]
  apply Nat.mul_le_mul_left
  fin_cases i
  · exact hh.2.2.1
  exact hh.2.2.2
theorem Heavy.priced (hh : Heavy H u v α β) (hn : H ≠ 0)
    (hs : V ≤ boxSpace slots Ω 88021 28892 limits)
    (hd : ∀ f ∈ V, H^n ∣ f) (hv : V ≠ ⊥) :
    fits u v α β n ∧ finrank Ω V ≤ room u v α β n := by
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  obtain ⟨hx,hy,hz⟩ := (box_mem slots).mp (factorBox (hd _ hf) hf0 (hs hf))
  obtain ⟨hd₁,hd₂,hd₃⟩ := hh.lower hn n
  refine ⟨⟨hd₁.trans hx,hd₂.trans hy,(hd₃ 0).trans (hz 0),(hd₃ 1).trans (hz 1)⟩,?_⟩
  let A₀ := fun i => limits i - n * (![α,β] i)
  let W := boxSpace slots Ω (88021-n*u) (28892-n*v) A₀
  have hw : Module.Finite Ω W := (box_good slots Ω _ _ A₀).2
  have le : V ≤ W.map (LinearMap.mulLeft Ω (H^n)) := by
    intro p hp
    obtain ⟨q,rfl⟩ := hd p hp
    have hq := (shrink slots (pow_ne_zero _ hn) hx hy hz).mp (hs hp)
    exact ⟨q,box_incl slots (Nat.sub_le_sub_left hd₁ _) (Nat.sub_le_sub_left hd₂ _)
      (fun i => Nat.sub_le_sub_left (hd₃ i) _) hq,rfl⟩
  refine (Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans ?_)
  have ht := fold_rank slots Ω (88021-n*u) (28892-n*v) A₀
  rw [Fin.prod_univ_two] at ht
  exact ht
end DivisorBox
end Iris71.Geo
end
end

/- AtlasBinCheck71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
open Iris71.Certificate (sumN)
def clipRoom (a x : ℕ) := min (a*denominator) (6144*x)
def ticket (a b w v : ℕ) : Prop :=
  100000000*w*v < 1024*b*3*88024*denominator
instance (a b w v : ℕ) : Decidable (ticket a b w v) := by unfold ticket; infer_instance
def Tariff (a b : ℕ) := (a = 1024 ∧ b = 6283000) ∨ (a = 776 ∧ b = 6171249) ∨ (a = 638 ∧ b = 5782479)
def Cheap (w u v α β : ℕ) : Prop :=
  ∃ m : ℕ, ¬ fits u v α β (m+1) ∧ ∀ a b : ℕ, Tariff a b →
    ticket a b w (sumN m (fun i => clipRoom a (room u v α β (i+1))))
set_option maxRecDepth 90000
set_option maxHeartbeats 32000000
/-- A rectangular bound for all the jet dimensions with first argument
in [d₀,d₁] and second argument in [v₀,v₁].  At a transition of the
folded formula we take the larger of the two endpoint bounds. -/
def jetCeiling (d₀ d₁ v₀ v₁ : ℕ) : ℕ :=
  let j₀ := (v₀+1)/2
  let j₁ := (v₁+1)/2
  let k₀ := (d₀+1)/2
  let k₁ := (d₁+1)/2
  let a := (j₁+1)^2*(d₁-j₀+1)
  let b := 2*(k₁+1)^2*(d₁+1-k₀+1)
  if 2*j₁ ≤ d₀ then a else if d₁ < 2*j₀ then b else max a b

theorem jetSlots_bound {d₀ d₁ v₀ v₁ D V : ℕ}
    (h₀ : d₀ ≤ D) (h₁ : D ≤ d₁) (h₂ : v₀ ≤ V) (h₃ : V ≤ v₁) :
    jetSlots D V ≤ jetCeiling d₀ d₁ v₀ v₁ := by
  simp only [jetSlots,jetCeiling]
  split
  · have ha : ((V+1)/2+1)^2*(D-(V+1)/2+1) ≤ ((v₁+1)/2+1)^2*(d₁-(v₀+1)/2+1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
    split
    · exact ha
    split
    · omega
    · exact ha.trans (le_max_left _ _)
  · have hb : 2*((D+1)/2+1)^2*(D+1-(D+1)/2+1) ≤
        2*((d₁+1)/2+1)^2*(d₁+1-(d₀+1)/2+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
    split
    · omega
    split
    · exact hb
    · exact hb.trans (le_max_right _ _)

def roomCeiling (u v α β l r : ℕ) :=
  jetCeiling (88021-r*u) (88021-l*u) (28892-r*v) (28892-l*v) *
    ((3611999-l*α+1)*(277199-l*β+1))

theorem room_bound {l r n : ℕ} (hl : l ≤ n) (hr : n ≤ r) :
    room u v α β n ≤ roomCeiling u v α β l r := by
  apply Nat.mul_le_mul
  · exact jetSlots_bound
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hr) _)
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _)
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hr) _)
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _)
  exact Nat.mul_le_mul
    (Nat.succ_le_succ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _))
    (Nat.succ_le_succ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _))

theorem batch_bound (a n k : ℕ) :
    sumN (n*k) (fun i => clipRoom a (room u v α β (i+1))) ≤
    sumN n (fun i => k*clipRoom a (roomCeiling u v α β (i*k+1) (i*k+k))) := by
  rw [Iris71.Certificate.sumN_eq,Iris71.Certificate.sumN_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,sum_range_succ]
    apply Nat.add_le_add ih
    exact (sum_le_sum (g:=fun _ => clipRoom a (roomCeiling u v α β (n*k+1) (n*k+k)))
      (s:=range k) fun i hi => min_le_min le_rfl (Nat.mul_le_mul_left _ (room_bound (by omega)
        (by have := mem_range.mp hi; omega)))).trans (by simp)

def batchRoom (a u v α β n k : ℕ) :=
  sumN n (fun i => k*clipRoom a (roomCeiling u v α β (i*k+1) (i*k+k)))
theorem Cheap.batch {w : ℕ} (n k : ℕ) (he : ¬ fits u v α β (n*k+1))
    (hs : ticket 1024 6283000 w (batchRoom 1024 u v α β n k) ∧
          ticket 776 6171249 w (batchRoom 776 u v α β n k) ∧
          ticket 638 5782479 w (batchRoom 638 u v α β n k)) : Cheap w u v α β := by
  refine ⟨n*k,he,fun a b hab => ?_⟩
  have h : ticket a b w (batchRoom a u v α β n k) := by
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hs.1
    · exact hs.2.1
    exact hs.2.2
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (batch_bound a n k)) h
theorem price51_0 : Cheap 51 120 0 0 0 := by
  exact Cheap.batch 74 10 (by decide +kernel) (by decide +kernel)
theorem price51_1 : Cheap 51 99 12 0 0 := by
  exact Cheap.batch 99 9 (by decide +kernel) (by decide +kernel)
theorem price51_2 : Cheap 51 88 17 0 0 := by
  exact Cheap.batch 84 12 (by decide +kernel) (by decide +kernel)
theorem price51_3 : Cheap 51 82 19 0 0 := by
  exact Cheap.batch 98 11 (by decide +kernel) (by decide +kernel)
theorem price51_4 : Cheap 51 79 20 0 0 := by
  exact Cheap.batch 93 12 (by decide +kernel) (by decide +kernel)
theorem price51_5 : Cheap 51 76 21 0 0 := by
  exact Cheap.batch 90 13 (by decide +kernel) (by decide +kernel)
theorem price51_6 : Cheap 51 72 22 0 0 := by
  exact Cheap.batch 94 13 (by decide +kernel) (by decide +kernel)
theorem price51_7 : Cheap 51 67 23 0 0 := by
  exact Cheap.batch 105 12 (by decide +kernel) (by decide +kernel)
theorem price51_8 : Cheap 51 62 24 0 0 := by
  exact Cheap.batch 101 12 (by decide +kernel) (by decide +kernel)
theorem price51_9 : Cheap 51 56 25 0 0 := by
  exact Cheap.batch 97 12 (by decide +kernel) (by decide +kernel)
theorem price51_10 : Cheap 51 49 26 0 0 := by
  exact Cheap.batch 101 11 (by decide +kernel) (by decide +kernel)
theorem price51_11 : Cheap 51 34 28 0 0 := by
  exact Cheap.batch 94 11 (by decide +kernel) (by decide +kernel)
theorem price51_12 : Cheap 51 6 31 0 0 := by
  exact Cheap.batch 85 11 (by decide +kernel) (by decide +kernel)
theorem price51_13 : Cheap 51 0 32 0 0 := by
  exact Cheap.batch 51 18 (by decide +kernel) (by decide +kernel)
theorem price3_0 : Cheap 3 6 1 0 0 := by
  exact Cheap.batch 18 832 (by decide +kernel) (by decide +kernel)
theorem price3_1 : Cheap 3 4 1 0 8 := by
  exact Cheap.batch 116 191 (by decide +kernel) (by decide +kernel)
theorem price3_2 : Cheap 3 0 2 0 0 := by
  exact Cheap.batch 18 844 (by decide +kernel) (by decide +kernel)
theorem price3_3 : Cheap 3 7 0 0 0 := by
  exact Cheap.batch 130 97 (by decide +kernel) (by decide +kernel)
theorem price3_4 : Cheap 3 0 0 0 31 := by
  exact Cheap.batch 5 2011 (by decide +kernel) (by decide +kernel)
theorem price3_5 : Cheap 3 0 0 35001 0 := by
  exact Cheap.batch 1 103 (by decide +kernel) (by decide +kernel)
theorem price3_6 : Cheap 3 5 1 0 1 := by
  exact Cheap.batch 140 126 (by decide +kernel) (by decide +kernel)
theorem price3_7 : Cheap 3 4 1 326 0 := by
  exact Cheap.batch 4 3319 (by decide +kernel) (by decide +kernel)
end DivisorBox
end Iris71.Geo
end
end

/- AtlasBinsTotal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
variable {w h : ℕ}
open Iris71.Certificate (sumN sumN_eq)
theorem icount (rows : Layers μ) (a : ℕ) (m L₀ W : ℕ) (cap : ℕ → ℚ)
    (hc : ∀ i, 0 ≤ cap i)
    (ha : ∀ i < rows.n, L₀+m*W ≤ i → rows.R i ≤ 0)
    (hb : ∀ j < m, ∀ i < rows.n, L₀+j*W ≤ i → min (a:ℚ) (1024*rows.R i) ≤ cap j) :
    (∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i)) ≤ a*(L₀:ℚ) + (W:ℚ)*∑ j ∈ range m, cap j := by
  let f := fun i => if i < rows.n then min (a:ℚ) (1024*rows.R i) else 0
  have first : ∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i) ≤ ∑ i ∈ range (L₀+m*W), f i := by
    rw [show (∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i)) = ∑ i ∈ range rows.n, f i from
      sum_congr rfl (fun i hi => (if_pos (mem_range.mp hi)).symm)]
    rcases le_total rows.n (L₀+m*W) with h|h
    · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
      intro i _ hi
      simp [f,mt mem_range.mpr hi]
    have hs := sum_le_sum_of_subset_of_nonneg (f:=fun i => -f i) (range_mono h) (by
      intro i hi hi'
      rw [neg_nonneg,show f i = min (a:ℚ) (1024*rows.R i) from if_pos (mem_range.mp hi)]
      exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ha _ (mem_range.mp hi) (le_of_not_gt (mt mem_range.mpr hi')))))
    simpa only [sum_neg_distrib,neg_le_neg_iff] using hs
  have aux (k : ℕ) (hk : k ≤ m) :
      ∑ i ∈ range (L₀+k*W), f i ≤ a*(L₀:ℚ)+(W:ℚ)*∑ j ∈ range k, cap j := by
    induction k with
    | zero =>
      simp only [zero_mul,add_zero,sum_range_zero,mul_zero]
      calc
        _ ≤ ∑ _ ∈ range L₀, (a:ℚ) := by
          apply sum_le_sum
          intro i _
          unfold f
          split
          · exact min_le_left _ _
          exact Nat.cast_nonneg _
        _ = _ := by simp [mul_comm]
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,sum_range_add,sum_range_succ,mul_add,← add_assoc]
      refine add_le_add (ih (by omega)) ?_
      calc
        _ ≤ ∑ _ ∈ range W, cap k := by
          apply sum_le_sum
          intro i _
          unfold f
          split
          · exact hb k hk _ ‹_› (Nat.le_add_right _ _)
          exact hc _
        _ = _ := by simp
  exact first.trans (aux m le_rfl)
def RankPay (x : ℕ) : ℚ := 6*(x:ℚ)/denominator
def Reserve (rows : Layers μ) (z : ℚ) : Prop :=
  z < μ ∧ ∃ a b, Tariff a b ∧
    ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale ≤
    ∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i)
theorem reserve_full (rows : Layers μ) (hm : z+6283/100000 ≤ μ) : Reserve rows z := by
  refine ⟨by linarith only [hm],1024,6283000,Or.inl ⟨rfl,rfl⟩,?_⟩
  have he (i : ℕ) (hi : i ∈ range rows.n) : min ((1024:ℕ):ℚ) (1024*rows.R i) = 1024*rows.R i :=
    min_eq_right (by push_cast; linarith only [rows.upper i (mem_range.mp hi)])
  rw [sum_congr rfl he,← mul_sum]
  push_cast
  linarith only [rows.total,mul_le_mul_of_nonneg_right hm rows.pos.le]
theorem Cheap.contra (ht : Cheap w u v α β) (hh : 0 < h)
    (hs : rows.scale = (3*h*88024:ℕ)) (hz : 0 ≤ z) (hm : Reserve rows z)
    (hb : ∀ i < rows.n, 0 < rows.R i → ∀ j : ℕ,
      z*rows.scale+(j:ℚ)*(w*h:ℕ) < (i:ℚ)+1 →
      fits u v α β (j+1) ∧ rows.R i ≤ RankPay (room u v α β (j+1))) : False := by
  obtain ⟨m,hf,hc⟩ := ht
  let L₀ := ⌊z*rows.scale⌋₊
  have hl : (L₀:ℚ) ≤ z*rows.scale := Nat.floor_le (mul_nonneg hz rows.pos.le)
  have hu : z*rows.scale < (L₀:ℚ)+1 := Nat.lt_floor_add_one _
  have step (j i : ℕ) (hi : i < rows.n) (hr : 0 < rows.R i) (hx : L₀+j*(w*h) ≤ i) :=
    hb i hi hr j (by
      have hy : (L₀:ℚ)+j*(w*h:ℕ) ≤ i := by exact_mod_cast hx
      linarith only [hy,hu])
  have hd : 0 < (denominator:ℚ) := by exact_mod_cast (show 0 < denominator by decide)
  obtain ⟨_,a,b,hab,ht⟩ := hm
  let cost := fun j => clipRoom a (room u v α β (j+1))
  have nn (j : ℕ) : 0 ≤ (cost j:ℚ)/denominator := by positivity
  have bound := icount rows a m L₀ (w*h) _ nn (by
    intro i hi hx
    exact le_of_not_gt fun hr => hf (step m i hi hr hx).1) (by
    intro j _ i hi hx
    rcases le_or_gt (rows.R i) 0 with hr|hr
    · exact (min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
    have h := (step j i hi hr hx).2
    unfold RankPay at h
    apply (le_div_iff₀ hd).mpr
    unfold cost clipRoom
    rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
    apply min_le_min le_rfl
    push_cast
    linarith only [(le_div_iff₀ hd).mp h])
  have he := ht.trans bound
  rw [add_mul,mul_assoc] at he
  have hh₁ := le_of_add_le_add_left (he.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
  rw [← sum_div,hs] at hh₁
  let S := sumN m cost
  have hS : ∑ j ∈ range m, (cost j:ℚ) = (S:ℚ) := by unfold S;rw [sumN_eq,Nat.cast_sum]
  rw [hS,← mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
  have good : 100000000*(w:ℚ)*S < 1024*(b:ℚ)*3*88024*denominator := by
    exact_mod_cast (show 100000000*w*S < 1024*b*3*88024*denominator from hc a b hab)
  push_cast at hh₁
  linarith only [hh₁,mul_lt_mul_of_pos_right good (show 0 < (h:ℚ) by positivity)]
end DivisorBox
end Iris71.Geo
end
end

/- AtlasForce71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
def Force (N : Net Ω (Fin 5)) (t : ℚ) (D : ℕ) (F : R) : Prop :=
  F ≠ 0 ∧ ∀ i ≤ N.T, ∀ j : ℕ, t+(j:ℚ)*D < i → ∀ f ∈ N.V i, F^(j+1) ∣ f
variable {D : ℕ} {t : ℚ}
theorem Force.heavy (hf : Force N t D H) (hd : D ≤ b₀*(w*(h-19)))
    (s₀ : Supply g w₀ Γ h U₁) (sc : Scale h a₀ b₀) (sa : Pattern U₁ h rows)
    (sn : N = sc.net g w₀ Γ)
    (hz : 0 ≤ z) (hm : Reserve rows z) (hx : t ≤ z*unitC (3*(h-19)*b₀))
    (ht : Cheap w u v α β) : ¬Heavy H u v α β := by
  intro hh
  subst N
  refine ht.contra (show 0 < h-19 by have := sc.low; omega) sa.weight hz hm ?_
  intro i hi hr j hj
  rw [sa.num] at hi
  have hd₁ : (j:ℚ)*D ≤ j*(b₀*(w*(h-19):ℕ):ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Nat.cast_nonneg _)
  have hd₂ : t+(j:ℚ)*D < (↑(b₀*(i+1):ℕ):ℚ) := by
    refine (add_le_add hx hd₁).trans_lt ?_
    rw [sa.weight] at hj
    have hh' := mul_lt_mul_of_pos_left hj (show 0 < (b₀:ℚ) by exact_mod_cast sc.pos)
    unfold Atlas71.Physical.factor
    push_cast at hh' ⊢
    linarith only [hh']
  have ht₁ : b₀*(i+1) ≤ (sc.net g w₀ Γ).T := Nat.mul_le_mul_left b₀ hi
  have hrank := s₀.rank_at sc hi
  rw [sa.rank,levelRank] at hr ⊢
  have hn : (sc.net g w₀ Γ).V (b₀*(i+1)) ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hrank
    rw [Nat.eq_zero_of_le_zero hrank,Nat.cast_zero,mul_zero,zero_div] at hr
    exact lt_irrefl _ hr
  obtain ⟨he,hb⟩ := hh.priced hf.1 (sc.box _ _ _ _) (hf.2 _ ht₁ j hd₂) hn
  exact ⟨he,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hrank.trans hb)) (by norm_num)) (Nat.cast_nonneg _)⟩
end DivisorBox
end Iris71.Geo
end
end

/- AtlasPowerForced71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
theorem prime_power (hp : P.IsPrime) (hF : Prime F) (he : P = Ideal.span {F})
    (ho : van N P F ≤ D) (hH : H ≠ 0)
    (hn : n*D < van N P H) : F^(n+1) ∣ H := by
  induction n generalizing H with
  | zero =>
    rw [zero_mul] at hn
    rw [pow_one,← Ideal.mem_span_singleton,← he]
    exact (van_pos N hp hH).mp hn
  | succ n ih =>
    have hi := (van_pos N hp hH).mp (Nat.zero_lt_of_lt hn)
    rw [he,Ideal.mem_span_singleton] at hi
    obtain ⟨q,rfl⟩ := hi
    have hq := right_ne_zero_of_mul hH
    rw [Nat.succ_mul,van_mul N P hF.ne_zero hq] at hn
    rw [pow_succ']
    exact mul_dvd_mul_left F (ih hq (by omega))
theorem force_one (hv : N.Valid p7000) (hp : P.IsPrime) (hF : Prime F)
    (he : P = Ideal.span {F}) (hb : (N.top P:ℚ) ≤ t)
    (hd : ∃ i, pderiv i F ≠ 0 ∧ N.w i ≤ D) : Force N t D F := by
  obtain ⟨i,hi,hw⟩ := hd
  have ho : van N P F ≤ D := by
    by_contra! hn
    have hm := (van_pos N hp hi).mp
      ((Nat.sub_pos_of_lt (hw.trans_lt hn)).trans_le (van_partial N hp hF.ne_zero hi))
    rw [he,Ideal.mem_span_singleton] at hm
    exact (partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hm hi)
  refine ⟨hF.ne_zero,?_⟩
  intro j hj n hn f hf
  by_cases h₀ : f = 0
  · rw [h₀];exact dvd_zero _
  apply prime_power hp hF he ho h₀
  have hc : N.top P+n*D < j := by
    exact_mod_cast (add_le_add_left hb _).trans_lt hn
  have hd' : j - N.top P ≤ van N P f := by
    letI := hp
    letI := through_char Ω (FractionRing (R ⧸ P)) p7000
    rw [van_eq N hp,orderAt_iff h₀]
    have hh := N.order (geomPoint P) hv hj hf
    rwa [ker_geomPoint] at hh
  exact Nat.lt_of_lt_of_le (by omega) hd'
structure Roots (A₀ : Finset (Ideal R)) (φ : Ideal R → R) : Prop where
  prime : ∀ P ∈ A₀, Prime (φ P)
  span : ∀ P ∈ A₀, P = Ideal.span {φ P}
theorem Roots.prod_ne (hs : Roots A₀ φ) : (∏ P ∈ A₀, φ P) ≠ 0 :=
  prod_ne_zero_iff.mpr fun P hP => (hs.prime P hP).ne_zero
theorem Roots.force (hs : Roots A₀ φ) (hh : ∀ P ∈ A₀, Force N t D (φ P)) :
    Force N t D (∏ P ∈ A₀, φ P) := by
  refine ⟨hs.prod_ne,?_⟩
  intro i hi j hj f hf
  rw [← prod_pow]
  refine prod_dvd_of_isRelPrime ?_ fun P hP => (hh _ hP).2 _ hi _ hj f hf
  intro P hP Q hQ hn
  apply IsRelPrime.pow
  apply (hs.prime P hP).irreducible.isRelPrime_iff_not_dvd.mpr
  intro hd
  have ha := ((hs.prime Q hQ).irreducible.dvd_iff.mp hd).resolve_left (hs.prime P hP).not_isUnit
  exact hn ((hs.span P hP).trans ((Ideal.span_singleton_eq_span_singleton.mpr ha.symm).trans
    (hs.span Q hQ).symm))
end DivisorBox
end Iris71.Geo
end
end

/- AtlasTight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
structure Tight (N : Net Ω (Fin 5)) (t : ℚ) (G C : ℕ) : Prop where
  weights : Weigh N G C
  rich : ∃ i ≤ N.T, t < (i:ℚ) ∧ ∃ f ∈ N.V i, f ≠ 0 ∧ SmallFactor f
  forbid : ∀ {H u v α β}, Force N t C H → Cheap 3 u v α β → ¬ Heavy H u v α β
  reserve : ∀ {H u v α β}, Force N t G H → Cheap 51 u v α β → ¬ Heavy H u v α β
theorem tight (s₀ : Supply g w₀ Γ h U₁) (sc : Scale h a₀ b₀) (sa : Pattern U₁ h rows)
    (hz : 0 ≤ z) (hm : Reserve rows z) (hw : 3*a₀ ≤ b₀*51) :
    Tight (sc.net g w₀ Γ) (z*unitC (3*(h-19)*b₀)) (3*(h-19)*a₀) (3*(h-19)*b₀) := by
  let L := sc.net g w₀ Γ
  have hh : 0 < h := by have := sc.low;omega
  refine ⟨sc.weigh _ _ _,?_,?_,?_⟩
  · have hl : rows.Width (strip 1 0) (L.top ⊥/unitC (3*(h-19)*b₀)) := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) sc.factor_pos.le,?_⟩
      intro i hi hr
      rw [strip,Nat.cast_zero,zero_div,sa.rank,levelRank] at hr
      rw [← sc.level sa i]
      apply div_le_div_of_nonneg_right _ sc.factor_pos.le
      apply Nat.cast_le.mpr
      by_contra! hsmall
      rw [sa.num] at hi
      have he : L.V (b₀*(i+1)) = ⊥ :=
        bot_unique fun _ hf => by
          have hh := L.vanish (Nat.mul_le_mul_left b₀ hi) hsmall hf
          rw [Submodule.mem_bot];exact hh
      have hb : drop U₁ h i ≤ finrank Ω (L.V (b₀*(i+1))) := s₀.rank_at sc hi
      rw [he,finrank_bot] at hb
      rw [Nat.eq_zero_of_le_zero hb,Nat.cast_zero,mul_zero,zero_div] at hr
      exact lt_irrefl _ hr
    have bound : μ ≤ L.top ⊥/unitC (3*(h-19)*b₀) := by
      simpa using rows.integrate (N:=1) (by decide) (x:=fun _ => L.top ⊥/unitC (3*(h-19)*b₀))
        (fun i hi => by have : i=0 := by omega
                        subst i;exact hl)
    obtain ⟨f,hf,hn⟩ := L.attain (show (⊥ : Ideal R) ≠ ⊤ from bot_ne_top)
    exact ⟨L.top ⊥,L.top_le _,(lt_div_iff₀ sc.factor_pos).mp (by linarith only [bound,hm.1]),
      f,hf,by simpa using hn,sc.box _ _ _ _ hf⟩
  · intro H u v α β hf hc
    exact hf.heavy (by rw [mul_comm (3*(h-19))]) s₀ sc sa rfl hz hm le_rfl hc
  intro H u v α β hf hc
  exact hf.heavy (by nlinarith only [Nat.mul_le_mul_right (h-19) hw]) s₀ sc sa rfl hz hm le_rfl hc
theorem Tight.cheap_static (th : Tight N t G C) (hf : Force N t G F) :
    staticFee slots F < 93/10 := by
  have cut0 := th.reserve hf price51_0
  have cut1 := th.reserve hf price51_1
  have cut2 := th.reserve hf price51_2
  have cut3 := th.reserve hf price51_3
  have cut4 := th.reserve hf price51_4
  have cut5 := th.reserve hf price51_5
  have cut6 := th.reserve hf price51_6
  have cut7 := th.reserve hf price51_7
  have cut8 := th.reserve hf price51_8
  have cut9 := th.reserve hf price51_9
  have cut10 := th.reserve hf price51_10
  have cut11 := th.reserve hf price51_11
  have cut12 := th.reserve hf price51_12
  have cut13 := th.reserve hf price51_13
  rw [staticFee,jetArea,div_lt_iff₀ (by norm_num)]
  suffices 10 * jetCoef (wt (jetF slots) F) (wt (idxF slots) F) < 93*88024^2 by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast this
  unfold jetCoef
  unfold Heavy at *
  norm_num
  omega
structure Slim (F : R) : Prop where
  x : wt (jetF slots) F ≤ 6
  y : wt (idxF slots) F ≤ 1
  a : wt (seedF slots 0) F ≤ 35000
  b : wt (seedF slots 1) F ≤ 30
  rate : 0 < wt (idxF slots) F → wt (jetF slots) F ≤ 3 ∨
    (wt (jetF slots) F ≤ 5 ∧ wt (seedF slots 1) F ≤ 7 ∧ wt (seedF slots 0) F ≤ 325 ∧
      (4 < wt (jetF slots) F → wt (seedF slots 1) F = 0))
theorem Tight.moving (th : Tight N t G C) (hf : Force N t C F) : Slim F := by
  have h₀ := th.forbid hf price3_0
  have h₁ := th.forbid hf price3_1
  have h₂ := th.forbid hf price3_2
  have h₃ := th.forbid hf price3_3
  have h₄ := th.forbid hf price3_4
  have h₅ := th.forbid hf price3_5
  have h₆ := th.forbid hf price3_6
  have h₇ := th.forbid hf price3_7
  unfold Heavy at *
  constructor <;> omega
end DivisorBox
end Iris71.Geo
end
end

/- AtlasEarly71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
def Early (N : Net Ω (Fin 5)) (t : ℚ) (P : Ideal R) :=
  P.IsPrime ∧ dim P = 4 ∧ (N.top P:ℚ) ≤ t
theorem Early.obtain (he : Early N t P) : ∃ F : R, Prime F ∧ P = Ideal.span {F} := by
  have hh : P ≠ ⊥ := by
    intro h
    have hd := he.2.1
    rw [h,dim_zero_ideal,Fintype.card_fin] at hd
    contradiction
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh
  obtain ⟨f,hf,hp,_⟩ := prime_incident he.1 hx' hx
  refine ⟨f,hp,(prime_eq_of_dim (Ideal.isPrime_span_singleton_of_prime hp) he.1.ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)) ?_).symm⟩
  have ht := (NZ.bot hp.ne_zero).cut_dim (n:=4) (by rw [dim_zero_ideal,Fintype.card_fin])
  rw [bot_sup_eq] at ht
  rw [he.2.1]
  exact ht
theorem early_roots (he : ∀ P ∈ A₀, Early N t P) : ∃ φ, Roots A₀ φ := by
  have ht (P : Ideal R) : ∃ F : R, P ∈ A₀ → Prime F ∧ P = Ideal.span {F} := by
    by_cases hp : P ∈ A₀
    · obtain ⟨F,hF,h⟩ := (he P hp).obtain
      exact ⟨F,fun _ => ⟨hF,h⟩⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose φ hp using ht
  exact ⟨φ,fun P hP => (hp P hP).1,fun P hP => (hp P hP).2⟩
theorem Early.small (he : Early N t P) (th : Tight N t G C)
    (h : P = Ideal.span {F}) : SmallFactor F := by
  obtain ⟨i,hi,hb,f,hf,hn,hs⟩ := th.rich
  have hm := N.vanish (I:=P) hi (Nat.cast_lt.mp (he.2.2.trans_lt hb)) hf
  rw [h,Ideal.mem_span_singleton] at hm
  exact factorBox hm hn hs
theorem Roots.sub {A₁ : Finset (Ideal R)} (hs : Roots A₀ φ) (h : A₁ ⊆ A₀) : Roots A₁ φ :=
  ⟨fun P hP => hs.prime P (h hP),fun P hP => hs.span P (h hP)⟩
theorem Roots.stationary (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Tight N t G C) :
    staticFee slots (∏ P ∈ A₀, φ P) < 93/10 := by
  apply th.cheap_static
  apply hs.force
  intro P hP
  have hp := hs.prime P hP
  have hx := hs.span P hP
  have hl := he P hP
  obtain ⟨i,hi⟩ := factor_deriv (hl.small th hx) hp
  exact force_one th.weights.valid hl.1 hp hx hl.2.2 ⟨i,hi,th.weights.high i⟩
theorem Roots.travel (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Tight N t G C)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P)) : Slim (∏ P ∈ A₀, φ P) := by
  apply th.moving
  apply hs.force
  intro P hP
  have hx := hs.span P hP
  have hl := he P hP
  obtain ⟨i,hi,hw⟩ := moving_deriv th.weights (hl.small th hx) (hm _ hP)
  exact force_one th.weights.valid hl.1 (hs.prime P hP) hx hl.2.2 ⟨i,hi,hw.le⟩
theorem Roots.total (hs : Roots A₀ φ) :
    staticFee slots (∏ P ∈ A₀, φ P) = ∑ P ∈ A₀, staticFee slots (φ P) := by
  induction A₀ using Finset.induction_on with
  | empty =>
    simp [staticFee,area_formula,wt,MvPolynomial.support_one,jetF,idxF]
  | @insert a s ha ih =>
    have hr := hs.sub (subset_insert a s)
    have hn := (hs.prime a (mem_insert_self _ _)).ne_zero
    rw [prod_insert ha,sum_insert ha,← ih hr]
    simp only [staticFee,area_formula,wt,
      sup_weight_mul_field _ (jetF_add slots) hn hr.prod_ne,
      sup_weight_mul_field _ (idxF_add slots) hn hr.prod_ne,Nat.cast_add]
    ring
end DivisorBox
end Iris71.Geo
end
end

/- AtlasDirectCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
def allowance (x y : ℚ) := 588000000000*x+56000000000*y
theorem allowance_nn {y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ allowance x y := by unfold allowance;positivity
theorem allowance_sum (ha : (∑ i ∈ U₀, w i) ≤ 1496) (hb : (∑ i ∈ U₀, t i) ≤ 1496) :
    (∑ i ∈ U₀, allowance (w i) (t i)) ≤ 964/1000*Census.scale := by
  simp only [allowance,sum_add_distrib,← mul_sum,Census.scale]
  linarith only [ha,hb]
theorem direct_limit (q : Charged c ρ) (hh : ρ.H ≤ 1500) (hj : ρ.J ≤ 1500) :
    debit ρ ≤ allowance ρ.H ρ.J := by
  have hn := q.degree
  have hi : 0 ≤ ρ.I := mul_nonneg (mul_pos (by norm_num) Dual.B_pos).le (sub_nonneg.mpr q.front)
  have hr : 0 ≤ ρ.R := mul_nonneg (mul_pos (by norm_num) Dual.A_pos).le (sub_nonneg.mpr q.reverseHalf)
  have hg : ρ.G ≤ 3000 := by linarith only [hh,q.front]
  have hi' : ρ.I ≤ 4*Dual.B*1500 :=
    mul_le_mul_of_nonneg_left (by linarith only [hh,hn]) (mul_pos (by norm_num) Dual.B_pos).le
  have hr' : ρ.R ≤ 4*Dual.A*1500 :=
    mul_le_mul_of_nonneg_left (by linarith only [hj,hn]) (mul_pos (by norm_num) Dual.A_pos).le
  have hx := mul_le_mul_of_nonneg_right hg hn
  have hy := mul_le_mul_of_nonneg_right hi' hi
  have hz := mul_le_mul_of_nonneg_right hr' hr
  -- The same degree contributes to the quadratic term and decreases I.
  have hI : ρ.I = 4*Dual.B*(ρ.H-ρ.G/2) := rfl
  have hJ : ρ.R ≤ 4*Dual.A*ρ.J :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg hn (by norm_num))) (mul_pos (by norm_num) Dual.A_pos).le
  norm_num [debit,allowance,Link.c,Plane.a,θ,Census.p,Dual.A,Dual.B] at hx hy hz hI hJ ⊢
  linarith only [hx,hy,hz,hI,hJ,q.front,q.height,q.reverse,hn]
def ParentPrices (c : Phase) (D₁ : Catalog) (E : ℚ)
    (g : Decoders) (w₀ : K) (Γ : Finset K) (h : ℕ) : Prop :=
  ∀ {P axis ρ Γ'} {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve},
    Host c E P axis ρ g w₀ Γ Γ' h I D sh cv →
    ρ.N*Census.scale + debit ρ ≤ Γ'.card → Outcome c D₁ P ρ
end Iris71.Geo
end
end
end Twice
