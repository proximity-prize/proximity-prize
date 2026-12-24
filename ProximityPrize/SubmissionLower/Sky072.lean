-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky071

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCongruenceSpace -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a u w b S l : ℕ} {f : ℕ → ℕ}
abbrev Index (u w S : ℕ) (f : ℕ → ℕ) :=
  (i : Fin u) × Fin w × Fin (f i) × Fin S
def expo (j : Index u w S f) : Exp := vector j.1 j.2.1 j.2.2.1 j.2.2.2
theorem expo_inj : Function.Injective (expo (u := u) (w := w) (S := S) (f := f)) := by
  rintro ⟨i,j,x,z⟩ ⟨i',j',x',z'⟩ he
  have hi : i = i' := Fin.ext (DFunLike.congr_fun he 0)
  subst i'
  have hj : j = j' := Fin.ext (DFunLike.congr_fun he 1)
  have hx : x = x' := Fin.ext (DFunLike.congr_fun he 2)
  have hz : z = z' := Fin.ext (DFunLike.congr_fun he 3)
  rw [hj,hx,hz]
def shelf (u w S : ℕ) (f : ℕ → ℕ) : Submodule L Panel :=
  restrictSupport L (Set.range (expo : Index u w S f → Exp))
def shelfBasis (u w S : ℕ) (f : ℕ → ℕ) : Basis (Index u w S f) L (shelf u w S f) :=
  (basisRestrictSupport L (Set.range (expo : Index u w S f → Exp))).reindex
    (Equiv.ofInjective _ expo_inj).symm
instance (u w S : ℕ) (f : ℕ → ℕ) : Module.Finite L (shelf u w S f) :=
  .of_basis (shelfBasis ..)
theorem shelf_rank (u w S : ℕ) (f : ℕ → ℕ) :
    finrank L (shelf u w S f) = w*S*∑ i ∈ range u, f i := by
  rw [finrank_eq_card_basis (shelfBasis u w S f)]
  simp only [Index,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  rw [← Fin.sum_univ_eq_sum_range,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
theorem shelf_mem : P ∈ shelf u w S f ↔
    ∀ d ∈ P.support, d 0 < u ∧ d 1 < w ∧ d 2 < f (d 0) ∧ d 3 < S := by
  rw [shelf,mem_restrictSupport_iff]
  constructor
  · intro h d hd
    obtain ⟨j,rfl⟩ := h hd
    exact ⟨j.1.isLt,j.2.1.isLt,j.2.2.1.isLt,j.2.2.2.isLt⟩
  · intro h d hd
    obtain ⟨hu,hw,hf,hs⟩ := h d hd
    refine ⟨⟨⟨d 0,hu⟩,⟨d 1,hw⟩,⟨d 2,hf⟩,⟨d 3,hs⟩⟩,?_⟩
    exact (vector_repr d).symm
abbrev plane (u w S l : ℕ) := shelf u w S (fun _ => l)
abbrev cone (u w S a : ℕ) := shelf u w S (fun i => a*(u-i))
abbrev reverse (u w S l a : ℕ) := shelf u w S (fun i => l-a*(u-i))
def tri (u : ℕ) := ∑ i ∈ range u, (u-i)
theorem plane_rank (u w S l : ℕ) : finrank L (plane u w S l) = w*S*(u*l) := by
  rw [plane,shelf_rank,sum_const,smul_eq_mul,card_range]
theorem cone_rank (u w S a : ℕ) : finrank L (cone u w S a) = w*S*(a*tri u) := by
  rw [cone,shelf_rank,tri,← mul_sum]
theorem reverse_rank (u w S l a : ℕ) (hl : a*u ≤ l) :
    finrank L (reverse u w S l a) + w*S*(a*tri u) = w*S*(u*l) := by
  rw [reverse,shelf_rank,← Nat.left_distrib,tri,mul_sum,← sum_add_distrib]
  have he : (∑ i ∈ range u, (l-a*(u-i)+a*(u-i))) = u*l := by
    rw [sum_congr rfl (g := fun _ => l) (fun i _ =>
      Nat.sub_add_cancel ((Nat.mul_le_mul_left a (Nat.sub_le _ i)).trans hl)),
      sum_const,smul_eq_mul,card_range]
  rw [he]
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceCone -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a u w b S l : ℕ} {f : ℕ → ℕ}
theorem degree_lt (hn : P ≠ 0) (h : ∀ d ∈ P.support, d i < k) :
    degreeOf i P < k := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  exact (degreeOf_lt_iff (Nat.zero_lt_of_lt (h d hd))).mpr h
theorem degree_power (hf : F ≠ 0) (n : ℕ) :
    degreeOf i (F^n) = degreeOf i F * n := by
  induction n with
  | zero => rw [pow_zero,degreeOf_one,mul_zero]
  | succ n ih =>
    rw [pow_succ,degreeOf_mul_eq (pow_ne_zero _ hf) hf,ih,Nat.mul_succ]
theorem cone_caps (hp : P ∈ cone u w S a) (hn : P ≠ 0) :
    degreeOf 0 P < u ∧ degreeOf 1 P < w ∧ degreeOf 2 P < a*u ∧ degreeOf 3 P < S := by
  have h := shelf_mem.mp hp
  refine ⟨degree_lt hn (fun d hd => (h d hd).1),degree_lt hn (fun d hd => (h d hd).2.1),
    degree_lt hn ?_,degree_lt hn (fun d hd => (h d hd).2.2.2)⟩
  exact fun d hd => (h d hd).2.2.1.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le ..))
theorem mono_cap (d : Exp) (a : L) (F : Panel) (n : ℕ) (i : Fin 4) :
    degreeOf i (F^n * monomial d a) ≤ n*degreeOf i F + d i :=
  (degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (monomial_degree ..))
theorem cone_inflate (hp : P ∈ cone u w S a) (hn : inflate F P ≠ 0)
    (hf : degreeOf 2 F = a) :
    degreeOf 2 (inflate F P) < a*u := by
  refine degree_lt hn fun d hd => ?_
  rw [P.as_sum,map_sum] at hd
  obtain ⟨e,he,hde⟩ := mem_biUnion.mp (support_sum hd)
  rw [inflate_mono] at hde
  refine (le_degreeOf_of_mem_support _ hde).trans_lt ((mono_cap ..).trans_lt ?_)
  obtain ⟨hu,_,hx,_⟩ := shelf_mem.mp hp e he
  rw [hf,Nat.mul_comm (e 0)]
  rw [Nat.mul_sub] at hx
  omega
theorem cone_zero (hp : P ∈ cone u w S a) (h : F^u ∣ inflate F P)
    (hf : F ≠ 0) (h₀ : degreeOf 0 F = 0) (ha : degreeOf 2 F = a) : P = 0 := by
  by_contra hn
  have hs := inflate_ne h₀ hf hn
  have hx := deg_dvd 2 h hs
  rw [degree_power hf,ha] at hx
  exact (cone_inflate hp hs ha).not_ge hx
theorem pad_reverse (hp : P ∈ reverse u w (S-u) l a) (h₀ : degreeOf 0 F = 0)
    (h₁ : degreeOf 1 F = 0) (ha : degreeOf 2 F = a) (hz : degreeOf 3 F ≤ 1) :
    pad F u P ∈ plane u w S l := by
  rw [pad,mask_sum]
  apply Submodule.sum_mem
  intro d hd
  obtain ⟨hu,hw,hx,hs⟩ := shelf_mem.mp hp d hd
  refine shelf_mem.mpr fun e he => ?_
  have ht (i : Fin 4) := (le_degreeOf_of_mem_support i he).trans
    (mono_cap d (P.coeff d) F (u-d 0) i)
  have hi := ht 0
  have hj := ht 1
  have hk := ht 2
  have hr := (ht 3).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz) _)
  rw [h₀,mul_zero] at hi
  rw [h₁,mul_zero] at hj
  rw [ha,Nat.mul_comm] at hk
  rw [mul_one] at hr
  omega
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceReport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a u w b S l : ℕ} {f : ℕ → ℕ}
def ideal (F : Panel) (u : ℕ) : Submodule L Panel :=
  (Ideal.span ({F^u} : Set Panel)).restrictScalars L
def cut (F : Panel) (u : ℕ) : Panel →ₗ[L] Panel ⧸ ideal F u :=
  (ideal F u).mkQ.comp (inflate F).toLinearMap
theorem cut_zero : cut F u P = 0 ↔ F^u ∣ inflate F P :=
  (Submodule.Quotient.mk_eq_zero _).trans Ideal.mem_span_singleton
def truncate (u : ℕ) : Panel →ₗ[L] Panel := mask (fun i => if i < u then 1 else 0)
theorem cut_truncate (F : Panel) (u : ℕ) (P : Panel) :
    cut F u (truncate u P) = cut F u P := by
  rw [P.as_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [truncate,mask_mono]
  split
  · rw [one_mul]
  · rename_i h
    rw [zero_mul,map_zero,eq_comm,cut_zero,inflate_mono]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt h)) _
theorem truncate_mem (h₁ : degreeOf 1 P < w) (h₂ : degreeOf 2 P < l)
    (h₃ : degreeOf 3 P < S) (u : ℕ) : truncate u P ∈ plane u w S l := by
  rw [truncate,mask_sum]
  apply Submodule.sum_mem
  intro d hd
  split
  · rename_i hu
    rw [one_mul]
    refine shelf_mem.mpr fun e he => ?_
    have hh (i : Fin 4) := (le_degreeOf_of_mem_support i he).trans
      (monomial_degree i d (P.coeff d))
    have ht (i : Fin 4) := (hh i).trans (le_degreeOf_of_mem_support i hd)
    exact ⟨(hh 0).trans_lt hu,(ht 1).trans_lt h₁,(ht 2).trans_lt h₂,(ht 3).trans_lt h₃⟩
  · rw [zero_mul]
    exact Submodule.zero_mem _
def restrictCut (F : Panel) (u w S l : ℕ) :=
  (cut F u).comp (plane u w S l).subtype
abbrev report (F : Panel) (u w S l : ℕ) := LinearMap.range (restrictCut F u w S l)
theorem cut_mem (h₁ : degreeOf 1 P < w) (h₂ : degreeOf 2 P < l)
    (h₃ : degreeOf 3 P < S) (F : Panel) (u : ℕ) :
    cut F u P ∈ report F u w S l :=
  ⟨⟨_,truncate_mem h₁ h₂ h₃ u⟩,cut_truncate F u P⟩
theorem reverse_U (hp : P ∈ reverse u w S l a) : degreeOf 0 P ≤ u :=
  degreeOf_le_iff.mpr fun d hd => (shelf_mem.mp hp d hd).1.le
theorem reverse_lower (hf : F ≠ 0) (h₀ : degreeOf 0 F = 0)
    (h₁ : degreeOf 1 F = 0) (ha : degreeOf 2 F = a) (hz : degreeOf 3 F ≤ 1) :
    finrank L (reverse u w (S-u) l a) ≤ finrank L (LinearMap.ker (restrictCut F u w S l)) := by
  let j := ((pad F u).comp (reverse u w (S-u) l a).subtype).codRestrict
    (plane u w S l) (fun p => pad_reverse p.property h₀ h₁ ha hz)
  let g := j.codRestrict (LinearMap.ker (restrictCut F u w S l)) (fun p => by
    apply LinearMap.mem_ker.mpr
    change cut F u (pad F u p.val) = 0
    rw [cut_zero,inflate_pad h₀ (reverse_U p.property)]
    exact dvd_mul_right ..)
  refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
  refine (injective_iff_map_eq_zero g).mpr fun p hp => ?_
  apply Subtype.ext
  by_contra hn
  exact pad_ne h₀ hf hn (reverse_U p.property) (congrArg
    (fun z : LinearMap.ker (restrictCut F u w S l) => z.val.val) hp)
theorem report_rank (hf : F ≠ 0) (h₀ : degreeOf 0 F = 0)
    (h₁ : degreeOf 1 F = 0) (ha : degreeOf 2 F = a) (hz : degreeOf 3 F ≤ 1)
    (hu : u ≤ S) (hl : a*u ≤ l) :
    finrank L (report F u w S l) ≤ w*S*(a*tri u) + w*u*(u*l) := by
  have hk := reverse_lower (u := u) (w := w) (S := S) (l := l) hf h₀ h₁ ha hz
  have hr := reverse_rank u w (S-u) l a hl
  have ht := LinearMap.finrank_range_add_finrank_ker (restrictCut F u w S l)
  rw [plane_rank] at ht
  have hq : w*(S-u)*(a*tri u) ≤ w*S*(a*tri u) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have he : w*(S-u)*(u*l) + w*u*(u*l) = w*S*(u*l) := by
    rw [← add_mul,← mul_add,Nat.sub_add_cancel hu]
  unfold report
  omega
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceLayout -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a u w b S l : ℕ} {f : ℕ → ℕ}
theorem degree_X (P : Panel) : degreeOf 2 P ≤ ht P :=
  degreeOf_le_iff.mpr fun _ hd => (Nat.le_add_left ..).trans (height_index hd)
theorem change_mono_lift (hi : i = 2 ∨ i = 3) (hr : degreeOf i R ≤ n)
    (d : Exp) (a : L) :
    degreeOf i (changeU (uVar+R) (monomial d a)) ≤ d 0*n+d i := by
  have hu : degreeOf i (uVar+R) ≤ n := by
    refine (degreeOf_add_le ..).trans (max_le ?_ hr)
    rw [uVar,degreeOf_X_of_ne (by rcases hi with rfl|rfl <;> decide)]
    exact Nat.zero_le _
  rw [change_mono]
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_mul_le ..).trans
    (Nat.add_le_add ((degreeOf_mul_le ..).trans
      (Nat.add_le_add ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hu))
        (degreeOf_pow_le ..))) (degreeOf_pow_le ..))) (degreeOf_pow_le ..)).trans ?_)
  rcases hi with rfl|rfl <;> simp [vVar,xVar,zVar,degreeOf_X]
theorem transform_lift (hi : i = 2 ∨ i = 3)
    (hb : degreeOf i B ≤ n) (h₀ : degreeOf 0 B = 0) (hr : degreeOf i R ≤ n)
    (hu : degreeOf 0 P ≤ k) :
    degreeOf i (transform B R k P) ≤ k*n+degreeOf i P := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
  intro d hd
  have h := degreeOf_le_iff.mp hu d hd
  change degreeOf i (changeU _ (pad B k _)) ≤ _
  rw [pad_mono,map_mul,change_fixed _ (degree_free h₀ _)]
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add
    ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hb))
    (change_mono_lift hi hr d (P.coeff d))).trans ?_)
  rw [← add_assoc,← add_mul,Nat.sub_add_cancel h]
  exact Nat.add_le_add_left (le_degreeOf_of_mem_support i hd) _
structure Layout (J : Switch) (a : ℕ) : Prop extends J.Base where
  bound : a ≤ 21100
  degree : degreeOf 2 J.F = a
  bX : degreeOf 2 J.B ≤ 21100
  gX : degreeOf 2 J.G ≤ 21100
  bZ : degreeOf 3 J.B = 0
  fZ : degreeOf 3 J.F ≤ 1
  gZ : degreeOf 3 J.G ≤ 1
  coprime : IsRelPrime J.F J.B
namespace Layout
variable {J : Switch} (h : Layout J a)
include h
theorem bU : degreeOf 0 J.B = 0 := Nat.eq_zero_of_le_zero ((degree0 _).trans h.b.le)
theorem fU : degreeOf 0 J.F = 0 := Nat.eq_zero_of_le_zero ((degree0 _).trans h.f.le)
theorem gU : degreeOf 0 J.G = 0 := Nat.eq_zero_of_le_zero ((degree0 _).trans h.g.le)
theorem transform_cap (hu : jdeg P ≤ k) :
    degreeOf 1 (transform J.B J.G k P) ≤ degreeOf 1 P ∧
    degreeOf 2 (transform J.B J.G k P) ≤ k*21100+ht P ∧
    degreeOf 3 (transform J.B J.G k P) ≤ k+degreeOf 3 P := by
  have hh := (degree0 P).trans hu
  refine ⟨degree_transform (Switch.base_slope h.b) (Switch.base_slope h.g) _ _,
    (transform_lift (Or.inl rfl) h.bX h.bU h.gX hh).trans
      (Nat.add_le_add_left (degree_X P) _),?_⟩
  simpa only [mul_one] using transform_lift (Or.inr rfl)
    (show degreeOf 3 J.B ≤ 1 by rw [h.bZ]; decide) h.bU h.gZ hh
theorem report_upper (hu : u ≤ S) (hu' : u ≤ 451) :
    finrank L (report J.F u w S 100000000) ≤ w*S*(a*tri u) + w*u*(u*100000000) :=
  report_rank h.fn h.fU (Switch.base_slope h.f) h.degree h.fZ hu
    ((Nat.mul_le_mul h.bound hu').trans (by decide))
end Layout
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceGate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a u w b S l : ℕ} {f : ℕ → ℕ}
variable {J : Switch} {h : ℕ} {M : Panel}
theorem Layout.cut_box (hJ : Layout J a) (hb : b ≤ 451) (hh : h ≤ 80000000)
    (hq : Q ∈ box b w S h) (u : ℕ) :
    cut J.F u (transform J.B J.G b Q) ∈ report J.F u (w+1) (S+b) 100000000 := by
  by_cases hn : Q = 0
  · rw [hn,map_zero,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₃,h₂⟩ := box_caps hq hn
  obtain ⟨hv,hx,hz⟩ := hJ.transform_cap h₀
  exact cut_mem (by omega) (by omega) (by omega) _ _
theorem Layout.cut_cone (hJ : Layout J a) (hb : 4 ≤ b) (hu : u ≤ 451)
    (hj : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hx : ht P ≤ 900000)
    (hm : M ∈ cone (u-4) w (S-degreeOf 3 P) a) :
    cut J.F u (transform J.B J.G 4 P*M) ∈ report J.F u (w+1) (S+b) 100000000 := by
  by_cases hn : M = 0
  · rw [hn,mul_zero,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨_,h₁,h₂,h₃⟩ := cone_caps hm hn
  obtain ⟨hv',hx',hz⟩ := hJ.transform_cap hj
  have ha := Nat.mul_le_mul hJ.bound (show u-4 ≤ 451 by omega)
  apply cut_mem <;> exact (degreeOf_mul_le ..).trans_lt (by omega)
def adjust (J : Switch) (P : Panel) (a b w u S h : ℕ) :
    box b w S h × cone (u-4) w (S-degreeOf 3 P) a →ₗ[L] Panel :=
  (transform J.B J.G b).comp ((box b w S h).subtype.comp (LinearMap.fst L _ _)) -
  (LinearMap.mulLeft L (transform J.B J.G 4 P)).comp
    ((cone (u-4) w (S-degreeOf 3 P) a).subtype.comp (LinearMap.snd L _ _))
def gate (hJ : Layout J a) (hb : 4 ≤ b) (hb' : b ≤ 451) (hu : u ≤ 451)
    (hj : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hx : ht P ≤ 900000)
    (hh : h ≤ 80000000) (w S : ℕ) :
    box b w S h × cone (u-4) w (S-degreeOf 3 P) a →ₗ[L]
      report J.F u (w+1) (S+b) 100000000 :=
  ((cut J.F u).comp (adjust J P a b w u S h)).codRestrict _ fun y => by
    change cut J.F u (transform J.B J.G b y.1.val - transform J.B J.G 4 P*y.2.val) ∈ _
    rw [map_sub]
    exact Submodule.sub_mem _ (hJ.cut_box hb' hh y.1.property u)
      (hJ.cut_cone hb hu hj hv hx y.2.property)
variable {hJ : Layout J a} {hb : 4 ≤ b} {hb' : b ≤ 451} {hu : u ≤ 451}
    {hj : jdeg P ≤ 4} {hv : degreeOf 1 P ≤ 1} {hx : ht P ≤ 900000}
    {hh : h ≤ 80000000}
theorem gate_zero {Q : box b w S h} {M : cone (u-4) w (S-degreeOf 3 P) a}
    (h₀ : gate hJ hb hb' hu hj hv hx hh w S (Q,M) = 0) :
    J.F^u ∣ inflate J.F (transform J.B J.G b Q.val - transform J.B J.G 4 P*M.val) :=
  cut_zero.mp (congrArg Subtype.val h₀)
theorem gate_test (hi : Irreducible P) (hd : degreeOf 1 P = 1) (hk : 4 ≤ u)
    {M : cone (u-4) w (S-degreeOf 3 P) a}
    (h₀ : gate hJ hb hb' hu hj hv hx hh w S (0,M) = 0) : M = 0 := by
  have he := gate_zero h₀
  rw [Submodule.coe_zero,map_zero,zero_sub,map_neg,dvd_neg] at he
  have hp := prime_slope hi hd hJ.fn (Switch.base_slope hJ.f)
  have hh' := catch_product hJ.fn hJ.fU hJ.bU hJ.gU ((degree0 _).trans hj)
    hJ.coprime hp hk he
  exact Subtype.ext (cone_zero M.property hh' hJ.fn hJ.fU hJ.degree)
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceFit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a u w b S l : ℕ} {f : ℕ → ℕ}
variable {J : Switch} {h : ℕ} {M : Panel}
theorem triple_fit {M M' N N' D : Type} [AddCommGroup M] [Module L M]
    [Module.Finite L M] [AddCommGroup M'] [Module L M'] [Module.Finite L M']
    [AddCommGroup N] [Module L N] [Module.Finite L N]
    [AddCommGroup N'] [Module L N'] [Module.Finite L N']
    [AddCommGroup D] [Module L D] [Module.Finite L D]
    (T : (box b w S h) × M →ₗ[L] N) (U : (box b w S h) × M' →ₗ[L] N')
    (chk : (box b w S h) →ₗ[L] D) (hn : P ≠ 0)
    (htest : ∀ f : M, T (0,f) = 0 → f = 0)
    (hu : ∀ f : M', U (0,f) = 0 → f = 0)
    (hc : (S-degreeOf 3 P)*layers (b-jdeg P) (w-degreeOf 1 P) (h-ht P) +
      finrank L N + finrank L N' + finrank L D <
      S*layers b w h + finrank L M + finrank L M') :
    ∃ Q : box b w S h, ∃ f : M, ∃ g : M', T (Q,f) = 0 ∧ U (Q,g) = 0 ∧
      chk Q = 0 ∧ ¬P ∣ Q.val := by
  let fst := LinearMap.fst L (box b w S h) (M × M')
  let snd := LinearMap.snd L (box b w S h) (M × M')
  let V := (T.comp (fst.prod ((LinearMap.fst L _ _).comp snd))).prod
    ((U.comp (fst.prod ((LinearMap.snd L _ _).comp snd))).prod (chk.comp fst))
  have he (fg : M × M') (hz : V (0,fg) = 0) : fg = 0 :=
    Prod.ext (htest _ (congrArg Prod.fst hz))
      (hu _ (congrArg (fun t => t.2.1) hz))
  have hk : (S-degreeOf 3 P)*layers (b-jdeg P) (w-degreeOf 1 P) (h-ht P) +
      finrank L (N × N' × D) < S*layers b w h + finrank L (M × M') := by
    rw [finrank_prod,finrank_prod,finrank_prod]
    omega
  obtain ⟨Q,fg,hz,hnd⟩ := escape V hn he hk
  exact ⟨Q,fg.1,fg.2,congrArg Prod.fst hz,congrArg (fun t => t.2.1) hz,
    congrArg (fun t => t.2.2) hz,hnd⟩
def fee (u w S a : ℕ) := (w+1)*S*(a*tri u) + (w+1)*u*(u*100000000)
def rebate (u w S a : ℕ) := w*S*(a*tri (u-4))
variable {p : Scheme} {q : I → ℕ} {A : I → Frame}
def fits (P : Panel) (p : Scheme) (q : I → ℕ) (S h a u extra : ℕ) : Prop :=
  (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) +
    (S+p.B)*p.fullFee + fee u p.w (S+p.B) a + extra <
  S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q +
    rebate u p.w (S-degreeOf 3 P) a
theorem rank_fit (hJ : Layout J a) (hj : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hu : u ≤ 451) (hs : u ≤ S+p.B) {extra : ℕ} (hc : fits P p q S h a u extra) :
    (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
      finrank L (p.Report S) + finrank L (report J.F u (p.w+1) (S+p.B) 100000000) + extra <
      S*layers p.B p.w h + finrank L (p.Extra P q S) +
        finrank L (cone (u-4) p.w (S-degreeOf 3 P) a) := by
  rw [hj,hv,p.extra_rank,cone_rank]
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (p.report_rank S) _) (hJ.report_upper hs hu)) _) hc
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceTrain -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a u w b S l : ℕ} {f : ℕ → ℕ}
variable {J : Switch} {h : ℕ} {M : Panel}
variable {p : Scheme} {q : I → ℕ} {A : I → Frame}
def residue (J : Switch) (P Q : Panel) (b u : ℕ) : Prop :=
  ∃ M : Panel, J.F^u ∣ inflate J.F (transform J.B J.G b Q - transform J.B J.G 4 P*M)
structure Bounds (p : Scheme) (P : Panel) (u S h : ℕ) : Prop where
  regular : p.regular
  size : p.B+3*p.w ≤ 451
  min : 4 ≤ u
  max : u ≤ 451
  room : u ≤ S+p.B
  top : ht P ≤ 900000
  height : h ≤ 80000000
theorem joint (hJ : Layout J a) (hi : Irreducible P) (hj : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hb : Bounds p P u S h)
    {D : Type} [AddCommGroup D] [Module L D] [Module.Finite L D]
    (chk : box p.B p.w S h →ₗ[L] D)
    (hc : fits P p q S h a u (finrank L D)) :
    ∃ Q : box p.B p.w S h, ∃ f : p.Extra P q S, ∃ g : cone (u-4) p.w (S-degreeOf 3 P) a,
      Scheme.gridMap hb.regular hj.le hv.le A q S h (Q,f) = 0 ∧
      gate hJ hb.regular.1 ((Nat.le_add_right ..).trans hb.size) hb.max hj.le hv.le
        hb.top hb.height p.w S (Q,g) = 0 ∧ chk Q = 0 ∧ ¬P ∣ Q.val := by
  have hb' : p.B ≤ 451 := (Nat.le_add_right ..).trans hb.size
  exact triple_fit
    (M := p.Extra P q S) (M' := cone (u-4) p.w (S-degreeOf 3 P) a)
    (N := p.Report S) (N' := report J.F u (p.w+1) (S+p.B) 100000000)
    (D := D) (b := p.B) (w := p.w) (S := S) (h := h)
    (Scheme.gridMap hb.regular hj.le hv.le A q S h)
    (gate hJ hb.regular.1 hb' hb.max hj.le hv.le hb.top hb.height p.w S)
    chk hi.ne_zero
    (Scheme.gate_test hh (hp := hb.regular) (hu := hj.le) (hv := hv.le))
    (fun _ he => gate_test hi hv hb.min he)
    (rank_fit hJ hj hv hb.max hb.room hc)
theorem train (hJ : Layout J a) (hi : Irreducible P) (hj : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hb : Bounds p P u S h)
    {D : Type} [AddCommGroup D] [Module L D] [Module.Finite L D]
    (chk : box p.B p.w S h →ₗ[L] D)
    (hc : fits P p q S h a u (finrank L D)) :
    ∃ Q : box p.B p.w S h, ¬P ∣ Q.val ∧ trained₄ A q p P Q.val ∧
      residue J P Q.val p.B u ∧ chk Q = 0 := by
  obtain ⟨Q,f,g,hf,hg,hchk,hnd⟩ := joint hJ hi hj hv hh hb chk hc
  refine ⟨Q,hnd,fun i => ?_,⟨g.val,gate_zero hg⟩,hchk⟩
  have hz := Scheme.gate_zero hf i
  rw [Scheme.gate_value,trim_zero] at hz
  exact ⟨(A i).multiplier₄ P p.B p.w S (p.need i) (q i) (f i),hz⟩
theorem train_plain (hJ : Layout J a) (hi : Irreducible P) (hj : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hb : Bounds p P u S h)
    (hc : fits P p q S h a u 0) :
    ∃ Q ∈ box p.B p.w S h, ¬P ∣ Q ∧ trained₄ A q p P Q ∧ residue J P Q p.B u := by
  have hh' : finrank L (Fin 0 → L) = 0 := by rw [finrank_pi L,Fintype.card_fin]
  obtain ⟨Q,hnd,ht,hr,_⟩ := train hJ hi hj hv hh hb (D := Fin 0 → L) 0 (by rwa [hh'])
  exact ⟨Q,Q.property,hnd,ht,hr⟩
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceInsert -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a u w b S l : ℕ} {f : ℕ → ℕ}
variable {J : Switch} {h : ℕ} {M : Panel}
variable {p : Scheme} {q : I → ℕ} {A : I → Frame}
variable {f g : Polynomial L} {z : L}
theorem insert_change (f g : Polynomial L) (z : L) (P U : Panel) :
    insert f g z (changeU U P) = insert (insert f g z U) g z P := by
  rw [P.as_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [change_mono,insert_monomial]
  simp only [map_mul,map_pow,insert_C,insert_X,insert_Z,insert_V]
theorem insert_fixed (hp : jdeg P = 0) (f g : Polynomial L) (z : L) :
    insert f g z P = sample f z P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := (jdeg_index hd).trans hp.le
  rw [sample,insert_monomial,insert_monomial,show d 1 = 0 by omega]
  simp
theorem insert_pad (hb : jdeg B = 0) (hp : degreeOf 0 P ≤ b)
    (f g : Polynomial L) (z : L) :
    insert (sample f z B*f) g z (pad B b P) = sample f z B^b * insert f g z P := by
  have he := insert_change f g z (pad B b P) (B*uVar)
  rw [map_mul,insert_fixed hb,insert_U] at he
  rw [← he,← show inflate B (pad B b P) = changeU (B*uVar) (pad B b P) from rfl]
  rw [inflate_pad (Nat.eq_zero_of_le_zero ((degree0 B).trans hb.le)) hp,
    map_mul,map_pow,insert_fixed hb]
theorem insert_transform (hJ : J.Base) (hf : J.Fit g f z) (hp : degreeOf 0 P ≤ b) :
    insert g f.derivative z (inflate J.F (transform J.B J.G b P)) =
      sample g z J.B^b * sample f z P := by
  change insert g f.derivative z (changeU (J.F*uVar)
    (changeU (uVar+J.G) (pad J.B b P))) = _
  rw [insert_change,insert_change,map_mul,insert_fixed hJ.f,insert_U,
    map_add,insert_U,insert_fixed hJ.g,sample_fixed hJ.g _ g,← hf,
    sample_fixed hJ.b g f,insert_pad hJ.b hp]
  rfl
theorem residue_dvd (hr : residue J P Q b u) (hJ : J.Base)
    (hf : J.Fit g f z) (hc : IsCoprime (sample g z J.F) (sample g z J.B))
    (hp : jdeg P = 4) (hq : jdeg Q ≤ b) (he : sample f z P = 0) :
    (sample g z J.F)^u ∣ sample f z Q := by
  obtain ⟨M,hM⟩ := hr
  have hd := map_dvd (insert g f.derivative z) hM
  rw [map_pow,insert_fixed hJ.f,map_sub,map_mul,map_sub,map_mul,
    insert_transform hJ hf ((degree0 _).trans hq),
    insert_transform hJ hf ((degree0 _).trans hp.le),he,
    mul_zero,zero_mul,sub_zero] at hd
  exact (hc.pow).dvd_of_dvd_mul_left hd
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceBase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
variable {P Q F G B R : Panel} {d : Exp} {i : Fin 4} {k n a u w b S l : ℕ} {f : ℕ → ℕ}
variable {J : Switch} {h : ℕ} {M : Panel}
variable {p : Scheme} {q : I → ℕ} {A : I → Frame}
variable {f g : Polynomial L} {z : L}
theorem xp_bound (b : Polynomial L) : degreeOf 2 (xp b) ≤ b.natDegree := by
  conv_lhs => rw [b.as_sum_range_C_mul_X_pow,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  rw [map_mul,xp_C,map_pow,xp_X]
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  refine (degreeOf_pow_le ..).trans ?_
  rw [xVar,degreeOf_X_self,mul_one]
  exact Nat.le_of_lt_succ (mem_range.mp hd)
theorem base_bound (h : jdeg P = 0) (z : L) :
    (sample 0 z P).natDegree ≤ degreeOf 2 P := by
  refine (sample_degree (by rw [Polynomial.natDegree_zero]; exact Nat.zero_le _) _ _).trans ?_
  apply ht_le.mpr
  intro d hd
  have h₀ := Nat.eq_zero_of_le_zero ((jdeg_index hd).trans h.le)
  rw [grade,h₀,mul_zero,zero_add]
  exact le_degreeOf_of_mem_support _ hd
theorem xp_sample (h₀ : degreeOf 0 P = 0) (h₁ : degreeOf 1 P = 0)
    (h₃ : degreeOf 3 P = 0) (z : L) : xp (sample 0 z P) = P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have hu := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h₀.le)
  have hv := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans h₁.le)
  have hz := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hd).trans h₃.le)
  rw [sample,insert_monomial,monomial4,hu,hv,hz]
  simp
theorem base_coprime (hJ : J.Base) (hz : degreeOf 3 J.B = 0)
    (hc : IsCoprime (sample 0 z J.F) (sample 0 z J.B)) :
    IsRelPrime J.F J.B := by
  intro D hf hb
  have h₀ := Nat.eq_zero_of_le_zero ((deg_dvd 0 hb hJ.bn).trans ((degree0 _).trans hJ.b.le))
  have h₁ := Nat.eq_zero_of_le_zero ((deg_dvd 1 hb hJ.bn).trans ((degree1 _).trans hJ.b.le))
  have h₃ := Nat.eq_zero_of_le_zero ((deg_dvd 3 hb hJ.bn).trans hz.le)
  have hu := hc.isRelPrime (map_dvd (sample 0 z) hf) (map_dvd (sample 0 z) hb)
  rw [← xp_sample h₀ h₁ h₃ z]
  exact hu.map xp
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceBank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {P Q : Panel} {p : Scheme} {q : I → ℕ} {u S h E : ℕ}
theorem affine_height (hh : Input r g t B V F a w) :
    (F 0).natDegree ≤ a ∧ (F 1-F 0).natDegree ≤ a := by
  obtain ⟨z,hz,hne⟩ := exists_mem_ne (lt_of_lt_of_le (by decide) hh.large) w
  have he : F z - F w = Polynomial.C (z-w)*(F 1 - F 0) := by
    rw [hh.affine z,hh.affine w,map_sub]
    ring
  have he' : F 1 - F 0 = Polynomial.C (z-w)⁻¹*(F z - F w) := by
    rw [he,← mul_assoc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),map_one,one_mul]
  have hm : (F 1-F 0).natDegree ≤ a := by
    rw [he']
    exact (Polynomial.natDegree_C_mul_le ..).trans
      ((Polynomial.natDegree_sub_le ..).trans
        (max_le (hh.height z hz).le (hh.height w hh.anchor).le))
  refine ⟨?_,hm⟩
  have hw : F 0 = F w - Polynomial.C w*(F 1 - F 0) :=
    (eq_sub_iff_add_eq.mpr (hh.affine w).symm)
  conv_lhs => rw [hw]
  exact (Polynomial.natDegree_sub_le ..).trans
    (max_le (hh.height w hh.anchor).le ((Polynomial.natDegree_C_mul_le ..).trans hm))
theorem bank_degree (hh : Input r g t B V F a w) (ho : Output B V F g f w t) :
    degreeOf 2 (bank B V F w).F = a := by
  apply le_antisymm
  · obtain ⟨h₀,h₁⟩ := affine_height hh
    dsimp only [bank]
    refine (degreeOf_add_le ..).trans (max_le ((xp_bound _).trans ?_)
      ((degreeOf_mul_le ..).trans ?_))
    · rwa [lift_degree]
    · rw [zVar,degreeOf_X_of_ne (by decide),zero_add]
      exact (xp_bound _).trans (by rwa [lift_degree])
  · have hl := base_bound (bank_transfer hh ho).f (label w)
    rw [bank_value hh,lift_degree,hh.height w hh.anchor] at hl
    exact hl
theorem bank_coprime (hh : Input r g t B V F a w) (hz : z ∈ t) (u : Polynomial L) :
    IsCoprime (sample u (label z) (bank B V F w).F) (sample u (label z) (bank B V F w).B) := by
  rw [bank_value hh]
  dsimp only [bank]
  rw [sample_xp]
  exact (hh.clean z hz).symm.map Sheet.lift
theorem layout (hh : Input r g t B V F a w) (ho : Output B V F g f w t) :
    Layout (bank B V F w) a := by
  have ht := bank_transfer hh ho
  have hl := hh.lower
  have hb := hh.cap
  refine ⟨ht.toBase,by omega,bank_degree hh ho,?_,?_,ht.degreeB,ht.degreeF,ht.degreeG,
    base_coprime ht.toBase ht.degreeB (bank_coprime hh hh.anchor 0)⟩
  · exact (xp_bound _).trans (by rw [lift_degree]; exact hb)
  · dsimp only [bank]
    have hz : degreeOf 2 (zVar - MvPolynomial.C (label w)) = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans ?_)
      rw [degreeOf_C,zVar,degreeOf_X_of_ne (by decide),max_self]
    refine (degreeOf_mul_le ..).trans ?_
    rw [hz,zero_add]
    have hm := Polynomial.natDegree_mod_lt V (show B.natDegree ≠ 0 by omega)
    exact (xp_bound _).trans (by rw [lift_degree]; omega)
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzCongruenceFloor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Congruence
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {P Q : Panel} {p : Scheme} {q : I → ℕ} {u S h E : ℕ}
theorem floor_degree {d : Polynomial L} {A : I → Frame} {p₀ : Polynomial L} {y : L}
    (ha : Function.Injective fun i => (A i).α) (hf : p₀.natDegree ≤ d₀)
    (hn : sample p₀ y Q ≠ 0) (hd : d^u ∣ sample p₀ y Q)
    (hs : ∀ i, d.eval (A i).α ≠ 0) (m : I → ℕ)
    (hm : ∀ i, (Polynomial.X - Polynomial.C (A i).α)^(m i) ∣ sample p₀ y Q) :
    (∑ i, m i) + u*d.natDegree ≤ ht Q := by
  let b (i : I) := (Polynomial.X - Polynomial.C (A i).α)^m i
  have hg : (∏ i, b i) ∣ sample p₀ y Q :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
  have hp : IsCoprime (∏ i, b i) (d^u) := by
    refine IsCoprime.prod_left fun i _ => ?_
    exact ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      fun h => hs i (Polynomial.dvd_iff_isRoot.mp h)).pow
  have hk := hp.mul_dvd hg hd
  have hh := (Polynomial.natDegree_le_of_dvd hk hn).trans (sample_degree hf _ _)
  rw [Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn hg) (ne_zero_of_dvd_ne_zero hn hd),
    Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)] at hh
  simpa only [b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hh
theorem fixed_credit (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (ha : Function.Injective fun i => (frame r B V F w i).α)
    (hz : z ∈ t) (hp : jdeg P = 4) (hq : jdeg Q ≤ p.B)
    (he : sample (raw f z) (label z) P = 0)
    (ht : trained₄ (frame r B V F w) q p P Q)
    (hr : residue (bank B V F w) P Q p.B u)
    (hx : Pressure.ht Q < p.credit (frame r B V F w) (raw f z) (label z) + u*a) :
    sample (raw f z) (label z) Q = 0 := by
  by_contra hn
  have hd := residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
    (bank_coprime hh hz _) hp hq he
  rw [bank_value hh] at hd
  apply hx.not_ge
  conv_lhs => rhs; rhs; rw [← hh.height z hz,← lift_degree]
  apply floor_degree ha (ho.degree hh hz) hn hd (lift_clean (hh.safe z hz))
  intro i
  split
  · rename_i hhit
    obtain ⟨M,hM⟩ := ht i
    have he' := (frame r B V F w i).contact_at hhit hM
    rwa [map_sub,map_mul,he,zero_mul,sub_zero] at he'
  · rw [pow_zero]; exact one_dvd _
end Congruence
end Pressure
end Quartz71
end
end

/- QuartzMissPlant -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {D J f : Polynomial L} {b w m u n k S h E : ℕ}
  {A : Frame} {z : L}
def zp : Polynomial L →+* Panel := Polynomial.eval₂RingHom MvPolynomial.C zVar
@[simp] theorem zp_C (a : L) : zp (Polynomial.C a) = MvPolynomial.C a :=
  Polynomial.eval₂_C _ _
@[simp] theorem zp_X : zp Polynomial.X = zVar := Polynomial.eval₂_X ..
theorem zp_wt (v : Fin 4 → ℕ) (hv : v 3 = 0) (d : Polynomial L) :
    weightedTotalDegree v (zp d) = 0 := by
  induction d using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((wt_add ..).trans (by rw [hP,hQ,max_self]))
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X]
    exact Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
      ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans
        (by rw [weightedTotalDegree_C,wt_var,hv,mul_zero,zero_add])))
theorem zp_jdeg (d : Polynomial L) : jdeg (zp d) = 0 := zp_wt _ (by decide) _
theorem zp_degree (d : Polynomial L) : degreeOf 3 (zp d) ≤ d.natDegree := by
  conv_lhs => rw [d.as_sum_range_C_mul_X_pow,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => ?_)
  rw [map_mul,zp_C,map_pow,zp_X]
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  refine (degreeOf_pow_le ..).trans ?_
  rw [zVar,degreeOf_X_self,mul_one]
  exact Nat.le_of_lt_succ (mem_range.mp hi)
theorem insert_zp (f g : Polynomial L) (z : L) (d : Polynomial L) :
    insert f g z (zp d) = Polynomial.C (d.eval z) := by
  induction d using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,Polynomial.eval_add,map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X,
      map_mul,map_pow,insert_C,insert_Z,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow]
def liftAt (D J : Polynomial L) (b : ℕ) : Panel →ₗ[L] Panel :=
  (changeU (zp D*uVar+zp J)).toLinearMap.comp (pad (zp D) b)
theorem insert_liftAt (hu : degreeOf 0 Q ≤ b) (f : Polynomial L) (z : L)
    (d j : Polynomial L) :
    sample f z (liftAt d j b Q) =
    Polynomial.C (d.eval z)^b * insert (f + Polynomial.C (j.eval z / d.eval z))
      f.derivative z Q ∨ d.eval z = 0 := by
  by_cases hn : d.eval z = 0
  · exact Or.inr hn
  left
  change insert f f.derivative z (changeU _ (pad (zp d) b Q)) = _
  rw [insert_change,map_add,map_mul,insert_zp,insert_U,insert_zp]
  have he : Polynomial.C (d.eval z) * f + Polynomial.C (j.eval z) =
      sample (f + Polynomial.C (j.eval z / d.eval z)) z (zp d) *
        (f + Polynomial.C (j.eval z / d.eval z)) := by
    rw [sample,insert_zp,mul_add,← map_mul,mul_div_cancel₀ _ hn]
  rw [he,insert_pad (zp_jdeg _) hu,sample,insert_zp]
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissRoom -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {D J f : Polynomial L} {b w m u n k S h E : ℕ}
  {A : Frame} {z : L}
theorem mono_change (v : Fin 4 → ℕ) (hu : weightedTotalDegree v Q ≤ n + v 0)
    (d : Exp) (a : L) :
    weightedTotalDegree v (changeU Q (monomial d a)) ≤ d 0*n + Finsupp.weight v d := by
  apply wt_subst
  intro e he
  rw [support_monomial] at he
  split at he
  · exact (notMem_empty _ he).elim
  rw [mem_singleton.mp he]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ hu)
    (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 1))))
    (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 2))))
    (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 3)))).trans ?_
  rw [exp_weight,mul_add]
  omega
theorem lift_wt (v : Fin 4 → ℕ) (hd : weightedTotalDegree v (zp D) ≤ n)
    (hj : weightedTotalDegree v (zp J) ≤ n) (hu : degreeOf 0 Q ≤ b) :
    weightedTotalDegree v (liftAt D J b Q) ≤ b*n + weightedTotalDegree v Q := by
  have h₀ := Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg D).le)
  have hl : weightedTotalDegree v (zp D*uVar+zp J) ≤ n + v 0 := by
    refine (wt_add ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
      (hj.trans (Nat.le_add_right ..)))
    exact Nat.add_le_add hd (le_of_eq (wt_var _ _))
  conv_lhs => rw [Q.as_sum,map_sum]
  apply wt_sum
  intro d h
  have hh := degreeOf_le_iff.mp hu d h
  change weightedTotalDegree v (changeU _ (pad _ b _)) ≤ _
  rw [pad_mono,map_mul,change_fixed _ (degree_free h₀ _)]
  refine (weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
    ((weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ hd))
    (mono_change v hl d (Q.coeff d))).trans ?_)
  rw [← add_assoc,← add_mul,Nat.sub_add_cancel hh]
  exact Nat.add_le_add_left (Finset.le_sup h) _
theorem lift_strip (hd : D.natDegree ≤ E) (hj : J.natDegree ≤ E)
    (hq : Q ∈ strip b w S) : liftAt D J b Q ∈ strip b w (S+b*E) := by
  by_cases hn : Q = 0
  · rw [hn,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨hu,hv,hz⟩ := strip_caps hq hn
  have h₀ := (degree0 Q).trans hu
  refine strip_of ?_ ?_ ?_
  · refine (lift_wt _ (zp_jdeg D).le (zp_jdeg J).le h₀).trans ?_
    rwa [mul_zero,zero_add]
  · rw [← weightedTotalDegree_piSingle]
    refine (lift_wt _ (zp_wt _ (by simp [Pi.single_apply]) D).le
      (zp_wt _ (by simp [Pi.single_apply]) J).le h₀).trans ?_
    rwa [mul_zero,zero_add,weightedTotalDegree_piSingle]
  · rw [← weightedTotalDegree_piSingle]
    refine (lift_wt _ (D := D) (J := J) (n := E) ?_ ?_ h₀).trans_lt ?_
    · rw [weightedTotalDegree_piSingle]
      exact (zp_degree D).trans hd
    · rw [weightedTotalDegree_piSingle]
      exact (zp_degree J).trans hj
    · rw [weightedTotalDegree_piSingle,add_comm]
      exact Nat.add_lt_add_right hz _
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissContact -/
section
set_option profiler true
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {D J f : Polynomial L} {b w m u n k S h E : ℕ}
  {A : Frame} {z : L}
def origin : Frame := ⟨0,0,0⟩
theorem shift_origin (P : Panel) : origin.shift P = scale P := by
  have he : origin.shift = scale := by
    ext i : 1
    fin_cases i <;> simp [origin,Frame.center,Frame.fromHere,uVar,xVar,vVar,zVar]
  rw [he]
theorem origin_contact (hf : f.eval 0 = 0) (hp : xVar^m ∣ scale Q) (z : L) :
    Polynomial.X^m ∣ sample f z Q := by
  have hh : origin.hit f z := by simp [origin,Frame.hit,Frame.c,hf]
  simpa [origin] using origin.contact_at hh (show xVar^m ∣ origin.shift Q by rwa [shift_origin])
theorem lift_contact (hu : degreeOf 0 Q ≤ b) (hd : D.eval z ≠ 0)
    (hf : D.eval z * f.eval 0 = J.eval z)
    (hp : xVar^m ∣ scale (liftAt D J b Q)) :
    Polynomial.X^m ∣ sample f z Q := by
  let g := f - Polynomial.C (f.eval 0)
  have hg : g.eval 0 = 0 := by rw [show g = f - Polynomial.C (f.eval 0) from rfl,Polynomial.eval_sub,Polynomial.eval_C,sub_self]
  have he := (insert_liftAt hu g z D J).resolve_right hd
  have hz : J.eval z / D.eval z = f.eval 0 := (div_eq_iff hd).mpr
    (hf.symm.trans (mul_comm ..))
  have hv : g.derivative = f.derivative := by rw [show g = f - Polynomial.C (f.eval 0) from rfl,map_sub,Polynomial.derivative_C,sub_zero]
  rw [hz,show g + Polynomial.C (f.eval 0) = f from sub_add_cancel ..,hv] at he
  have hh := origin_contact hg hp z
  rw [he] at hh
  have hs : IsUnit (Polynomial.C (D.eval z)^b) :=
    ((isUnit_iff_ne_zero.mpr hd).map Polynomial.C).pow _
  exact (hs.dvd_mul_left).mp hh
def targetPoly (A : Frame) (P : Panel) (b : ℕ) : Panel →ₗ[L] Panel :=
  (liftAt (top (A.move P)) (line (A.move P)) b).comp A.move.toLinearMap
theorem miss_contact (hu : jdeg Q ≤ b) (h : Ready (A.move P)) (hs : sample f z P = 0)
    (hm : ¬A.hit f z) (hd : (top (A.move P)).eval z ≠ 0)
    (hp : xVar^m ∣ scale (targetPoly A P b Q)) :
    (Polynomial.X - Polynomial.C A.α)^m ∣ sample f z Q := by
  apply remove_taylor
  rw [← moved]
  exact lift_contact (J := line (A.move P)) (Q := A.move Q) (f := delta A f z)
    ((degree0 _).trans ((A.move_jdeg _).trans hu)) hd
    (by rw [delta_zero]; exact residual_root h hs hm) hp
theorem target_room (he : degreeOf 3 P + 4 ≤ E) (hu : jdeg P ≤ 4)
    (hq : Q ∈ strip b w S) (A : Frame) :
    targetPoly A P b Q ∈ strip b w (S+b+b*E) := by
  have hz := (A.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
  exact lift_strip (D := top (A.move P)) (J := line (A.move P))
    ((Apex.face_degree _ 4 0 0).trans hz) ((Apex.face_degree _ 2 1 1).trans hz)
    (A.move_strip hq)
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissGate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {b w m u n k S h E r μ ν : ℕ}
    {A : I → Frame} {z : L} {q : I → ℕ}
def alt (n t : ℕ) := if n = 4 then t else 0
def quartic (q : I → ℕ) := (univ.filter fun i => q i = 4).card
theorem count_four (q : I → ℕ) : quartic q + cnt q 5 = cnt q 4 := by
  unfold quartic cnt
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> omega
abbrev Report (q : I → ℕ) (b w S m : ℕ) := (i : I) → hub b w S (alt (q i) m)
instance (q : I → ℕ) (b w S m : ℕ) : Module.Finite L (Report q b w S m) := by
  unfold Report
  infer_instance
theorem area_zero (b w : ℕ) : area b w 0 = 0 :=
  Nat.eq_zero_of_le_zero ((area_bound ..).trans (by rw [mul_zero,mul_zero]))
theorem report_cap (q : I → ℕ) (b w S m : ℕ) :
    finrank L (Report q b w S m) ≤ S*(quartic q * area b w m) := by
  let _ : ∀ i : I, Module.Free L (hub b w S (alt (q i) m)) := fun i => inferInstance
  rw [finrank_pi_fintype]
  refine (sum_le_sum (s := univ) fun i _ => hub_rank b w S (alt (q i) m)).trans ?_
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  have ht (i : I) : area b w (alt (q i) m) = if q i = 4 then area b w m else 0 := by
    unfold alt
    split
    · rfl
    · exact area_zero ..
  simp only [ht,← sum_filter,sum_const,smul_eq_mul,quartic,le_refl]
def gate (A : I → Frame) (q : I → ℕ) (he : degreeOf 3 P + 4 ≤ E)
    (hu : jdeg P ≤ 4) (b w S h m : ℕ) :
    box b w S h →ₗ[L] Report q b w (S+b+b*E) m :=
  LinearMap.pi fun i =>
    ((trim (alt (q i) m)).comp (scale.toLinearMap.comp
      ((targetPoly (A i) P b).comp (box b w S h).subtype))).codRestrict _
      fun Q => scale_room (target_room he hu (box_strip Q.property) (A i)) _
theorem gate_zero {he : degreeOf 3 P + 4 ≤ E} {hu : jdeg P ≤ 4}
    {Q : box b w S h} (hz : gate A q he hu b w S h m Q = 0) (i : I) :
    xVar^(alt (q i) m) ∣ scale (targetPoly (A i) P b Q.val) :=
  trim_zero.mp (congrArg Subtype.val (congrFun hz i))
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissFailure -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {b w m u n k S h E r μ ν : ℕ}
    {A : I → Frame} {z : L} {q : I → ℕ}
variable {f : K → Polynomial L} {Γ : Finset K}
def failure (P : Panel) (A : I → Frame) (q : I → ℕ) (g : Polynomial L) (z : L)
    (i : I) := q i = 4 ∧ ¬(A i).hit g z ∧ (top ((A i).move P)).eval z = 0
def lost (P : Panel) (A : I → Frame) (q : I → ℕ) (g : Polynomial L) (z : L) :=
  (univ.filter (failure P A q g z)).card
def bad (ν : ℕ) (P : Panel) (A : I → Frame) (q : I → ℕ)
    (f : K → Polynomial L) (Γ : Finset K) :=
  Γ.filter fun z => ν < lost P A q (f z) (label z)
theorem failure_bound (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (hf : Solves f Γ P) (i : I) :
    (Γ.filter fun z => failure P A q (f z) (label z) i).card ≤
      if 5 ≤ Axis.Forced.bump q i then E else 0 := by
  by_cases hq : q i = 4
  · rw [ite_eq_left (show 5 ≤ Axis.Forced.bump q i by rw [Axis.Forced.bump,hq])]
    have hm := ready hi hu hv (A := A i) ((pow_dvd_pow _ hq.ge).trans (hh.vanish i))
    have hd := ((A i).move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
    rcases hm.nonempty with hn|hn
    · refine (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
        label.injective.injOn ?_).trans ((Apex.face_degree ..).trans hd)
      intro z hz
      obtain ⟨hz,_,hmiss,hzero⟩ := mem_filter.mp hz
      rw [← residual_root hm (hf z hz) hmiss,hzero,zero_mul]
    · refine (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
        label.injective.injOn ?_).trans ((Apex.face_degree ..).trans hd)
      exact fun _ hz => (mem_filter.mp hz).2.2.2
  · simp [failure,hq]
theorem bad_price (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (hf : Solves f Γ P) (ν : ℕ) :
    (ν+1)*(bad ν P A q f Γ).card ≤ cnt q 4 * E := by
  rw [← Axis.Forced.bump_eq]
  exact charge_select Γ (Axis.Forced.bump q)
    (fun z => failure P A q (f z) (label z)) (failure_bound hi hu hv he hh hf)
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissCredit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {P Q : Panel} {b w m u n k S h E r μ ν : ℕ}
    {A : I → Frame} {z : L} {q : I → ℕ}
variable {f : Polynomial L}
def need (n m u r : ℕ) := (m + if 5 ≤ n then u else 0) + alt n r
def plan (q : I → ℕ) (b w m u r : ℕ) : Scheme :=
  ⟨b,w,fun i => need (q i) m u r⟩
def weight (P : Panel) (A : I → Frame) (q : I → ℕ) (f : Polynomial L) (z : L)
    (m u r : ℕ) (i : I) :=
  (if (A i).hit f z then (m + if 5 ≤ q i then u else 0) else 0) +
    if failure P A q f z i then 0 else alt (q i) r
theorem balance (P : Panel) (A : I → Frame) (q : I → ℕ) (f : Polynomial L) (z : L)
    (b w m u r : ℕ) :
    (boost q b w m u).credit A f z + r*quartic q =
      (∑ i, weight P A q f z m u r i) + r*lost P A q f z := by
  unfold Scheme.credit quartic lost
  rw [Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : failure P A q f z i
  · simp [weight,boost,h,h.1]
  · by_cases he : q i = 4 <;> simp [weight,boost,h,alt,he]
theorem credit (hs : target ≤ score A f z) (hl : lost₄ A f z q ≤ μ)
    (hr : lost P A q f z ≤ ν) (m u r : ℕ) :
    m*target + u*(cnt q 5-μ) + r*(quartic q-ν) ≤
      ∑ i, weight P A q f z m u r i := by
  rw [Nat.mul_sub r]
  apply gain_arith (balance P A q f z 0 0 m u r) (gain_floor hs hl 0 0 m u)
    (Nat.mul_le_mul_left r hr)
  exact Nat.mul_le_mul_left _ (card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
theorem order (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q) (he : sample f z P = 0) (hq : jdeg Q ≤ b)
    (ht : trained₄ A q (plan q b w m u r) P Q)
    (hg : ∀ i, xVar^(alt (q i) r) ∣ scale (targetPoly (A i) P b Q)) (i : I) :
    (Polynomial.X - Polynomial.C (A i).α)^(weight P A q f z m u r i) ∣ sample f z Q := by
  by_cases hm : (A i).hit f z
  · obtain ⟨M,hM⟩ := ht i
    have hx := (A i).contact_at hm hM
    rw [map_sub,map_mul,he,zero_mul,sub_zero] at hx
    rw [weight,ite_eq_left hm,ite_eq_right (show ¬failure P A q f z i from
      fun h => h.2.1 hm)]
    exact hx
  · by_cases h₄ : q i = 4
    · by_cases hd : (top ((A i).move P)).eval z = 0
      · rw [weight,ite_eq_right hm,ite_eq_left (show failure P A q f z i from ⟨h₄,hm,hd⟩),
          zero_add,pow_zero]
        exact one_dvd _
      · rw [weight,ite_eq_right hm,ite_eq_right (show ¬failure P A q f z i from
          fun h => hd h.2.2),zero_add]
        exact miss_contact hq (ready hi hu hv ((pow_dvd_pow _ h₄.ge).trans (hh.vanish i)))
          he hm hd (hg i)
    · simp [weight,hm,alt,h₄]
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissTrain -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
def depth (q : I → ℕ) (m u l k a μ ν : ℕ) :=
  m*target + u*(cnt q 5-μ) + l*(quartic q-ν) + k*a
def fee (q : I → ℕ) (b v S l E : ℕ) :=
  (S+b+b*E)*(quartic q * area b v l)
theorem train {A : I → Frame} {J : Switch} (hJ : Layout J a)
    (hi : Irreducible P) (hj : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q)
    (hb : Bounds (plan q b v m u l) P k S h)
    (hc : fits P (plan q b v m u l) q S h a k (fee q b v S l E)) :
    ∃ Q ∈ box b v S h, ¬P ∣ Q ∧ trained₄ A q (plan q b v m u l) P Q ∧
      residue J P Q b k ∧ ∀ i, xVar^(alt (q i) l) ∣ scale (targetPoly (A i) P b Q) := by
  have hd := report_cap q b v (S+b+b*E) l
  obtain ⟨Q,hnd,ht,hr,hg⟩ := @Congruence.train P a k S J h (plan q b v m u l) q A hJ hi hj hv hh hb
    (Report q b v (S+b+b*E) l) inferInstance inferInstance inferInstance
    (gate A q he hj.le b v S h l) (lt_of_le_of_lt (Nat.add_le_add_left hd _) hc)
  exact ⟨Q,Q.property,hnd,ht,hr,gate_zero hg⟩
theorem fixed (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (ha : Function.Injective fun i => (frame r B V F w i).α)
    (hz : z ∈ t) (hi : Irreducible P) (hj : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hex : Exact (frame r B V F w) P q)
    (he : sample (raw f z) (label z) P = 0) (hq : jdeg Q ≤ b)
    (ht : trained₄ (frame r B V F w) q (plan q b v m u l) P Q)
    (hr : residue (bank B V F w) P Q b k)
    (hg : ∀ i, xVar^(alt (q i) l) ∣ scale (targetPoly (frame r B V F w i) P b Q))
    (hl : lost₄ (frame r B V F w) (raw f z) (label z) q ≤ μ)
    (hm : lost P (frame r B V F w) q (raw f z) (label z) ≤ ν)
    (hx : Pressure.ht Q < depth q m u l k a μ ν) : sample (raw f z) (label z) Q = 0 := by
  by_contra hn
  have hd := residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
    (bank_coprime hh hz _) hj hq he
  rw [bank_value hh] at hd
  have hy := floor_degree ha (ho.degree hh hz) hn hd (lift_clean (hh.safe z hz))
    _ (order hi hj.le hv hex he hq ht hg)
  rw [lift_degree,hh.height z hz] at hy
  exact hx.not_ge ((Nat.add_le_add_right (credit (ho.hits hh hz) hl hm _ _ _) _).trans hy)
end Miss
end Pressure
end Quartz71
end
end
