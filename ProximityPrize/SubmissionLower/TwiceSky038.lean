-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky071
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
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
theorem report_upper (hu : u ≤ S) (hu' : u ≤ 448) :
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
theorem Layout.cut_box (hJ : Layout J a) (hb : b ≤ 448) (hh : h ≤ 80000000)
    (hq : Q ∈ box b w S h) (u : ℕ) :
    cut J.F u (transform J.B J.G b Q) ∈ report J.F u (w+1) (S+b) 100000000 := by
  by_cases hn : Q = 0
  · rw [hn,map_zero,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₃,h₂⟩ := box_caps hq hn
  obtain ⟨hv,hx,hz⟩ := hJ.transform_cap h₀
  exact cut_mem (by omega) (by omega) (by omega) _ _
theorem Layout.cut_cone (hJ : Layout J a) (hb : 4 ≤ b) (hu : u ≤ 448)
    (hj : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hx : ht P ≤ 900000)
    (hm : M ∈ cone (u-4) w (S-degreeOf 3 P) a) :
    cut J.F u (transform J.B J.G 4 P*M) ∈ report J.F u (w+1) (S+b) 100000000 := by
  by_cases hn : M = 0
  · rw [hn,mul_zero,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨_,h₁,h₂,h₃⟩ := cone_caps hm hn
  obtain ⟨hv',hx',hz⟩ := hJ.transform_cap hj
  have ha := Nat.mul_le_mul hJ.bound (show u-4 ≤ 448 by omega)
  apply cut_mem <;> exact (degreeOf_mul_le ..).trans_lt (by omega)
def adjust (J : Switch) (P : Panel) (a b w u S h : ℕ) :
    box b w S h × cone (u-4) w (S-degreeOf 3 P) a →ₗ[L] Panel :=
  (transform J.B J.G b).comp ((box b w S h).subtype.comp (LinearMap.fst L _ _)) -
  (LinearMap.mulLeft L (transform J.B J.G 4 P)).comp
    ((cone (u-4) w (S-degreeOf 3 P) a).subtype.comp (LinearMap.snd L _ _))
def gate (hJ : Layout J a) (hb : 4 ≤ b) (hb' : b ≤ 448) (hu : u ≤ 448)
    (hj : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hx : ht P ≤ 900000)
    (hh : h ≤ 80000000) (w S : ℕ) :
    box b w S h × cone (u-4) w (S-degreeOf 3 P) a →ₗ[L]
      report J.F u (w+1) (S+b) 100000000 :=
  ((cut J.F u).comp (adjust J P a b w u S h)).codRestrict _ fun y => by
    change cut J.F u (transform J.B J.G b y.1.val - transform J.B J.G 4 P*y.2.val) ∈ _
    rw [map_sub]
    exact Submodule.sub_mem _ (hJ.cut_box hb' hh y.1.property u)
      (hJ.cut_cone hb hu hj hv hx y.2.property)
variable {hJ : Layout J a} {hb : 4 ≤ b} {hb' : b ≤ 448} {hu : u ≤ 448}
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
    (hu : u ≤ 448) (hs : u ≤ S+p.B) {extra : ℕ} (hc : fits P p q S h a u extra) :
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
  size : p.B+3*p.w ≤ 448
  min : 4 ≤ u
  max : u ≤ 448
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
  have hb' : p.B ≤ 448 := (Nat.le_add_right ..).trans hb.size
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
end Twice
