-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart069
import Mathlib.LinearAlgebra.Vandermonde

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Filtration
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι : Type*} {d B W m D L t g r A : ℕ}
variable {P Q H : DifferentialPolynomial F d} {x : ι ↪ F} {y : ι → F} {a : F}
def jets (d : ℕ) (a : F) (f : (Polynomial F)) : Fin (d+1) → F :=
  fun i => (Polynomial.hasseDeriv i.val f).eval a
theorem face_ray (a : F) (f : (Polynomial F)) (b : Fin (d+1) → F) (P : DifferentialPolynomial F d) :
    rayHom (jets d a f) b (face d a P) =
      Koala73.ray (MvPolynomial.map Polynomial.C P) a 0 0 f b := by
  unfold Koala73.ray face
  induction P using MvPolynomial.induction_on with
  | C r => simp [rayHom,algebraMap_eq]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,aeval_X,map_X,eval₂Hom_X']
    cases j <;> simp [rayHom,jets]
theorem face_thick [Infinite F] (ha : ∀ i, x i≠a)
    (hp : P∈layer x y d m W B D L) (s : Finset ι) (hs : 0<s.card)
    {f : (Polynomial F)} (hf : f.natDegree ≤ D)
    (hw : ∀ i ∈ s, f.eval (x i) = y i)
    (hd : s.card ≤ D+g) (ht : L+g*t ≤ m*s.card) (he : 0<L) :
    face d a P ∈ thick (jets d a f) (t+1) := by
  obtain ⟨hv,hc⟩ := layer_iff.mp hp
  apply thick_of_rays
  intro b
  rw [face_ray]
  refine Diagonal.force_ray (x:=x) (u:=y) (v:=fun _ => 0) _ ?_ ?_
    s hs hf a 0 0 (fun i _ => ha i) b ?_ hd ht he
  · intro i
    simpa only [map_zero,mul_zero,add_zero] using
      SatisfiesLocalConstraints.map Polynomial.C _ _ _ _ (hc i)
  · intro l hl
    exact source_eval ((mem_restrictSupport_iff F).mp hv (MvPolynomial.support_map_subset Polynomial.C P hl))
  · intro i hi
    rw [hw i hi,zero_mul,add_zero]
end Koala73.Filtration
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Filtration
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι : Type*} {d B W m D L t g r A : ℕ}
variable {P Q H : DifferentialPolynomial F d} {x : ι ↪ F} {y : ι → F} {a : F}
def cap (W B : ℕ) (p : Form F d) :=
  WeightCap (fun _ => 1) B p ∧ WeightCap Fin.val W p
theorem face_cap_aux (v : Fin (d+1) → ℕ) (a : F)
    (hp : WeightCap (fun | none => 0 | some i => v i) B P) :
    WeightCap v B (face d a P) := by
  refine hp.substitute (face d a).toRingHom (fun c => ?_) (fun i => ?_)
  · change WeightCap v 0 (face d a (C c))
    rw [show face d a (C c) = C c from (face d a).commutes _]
    exact WeightCap.const _
  change WeightCap v _ (face d a (X i))
  rw [face,aeval_X]
  cases i with
  | none => exact WeightCap.const _
  | some i => exact WeightCap.var _
theorem face_cap (a : F) (hp : P∈layer x y d m W B D (L+1)) :
    cap W B (face d a P) := by
  obtain ⟨hb,hw,_⟩ := domain_iff.mp (layer_iff.mp hp).1
  exact ⟨face_cap_aux _ a (Loom.cap_equiv.mp hb),
    face_cap_aux _ a (Loom.cap_equiv.mp hw)⟩
theorem cap.pd {p : Form F d} (hp : cap W B p) (i : Fin (d+1)) :
    cap W B (pderiv i p) :=
  ⟨(hp.1.pd i).mono (Nat.sub_le _ _),(hp.2.pd i).mono (Nat.sub_le _ _)⟩
theorem embed_cap_aux (v : JetVariable d → ℕ) {f : Form F d}
    (hp : WeightCap (fun i => v (some i)) B f) :
    WeightCap v B (rename some f) := by
  refine hp.substitute (rename some).toRingHom (fun c => ?_) (fun i => ?_)
  · change WeightCap v 0 (rename some (C c))
    rw [rename_C]
    exact WeightCap.const _
  change WeightCap v _ (rename some (X i))
  rw [rename_X]
  exact WeightCap.var _
theorem embed_cap {p : Form F d} (hp : cap W B p) :
    rename some p ∈ domain F d W B 0 1 := by
  apply domain_iff.mpr
  refine ⟨Loom.cap_equiv.mpr (embed_cap_aux _ hp.1),Loom.cap_equiv.mpr (embed_cap_aux _ hp.2),
    Loom.cap_equiv.mpr (embed_cap_aux _ ?_)⟩
  intro u _
  rw [Finsupp.weight_eq_sum]
  simp [flat]
theorem face_embed (a : F) (p : Form F d) :
    face d a (rename some p) = p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [rename_C]; exact (face d a).commutes r
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p j hp => rw [map_mul,map_mul,hp,rename_X,face,aeval_X];rfl
end Koala73.Filtration
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Filtration
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι : Type*} {d B W m D L t g r A : ℕ}
variable {P Q H : DifferentialPolynomial F d} {x : ι ↪ F} {y : ι → F} {a : F}
variable {p h : Form F d} {S : Set (Fin (d+1) → F)} {l M E T q w : ℕ}
  {i : Fin (d+1)}
def common (S : Set (Fin (d+1) → F)) (W B T : ℕ) (h : Form F d) :=
  ∀ p : Form F d, cap W B p → (∀ z ∈ S, p ∈ thick z T) → h ∣ p
theorem common_power [CharP F l] (hp : cap W B p) (hh : Prime h) (hi : pderiv i h ≠ 0)
    (hc : common S W B T h) (ht : t < l)
    (hx : ∀ z ∈ S, p ∈ thick z (T+t)) : h^(t+1) ∣ p := by
  induction t generalizing p with
  | zero => rw [pow_one]; exact hc p hp hx
  | succ t ih =>
    refine raise_power hh hi ht (ih hp (by omega) ?_) (ih (hp.pd i) (by omega) ?_)
    · exact fun z hz => thick_anti z (by omega : T+t ≤ T+(t+1)) (hx z hz)
    exact fun z hz => partial_thick _ (hx z hz)
theorem weight_pow {σ : Type*} (u : σ → ℕ) {p : MvPolynomial σ F}
    (hp : p ≠ 0) (n : ℕ) :
    weightedTotalDegree u (p^n) = n*weightedTotalDegree u p := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    exact Nat.eq_zero_of_le_zero (Loom.cap_equiv.mpr WeightCap.one)
  | succ n ih =>
    rw [pow_succ,Loom.weight_mul _ (pow_ne_zero n hp) hp,ih,Nat.succ_mul]
def volume (d W B w q j : ℕ) :=
  if j*w≤W ∧ j*q≤B then srcCost d (W-j*w) (B-j*q) 1 0 else 0
abbrev multiples (W B : ℕ) (h : Form F d) :=
  (domain F d W B 0 1).map ((LinearMap.mulLeft F h).comp (face d 0).toLinearMap)
theorem of_cap_mul {v : Form F d} (hv : cap W B v) (h : Form F d) :
    h*v ∈ multiples W B h := by
  refine ⟨rename some v,embed_cap hv,?_⟩
  change h * face d 0 (rename some v) = h*v
  rw [face_embed]
theorem multiple_rank (h : Form F d) (W B : ℕ) :
    finrank F (multiples W B h) ≤ srcCost d W B 1 0 := by
  rw [←domain_dim F]
  exact Submodule.finrank_map_le _ _
theorem power_rank {U : Submodule F (Form F d)} (hh : h≠0)
    (hw : w ≤ weightedTotalDegree Fin.val h)
    (hq : q ≤ weightedTotalDegree (fun _ => 1) h)
    (hu : ∀ p ∈ U, cap W B p ∧ h^r ∣ p) :
    finrank F U ≤ volume d W B w q r := by
  have ha (p) (hp : p∈U) (hn : p≠0) :
      (r*w≤W ∧ r*q≤B) ∧ p ∈ multiples (W-r*w) (B-r*q) (h^r) := by
    obtain ⟨⟨hb,hl⟩,v,rfl⟩ := hu p hp
    have hv := right_ne_zero_of_mul hn
    rw [←Loom.cap_equiv,Loom.weight_mul _ (pow_ne_zero r hh) hv,weight_pow _ hh] at hb hl
    have hw' := Nat.mul_le_mul_left r hw
    have hq' := Nat.mul_le_mul_left r hq
    refine ⟨by omega,of_cap_mul ⟨Loom.cap_equiv.mp ?_,Loom.cap_equiv.mp ?_⟩ _⟩ <;> omega
  unfold volume
  split
  · refine (Submodule.finrank_mono ?_).trans (multiple_rank (h^r) (W-r*w) (B-r*q))
    intro p hp
    by_cases hn : p=0
    · rw [hn];exact Submodule.zero_mem _
    exact (ha p hp hn).2
  next hn =>
    have hz : U=⊥ := eq_bot_iff.mpr fun p hp => by
      have h₀ : p=0 := Classical.byContradiction fun h' => hn (ha p hp h').1
      rw [h₀];exact Submodule.zero_mem _
    rw [hz,finrank_bot]
end Koala73.Filtration
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Filtration
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι : Type*} {d B W m D L t g r A : ℕ}
variable {P Q H : DifferentialPolynomial F d} {x : ι ↪ F} {y : ι → F} {a : F}
variable {U : ℕ → ℕ}
theorem bound_add (L k c : ℕ)
    (h : ∀ i < L+k, U (i+1) ≤ c + U i) :
    U (L+k) ≤ U L + k*c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,Nat.succ_mul]
    have := ih (fun i hi => h i (by omega))
    exact (h (L+k) (by omega)).trans (by omega)
theorem bill_layers (U fee : ℕ → ℕ) (g E M : ℕ)
    (h₀ : U 0=0)
    (h : ∀ t ≤ M, ∀ i < E-g*t, U (i+1) ≤ fee t + U i)
    (hlast : fee M=0 ∨ E ≤ g*M) :
    U E ≤ g * ∑ j ∈ range M, fee j := by
  suffices ∀ k t : ℕ, t+k=M → U (E-g*t) ≤ g * ∑ j ∈ range k, fee (t+j) by
    simpa only [mul_zero,Nat.sub_zero,zero_add] using this M 0 (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    rw [Nat.add_zero] at ht
    subst t
    rw [sum_range_zero,mul_zero]
    rcases hlast with hlast|hlast
    · have hb := bound_add 0 (E-g*M) (fee M) (fun i hi => h M le_rfl i (by omega))
      simpa only [h₀,hlast,mul_zero,zero_add] using hb
    rw [Nat.sub_eq_zero_of_le hlast,h₀]
  | succ k ih =>
    intro t ht
    rw [sum_range_succ',Nat.add_zero,mul_add]
    have hp := ih (t+1) (by omega)
    simp only [Nat.add_right_comm t 1, Nat.add_assoc] at hp
    let a := E-g*(t+1)
    let b := E-g*t-a
    have he : a+b=E-g*t := by dsimp [a,b];rw [Nat.mul_succ];omega
    have hb : b≤g := by dsimp [b,a];rw [Nat.mul_succ];omega
    have hh := bound_add a b (fee t) (fun i hi => h t (by omega) i (he ▸ hi))
    rw [he] at hh
    exact hh.trans (Nat.add_le_add hp (Nat.mul_le_mul_right _ hb))
end Koala73.Filtration
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Filtration
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι : Type*} {d B W m D L t g r A : ℕ}
variable {P Q H : DifferentialPolynomial F d} {x : ι ↪ F} {y : ι → F} {a : F}
variable {p h : Form F d} {S : Set (Fin (d+1) → F)} {l M E T q w : ℕ}
  {i : Fin (d+1)}
def realized (x : ι ↪ F) (y : ι → F) (a : F) (D A : ℕ)
    (S : Set (Fin (d+1) → F)) :=
  ∀ z ∈ S, ∃ (f : (Polynomial F)) (s : Finset ι), jets d a f = z ∧
    f.natDegree ≤ D ∧ s.card=A ∧ ∀ i ∈ s, f.eval (x i) = y i
theorem projected [Infinite F] (ha : ∀ i, x i ≠ a)
    (hz : realized x y a D A S) (hd : A≤D+g)
    (ht : L+1+g*t ≤ m*A)
    (hp : p ∈ (layer x y d m W B D (L+1)).map (face d a).toLinearMap) :
    cap W B p ∧ ∀ z ∈ S, p ∈ thick z (t+1) := by
  obtain ⟨P,hP,rfl⟩ := hp
  refine ⟨face_cap a hP,?_⟩
  intro z hs
  obtain ⟨f,s,rfl,hf,rfl,hw⟩ := hz z hs
  refine face_thick ha hP s ?_ hf hw hd ht (by omega)
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,mul_zero] at ht
  omega
theorem buffered [CharP F l] (hp : cap W B p) (hh : Prime h) (hi : pderiv i h ≠ 0)
    (hc : common S W B (T+1) h) (ht : t < l)
    (hx : ∀ z ∈ S, p ∈ thick z (t+1)) : h^(t+1-T) ∣ p := by
  by_cases he : t<T
  · rw [Nat.sub_eq_zero_of_le he,pow_zero];exact one_dvd _
  rw [show t+1-T=t-T+1 by omega]
  exact common_power hp hh hi hc (by omega) (fun z hz =>
    (show T+1+(t-T)=t+1 by omega).symm ▸ hx z hz)
end Koala73.Filtration
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Filtration
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι : Type*} {d B W m D L t g r A : ℕ}
variable {P Q H : DifferentialPolynomial F d} {x : ι ↪ F} {y : ι → F} {a : F}
def cells (U V : ℕ → ℕ → ℕ) (d W B w q j : ℕ) :=
  if j*w ≤ W ∧ j*q ≤ B then scan U V d (B-j*q) (W-j*w) else 0
def layers (U V : ℕ → ℕ → ℕ) (d W B w q M : ℕ) :=
  sumNat (fun j => cells U V d W B w q (j+1)) M
theorem layers_correct {U V : ℕ → ℕ → ℕ} (hu : TableOK U d L) (ht : trails U V d L)
    (hw : W<L) (B w q M : ℕ) :
    layers U V d W B w q M = ∑ j ∈ range M, volume d W B w q (j+1) := by
  rw [layers,sumNat_eq]
  apply sum_congr rfl
  intro i _
  rw [cells,volume,scan_correct hu ht (by omega)]
variable {h : Form F d} {S : Set (Fin (d+1) → F)} {l w q M : ℕ} {i : Fin (d+1)}
end Koala73.Filtration
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Filtration
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {ι : Type*} {d B W m D L t g r A : ℕ}
variable {P Q H : DifferentialPolynomial F d} {x : ι ↪ F} {y : ι → F} {a : F}
variable {p h : Form F d} {S : Set (Fin (d+1) → F)} {l M E T q w : ℕ}
  {i : Fin (d+1)}
theorem degree_le {p : Form F d} (hp : WeightCap (fun _ => 1) B p) : p.totalDegree ≤ B := by
  apply Finset.sup_le
  intro j hj
  change Finsupp.degree j ≤ B
  rw [Finsupp.degree_eq_weight_one]
  exact hp j hj
variable [Infinite F] [Fintype ι] [CharP F l]
end Koala73.Filtration
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Window
open MvPolynomial Finset Module Matrix Koala73.Geometry
open scoped Polynomial Classical
variable {k σ ι : Type*} [Field k] {e d b m n : ℕ}
local notation "R" => MvPolynomial σ k
variable {T : Finset ι} {v c : ι → k}
def dual (T : Finset ι) (v : ι → k) (x : ι) : k :=
  (∏ y ∈ T.erase x, (v x - v y))⁻¹
theorem dual_ne (hv : Function.Injective v) {x : ι} (_hx : x ∈ T) : dual T v x ≠ 0 := by
  apply inv_ne_zero
  exact prod_ne_zero_iff.mpr fun y hy ↦ sub_ne_zero.mpr
    (fun h ↦ (mem_erase.mp hy).1 (hv h).symm)
theorem zero_moment (hv : Function.Injective v) (hn : n+1 < T.card) :
    ∑ x ∈ T, dual T v x * v x^n = 0 := by
  have he := Lagrange.coeff_eq_sum (hv.injOn (s:=↑T)) (P:=Polynomial.X ^ n)
    (by rw [Polynomial.degree_X_pow];exact_mod_cast (by omega : n < T.card))
  rw [Polynomial.coeff_X_pow,ite_eq_right (by omega)] at he
  rw [he]
  apply sum_congr rfl
  intro x hx
  rw [Polynomial.eval_pow,Polynomial.eval_X,div_eq_mul_inv,mul_comm,dual]
def moment (T : Finset ι) (v : ι → k) (i j : ℕ) : k :=
  ∑ x ∈ T, dual T v x * (v x)⁻¹ ^ (i+1) * v x^j
theorem moment_zero (hv : Function.Injective v) (hn : ∀ x ∈ T, v x ≠ 0)
    (i j : ℕ) (hj : j ≤ T.card-1) (hi : i < j) : moment T v i j = 0 := by
  have ht : j - (i+1) + 1 < T.card := by omega
  rw [←zero_moment hv ht]
  unfold moment
  refine sum_congr rfl fun x hx => ?_
  rw [mul_assoc,inv_pow,mul_comm ((v x^(i+1))⁻¹),
    ←pow_sub₀ _ (hn x hx) (by omega : i+1 ≤ j)]
end Koala73.Window
end
end
