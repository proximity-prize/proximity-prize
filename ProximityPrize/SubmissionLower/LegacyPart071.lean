import ProximityPrize.SubmissionLower.LegacyPart031
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Vandermonde

set_option Elab.async true

section GroupLegacyPart069
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
namespace Koala73.Filtration
open Finset
variable {U V : ℕ → ℕ → ℕ} {D L B W d k : ℕ}
def trails (U V : ℕ → ℕ → ℕ) (D L : ℕ) :=
  allNat (fun k => allNat (fun v => V (k+1) v == U D v + V (k+1) (v-(k+1))) (L+1)) D
theorem trail_step (ht : trails U V D L) {v : ℕ} (hk : 1≤k) (hle : k≤D) (hv : v≤L) :
    (U D v : ℤ) = V k v - (V k (v-k) : ℤ) := by
  cases k with
  | zero => omega
  | succ k =>
    have := beq_iff_eq.mp (allNat_get (allNat_get ht k (by omega)) v (by omega))
    omega
def tower (U V : ℕ → ℕ → ℕ) (D B : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, 0, v => ↑((B+1) * U D v)
  | 0, k+1, v => (V (k+1) v : ℤ) - ↑(V (k+1) (v-(B+1)*(k+1)))
  | d+1, k, v => tower U V D B d k v - tower U V D B d (k+1) (v-(d+1))
theorem tower_correct (ht : trails U V D L) (B : ℕ) {v : ℕ}
    (hd : d+k≤D) (hv : v≤L) :
    tower U V D B d k v =
      ∑ i ∈ range (B+1), boxDiff d i (fun n => (U D n : ℤ)) (v-i*k) := by
  induction d generalizing v k with
  | zero =>
    cases k with
    | zero => simp [tower,boxDiff]
    | succ k =>
      rw [tower]
      simp only [boxDiff]
      have he (i : ℕ) : (U D (v-i*(k+1)) : ℤ) =
          (V (k+1) (v-i*(k+1)) : ℤ) - V (k+1) (v-(i+1)*(k+1)) := by
        rw [trail_step ht (Nat.succ_pos k) (by omega) (by omega),Nat.succ_mul i,Nat.sub_sub]
      simp only [he]
      symm
      simpa only [zero_mul,Nat.sub_zero] using
        sum_range_sub' (fun i => (V (k+1) (v-i*(k+1)) : ℤ)) (B+1)
  | succ d ih =>
    rw [tower,ih (by omega) hv,ih (by omega) (by omega),←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [boxDiff,Nat.mul_succ,show v-(d+1)-(i*k+i)=v-i*k-(i+d+1) by omega]
def scan (U V : ℕ → ℕ → ℕ) (d B W : ℕ) :=
  (tower U V d B d 0 (W+1)-tower U V d B d 0 W).toNat
theorem scan_correct (hu : TableOK U D L) (ht : trails U V D L) (hw : W<L) (B : ℕ) :
    scan U V D B W = srcCost D W B 1 0 := by
  unfold scan
  rw [tower_correct ht _ le_rfl hw,tower_correct ht _ le_rfl hw.le,←sum_sub_distrib]
  simp only [mul_zero,Nat.sub_zero,hu.correct _ _ _ le_rfl hw,
    hu.correct _ _ _ le_rfl hw.le,mass_succ,Int.natCast_add,add_sub_cancel_left]
  rw [← Nat.cast_sum,Int.toNat_natCast]
  simp [srcCost]
end Koala73.Filtration
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Loom
open Finset
open scoped Classical
variable {a b c d e s i j k m n r u v t w : ℕ}
open MvPolynomial Geometry
variable {σ F : Type*} [Field F] {wt : σ → ℕ} {P Q : MvPolynomial σ F}
theorem cap_equiv : weightedTotalDegree wt P ≤ n ↔ WeightCap wt n P := Finset.sup_le_iff
theorem highest (wt : σ → ℕ) (P : MvPolynomial σ F) :
    WeightCap wt (weightedTotalDegree wt P) P := cap_equiv.mp le_rfl
abbrev crest (wt : σ → ℕ) (P : MvPolynomial σ F) :=
  weightedHomogeneousComponent wt (weightedTotalDegree wt P) P
theorem crest_ne (wt : σ → ℕ) (h : P≠0) : crest wt P ≠ 0 := by
  obtain ⟨e,he,hg⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr h) (Finsupp.weight wt)
  have hh : Finsupp.weight wt e=weightedTotalDegree wt P := hg.symm
  have hx : e ∈ (crest wt P).support := by
    rwa [mem_support_iff,crest,coeff_weightedHomogeneousComponent,ite_eq_left hh,←mem_support_iff]
  exact support_nonempty.mp ⟨e,hx⟩
theorem crest_coeff {e : σ →₀ ℕ}
    (h : Finsupp.weight wt e = weightedTotalDegree wt P + weightedTotalDegree wt Q) :
    (P*Q).coeff e=(crest wt P*crest wt Q).coeff e := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨x,y⟩ hxy
  simp only [crest,coeff_weightedHomogeneousComponent]
  replace hxy : x+y=e := mem_antidiagonal.mp hxy
  rw [← hxy,map_add] at h
  by_cases hp : P.coeff x=0
  · simp [hp]
  by_cases hq : Q.coeff y=0
  · simp [hq]
  have h₁ := le_weightedTotalDegree wt (mem_support_iff.mpr hp)
  have h₂ := le_weightedTotalDegree wt (mem_support_iff.mpr hq)
  rw [ite_eq_left (by omega : Finsupp.weight wt x=weightedTotalDegree wt P),
      ite_eq_left (by omega : Finsupp.weight wt y=weightedTotalDegree wt Q)]
theorem weight_mul (wt : σ → ℕ) (hp : P≠0) (hq : Q≠0) :
    weightedTotalDegree wt (P*Q)=weightedTotalDegree wt P+weightedTotalDegree wt Q := by
  refine le_antisymm (cap_equiv.mpr ((highest wt P).mul (highest wt Q))) ?_
  obtain ⟨e,he⟩ := support_nonempty.mpr (mul_ne_zero (crest_ne wt hp) (crest_ne wt hq))
  have h₁ : IsWeightedHomogeneous wt (crest wt P) (weightedTotalDegree wt P) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have h₂ : IsWeightedHomogeneous wt (crest wt Q) (weightedTotalDegree wt Q) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have hh := h₁.mul h₂ (mem_support_iff.mp he)
  have hd : e ∈ (P*Q).support := by rwa [mem_support_iff,crest_coeff hh,←mem_support_iff]
  exact hh ▸ le_weightedTotalDegree wt hd
end Koala73.Loom
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Diagonal
open Geometry Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative Finset Module
open Polynomial.Bivariate
open scoped Classical
variable {F E : Type*} [Field F] [Field E] {ι : Type*} {g D L d m t W B H : ℕ}
section
variable {k : Type*} [CommRing k]
theorem swap_dvd {P : k[X][X]} {x : k}
    (h : (X-C (C x))^m ∣ P) (j : ℕ) :
    (X-C x)^m ∣ (swap P).coeff j := by
  obtain ⟨q,hq⟩ := h
  rw [hq,map_mul,map_pow,map_sub,swap_Y,swap_C_C,←map_sub (C : k[X] →+* k[X][X]),←map_pow (C : k[X] →+* k[X][X]),coeff_C_mul]
  exact dvd_mul_right _ _
def pencil (f h : k[X]) : k[X][X] := f.map C + (X : k[X]) • h.map C
theorem pencil_swap (f h : k[X]) (i : ℕ) :
    swap (hasseDeriv i (pencil f h)) = C (hasseDeriv i f) + X * C (hasseDeriv i h) := by
  unfold pencil
  rw [map_add, map_smul,hasseDeriv_map,hasseDeriv_map,smul_eq_C_mul,map_add,
    map_mul,swap_X,swap_map_C,swap_map_C]
def pencilSeed (z β : k) : k[X] →+* k[X] :=
  eval₂RingHom C (C z + X * C β)
@[simp] theorem seed_C (z β u : k) : pencilSeed z β (C u) = C u :=
  eval₂_C _ _
@[simp] theorem seed_X (z β : k) : pencilSeed z β X = C z + X * C β :=
  eval₂_X _ _
def ray (Q : DifferentialPolynomial k[X] d) (a z β : k) (f : k[X]) (b : Fin (d+1) → k) :=
  MvPolynomial.eval₂Hom (pencilSeed z β) (fun v : JetVariable d =>
    v.elim (C a) (fun j => C ((hasseDeriv j.val f).eval a) + X * C (b j))) Q
theorem ray_eq (Q : DifferentialPolynomial k[X] d) (a z β : k) (f h : k[X])
    (b : Fin (d+1) → k) (hb : ∀ j : Fin (d+1), (hasseDeriv j.val h).eval a = b j) :
    ray Q a z β f b = (swap (differentialSpecialization (MvPolynomial.map (pencilSeed z β) Q)
      (pencil f h))).map (evalRingHom a) := by
  unfold ray differentialSpecialization
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval₂Hom_C,MvPolynomial.map_C]
    rw [differentialSpecializationHom_apply,differentialSpecialization_C,swap_C,Polynomial.map_map,show (evalRingHom a).comp C = RingHom.id k by ext; simp,Polynomial.map_id]
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,Polynomial.map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,Polynomial.map_mul,hp]
    congr 1
    rw [MvPolynomial.eval₂Hom_X',MvPolynomial.map_X]
    cases i with
    | none =>
      rw [differentialSpecializationHom_apply,differentialSpecialization_x]
      simp [swap_Y]
    | some j =>
      rw [differentialSpecializationHom_apply,differentialSpecialization_jet]
      simp [pencil_swap,hb]
end
end Koala73.Diagonal
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Diagonal
open Geometry Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative Finset Module
open Polynomial.Bivariate
open scoped Classical
variable {F E : Type*} [Field F] [Field E] {ι : Type*} {g D L d m t W B H : ℕ}
def diag (z β : F) (f : F[X]) (b : Fin (d+1) → F[X]) :=
  fun Q : DifferentialPolynomial F[X] d =>
    ray (MvPolynomial.map (mapRingHom C) Q) X (C z) (C β) (f.map C) b
theorem jet_on_diag (j : ℕ) (f : F[X]) :
    eval X (hasseDeriv j (f.map C)) = hasseDeriv j f := by
  rw [hasseDeriv_map]
  rw [eval_map,eval₂_C_X]
theorem contact {x : ι ↪ F} {u v : ι → F}
    (Q : DifferentialPolynomial F[X] d)
    (hQ : ∀ i, SatisfiesLocalConstraints m (C (x i)) (C (u i) + X * C (v i)) Q)
    (i : ι) (z β : F) (f : F[X]) (h : F[X][X]) (b : Fin (d+1) → F[X])
    (hh : h.eval (C (x i)) = C (β * v i)) (hb : ∀ j, (hasseDeriv j.val h).eval X = b j)
    (hw : f.eval (x i) = u i + z * v i) (j : ℕ) :
    (X - C (x i))^m ∣ (diag z β f b Q).coeff j := by
  let θ := (pencilSeed (C z) (C β)).comp (mapRingHom C)
  have hp := SatisfiesLocalConstraints.map θ m _ _ Q (hQ i)
  have he (a : F) : θ (C a) = C (C a) := by simp [θ]
  change SatisfiesLocalConstraints m (θ (C (x i))) (θ (C (u i) + X*C (v i)))
    (MvPolynomial.map θ Q) at hp
  rw [he] at hp
  let p := pencil (f.map C) h
  have hq : p.eval (C (C (x i))) = θ (C (u i) + X*C (v i)) := by
    have hx : θ (X : F[X]) = C (C z) + X * C (C β) := by simp [θ]
    rw [show p = pencil (f.map C) h from rfl,pencil,eval_add,eval_map_apply,eval_map_apply,
      eval_smul,eval_map_apply,hh,hw]
    simp only [smul_eq_mul,map_add,map_mul,he,hx]
    ring
  have hd := X_sub_C_pow_dvd_differentialSpecialization_of_contact _ _ _ _ hq hp
  have ht := swap_dvd hd j
  obtain ⟨q,hqt⟩ := ht
  rw [diag,ray_eq _ X (C z) (C β) (f.map C) h b hb,MvPolynomial.map_map,coeff_map]
  change (X-C (x i))^m ∣ eval X ((swap (differentialSpecialization
    (MvPolynomial.map θ Q) p)).coeff j)
  rw [hqt,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  exact dvd_mul_right _ _
end Koala73.Diagonal
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Diagonal
open Geometry Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative Finset Module
open Polynomial.Bivariate
open scoped Classical
variable {F E : Type*} [Field F] [Field E] {ι : Type*} {g D L d m t W B H : ℕ}
def args (f : F[X]) (b : Fin (d+1) → F[X]) : JetVariable d → F[X][X]
  | none => C X
  | some j => C (hasseDeriv j.val f) + X * C (b j)
theorem diag_eq (z β : F) (f : F[X]) (b : Fin (d+1) → F[X]) (Q : DifferentialPolynomial F[X] d) :
    diag z β f b Q = MvPolynomial.eval₂Hom ((mapRingHom C).comp (Koala73.pencilSeed z β)) (args f b) Q := by
  have he : (pencilSeed (C z) (C β)).comp (mapRingHom C) = (mapRingHom C).comp (Koala73.pencilSeed z β) := by
    ext <;> simp
  unfold diag ray
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]
    exact DFunLike.congr_fun he a
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,MvPolynomial.map_X,MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_X']
    cases i <;> simp [args,eval_map,eval₂_C_X]
theorem height (z β : F) {f : F[X]} {b : Fin (d+1) → F[X]} (hf : f.natDegree ≤ D)
    (hb : ∀ j, (b j).natDegree ≤ D+g) (Q : DifferentialPolynomial F[X] d)
    (hq : ∀ u ∈ Q.support, u none + D * totalJetDegree u ≤ L) :
    band g L (diag z β f b Q) := by
  rw [diag_eq,MvPolynomial.as_sum Q,map_sum]
  apply band.sum
  intro u hu
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod]
  let a : JetVariable d → ℕ := fun i => i.elim 1 (fun _ => D)
  have he : (∑ i ∈ u.support, u i * a i) = u none + D * totalJetDegree u := by
    change u.weight a = _
    rw [Finsupp.weight_eq_sum,Fintype.sum_option,←degree_in]
    simp [a,deg,inJet,mul_sum,mul_comm]
  refine band.mono ?_ (hq u hu)
  rw [← he,← Nat.zero_add (∑ i ∈ u.support, u i * a i)]
  refine (band.scalar _ _).mul (band.prod _ _ _ ?_)
  intro i _
  apply band.pow
  cases i with
  | none => exact band.const (by simp [a])
  | some j => exact band.linear ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans hf)) (hb j)
end Koala73.Diagonal
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Diagonal
open Geometry Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative Finset Module
open Polynomial.Bivariate
open scoped Classical
variable {F E : Type*} [Field F] [Field E] {ι : Type*} {g D L d m t W B H : ℕ}
def lift (a : F) (p : F[X]) := taylor (C a - X) (p.map C)
theorem lift_diag (a : F) (p : F[X]) (i : ℕ) :
    eval X (hasseDeriv i (lift a p)) = C (eval a (hasseDeriv i p)) := by
  rw [← taylor_coeff,lift,taylor_taylor,add_sub_cancel, taylor_coeff,hasseDeriv_map,eval_map_apply]
theorem lift_mul (a : F) (Z q p : F[X]) (i : ℕ) :
    eval a (eval X (hasseDeriv i (q.map C + Z.map C * lift a p))) =
    eval a (hasseDeriv i (q + Z*p)) := by
  rw [map_add,map_add,eval_add,jet_on_diag,eval_add,eval_add,hasseDeriv_mul,hasseDeriv_mul,
      eval_finsetSum,eval_finsetSum,eval_finsetSum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul,jet_on_diag,lift_diag,eval_mul,eval_C,eval_mul]
theorem lift_le (a : F) (Z q p : F[X]) (i : ℕ) (hz : Z.natDegree ≤ L) (hq : q.natDegree ≤ L) :
    (eval X (hasseDeriv i (q.map C + Z.map C * lift a p))).natDegree ≤ L := by
  rw [map_add,eval_add,jet_on_diag,hasseDeriv_mul,eval_finsetSum]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_hasseDeriv_le _ _).trans
      ((Nat.sub_le _ _).trans hq)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  rw [eval_mul,jet_on_diag,lift_diag]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,add_zero]
  exact le_trans le_rfl ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans hz))
theorem prescribe_diagonal (x : ι ↪ F) (s : Finset ι) (hs : 0 < s.card)
    (a : F) (ha : ∀ i ∈ s, x i ≠ a) (b : Fin (d+1) → F) (v : ι → F) :
    ∃ (h : F[X][X]) (r : Fin (d+1) → F[X]),
      (∀ i ∈ s, h.eval (C (x i)) = C (v i)) ∧
      (∀ j, (hasseDeriv j.val h).eval X = r j) ∧
      (∀ j, (r j).natDegree ≤ s.card) ∧ ∀ j, (r j).eval a = b j := by
  let Z := ∏ i ∈ s, (X-C (x i))
  let q := Lagrange.interpolate s (x : ι → F) v
  have hz : Z.natDegree ≤ s.card := by
    unfold Z
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hq : q.natDegree ≤ s.card := by
    by_cases he : q = 0
    · simp [he]
    exact ((natDegree_lt_iff_degree_lt he).mpr (Lagrange.degree_interpolate_lt v x.injective.injOn)).le
  have hqv (i : ι) (hi : i ∈ s) : q.eval (x i) = v i :=
    Lagrange.eval_interpolate_at_node v x.injective.injOn hi
  obtain ⟨g,_,hg,hb⟩ := Koala73.prescribe x s hs a ha b v
  have hd : Z ∣ g-q := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hn
      exact pairwise_coprime_X_sub_C x.injective hn
    · intro i hi
      rw [dvd_iff_isRoot,IsRoot,eval_sub,hg i hi,hqv i hi,sub_self]
  obtain ⟨p,hp⟩ := hd
  let h := q.map C + Z.map C * lift a p
  refine ⟨h, fun j => eval X (hasseDeriv j.val h),?_,fun _ => rfl,
    fun j => lift_le a Z q p j.val hz hq,fun j => ?_⟩
  · intro i hi
    have he : Z.eval (x i) = 0 := by
      unfold Z
      rw [eval_prod]
      exact prod_eq_zero hi (by simp)
    unfold h
    rw [eval_add,eval_mul,eval_map_apply,eval_map_apply,he,hqv i hi,map_zero,zero_mul,add_zero]
  · unfold h
    rw [lift_mul,←hp,add_sub_cancel,hb j]
end Koala73.Diagonal
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Diagonal
open Geometry Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative Finset Module
open Polynomial.Bivariate
open scoped Classical
variable {F E : Type*} [Field F] [Field E] {ι : Type*} {g D L d m t W B H : ℕ}
theorem at_center (Q : DifferentialPolynomial F[X] d) (a z β : F) (f : F[X])
    (r : Fin (d+1) → F[X]) :
    (diag z β f r Q).map (evalRingHom a) =
      Koala73.ray Q a z β f (fun j => (r j).eval a) := by
  rw [diag_eq]
  unfold Koala73.ray
  induction Q using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,coe_mapRingHom,
      Polynomial.map_map,show (evalRingHom a).comp C = RingHom.id F by ext; simp,Polynomial.map_id]
  | add p q hp hq => rw [map_add,map_add,Polynomial.map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,Polynomial.map_mul,hp,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
    cases i <;> simp [args]
theorem force_ray {x : ι ↪ F} {u v : ι → F}
    (Q : DifferentialPolynomial F[X] d)
    (hQ : ∀ i, SatisfiesLocalConstraints m (C (x i)) (C (u i) + X*C (v i)) Q)
    (hq : ∀ l ∈ Q.support, l none + D * totalJetDegree l < L)
    (s : Finset ι) (hs : 0 < s.card) {f : F[X]} (hf : f.natDegree ≤ D)
    (a z β : F) (ha : ∀ i ∈ s, x i ≠ a) (b : Fin (d+1) → F)
    (hw : ∀ i ∈ s, f.eval (x i) = u i + z * v i)
    (hd : s.card ≤ D+g) (ht : L+g*t ≤ m*s.card) (he : 0 < L) :
    X^(t+1) ∣ Koala73.ray Q a z β f b := by
  obtain ⟨h,r,hh,hr,hb,ha'⟩ := prescribe_diagonal x s hs a ha b (fun i => β*v i)
  have hv : X^(t+1) ∣ diag z β f r Q := by
    rw [X_pow_dvd_iff]
    intro j hj
    have ht' := height (g := g) (L := L-1) z β hf (fun i => (hb i).trans hd) Q
      (fun l hl => Nat.le_sub_one_of_lt (hq l hl)) j
    refine zero_by_contacts (m := m) x s ?_ (ht'.trans_lt ?_)
    · exact fun i hi => contact Q hQ i z β f h r (hh _ hi) hr (hw _ hi) j
    · have := Nat.mul_le_mul_left g (Nat.le_of_lt_succ hj)
      omega
  have heq : (diag z β f r Q).map (evalRingHom a) = Koala73.ray Q a z β f b := by
    rw [at_center, funext ha']
  obtain ⟨q,hq'⟩ := hv
  rw [←heq,hq',Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
  exact dvd_mul_right _ _
end Koala73.Diagonal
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
abbrev Form (F : Type*) [Field F] (d : ℕ) := MvPolynomial (Fin (d+1)) F
def point (d : ℕ) (a : F) : DifferentialPolynomial F d := X none-C a
def face (d : ℕ) (a : F) : DifferentialPolynomial F d →ₐ[F] Form F d :=
  aeval (fun i => i.elim (C a) X)
theorem face_dvd (a : F) (P : DifferentialPolynomial F d) :
    point d a ∣ P-rename some (face d a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [face]
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul]
    have h : point d a ∣ X i - rename some (face d a (X i)) := by
      cases i <;> simp [face,point]
    rw [show p * X i - rename some (face d a p) * rename some (face d a (X i)) =
      (p-rename some (face d a p))*X i +
      rename some (face d a p) * (X i - rename some (face d a (X i))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right h _)
theorem cancel_local {x y : F} (h : x ≠ a)
    (hp : SatisfiesLocalConstraints m x y (point d a*P)) :
    SatisfiesLocalConstraints m x y P := by
  rw [satisfiesLocalConstraints_iff_coeff_eq_zero] at hp ⊢
  have hh : unscaledLocalSubstitution d x y (point d a*P) =
      C (x-a) * unscaledLocalSubstitution d x y P +
      X (localT d)*unscaledLocalSubstitution d x y P := by
    rw [point,map_mul,map_sub,unscaledLocalSubstitution_X]
    rw [show unscaledLocalSubstitution d x y (C a) = C a from
      (unscaledLocalSubstitution d x y).commutes a,map_sub]
    ring
  rw [hh] at hp
  suffices ∀ n : ℕ, ∀ i, localContactOrder d i < m → localContactOrder d i < n →
      (unscaledLocalSubstitution d x y P).coeff i=0 from
    fun i hi => this m i hi hi
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro i hi hi'
    have H := hp i hi
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul,coeff_X_mul'] at H
    have he : (if localT d ∈ i.support then
        (unscaledLocalSubstitution d x y P).coeff (i-Finsupp.single (localT d) 1) else 0)=0 := by
      split
      next ht =>
        have he : Finsupp.single (localT d) 1 ≤ i :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ht))
        have hd : localContactOrder d i =
            localContactOrder d (i-Finsupp.single (localT d) 1)+1 := by
          unfold localContactOrder
          conv_lhs => rw [←tsub_add_cancel_of_le he]
          rw [map_add,Finsupp.weight_single,one_smul]
          rfl
        exact ih _ (by omega) (by omega)
      rfl
    rw [he,add_zero] at H
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr h)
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
def flat (D : ℕ) : JetVariable d → ℕ
  | none => 1
  | some _ => D
theorem flat_eq (D : ℕ) (u : InExp d) :
    Finsupp.weight (flat D) u = u none + D * totalJetDegree u := by
  rw [←degree_in,deg,Finsupp.weight_eq_sum,Fintype.sum_option]
  simp only [flat,smul_eq_mul,mul_one,inJet,mul_sum]
  exact congrArg (_+·) (sum_congr rfl (fun _ _ => Nat.mul_comm _ _))
theorem source_test {u : InExp d} :
    u ∈ source d W B L D ↔ totalJetDegree u ≤ B ∧
      fullDerivativeJetWeight u ≤ W ∧ Finsupp.weight (flat D) u < L := by
  rw [flat_eq]
  constructor
  · intro h
    exact ⟨(source_bounds h).1,(source_bounds h).2.1,source_eval h⟩
  rintro ⟨hb,hw,hl⟩
  let i : Ix d := ⟨totalJetDegree u,inJet u,u none⟩
  refine mem_image.mpr ⟨i,mem_inSet.mpr ?_,?_⟩
  · simp only [i,degree_in,weight_in]
    exact ⟨hb,⟨trivial,hw⟩,by omega⟩
  ext j
  cases j <;> rfl
def domain (F : Type*) [Field F] (d W B D L : ℕ) :=
  restrictSupport F (↑(source d W B L D) : Set (InExp d))
instance (F : Type*) [Field F] (d W B D L : ℕ) :
    Module.Finite F (domain F d W B D L) :=
  Module.Finite.of_basis (basisRestrictSupport F (↑(source d W B L D) : Set (InExp d)))
theorem domain_dim (F : Type*) [Field F] (d W B D L : ℕ) :
    finrank F (domain F d W B D L) = srcCost d W B L D := by
  rw [←source_card,←Fintype.card_coe]
  exact Module.finrank_eq_card_basis (basisRestrictSupport F _)
theorem domain_iff : P ∈ domain F d W B D (L+1) ↔
    weightedTotalDegree jetDegreeWeight P ≤ B ∧
    weightedTotalDegree jetDerivativeWeight P ≤ W ∧
    weightedTotalDegree (flat D) P ≤ L := by
  rw [domain,mem_restrictSupport_iff,Loom.cap_equiv,Loom.cap_equiv,Loom.cap_equiv]
  constructor
  · intro h
    exact ⟨fun u hu => (source_test.mp (h hu)).1,
      fun u hu => (source_test.mp (h hu)).2.1,
      fun u hu => Nat.le_of_lt_succ (source_test.mp (h hu)).2.2⟩
  rintro ⟨hb,hw,hl⟩ u hu
  exact source_test.mpr ⟨hb u hu,hw u hu,Nat.lt_succ_of_le (hl u hu)⟩
theorem point_top (d D : ℕ) (a : F) : 1 ≤ weightedTotalDegree (flat D) (point d a) := by
  have h : Finsupp.single none 1 ∈ (point d a).support := by
    rw [MvPolynomial.mem_support_iff,point,coeff_sub,coeff_X_same,coeff_C,
      ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)),sub_zero]
    exact one_ne_zero
  simpa only [Finsupp.weight_single,one_smul,flat] using le_weightedTotalDegree (flat D) h
theorem point_ne (d : ℕ) (a : F) : point d a ≠ 0 := by
  intro h
  have ht := point_top d 0 a
  rw [h] at ht
  exact Nat.not_succ_le_zero _ (ht.trans (Loom.cap_equiv.mpr WeightCap.zero))
theorem remove_point (hp : point d a * P ∈ domain F d W B D (L+1)) :
    P ∈ domain F d W B D L := by
  by_cases h : P=0
  · rw [h];exact Submodule.zero_mem _
  rw [domain_iff,Loom.weight_mul _ (point_ne d a) h,Loom.weight_mul _ (point_ne d a) h,
      Loom.weight_mul _ (point_ne d a) h] at hp
  have ht := point_top d D a
  cases L with
  | zero => omega
  | succ L => rw [domain_iff];omega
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
def record (x : ι ↪ F) (y : ι → F) (d m : ℕ) :
    DifferentialPolynomial F d →ₗ[F] (ι × LowContactIndex d m → F) :=
  LinearMap.pi (fun i => (LinearMap.proj i.2).comp
    (localConstraintCoordinatesAt m (x i.1) (y i.1)))
def layer (x : ι ↪ F) (y : ι → F) (d m W B D L : ℕ) :=
  domain F d W B D L ⊓ LinearMap.ker (record x y d m)
instance (x : ι ↪ F) (y : ι → F) (d m W B D L : ℕ) :
    Module.Finite F (layer x y d m W B D L) :=
  Submodule.finiteDimensional_of_le (S₂:=domain F d W B D L) inf_le_left
theorem layer_iff : P∈layer x y d m W B D L ↔ P∈domain F d W B D L ∧
    ∀ i, SatisfiesLocalConstraints m (x i) (y i) P := by
  rw [layer,Submodule.mem_inf,LinearMap.mem_ker]
  simp only [satisfiesLocalConstraints_iff_coordinates_eq_zero]
  exact and_congr_right (fun _ => ⟨fun h i => funext (fun j => congrFun h (i,j)),
    fun h => funext fun i => congrFun (h i.1) i.2⟩)
theorem drop_zero (h : P∈layer x y d m W B D 0) : P=0 := by
  by_contra hn
  obtain ⟨u,hu⟩ := support_nonempty.mpr hn
  have hv : u∈source d W B 0 D := (mem_restrictSupport_iff F).mp (layer_iff.mp h).1 hu
  exact Nat.not_lt_zero _ (source_eval hv)
theorem layer_zero (x : ι ↪ F) (y : ι → F) (d m W B D : ℕ) :
    finrank F (layer x y d m W B D 0)=0 := by
  have hz : layer x y d m W B D 0 = ⊥ :=
    eq_bot_iff.mpr fun _ h => by rw [drop_zero h];exact Submodule.zero_mem _
  rw [hz,finrank_bot]
theorem splitting {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (S : Submodule F M) [Module.Finite F S]
    (f : M →ₗ[F] N) :
    finrank F S = finrank F (S.map f) + finrank F (S ⊓ LinearMap.ker f : Submodule F M) := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h.symm
theorem advance (ha : ∀ i, x i≠a) :
    finrank F (layer x y d m W B D (L+1)) ≤
      finrank F ((layer x y d m W B D (L+1)).map (face d a).toLinearMap) +
      finrank F (layer x y d m W B D L) := by
  let p := (face d a).toLinearMap
  let V := layer x y d m W B D L
  let V' := layer x y d m W B D (L+1)
  let u := LinearMap.mulLeft F (point d a)
  have hs : V' ⊓ LinearMap.ker p ≤ V.map u := by
    intro Q h
    obtain ⟨h₁,h₂⟩ := Submodule.mem_inf.mp h
    have he : face d a Q=0 := LinearMap.mem_ker.mp h₂
    have hd := face_dvd a Q
    rw [he,map_zero,sub_zero] at hd
    obtain ⟨q,rfl⟩ := hd
    obtain ⟨hp,hv⟩ := layer_iff.mp h₁
    exact ⟨q,layer_iff.mpr ⟨remove_point hp,fun i => cancel_local (ha i) (hv i)⟩,rfl⟩
  rw [splitting V' p]
  exact Nat.add_le_add_left ((Submodule.finrank_mono hs).trans (Submodule.finrank_map_le _ _)) _
end Koala73.Filtration
end
end
end GroupLegacyPart069

section GroupLegacyPart070
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true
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
end GroupLegacyPart070

section GroupLegacyPart071
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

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
theorem decompose {α A : Type*} [Fintype α] [DecidableEq α] [CommRing A]
    (T : Finset ι) (U V : ι → α → A) :
    (Matrix.of fun i j ↦ ∑ x ∈ T, U x i * V x j).det =
      ∑ f ∈ Fintype.piFinset (fun _ : α ↦ T),
        (Matrix.of fun i j ↦ U (f j) i).det * ∏ j, V (f j) j := by
  simp only [det_apply', of_apply]
  simp_rw [prod_univ_sum (fun _ : α ↦ T) (fun j x ↦ U x _ * V x j), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [prod_mul_distrib,mul_assoc]
end Koala73.Window
end
end
end GroupLegacyPart071
