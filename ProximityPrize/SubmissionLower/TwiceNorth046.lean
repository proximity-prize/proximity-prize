-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceNorth045
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzScalar -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Koala7014.Bezout4Cap
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
namespace Curve
variable {d e l R : ℕ} {P : Poly4}
theorem value_class (h₁ : P.degreeOf 1 = 0) (h₂ : P.degreeOf 2 = 0)
    (hd : P.degreeOf 0 ≤ d) (he : P.degreeOf 3 ≤ e) :
    HasCap4 P ((d,0,0,0),e) := by
  intro m hm
  have h0 := (le_degreeOf_of_mem_support 0 hm).trans hd
  have h1 := (le_degreeOf_of_mem_support 1 hm).trans h₁.le
  have h2 := (le_degreeOf_of_mem_support 2 hm).trans h₂.le
  have h3 := (le_degreeOf_of_mem_support 3 hm).trans he
  exact ⟨h3,h2,by omega,by omega,by change m 0 + m 1 + m 2 ≤ d; omega⟩
theorem value_proper (hp : P ≠ 0) (h₁ : P.degreeOf 1 = 0) : ¬ MvPolynomial.X 1 ∣ P := by
  rintro ⟨f,hf⟩
  have hn : f ≠ 0 := fun h => hp (hf.trans (by rw [h,mul_zero]))
  rw [hf,degreeOf_mul_eq (X_ne_zero _) hn,degreeOf_X] at h₁
  simp at h₁
theorem value_charge (d e l R : ℕ) :
    charge (ray2,0) ((d,0,0,0),e) (l,0,0,0) R =
      10000 * (d : ℤ) + 10000 * (e : ℤ) + (R : ℤ) * l * e := by
  simp [charge,I4,M4,M4Z,cap4Z,ray2,J0Class4,UClass4]
  ring
theorem value_plane (M : Model) (G : Family M t) (hlo : 0 ≤ M.overhead)
    (hhi : M.overhead ≤ 5433) (hΓ : Γ ⊆ t) (hp : P ≠ 0)
    (h₁ : P.degreeOf 1 = 0) (h₂ : P.degreeOf 2 = 0) (hd : P.degreeOf 0 ≤ d)
    (he : P.degreeOf 3 ≤ e) (hp0 : 1 ≤ l) (hl : d ≤ l + 1) (hdp : d < p7000)
    (heps : 1000 * lamMode1 178363 (131071 + M.overhead.toNat) (l,0,0,0) < 129 * p7000)
    (hk : Kcost1 178363 (131071 + M.overhead.toNat) (l,0,0,0) ≤ R)
    (hv : ∀ z ∈ Γ, eval (selectedJet value M G z) P = 0) :
    10000 * Γ.card ≤ 10000 * d + 10000 * e + R * l * e := by
  have hir : Irreducible (MvPolynomial.X 1 : Poly4) := prime_X.irreducible
  have hy : Chamber4 (((d,0,0,0),e) : Class4).1 := by simp [Chamber4]
  have hfix : onPlane (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [onPlane]
  have hkeep : Admissible value (l,0,0,0) := ⟨Or.inr rfl,Or.inr rfl⟩
  have hu : I4 (ray2,0) ((d,0,0,0),e) J0Class4 UClass4 < (p7000 : ℤ) := by
    simpa [I4,M4,M4Z,cap4Z,ray2,J0Class4,UClass4] using hdp
  have hx : Chamber4 ((ray2,0) : Class4).1 := chamber4_ray2
  have hv' : ∀ z ∈ Γ, eval (selectedJet value M G z) (MvPolynomial.X 1) = 0 := by
    intro z _
    rw [eval_X]
    rfl
  have h := curve_count value rfl M G hlo hhi hir hfix (onPlane_fixed h₂)
    (value_proper hp h₁) hx hy hasCap4_X_1 (value_class h₁ h₂ hd he) hkeep
    (by simp [Chamber4]) hp0 heps hk (by change 1+d ≤ l+2;omega)
    (by change 1+0 ≤ 0+1;decide) (by change 0+0=0;decide) (by change 1+0 ≤ 0+1;decide) hu hΓ hv' hv
  rw [value_charge] at h
  exact_mod_cast h
end Curve
end Quartz71
end
end

/- QuartzLinear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
section Transfer
open Matrix
variable {R E D ι : Type*} [CommRing R] [Field E] [Field D] [Fintype ι] [DecidableEq ι]
theorem specialize_kernel {j : R →+* E} (hj : Function.Injective j) (ρ : R →+* D)
    (A : Matrix ι ι R) {v : ι → E} (hne : v ≠ 0) (hv : (A.map j) *ᵥ v = 0) :
    ∃ w ≠ 0, (A.map ρ) *ᵥ w = 0 := by
  have hd := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hne,hv⟩
  apply Matrix.exists_mulVec_eq_zero_iff.mpr
  have hz := hj (((j.map_det A).trans hd).trans (map_zero j).symm)
  exact (ρ.map_det A).symm.trans (by rw [hz,map_zero])
end Transfer
section Linear
variable {k : ℕ}
private abbrev Grid (k : ℕ) := Fin k ⊕ Fin k
private def rows {R : Type*} [CommRing R] (s y : Grid k → R) :
    Matrix (Grid k) (Grid k) R :=
  Matrix.of fun i => Sum.elim
    (fun j : Fin k => y i * s i ^ j.val)
    (fun j : Fin k => s i ^ j.val)
private theorem rows_map {R E : Type*} [CommRing R] [CommRing E]
    (s y : Grid k → R) (j : R →+* E) :
    (rows s y).map j = rows (j ∘ s) (j ∘ y) := by
  ext i b
  cases b <;> simp only [Matrix.map_apply,rows,Matrix.of_apply,Sum.elim_inl,
    Sum.elim_inr,Function.comp_apply,map_mul,map_pow]
private theorem rows_mul {R : Type*} [CommRing R] (s y v : Grid k → R) (i : Grid k) :
    (rows s y).mulVec v i =
      y i * (∑ j : Fin k, s i ^ j.val * v (.inl j)) +
        ∑ j : Fin k, s i ^ j.val * v (.inr j) := by
  rw [Matrix.mulVec_apply,dotProduct,Fintype.sum_sum_type,mul_sum]
  simp only [Matrix.row,rows,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,mul_assoc]
private theorem rows_injective {E : Type*} [Field E] {s y v : Grid k → E} {d : E}
    (hl : Function.Injective (fun j : Fin k => s (.inl j)))
    (hr : Function.Injective (fun j : Fin k => s (.inr j)))
    (he : ∀ j, y (.inl j) = d) (hne : ∀ j, y (.inr j) ≠ d)
    (hv : (rows s y).mulVec v = 0) : v = 0 := by
  have ha : (fun j : Fin k => d * v (.inl j) + v (.inr j)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hl
    intro i
    have h := congrFun hv (.inl i)
    rw [rows_mul,he,mul_sum] at h
    simp only [mul_add,sum_add_distrib]
    simpa only [Pi.zero_apply,mul_left_comm d] using h
  have hb : (fun j : Fin k => v (.inl j)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hr
    intro i
    have h := congrFun hv (.inr i)
    rw [rows_mul,Pi.zero_apply] at h
    have hc : ∑ j : Fin k, s (.inr i) ^ j.val * (d * v (.inl j) + v (.inr j)) = 0 := by
      simp only [show ∀ j : Fin k, d * v (.inl j) + v (.inr j) = 0 from fun j => congrFun ha j,
        mul_zero,sum_const_zero]
    simp only [mul_add,sum_add_distrib,← mul_left_comm d,← mul_sum] at hc
    apply (mul_eq_zero.mp (show (y (.inr i) - d) *
        (∑ j : Fin k, s (.inr i) ^ j.val * v (.inl j)) = 0 by
      rw [sub_mul]
      exact sub_eq_zero.mpr (add_right_cancel (h.trans hc.symm)))).resolve_left
    exact sub_ne_zero.mpr (hne i)
  ext j
  cases j with
  | inl j => exact congrFun hb j
  | inr j =>
    have h : d * v (.inl j) + v (.inr j) = 0 := congrFun ha j
    simpa only [show v (.inl j) = 0 from congrFun hb j,mul_zero,zero_add,Pi.zero_apply] using h
private theorem rows_kernel {E : Type*} [Field E] {s y : Grid k → E}
    {P Q : Polynomial E} (hp : P.natDegree < k) (hq : Q.natDegree < k)
    (hn : P ≠ 0 ∨ Q ≠ 0)
    (hv : ∀ j, y j * P.eval (s j) + Q.eval (s j) = 0) :
    ∃ v ≠ 0, (rows s y).mulVec v = 0 := by
  let v : Grid k → E := Sum.elim (fun j => P.coeff j.val) (fun j => Q.coeff j.val)
  refine ⟨v,?_,?_⟩
  · intro h
    rcases hn with hn|hn
    · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inl ⟨_,hp⟩))
    · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inr ⟨_,hq⟩))
  · funext i
    rw [rows_mul,Pi.zero_apply]
    have h := hv i
    rw [eval_eq_sum_range' hp,eval_eq_sum_range' hq,← Fin.sum_univ_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range] at h
    simpa only [v,Sum.elim_inl,Sum.elim_inr,mul_comm ((s i)^_)] using h
private theorem choose_distinct {Γ : Finset K} (h : k ≤ Γ.card) :
    ∃ f : Fin k → K, Function.Injective f ∧ ∀ i, f i ∈ Γ := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card Γ by simpa using h)
  exact ⟨fun i => (f i).val,Subtype.val_injective.comp f.injective,fun i => (f i).property⟩
theorem linear_split {e : ℕ} {P Q : Polynomial XField}
    (hP : P.natDegree ≤ e) (hQ : Q.natDegree ≤ e) (hn : P ≠ 0 ∨ Q ≠ 0)
    (hv : ∀ z ∈ Γ, physical (g z) * P.eval (seed z) + Q.eval (seed z) = 0) :
    SplitAt r g Γ e := by
  intro i
  by_contra! hbad
  obtain ⟨l,hl,hleft⟩ := choose_distinct (k := e+1) hbad.1
  obtain ⟨m,hm,hright⟩ := choose_distinct (k := e+1) hbad.2
  let z : Grid (e+1) → K := Sum.elim l m
  have hz (j) : z j ∈ Γ := by
    cases j with
    | inl j => exact (mem_filter.mp (hleft j)).1
    | inr j => exact (mem_filter.mp (hright j)).1
  let s (j) := C (algebraMap K L (z j))
  let y (j) := liftPoly (g (z j))
  let ρ := evalRingHom (algebraMap K L (P1.node i))
  let ι := algebraMap (Polynomial L) XField
  have hs : ι ∘ s = seed ∘ z := by
    funext j
    exact RatFunc.algebraMap_C _
  obtain ⟨v,hv₀,hv₁⟩ := rows_kernel (s := seed ∘ z) (y := ι ∘ y)
    (Nat.lt_succ_iff.mpr hP) (Nat.lt_succ_iff.mpr hQ) hn (fun j => hv (z j) (hz j))
  rw [← hs,← rows_map] at hv₁
  obtain ⟨u,hu₀,hu₁⟩ := specialize_kernel (RatFunc.algebraMap_injective L) ρ (rows s y) hv₀ hv₁
  rw [rows_map] at hu₁
  have hse (j) : (ρ ∘ s) j = algebraMap K L (z j) := eval_C
  have hye (j) : (ρ ∘ y) j = algebraMap K L ((g (z j)).eval (P1.node i)) :=
    eval_map_apply _ _
  refine hu₀ (rows_injective (d := algebraMap K L (r i)) ?_ ?_ ?_ ?_ hu₁)
  · intro x y h
    simp only [hse] at h
    exact hl ((algebraMap K L).injective h)
  · intro x y h
    simp only [hse] at h
    exact hm ((algebraMap K L).injective h)
  · intro j
    rw [hye]
    exact congrArg (algebraMap K L) (mem_filter.mp (hleft j)).2
  · intro j h
    rw [hye] at h
    exact (mem_filter.mp (hright j)).2 ((algebraMap K L).injective h)
theorem Input.linear_value (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {e : ℕ} (he : 1 ≤ e) {P Q : Polynomial XField}
    (hP : P.natDegree ≤ e) (hQ : Q.natDegree ≤ e) (hn : P ≠ 0 ∨ Q ≠ 0)
    (hv : ∀ z ∈ Γ, physical (g z) * P.eval (seed z) + Q.eval (seed z) = 0) :
    Γ.card < 7 * e :=
  h.lt_seven hΓ he (linear_split hP hQ hn hv)
end Linear
end Quartz71
end
end

/- QuartzSlices -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {d : Fin 4 →₀ ℕ} {i j : ℕ}
theorem seed_frob (z : K) : seed (σ z) = seed z ^ p := by
  change seed (z ^ p) = seed z ^ p
  simp only [seed,map_pow]
def tag (d : Fin 4 →₀ ℕ) : ℕ := d 2 + p * d 3
def seedDegree (H : Law) : ℕ := degreeOf 2 H + p * degreeOf 3 H
def sliceSupport (H : Law) (i j : ℕ) :=
  H.support.filter fun d => d 0 = i ∧ d 1 = j
def slice (H : Law) (i j : ℕ) : Polynomial XField :=
  ∑ d ∈ sliceSupport H i j, Polynomial.monomial (tag d) (H.coeff d)
theorem slice_degree (H : Law) (i j : ℕ) : (slice H i j).natDegree ≤ seedDegree H := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hs : d ∈ H.support := (mem_filter.mp hd).1
  exact (Polynomial.natDegree_monomial_le _).trans
    (Nat.add_le_add (le_degreeOf_of_mem_support 2 hs)
      (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hs)))
theorem tag_inj (h : degreeOf 2 H < p) : Set.InjOn tag (sliceSupport H i j) := by
  intro u hu v hv he
  obtain ⟨hu,hu₀,hu₁⟩ := mem_filter.mp hu
  obtain ⟨hv,hv₀,hv₁⟩ := mem_filter.mp hv
  have hu₂ := (le_degreeOf_of_mem_support 2 hu).trans_lt h
  have hv₂ := (le_degreeOf_of_mem_support 2 hv).trans_lt h
  unfold tag at he
  unfold Soft.Twist.p at hu₂ hv₂ he
  ext k
  fin_cases k
  · exact hu₀.trans hv₀.symm
  · exact hu₁.trans hv₁.symm
  · change u 2 = v 2
    omega
  · change u 3 = v 3
    omega
theorem slice_coeff (h : degreeOf 2 H < p) (hd : d ∈ sliceSupport H i j) :
    (slice H i j).coeff (tag d) = H.coeff d := by
  rw [slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hd,Polynomial.coeff_monomial_same]
  intro u hu hne
  exact Polynomial.coeff_monomial_of_ne _ (fun he => hne (tag_inj h hd hu he).symm)
theorem slice_ne (h : degreeOf 2 H < p) (hd : d ∈ H.support) :
    slice H (d 0) (d 1) ≠ 0 := by
  have hc := slice_coeff (i := d 0) (j := d 1) h (mem_filter.mpr ⟨hd,rfl,rfl⟩)
  intro hz
  rw [hz,Polynomial.coeff_zero] at hc
  exact (mem_support_iff.mp hd) hc.symm
theorem slice_zero_bound (h : degreeOf 2 H < p) (hd : d ∈ H.support)
    (hv : ∀ z ∈ Γ, (slice H (d 0) (d 1)).eval (seed z) = 0) :
    Γ.card ≤ seedDegree H :=
  (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (slice_ne h hd)
    seed_injective.injOn hv).trans (slice_degree ..)
def jetIndex (d : Fin 4 →₀ ℕ) := (d 0,d 1)
theorem eval_slices (S : Finset (ℕ × ℕ)) (hs : ∀ d ∈ H.support, jetIndex d ∈ S)
    (u v : XField) (z : K) :
    eval ![u,v,seed z,seed (σ z)] H =
      ∑ k ∈ S, u ^ k.1 * v ^ k.2 * (slice H k.1 k.2).eval (seed z) := by
  rw [eval_eq',← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun k _ => ?_
  rw [slice,Polynomial.eval_finsetSum,mul_sum]
  have he : (H.support.filter fun d => jetIndex d = k) = sliceSupport H k.1 k.2 := by
    cases k
    ext d
    simp only [mem_filter,sliceSupport,jetIndex,Prod.mk.injEq]
  rw [he]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨_,hd₀,hd₁⟩ := mem_filter.mp hd
  rw [Polynomial.eval_monomial,Fin.prod_univ_four,hd₀,hd₁]
  change H.coeff d * (u ^ k.1 * v ^ k.2 * seed z ^ d 2 * seed (σ z) ^ d 3) = _
  rw [seed_frob,tag,pow_add,pow_mul]
  ac_rfl
theorem eval_linear_slices (hu : degreeOf 0 H ≤ 1) (hv : degreeOf 1 H = 0)
    (g : Decoders) (z : K) :
    eval (point g z) H =
      physical (g z) * (slice H 1 0).eval (seed z) + (slice H 0 0).eval (seed z) := by
  have hs : ∀ d ∈ H.support, jetIndex d ∈ ({(1,0),(0,0)} : Finset (ℕ × ℕ)) := by
    intro d hd
    have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
    have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv.le
    simp only [jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
    omega
  rw [point,eval_slices _ hs]
  simp
theorem Input.linear_law (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) (hn : H ≠ 0)
    (hu : degreeOf 0 H ≤ 1) (hv : degreeOf 1 H = 0) (hm : degreeOf 2 H < p)
    (he : 1 ≤ seedDegree H) (hh : Counts g Γ H) :
    Γ.card < 7 * seedDegree H := by
  refine h.linear_value hΓ he (slice_degree H 1 0) (slice_degree H 0 0) ?_ ?_
  · obtain ⟨d,hd⟩ := support_nonempty.mpr hn
    have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
    have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv.le
    have hc := slice_ne hm hd
    rw [show d 1 = 0 by omega] at hc
    rcases show d 0 = 1 ∨ d 0 = 0 by omega with h₀|h₀
    · exact .inl (h₀ ▸ hc)
    · exact .inr (h₀ ▸ hc)
  · intro z hz
    rw [← eval_linear_slices hu hv]
    exact hh z hz
end Quartz71
end
end

/- QuartzValue -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
namespace Curve
def toBase : Law →+* Poly4 := MvPolynomial.map baseFieldEquivRatFunc.symm.toRingHom
def scalarPoint (g : Decoders) (z : K) : Fin 4 → XField := ![physical (g z),0,0,seed z]
theorem toBase_support (H : Law) : (toBase H).support = H.support :=
  support_map_of_injective _ baseFieldEquivRatFunc.symm.toRingHom.injective
theorem toBase_ne {H : Law} (h : H ≠ 0) : toBase H ≠ 0 := by
  rw [← support_nonempty,toBase_support]
  exact support_nonempty.mpr h
theorem toBase_degree (H : Law) (i : Fin 4) : degreeOf i (toBase H) = degreeOf i H := by
  rw [degreeOf_eq_sup,degreeOf_eq_sup,toBase_support]
theorem toBase_point (g : Decoders) (z : K) :
    baseFieldEquivRatFunc.symm.toRingHom ∘ scalarPoint g z = point4 value g z := by
  funext i
  apply baseFieldEquivRatFunc.injective
  change baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  fin_cases i
  · exact (baseFieldEquivRatFunc_algebraMap _).symm
  · exact (map_zero baseFieldEquivRatFunc).symm
  · exact (map_zero baseFieldEquivRatFunc).symm
  · change seed z = baseFieldEquivRatFunc
      (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L z)))
    rw [baseFieldEquivRatFunc_algebraMap,RatFunc.algebraMap_C]
    rfl
theorem toBase_eval (h : Input r g t B V F a w) (H : Law) (z : K)
    (hv : eval (scalarPoint g z) H = 0) :
    eval (selectedJet value _ (fromInput h) z) (toBase H) = 0 := by
  rw [fromInput_jet,← toBase_point,toBase,← map_eval,hv,map_zero]
end Curve
open Quartz71.Curve
variable {H : Law} {d e l R : ℕ}
theorem Input.scalar_cost (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hp : H ≠ 0) (h₁ : H.degreeOf 1 = 0) (h₂ : H.degreeOf 2 = 0)
    (hd : H.degreeOf 0 ≤ d) (he : H.degreeOf 3 ≤ e) (hp0 : 1 ≤ l)
    (hl : d ≤ l + 1) (hdp : d < p7000)
    (heps : 1000 * lamMode1 178363 (131071 + (B.natDegree-a)) (l,0,0,0) < 129 * p7000)
    (hk : Kcost1 178363 (131071 + (B.natDegree-a)) (l,0,0,0) ≤ R)
    (hv : ∀ z ∈ Γ, eval (scalarPoint g z) H = 0) :
    10000 * Γ.card ≤ 10000 * d + 10000 * e + R * l * e := by
  have ht : (model r (B.natDegree-a)).overhead ≤ 5433 := by
    have := h.upper
    simp only [model]
    omega
  have h₁' := (toBase_degree H 1).trans h₁
  have h₂' := (toBase_degree H 2).trans h₂
  have hd' := (toBase_degree H 0).le.trans hd
  have he' := (toBase_degree H 3).le.trans he
  have hm : (model r (B.natDegree-a)).overhead.toNat = B.natDegree-a := by simp [model]
  exact value_plane _ (fromInput h) (by simp [model]) ht hΓ (toBase_ne hp)
    h₁' h₂' hd' he' hp0 hl hdp (by rw [hm]; exact heps) (by rw [hm]; exact hk)
    (fun z hz => toBase_eval h H z (hv z hz))
theorem Input.scalar_small (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hp : H ≠ 0) (h₁ : H.degreeOf 1 = 0) (h₂ : H.degreeOf 2 = 0)
    (hd : H.degreeOf 0 ≤ d) (he : H.degreeOf 3 ≤ e) (hlo : 2 ≤ d) (hhi : d ≤ 448)
    (hv : ∀ z ∈ Γ, eval (scalarPoint g z) H = 0) :
    10000 * Γ.card ≤ 10000 * d + 10000 * e + 89000 * (d-1) * e := by
  have hb := h.upper
  obtain ⟨heps,hk⟩ := value_cost (d := d-1) (k := 131071 + (B.natDegree-a))
    (by omega) (by omega)
  exact h.scalar_cost hΓ hp h₁ h₂ hd he (by omega) (by omega) (hhi.trans_lt (by decide))
    heps hk hv
end Quartz71
end
end
end Twice
