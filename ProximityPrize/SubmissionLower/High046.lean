-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.High045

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
    (hhi : M.overhead ≤ 5209) (hΓ : Γ ⊆ t) (hp : P ≠ 0)
    (h₁ : P.degreeOf 1 = 0) (h₂ : P.degreeOf 2 = 0) (hd : P.degreeOf 0 ≤ d)
    (he : P.degreeOf 3 ≤ e) (hp0 : 1 ≤ l) (hl : d ≤ l + 1) (hdp : d < p7000)
    (heps : 1000 * lamMode1 178469 (131071 + M.overhead.toNat) (l,0,0,0) < 129 * p7000)
    (hk : Kcost1 178469 (131071 + M.overhead.toNat) (l,0,0,0) ≤ R)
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
    (heps : 1000 * lamMode1 178469 (131071 + (B.natDegree-a)) (l,0,0,0) < 129 * p7000)
    (hk : Kcost1 178469 (131071 + (B.natDegree-a)) (l,0,0,0) ≤ R)
    (hv : ∀ z ∈ Γ, eval (scalarPoint g z) H = 0) :
    10000 * Γ.card ≤ 10000 * d + 10000 * e + R * l * e := by
  have ht : (model r (B.natDegree-a)).overhead ≤ 5209 := by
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
    (hd : H.degreeOf 0 ≤ d) (he : H.degreeOf 3 ≤ e) (hlo : 2 ≤ d) (hhi : d ≤ 451)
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

/- IrisGeoValue -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open Quartz71 (physical seed XField)
open Quartz71.Curve (toBase_point scalarPoint point4 value)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc)
open scoped Polynomial.Bivariate
variable {w : K} {G : Decoders} {Γ t : Finset K} {h d u : ℕ}
theorem to_labels {P : Polynomial (Polynomial Ω)} (hP : P ≠ 0) (hg : Iris71.Rect.Grid P d u)
    (hv : ∀ z ∈ Γ, Polynomial.aevalAeval (label z) (point G w z 0) P = 0) :
    ∃ c : ↥(shape d u) → XField, (∃ i, c i ≠ 0) ∧ ∀ z ∈ Γ,
      ∑ j, c j * ((seed z)^j.val.2 * (physical (G z))^j.val.1) = 0 := by
  obtain ⟨c,hc,h⟩ := hg.transfer baseFieldEquivRatFunc.toRingEquiv hP
  refine ⟨c,hc,?_⟩
  intro z hz
  have hh := h (point4 value G z 3) (point4 value G z 0) (hv z hz)
  have ht (i : Fin 4) : baseFieldEquivRatFunc.toRingEquiv (point4 value G z i) =
      scalarPoint G z i := by
    rw [← toBase_point];exact baseFieldEquivRatFunc.apply_symm_apply _
  simp only [ht] at hh
  exact hh
theorem law_le {n u d : ℕ} (hu : 2 ≤ u)
    (hn : 10000 * n ≤ 10000 * u + 10000 * d + 89000 * (u-1) * d) :
    (n:ℚ) ≤ 89/10*u*d+u := by
  have hh : (10000:ℚ)*n ≤ 10000*u+10000*d+89000*((u:ℚ)-1)*d := by
    have hh : (10000:ℚ)*n ≤ 10000*u+10000*d+89000*((u-1:ℕ):ℚ)*d := by exact_mod_cast hn
    rwa [Nat.cast_sub (show 1 ≤ u by omega),Nat.cast_one] at hh
  linarith only [hh,show (0:ℚ) ≤ d from Nat.cast_nonneg _]
theorem Packet.value_price (p : Packet G w t h) (hl : 880 ≤ h) (hh : h ≤ 5209)
    (hΓ : Γ ⊆ t) {P : Polynomial (Polynomial Ω)} (hP : P ≠ 0) (hg : Iris71.Rect.Grid P d u)
    (hd : 1 ≤ d) (hu : 1 ≤ u) (ht : u ≤ 451)
    (hv : ∀ z ∈ Γ, Polynomial.aevalAeval (label z) (point G w z 0) P = 0) :
    (Γ.card:ℚ) ≤ 89/10*u*d+u := by
  obtain ⟨r,B,V,F,a,hI,_⟩ := p.input hl hh
  obtain ⟨c,hc,h⟩ := to_labels hP hg hv
  rcases eq_or_lt_of_le hu with he|he
  · subst u
    have hd' := (build_grid c).1
    have hn := hI.linear_value hΓ hd ((horizontal_coeff _ 1).trans hd')
      ((horizontal_coeff _ 0).trans hd') (linear_ne hc)
      (fun z hz => (linear_eval (c:=c) _ _).trans (h z hz))
    have h₁ : (Γ.card:ℚ) < 7*d := by exact_mod_cast hn
    rw [Nat.cast_one]
    linarith only [h₁,show (0:ℚ) ≤ d from Nat.cast_nonneg _]
  · obtain ⟨h₀,h₁,h₂,h₃⟩ := pack_degree c
    apply law_le he
    apply hI.scalar_small hΓ (pack_ne hc) h₁ h₂ h₀ h₃ he ht
    intro z hz
    rw [pack_eval]
    exact h z hz
end Iris71.Geo
end
end

/- IrisPairRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Pair
open Module Submodule Polynomial
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
theorem rank_grid (e : F →ₐ[k] E) (x y : F) (a b : ℕ) :
    finrank k (Rect.evalGrid k (e x) (e y) a b).range = finrank k (Rect.evalGrid k x y a b).range := by
  have he : Rect.evalGrid k (e x) (e y) a b = e.toLinearMap.comp (Rect.evalGrid k x y a b) := by
    apply LinearMap.ext
    intro p
    exact (eval_pair e x y _).symm
  rw [he,LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
theorem minpoly_shift [Module.Finite k E] (x : E) (c : k) :
    (minpoly k (x+algebraMap k E c)).natDegree = (minpoly k x).natDegree := by
  have h : IntermediateField.adjoin k ({x+algebraMap k E c} : Set E) =
      IntermediateField.adjoin k ({x} : Set E) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      exact add_mem (IntermediateField.subset_adjoin k _ (by simp)) (IntermediateField.algebraMap_mem _ _)
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      let A := IntermediateField.adjoin k ({x+algebraMap k E c} : Set E)
      have hx : x + algebraMap k E c ∈ A := IntermediateField.subset_adjoin k _ (by simp)
      change x ∈ A
      simpa using A.sub_mem hx (A.algebraMap_mem c)
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite k (x+algebraMap k E c)),
    ← IntermediateField.adjoin.finrank (IsIntegral.of_finite k x),h]
end Iris71.Pair
namespace Iris71.Census
variable {n m u n' H : ℚ}
theorem bill_mono (h : m ≤ n) : bill u m n' H ≤ bill u n n' H := by
  have hm : 0 ≤ μ u := (μ_pos _).le
  unfold bill error
  linarith only [h,mul_le_mul_of_nonneg_left h (mul_nonneg hm p_pos.le)]
end Iris71.Census
end
end

/- IrisGeoBilling -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Polynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
def RelationPrice (k : Type) [Field k] [Algebra k E] (x y : E) (n' H N : ℚ) : Prop :=
  ∀ P : (Polynomial (Polynomial k)), Prime P → aevalAeval x y P = 0 →
    0 < P.natDegree → P.natDegree ≤ 111 → 0 < horizontal P →
    finrank k (evalGrid k x y (horizontal P) P.natDegree).range =
      horizontal P*P.natDegree+horizontal P+P.natDegree →
    ∃ δ : ℚ, 0 ≤ δ ∧ δ*finrank k E ≤
      ((horizontal P : ℚ)*P.natDegree+horizontal P+P.natDegree)*
        ((horizontal P : ℚ)*n'+(P.natDegree : ℚ)*H) ∧
      N ≤ 89/10*P.natDegree*(Census.p*horizontal P+δ)+P.natDegree
theorem conjugate_degree (f : R →ₐ[Ω] E) (w : K) :
    (minpoly (Generic 1) (conjugate f w)).natDegree =
      (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree := by
  rw [conjugate,IsScalarTower.algebraMap_apply Ω (Generic 1) E]
  exact Pair.minpoly_shift ..
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
variable {u : ℚ}
theorem Marked.receipt (h : Marked J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hg : Algebra.adjoin (Generic 1) ({x,y} : Set F) = ⊤)
    (hd : lineR J < (p7000:ℚ)*lineN J)
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    Census.Receipt (Generic 1) x y (lineR J) (lineH J) Γ.card := by
  refine ⟨hg,h.small_price hf hy,?_,h.rect_price hf hx hy,?_,?_⟩
  · intro P hp he hz _ hle
    apply h.scalar_price hf
    rw [← hy,minpoly.algHom_eq _ e.injective]
    exact (Pair.value_degree hp.ne_zero he hz).trans (hle.trans (by decide))
  · intro P hp he hz
    left
    have hl := (hf.seed_price h.size.le h.samples).resolve_right (not_le.mpr hd)
    have ha : (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree ≤ horizontal P := by
      rw [← conjugate_degree f w,← hx,minpoly.algHom_eq _ e.injective]
      exact Pair.seed_degree hp.ne_zero he hz
    have ha' : ((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree : ℚ) ≤ horizontal P :=
      Nat.cast_le.mpr ha
    change (Γ.card : ℚ) ≤ lineR J + Census.p*_ at hl
    linarith only [hl,mul_le_mul_of_nonneg_left ha' Census.p_pos.le]
  · intro P hp he hj ha hn hg
    have hj' : P.natDegree ≤ 111 := by
      have ht := hn.vertical
      have hu : (P.natDegree : ℚ) < 112 := by linarith only [ht]
      exact Nat.le_of_lt_succ (by exact_mod_cast hu)
    rw [← hx,← hy] at hr
    obtain ⟨δ,hδ,h₁,h₂⟩ := hr P hp (by rw [← Pair.eval_pair e,he,map_zero]) hj hj' ha
      (by rw [Pair.rank_grid e];exact hg)
    have hm : finrank (Generic 1) F ≤ finrank (Generic 1) E :=
      LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
    exact ⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem Marked.bound (h : Marked J G w Γ) (hf : Fibre J f)
    (hc : Census.Caps u (lineN J) (lineR J) (lineH J))
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    (Γ.card : ℚ) ≤ Census.bill u (lineN J) (lineR J) (lineH J) := by
  rcases lt_or_ge (lineR J) ((p7000:ℚ)*lineN J) with hd|hd
  · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
    intro F _ _ _ e x y hx hy hg
    have hm : (finrank (Generic 1) F : ℚ) ≤ lineN J := by
      rw [hf.degree]
      exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
        (f:=e.toLinearMap) e.injective)
    apply le_trans _ (Census.bill_mono hm)
    apply (h.receipt hf hx hy hg hd hr).bound
    exact ⟨hc.time,Nat.cast_pos.mpr finrank_pos,hc.reverse,hc.height,hc.cap⟩
  · have hn : (finrank (Generic 1) E : ℚ) ≤ 1000 := by
      have hh := hc.small
      rw [hf.degree] at hd
      unfold Census.p at hh
      norm_num [p7000] at hd
      linarith only [hd,hh]
    exact (h.small_price hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
      (by exact_mod_cast hn)).trans hc.value
end Iris71.Geo
end
end

/- IrisGeoCensus -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked.relation (h : Marked J G w Γ) (hf : Fibre J f) :
    RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card := by
  intro P hP hz hj hj' ha hr
  have hg : Iris71.Rect.Grid P (horizontal P) P.natDegree := ⟨le_rfl,le_rfl⟩
  obtain ⟨t,Q,δ,ht,hQ,hb,hh⟩ := h.delta hf hP.ne_zero hg hz hr
  refine ⟨δ,Nat.cast_nonneg _,hh,?_⟩
  have hn := specialize_ne_zero p7000 hg hP hj ht hQ
  have hm := hf.member P hg hz hQ
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  have he : 1 ≤ p7000 * horizontal P + δ :=
    le_trans (Nat.mul_pos (by decide) ha) (Nat.le_add_right _ _)
  have hv := p.value_price hl hh hΓ hn (specialize_grid _ hb) he hj (hj'.trans (by decide))
    (fun z hz => (sampleLaw w z Q G).symm.trans (h.samples z hz _ hm))
  rw [Nat.cast_add,Nat.cast_mul,show (p7000:ℚ) = Census.p by norm_num [p7000,Census.p]] at hv
  exact hv
theorem Marked.census (h : Marked J G w Γ) {u : ℚ}
    (hc : Census.Caps u (lineN J) (lineR J) (lineH J)) :
    (Γ.card : ℚ) ≤ Census.bill u (lineN J) (lineR J) (lineH J) := by
  apply via_line h.prime h.size h.seed
  intro E _ _ _ _ _ f hf
  exact h.bound hf hc (h.relation hf)
end Iris71.Geo
end
end

/- AtlasPanel71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
theorem step_size (hn : middle ≤ τ) : 65/10000 ≤ τ-start := by
  unfold middle start at *
  norm_num [Dual.val,Dual.unit,Certificate.rat] at hn ⊢
  linarith
theorem Schedule.upper (sd : Schedule p c E) (hm : τ ≤ stopAt) : τ-start ≤ val p.gap := by
  refine (sub_le_sub hm (le_refl start)).trans (le_trans ?_ sd.first)
  norm_num [start,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem Survey.individual (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Child J k) (hl : Later N C J k start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    l.payment E Dual.gap (τ-start) J k ≤ 34 := by
  have hh := l.pressure (U₀:=univ (α:=Unit)) (M:=fun _ => J) (d₀:=fun _ => k)
    (t:=fun _ => τ-start) ss.weights ss.scale ss.recipe.gap Dual.gap_pos.le hf
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp) (fun _ _ => hl)
    (fun _ _ => le_trans (by norm_num) (step_size hn)) (fun _ _ => sd.upper hm)
  apply sd.cap (rows:=tab)
  simpa only [sum_const,card_univ,Fintype.card_unit,one_smul] using hh
theorem Survey.sizes (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    surfaceJ J ≤ 3490000 ∧ surfaceN J < p7000 := by
  have h := ss.individual sd secondPane ss.right (.inr ⟨rfl,hp⟩) hl hm hn
  change (τ-start)*((surfaceJ J+Dual.A*surfaceN J)/(4*Dual.A*Dual.V*E)) ≤ 34 at h
  rw [← mul_div_assoc,div_le_iff₀ (show 0 < 4*Dual.A*Dual.V*E by
    have := Dual.A_pos;have := Dual.V_pos;have := ss.scale.large;positivity)] at h
  have hj : 0 ≤ surfaceJ J := secondPane.surf_nn hp
  have hz : 0 ≤ surfaceN J := mixed_nonneg seeds_proper hp.size.le
  have h' := (mul_le_mul_of_nonneg_right (step_size hn)
    (add_nonneg hj (mul_nonneg Dual.A_pos.le hz))).trans h
  have he := sd.high
  norm_num [Dual.A,Dual.V,Dual.E₁,p7000] at h' he ⊢
  constructor <;> linarith only [hj,hz,h',he]
theorem Survey.panel (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle < τ)
    (hg : On g w₀ J Γ') (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hΓ : Γ' ⊆ Γ) :
    Panel J c g w₀ Γ' := by
  obtain ⟨hj,hz⟩ := ss.sizes sd hp hl hm hn.le
  exact hp.panel (ss.reading sd hp hl hm hn) hj hz hg pk ht hΓ sd.price sd.high hn
end Iris71.Geo
end
end

/- AtlasLine71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
def lastAt : ℚ := 9/20000
def timeL (τ : ℚ) := τ-lastAt
theorem timeL_eq (τ : ℚ) : timeL τ = τ-start+Dual.gap := by
  norm_num [timeL,lastAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.gap]
  ring
theorem timeL_lo (hn : middle ≤ τ) : 171/20000 ≤ timeL τ := by
  rw [timeL_eq,Dual.gap]
  linarith only [step_size hn]
theorem line_capacity (l : Pane) (he : 0 < E)
    (hc : l.payment E Dual.gap (τ-start) P 0 ≤ 34) :
    timeL τ * l.count P * Dual.gap ≤ 34*(4*l.β*Dual.V*E)*E := by
  have hh := l.β_pos
  have hv := Dual.V_pos
  change (τ-start+Dual.gap)*Dual.gap*(l.count P/(4*l.β*Dual.V*E^2)) ≤ 34 at hc
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hc
  rw [timeL_eq]
  linarith only [hc]
theorem Survey.line_caps (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Line J) (hl : Later N C J 0 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    lineN J < p7000 ∧ Census.Caps (timeL τ) (lineN J) (lineR J) (lineH J) := by
  have q : Child J 0 := .inl ⟨rfl,hp⟩
  have h₁ := line_capacity firstPane ss.scale.large (ss.individual sd firstPane ss.left q hl hm hn)
  have h₂ := line_capacity secondPane ss.scale.large (ss.individual sd secondPane ss.right q hl hm hn)
  have hleft : timeL τ*lineN J ≤ 7/2000*Census.p :=
    le_of_mul_le_mul_right (h₁.trans sd.frame.forward) Dual.gap_pos
  have hright : timeL τ*lineR J ≤ 49/1000*Census.p :=
    le_of_mul_le_mul_right (h₂.trans sd.frame.cap) Dual.gap_pos
  have he : 0 < lineN J := lt_of_lt_of_le (by norm_num) (lineN_pos hp.prime hp.size hp.seed)
  have hr : 0 ≤ lineR J := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hp.size.le
  refine ⟨?_,timeL_lo hn,he,hr,lineH_nn hp.size.le,hright⟩
  have hh := (mul_le_mul_of_nonneg_right (timeL_lo hn) he.le).trans hleft
  norm_num [Census.p,p7000] at hh ⊢
  linarith only [hh]
def curveSheet (J : Ideal R) (hd : dim J ≤ 1) (τ N : ℚ) : Dual.Curve :=
  ⟨Dual.main (timeL τ) (lineN J) (lineR J) (lineH J) N, lineN J, le_max_left _ _, lineN_nn hd⟩
def curveLoss (J : Ideal R) (τ : ℚ) :=
  Census.error (timeL τ) (lineN J) (lineR J) (lineH J)
theorem curve_count (J : Ideal R) (hd : dim J ≤ 1) (τ N : ℚ) :
    N ≤ (curveSheet J hd τ N).N*Census.scale + curveLoss J τ := by
  rw [← sub_le_iff_le_add]
  exact (div_le_iff₀ Census.scale_pos).mp (le_max_right (0:ℚ) ((N-curveLoss J τ)/Census.scale))
theorem Survey.curve (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Line J) (hl : Later N C J 0 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ)
    (hg : On g w₀ J Γ') (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hΓ : Γ' ⊆ Γ) :
    (curveSheet J hp.size.le τ Γ'.card).Main τ := by
  obtain ⟨hj,hz⟩ := ss.line_caps sd hp hl hm hn
  have ht' : Marked J g w₀ Γ' := ⟨hp.prime,hp.size,hp.seed,hp.value,hp.other,hj,hg,
    Γ,h,pk,ht.low,ht.high,hΓ⟩
  apply max_le
  · exact div_nonneg (mul_nonneg (mul_nonneg (Census.μ_pos _).le Census.p_pos.le) hz.degree.le)
      Census.scale_pos.le
  apply div_le_div_of_nonneg_right _ Census.scale_pos.le
  exact sub_le_iff_le_add.mpr (ht'.census hz)
end Iris71.Geo
end
end

/- AtlasSpace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
theorem Focus.bottom (h : Focus N π e lim Λ n rows) :
    μ ≤ height N π Λ ⊥ := by
  have hh : rows.Width (Iris71.strip 1 0) (height N π Λ ⊥) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) h.clock.unit.le,?_⟩
    intro i hi hr
    rw [Iris71.strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,hq⟩ := h.layer _ hi hr
    rw [←he]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Stage.high hq.stage ht)) h.clock.unit.le
  simpa using rows.integrate (N:=1) (by decide) (x:=fun _ => height N π Λ ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem Focus.full (h : Focus N π e lim Λ n rows) (hm : 0 < μ) :
    (0:ℚ) < spaceMass n lim ∧ Fintype.card τ = n ∧
    deg ⊥ (paddedBox e F lim) = (spaceMass n lim:ℚ) := by
  have hr := (mul_pos hm rows.pos).trans_le rows.total
  have he : ∃ i ∈ range rows.n, 0 < rows.R i := by
    by_contra! hn
    exact hr.not_ge (sum_nonpos hn)
  obtain ⟨i,hi,hp⟩ := he
  obtain ⟨t,d,ht,he,hq⟩ := h.layer _ (mem_range.mp hi) hp
  have hs : d 0 = spaceMass n lim := hq.volume
  rw [← hs]
  exact ⟨Nat.cast_pos.mpr (hq.stage.positive 0 (Nat.zero_le _)),hq.size,hq.stage.dim_deg.2⟩
theorem Focus.total (h : Focus N π e lim Λ n rows) (hm : 0 < μ)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass n lim) n (L i) (z i) (q i) (k i) (low i))
    (hd : ∀ i ∈ U, ∀ j < n, k i ≤ j → z i ≤ low i (j+1))
    (hy : ∀ i ∈ U, low i n ≤ μ)
    (ha : ∀ i ∈ U, z i ≤ a) :
    ∑ i ∈ U, rise a (z i) (low i) (q i) (k i) n ≤ 1 := by
  obtain ⟨hW,hcard,hdeg⟩ := h.full hm
  have ht := h.clock.inside (g:=1) hW (padded_good ..) (show (⊥ : Ideal B).IsPrime from inferInstance)
    (by rw [dim_zero_ideal,hcard]) (le_refl n) hcard hn hh
    (by
      intro i hi
      obtain ⟨m,⟨Q⟩,hb⟩ := (hh i hi).probe
      exact ⟨m,Q,hb,Q.initial.ge⟩)
    hd (fun i hi => (hy i hi).trans h.bottom) ha
  rw [tsub_self,pow_zero,div_one,mul_one,hdeg] at ht
  exact le_of_mul_le_mul_right (ht.trans_eq (one_mul _).symm) hW
end Atlas71.Multi
end
end

/- AtlasCeiling71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
def minCut : ℚ := start + val 7011000
def minTime : ℚ := val 13611000
theorem minCut_le : minCut ≤ minTime := by
  norm_num [minCut,minTime,start,Dual.val,Dual.unit,Certificate.rat]
theorem stop_lt : stopAt < minCut := by
  norm_num [minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat]
theorem minTime_pos : 0 < minTime := Dual.val_pos (by decide)
theorem middle_lt : middle < stopAt := by
  norm_num [middle,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem start_lt : start < middle := by
  norm_num [middle,start,Dual.val,Dual.unit,Certificate.rat]
theorem Early.minCut (ht : Early N C P start (val p.gap) τ) (sd : Schedule p c E) :
    Early N C P start (val 7011000) τ :=
  ⟨ht.1,fun J hj hl hd => (add_le_add_right sd.first _).trans (ht.2 J hj hl hd)⟩
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem Survey.parents (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (ax i))
    (ht : ∀ i ∈ U₀, Early N C (M i) start (val p.gap) τ) (hm : τ ≤ stopAt) :
    (∑ i ∈ U₀, l.actual E (ax i) (M i))*((minTime-τ)*(minCut-τ)) ≤ E*Dual.V := by
  have hs : τ ≤ minCut := hm.trans stop_lt.le
  have ha := hs.trans minCut_le
  have he := hf.total (L:=fun i => l.image (M i)) (z:=fun _ => τ) (k:=fun _ => 2)
    (q:=fun i => l.actual E (ax i) (M i)/(E*Dual.V)) (a:=minTime)
    (low:=fun _ => parentFloor minTime start (val 7011000))
    (minTime_pos.trans_le sd.minimum)
    (U:=U₀)
    (by
      intro i hi j hj h
      have h₁ := hp i hi
      have h₂ := hp j hj
      have h₃ := l.compare h₁.prime (l.ind h₁.prime h₁.seeds) h₂.prime (l.ind h₂.prime h₂.seeds) h
      exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw [h₁.size,h₂.size])))
    (fun i hi => l.site_parent ss.weights ss.scale (hp i hi) ((ht i hi).minCut sd) _)
    (fun _ _ j hj hk => by interval_cases j;exact hs;exact ha)
    (fun _ _ => sd.minimum) (fun _ _ => ha)
  simp only [parent_rise,show min minTime (start+val 7011000) = minCut from min_eq_right minCut_le,
    ← sum_mul,← sum_div,div_mul_eq_mul_div] at he
  exact (div_le_one (mul_pos ss.scale.large Dual.V_pos)).mp he
theorem Survey.ceiling (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Parent P axis) (ht : Early N C P start (val p.gap) τ) (hm : τ ≤ stopAt) :
    l.actual E axis P ≤ 3200 := by
  have hh := ss.parents sd l hf (U₀:=univ (α:=Unit)) (M:=fun _ => P) (ax:=fun _ => axis)
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp)
    (fun _ _ => ⟨ht.1.trans hm,ht.2⟩) (le_refl stopAt)
  have he := sd.high
  norm_num [minTime,minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.V,Dual.E₁] at hh he
  linarith only [hh,he]
end Iris71.Geo
end
end

/- AtlasBoardSource71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
theorem invoice_equal {Q Q' : Motion} (h : Lens.Invoices Q U₀ M count)
    (hL : Q'.L = Q.L) (hA : Q'.A = Q.A) : Lens.Invoices Q' U₀ M count := by
  intro F hf hx hb
  rw [hL,hA]
  exact h _ hf hx hb
theorem Stated.priceG {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : 2*f ≤ smallFront) (he : ρ.family ≠ .base) : f*ρ.G ≤ ρ.N := by
  have hv := mul_le_mul_of_nonneg_right hf h.basic.degree
  have ha := mul_le_mul_of_nonneg_left h.front (show 0 ≤ smallFront from Dual.val_nn _)
  linarith only [hv,ha,(h.required he).1]
theorem Stated.priceH {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : f ≤ smallBack) (he : ρ.family ≠ .base) : f*ρ.H ≤ ρ.N :=
  (mul_le_mul_of_nonneg_right (hf.trans (by norm_num [smallBack,smallFront,Dual.val,
    Dual.unit,Certificate.rat])) h.basic.height).trans (h.required he).1
theorem Stated.priceJ {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : f ≤ smallBack) (he : ρ.family ≠ .base) : f*ρ.J ≤ ρ.N :=
  (mul_le_mul_of_nonneg_right hf h.basic.reverse).trans (h.required he).2
theorem Board.moment {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
    (h : Board N C E (val p.gap) U₀ M ax u) (ss : Survey N G C E p tab) (l₀ : Lens τ ι ν)
    {Q : Motion} (hc : l₀.Compatible Q E)
    (hF : Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) tab)
    (hz : Lens.Invoices Q U₀ M (fun i => (u i).N))
    (filter : Family → Bool) (f : Entry → ℚ) (hb : filter .base = false)
    (hn : ∀ i ∈ U₀, 0 ≤ f (u i))
    (ha : ∀ i ∈ U₀, M i ≠ ⊥ → f (u i) = l₀.bill E (ax i) (M i))
    (hp : ∀ i ∈ U₀, (u i).family ≠ .base → Q.f * f (u i) ≤ (u i).N)
    (hg : ∀ i ∈ U₀, filter (u i).family → l₀.Screen Q (M i)) :
    Q.Source ℕ tab U₀ (fun i => if filter (u i).family then f (u i) else 0)
      (fun i => (u i).t) (fun i => (u i).N) := by
  have hne (i : κ) (hi : i ∈ U₀) (he : filter (u i).family) : M i ≠ ⊥ := by
    intro h₀
    rw [((h.has i hi).zero h₀).1,hb] at he
    contradiction
  apply l₀.source (M:=M) (ax:=ax) ss.weights ss.scale hc hF ss.box _ _ _ _ _ hz
  · intro i hi; split;exact hn i hi;exact le_rfl
  · exact fun i hi => (Dual.val_nn _).trans (h.has i hi).basic.time
  · intro i hi
    split
    next he => exact hp i hi (by intro he';rw [he',hb] at he;contradiction)
    rw [mul_zero]
    exact (h.has i hi).basic.samples
  · intro i hi hn' j hj hm
    split at hn' <;> [skip;contradiction]
    split at hm <;> [skip;contradiction]
    exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
      (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
  intro i hi hn'
  split at hn' <;> [skip;contradiction]
  have he : filter (u i).family := by assumption
  have hm := hne i hi he
  rw [ite_eq_left he]
  exact ⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).early hm).1⟩
end Iris71.Geo
end
end

/- AtlasBoard71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
theorem Board.sources (h : Board N C E (val p.gap) U₀ M ax u)
    (ss : Survey N G C E p tab)
    (hs : Lens.Invoices p.G U₀ M (fun i => (u i).N))
    (hL : ∀ i ∈ U₀, Dual.Local c D₁ (u i))
    (htot : (∑ i ∈ U₀, (u i).Q) ≤ x)
    (hr : Pressure tab (val 250000) (val p.gap) (val 205000) x) :
    Dual.Sources ℕ p c D₁ U₀ u tab x := by
  have r := ss.recipe
  have hH := invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
  have hg := invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
  have hh := invoice_equal (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
  refine ⟨fun i hi => (h.has i hi).basic,hL,htot,hr,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.moment ss baseLens r.G ss.base hs Family.strongG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg) (fun i hi => (h.has i hi).kind.sG r)
  · exact h.moment ss firstPane.lens (r.H firstPane) ss.left hH Family.strongH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh) (fun i hi => (h.has i hi).kind.sH r)
  · exact h.moment ss secondPane.lens (r.H secondPane) ss.right hH Family.strongJ Entry.J rfl
      (fun i hi => (h.has i hi).basic.reverse) (fun i hi => (h.has i hi).reverse)
      (fun i hi => (h.has i hi).priceJ r.fh) (fun i hi => (h.has i hi).kind.sJ r)
  · exact h.moment ss baseLens r.g ss.base hg Family.useG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg') (fun i hi => (h.has i hi).kind.g r)
  · exact h.moment ss firstPane.lens r.h ss.left hh Family.useH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh') (fun i hi => (h.has i hi).kind.h r)
  · exact h.coarse ss firstPane ss.left (fun i hi => (h.has i hi).basic.height)
      (fun i hi => (h.has i hi).height) (fun i hi he => ((h.has i hi).zero he).2.2.1)
  exact h.coarse ss secondPane ss.right (fun i hi => (h.has i hi).basic.reverse)
    (fun i hi => (h.has i hi).reverse) (fun i hi he => ((h.has i hi).zero he).2.2.2)
end Iris71.Geo
end
end

/- AtlasDesk71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
open Certificate (Bin Table PayTable Prefix)
variable {b₀ : Bin}
def Designed (p : Parameters) := ∃ b₀ : Bin,
  Bin.Valid.{0,0,0,0,0,0,0,0,0} b₀ p ∧ ∀ L : Layers (val p.mass), PayTable L 1024 100000000 b₀.X
theorem designed880 : Designed params880 := ⟨bin880 0,validBin880_0,fun _ => X880_0pay⟩
theorem designed1080 : Designed params1080 := ⟨bin1080 0,validBin1080_0,fun _ => X1080_0pay⟩
theorem end_sum {T : Certificate.Table} {f : ℕ → ℕ} (hT : T.Valid)
    (hw : Prefix U₀ w t 100000000 T.size T.right f)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) (hf : ∀ i < T.size, f i ≤ n*100000000) :
    (∑ i ∈ U₀, w i) ≤ (n:ℚ) := by
  have hn := Nat.sub_lt hT.pos (show 0 < 1 by decide)
  have hh := hw _ hn
  change (∑ j ∈ U₀ with t j ≤ val (T.right (T.size-1)), w j) ≤ val (f (T.size-1)) at hh
  rw [filter_true_of_mem (fun i hi => (ht i hi).trans (Dual.val_le.mpr hT.last))] at hh
  exact hh.trans ((Dual.val_le.mpr (hf _ hn)).trans_eq (Dual.val_whole n))
theorem Designed.coarse (h : Designed p) (hm : Mass U₀ w t start stopAt)
    (hh : CoarseSource tab start (val p.gap) (p.G.E*p.G.V) U₀ w t) :
    (∑ i ∈ U₀, w i) ≤ 1700 := by
  obtain ⟨b,hv,hx⟩ := h
  have q := hv.coarse (hx tab) hh hm
  exact_mod_cast end_sum (n:=1700) hv.grid q.pref hm.hi (fun i hi => (hv.grid.row i hi).2.2.2.2.2.2.2.2)
theorem Designed.strongG (h : Designed p) (hh : p.G.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, w i) ≤ 401 := by
  obtain ⟨b,hv,hx⟩ := h
  have q := hv.strongG (hx tab) hh
  exact_mod_cast end_sum (n:=401) hv.grid q ht (fun i hi => (hv.grid.row i hi).2.2.2.2.1)
theorem Designed.strongH (h : Designed p) (hh : p.H.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, w i) ≤ 550 := by
  obtain ⟨b,hv,hx⟩ := h
  have q := hv.strongH (hx tab) hh
  exact_mod_cast end_sum (n:=550) hv.grid q ht (fun i hi => (hv.grid.row i hi).2.2.2.2.2.1)
theorem Designed.weakG (h : Designed p) (hh : p.g.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) (hl : ∀ i ∈ U₀, start ≤ t i) :
    (∑ i ∈ U₀, w i) ≤ 750 := by
  obtain ⟨b,hv,hx⟩ := h
  have q := hv.weakG (hx tab) hh ⟨hh.nonneg,hl,ht⟩
  exact_mod_cast end_sum (n:=750) hv.grid q.pref ht (fun i hi => (hv.grid.row i hi).2.2.2.2.2.2.1)
theorem Survey.aggregate (ss : Survey N G C E p tab) (hd : Designed p)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (ax i))
    (ht : ∀ i ∈ U₀, Early N C (M i) start (val p.gap) (t i))
    (hz : ∀ i ∈ U₀, start ≤ t i) (hm : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, l.actual E (ax i) (M i)) ≤ 1700 := by
  apply hd.coarse (tab:=tab) ⟨fun i hi => l.actual_nn ss.scale.large (hp i hi),hz,hm⟩
  rw [ss.recipe.G.heavy,ss.recipe.G.volume]
  exact l.coarse ss.weights ss.scale (Dual.val_nn _) ss.recipe.gap hf hn hp ht hz
theorem Survey.peak (ss : Survey N G C E p tab) (hd : Designed p)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Parent P axis) (ht : Early N C P start (val p.gap) τ) (hz : start ≤ τ)
    (hm : τ ≤ stopAt) : l.actual E axis P ≤ 1700 := by
  simpa using ss.aggregate hd l hf (U₀:=univ (α:=Unit)) (M:=fun _ => P) (ax:=fun _ => axis)
    (t:=fun _ => τ) (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp)
    (fun _ _ => ht) (fun _ _ => hz) (fun _ _ => hm)
end Iris71.Geo
end
end
