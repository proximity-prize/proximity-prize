import ProximityPrize.SubmissionLower.Jet4_BinaryLayers

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

namespace Koala6977.BinaryLayers
open MvPolynomial
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.AlgGeo
noncomputable section

variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 4) k
local notation "Der" => Derivation k A A

/-- Clear denominators in the two local generators. -/
theorem generators (P : Ideal A) [P.IsPrime] (ht : P.height ≤ 2) :
    ∃ u ∈ P, ∃ v ∈ P, (Ideal.span {u,v}).map (algebraMap A (Localization.AtPrime P)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  let R := Localization.AtPrime P
  let m := IsLocalRing.maximalIdeal R
  let φ := algebraMap A R
  obtain ⟨d,hd,y,hy⟩ := exists_generators_maximalIdeal_of_height_le P (h := 2) ht
  have aux (j : ℕ) : ∃ a ∈ P, ∀ i : Fin d, i.val = j → y i ∈ Ideal.span {φ a} := by
    by_cases hj : j < d
    · let i : Fin d := ⟨j,hj⟩
      obtain ⟨⟨u,s⟩,hu⟩ := IsLocalization.surj P.primeCompl (y i)
      have hu' : y i * φ s = φ u := hu
      have yi : y i ∈ m := by
        unfold m
        rw [← hy]
        exact Ideal.subset_span ⟨i,rfl⟩
      have h : u ∈ P := (IsLocalization.AtPrime.to_map_mem_maximal_iff R P u).mp
        (hu' ▸ Ideal.mul_mem_right (φ s) m yi : φ u ∈ m)
      refine ⟨u,h,fun i' hi' => ?_⟩
      rw [show i'=i from Fin.ext hi']
      obtain ⟨z,hz⟩ := IsLocalization.map_units R s
      have hz' : (z : R) = φ s := hz
      rw [← hz'] at hu'
      rw [show y i = φ u * ↑z⁻¹ by rw [← hu', mul_assoc, Units.mul_inv, mul_one]]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · exact ⟨0,P.zero_mem,fun i hi => by omega⟩
  obtain ⟨u,hu,hU⟩ := aux 0
  obtain ⟨v,hv,hV⟩ := aux 1
  refine ⟨u,hu,v,hv,le_antisymm ?_ ?_⟩
  · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P)]
    apply Ideal.map_mono
    rw [Ideal.span_le]
    rintro x (rfl | hx)
    · exact hu
    · rw [Set.mem_singleton_iff] at hx
      exact hx ▸ hv
  · rw [← hy, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    by_cases hi : i.val = 0
    · exact (Ideal.span_singleton_le_iff_mem _ |>.mpr
        (Ideal.mem_map_of_mem φ (Ideal.subset_span (Set.mem_insert u {v})))) (hU i hi)
    · exact (Ideal.span_singleton_le_iff_mem _ |>.mpr
        (Ideal.mem_map_of_mem φ (Ideal.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))))) (hV i (by omega))

private theorem clear (P I : Ideal A) [P.IsPrime]
    (h : I.map (algebraMap A (Localization.AtPrime P)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime P))
    {r : ℕ} {f : A} (hf : MemSymbolicPower P r f) :
    ∃ s : A, s ∉ P ∧ s * f ∈ I ^ r := by
  unfold MemSymbolicPower at hf
  rw [← h, ← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff P.primeCompl] at hf
  obtain ⟨⟨⟨g,hg⟩,s⟩,hsg⟩ := hf
  have inj : Function.Injective (algebraMap A (Localization.AtPrime P)) :=
    IsLocalization.injective (Localization.AtPrime P)
      (le_nonZeroDivisors_of_noZeroDivisors fun h0 => (Ideal.mem_primeCompl_iff.mp h0) P.zero_mem)
  have hsf : (s : A) * f = g := by
    apply inj
    rw [map_mul]
    simpa [mul_comm] using hsg
  exact ⟨s, s.property, by rwa [hsf]⟩

private theorem cancel (P : Ideal A) [P.IsPrime] {r : ℕ} {s f : A} (hs : s ∉ P)
    (hf : MemSymbolicPower P r (s * f)) : MemSymbolicPower P r f := by
  let R := Localization.AtPrime P
  let φ := algebraMap A R
  obtain ⟨z,hz⟩ := IsLocalization.map_units R (⟨s,hs⟩ : P.primeCompl)
  have he : (z : R) = φ s := hz
  unfold MemSymbolicPower at hf ⊢
  rw [map_mul, ← he] at hf
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using
    Ideal.mul_mem_left _ (↑z⁻¹ : R) hf

private theorem base_mem (P : Ideal A) [P.IsPrime] {r : ℕ} {f : A} (h : f ∈ P^r) :
    MemSymbolicPower P r f := by
  unfold MemSymbolicPower
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P), ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

private theorem lowering (P : Ideal A) (D : Der) {r : ℕ} {f : A} (hf : f ∈ P ^ (r+1)) :
    D f ∈ P ^ r := by
  induction r generalizing f with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ hx
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hy (ih hx)
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy

theorem down (P : Ideal A) [P.IsPrime] (D : Der) {r : ℕ} {f : A}
    (hf : MemSymbolicPower P (r+1) f) : MemSymbolicPower P r (D f) := by
  obtain ⟨s,hs,h⟩ := clear P P (Localization.AtPrime.map_eq_maximalIdeal (I := P)) hf
  apply cancel P hs
  have hd := base_mem P (lowering P D h)
  unfold MemSymbolicPower at hd hf ⊢
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add] at hd
  have hx := Ideal.mul_mem_right (algebraMap A (Localization.AtPrime P) (D s)) _
    (Ideal.pow_le_pow_right (Nat.le_succ r) hf)
  rw [← map_mul] at hx
  simpa only [add_sub_cancel_right] using (Submodule.sub_mem _ hd hx)

def det (D E : Der) (u v : A) := D u * E v - D v * E u

private theorem euler (I : Ideal A) (T : Der) (c : A)
    (h : ∀ x ∈ I, T x - c * x ∈ I ^ 2)
    (hT : ∀ x, T x ∈ I)
    (r : ℕ) {x : A} (hx : x ∈ I ^ r) :
    T x - (r : A) * c * x ∈ I ^ (r+1) := by
  induction r generalizing x with
  | zero => simpa using hT x
  | succ r ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [show T (a*b) - ((r+1 : ℕ) : A) * c * (a*b) =
          (T a - (r : A)*c*a)*b + a*(T b - c*b) by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Nat.cast_succ]; ring]
      apply Ideal.add_mem
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb
      · rw [show r+1+1 = r+2 by omega, pow_add]
        exact Ideal.mul_mem_mul ha (h b hb)
    · intro a b ha hb
      rw [map_add, mul_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

/-- The adjugate supplies a scaled Euler derivation on the two generators. -/
theorem detect_of_generators (P : Ideal A) [P.IsPrime] {u v : A} (hu : u ∈ P) (hv : v ∈ P)
    (gen : (Ideal.span {u,v}).map (algebraMap A (Localization.AtPrime P)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime P))
    (D E : Der) (hdet : det D E u v ∉ P)
    {r : ℕ} (hr : (r : k) ≠ 0) {x : A} (hx : MemSymbolicPower P r x)
    (hd : MemSymbolicPower P r (D x)) (he : MemSymbolicPower P r (E x)) :
    MemSymbolicPower P (r+1) x := by
  let I : Ideal A := Ideal.span {u,v}
  have huI : u ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hvI : v ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let a := u * E v - v * E u
  let b := v * D u - u * D v
  let T : Der := a • D + b • E
  let c := det D E u v
  have ha : a ∈ I := I.sub_mem (Ideal.mul_mem_right _ _ huI) (Ideal.mul_mem_right _ _ hvI)
  have hb : b ∈ I := I.sub_mem (Ideal.mul_mem_right _ _ hvI) (Ideal.mul_mem_right _ _ huI)
  have hT (y : A) : T y ∈ I :=
    I.add_mem (Ideal.mul_mem_right (D y) I ha) (Ideal.mul_mem_right (E y) I hb)
  have base (y : A) (hy : y ∈ I) : T y - c*y ∈ I^2 := by
    obtain ⟨s,t,rfl⟩ := Ideal.mem_span_pair.mp hy
    have eu : T u = c*u := by change a*D u+b*E u = _; unfold a b c det; ring
    have ev : T v = c*v := by change a*D v+b*E v = _; unfold a b c det; ring
    rw [map_add, Derivation.leibniz, Derivation.leibniz, eu, ev]
    simp only [smul_eq_mul]
    rw [pow_two]
    convert Ideal.add_mem (I*I) (Ideal.mul_mem_mul huI (hT s)) (Ideal.mul_mem_mul hvI (hT t)) using 1 <;> ring
  have sub : I ≤ P := by
    rw [show I = Ideal.span {u,v} from rfl, Ideal.span_le]
    rintro y (rfl | hy)
    · exact hu
    · rw [Set.mem_singleton_iff] at hy
      exact hy ▸ hv
  have mul {g f : A} (hg : g ∈ I) (hf : MemSymbolicPower P r f) :
      MemSymbolicPower P (r+1) (g*f) := by
    unfold MemSymbolicPower at hf ⊢
    rw [map_mul, pow_succ']
    exact Ideal.mul_mem_mul
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P g).mpr (sub hg)) hf
  obtain ⟨s,hs,hsx⟩ := clear P I gen hx
  have ht : MemSymbolicPower P (r+1) (T x) := by
    change MemSymbolicPower P (r+1) (a*D x + b*E x)
    unfold MemSymbolicPower
    rw [map_add]
    exact Ideal.add_mem _ (mul ha hd) (mul hb he)
  have hf := base_mem P ((Ideal.pow_right_mono (n := r+1) sub)
    (euler I T c base hT r hsx))
  have hu' : IsUnit (r : A) := by
    simpa using (isUnit_iff_ne_zero.mpr hr).map (algebraMap k A)
  apply cancel P hs
  apply cancel P (show (r : A)*c ∉ P from fun hp =>
    (Ideal.IsPrime.mem_or_mem inferInstance hp).elim
      (fun h => (inferInstance : P.IsPrime).ne_top (P.eq_top_of_isUnit_mem h hu')) hdet)
  have hs' : MemSymbolicPower P (r+1) (T (s*x)) := by
    unfold MemSymbolicPower at ht ⊢
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x, map_add]
    apply Ideal.add_mem
    · rw [map_mul]
      exact Ideal.mul_mem_left _ _ ht
    · exact mul (hT s) hx
  unfold MemSymbolicPower at hf hs' ⊢
  rw [map_sub] at hf
  simpa only [sub_sub_cancel] using (Submodule.sub_mem _ hs' hf)


/-- A nonzero minor on any two elements remains nonzero on the generators. -/
theorem det_generators (P : Ideal A) [P.IsPrime] {u v : A} (hu : u ∈ P) (hv : v ∈ P)
    (gen : (Ideal.span {u,v}).map (algebraMap A (Localization.AtPrime P)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime P))
    (D E : Der) {f g : A} (hf : f ∈ P) (hg : g ∈ P) (hdet : det D E f g ∉ P) :
    det D E u v ∉ P := by
  let φ := Ideal.Quotient.mk P
  have lift (x : A) (hx : x ∈ P) :
      ∃ s a b : A, φ s ≠ 0 ∧ ∀ T : Der, φ s * φ (T x) = φ a * φ (T u) + φ b * φ (T v) := by
    obtain ⟨s,hs,h⟩ := clear P _ gen (base_mem P (r := 1) (f := x) (by rwa [pow_one]))
    rw [pow_one, Ideal.mem_span_pair] at h
    obtain ⟨a,b,h⟩ := h
    refine ⟨s,a,b,mt Ideal.Quotient.eq_zero_iff_mem.mp hs,fun T => ?_⟩
    have e := congrArg φ (congrArg T h)
    simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul,
      show φ u = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hu,
      show φ v = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hv,
      show φ x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_mul, add_zero] at e
    exact e.symm
  obtain ⟨s,a,b,hs,h⟩ := lift f hf
  obtain ⟨t,c,d,ht,j⟩ := lift g hg
  intro bad
  apply hdet
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ (det D E f g) = 0
  apply (mul_eq_zero.mp (show (φ s * φ t) * φ (det D E f g) = 0 from ?_)).resolve_left
    (mul_ne_zero hs ht)
  calc
    _ = (φ s * φ (D f)) * (φ t * φ (E g)) - (φ t * φ (D g)) * (φ s * φ (E f)) := by
      simp only [det, map_sub, map_mul]; ring
    _ = (φ a * φ d - φ b * φ c) * φ (det D E u v) := by
      rw [h,j,j,h]; simp only [det, map_sub, map_mul]; ring
    _ = 0 := by rw [show φ (det D E u v) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr bad, mul_zero]

end
end Koala6977.BinaryLayers
