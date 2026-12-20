import ProximityPrize.SubmissionLower.SeedLength7044

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Seed

open Polynomial Finset
noncomputable section


open scoped ENat

variable {R : Type*} [CommRing R] {I T D : Ideal R[X]} {S : Ideal R} {F : R[X]}

/-- At least one coefficient is nonzero after restriction. -/
def Live (F : R[X]) (D : Ideal R[X]) : Prop :=
  ∃ i, C (F.coeff i) ∉ D

def depth (F : R[X]) (D : Ideal R[X]) : ℕ :=
  sInf {j | hasseDeriv j F ∉ D}

lemma Live.mono (h : Live F D) (ht : T ≤ D) : Live F T := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun hx => hi (ht hx)⟩

lemma Live.exists_order (h : Live F D) :
    ∃ j ≤ F.natDegree, hasseDeriv j F ∉ D := by
  let φ := Ideal.Quotient.mk D
  let f := F.map (φ.comp C)
  have hn : f ≠ 0 := by
    obtain ⟨i,hi⟩ := h
    intro hz
    apply hi
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change (φ.comp C) (F.coeff i) = 0
    rw [← coeff_map,show F.map (φ.comp C) = 0 from hz,coeff_zero]
  refine ⟨f.natDegree,natDegree_map_le,fun hm => ?_⟩
  have he : (hasseDeriv f.natDegree f).eval (φ X) = φ (hasseDeriv f.natDegree F) := by
    unfold f
    rw [hasseDeriv_map,eval_map,← eval₂_map,eval₂_at_apply,eval_map,eval₂_C_X]
  rw [hasseDeriv_natDegree_eq_C,eval_C] at he
  exact (leadingCoeff_ne_zero.mpr hn) (he.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm))

lemma Live.first (h : Live F D) : hasseDeriv (depth F D) F ∉ D := by
  obtain ⟨j,-,hj⟩ := h.exists_order
  exact Nat.sInf_mem (s := {j | hasseDeriv j F ∉ D}) ⟨j,hj⟩

lemma Live.le (h : Live F D) : depth F D ≤ F.natDegree := by
  obtain ⟨j,hj,hi⟩ := h.exists_order
  exact le_trans (Nat.sInf_le (s := {j | hasseDeriv j F ∉ D}) hi) hj

lemma depth_lt (F : R[X]) (D : Ideal R[X]) (i : ℕ) (hi : i < depth F D) :
    hasseDeriv i F ∈ D :=
  by_contra fun hn => hi.not_ge (Nat.sInf_le (s := {j | hasseDeriv j F ∉ D}) hn)

lemma Live.ge (h : Live F D) {m : ℕ} (hm : ∀ i < m, hasseDeriv i F ∈ D) :
    m ≤ depth F D := le_of_not_gt fun hn => h.first (hm _ hn)

lemma Live.pos (h : Live F D) (hf : F ∈ D) : 0 < depth F D := by
  apply h.ge (m := 1)
  intro i hi
  simpa [show i = 0 by omega] using hf

def Safe (F : R[X]) : Prop := ∀ n : ℕ, 0 < n → n ≤ F.natDegree → IsUnit (n : R[X])

lemma iter (a b : ℕ) (f : R[X]) :
    hasseDeriv a (hasseDeriv b f) = ((a+b).choose a : R[X]) * hasseDeriv (a+b) f := by
  have he := LinearMap.congr_fun (hasseDeriv_comp (R := R) a b) f
  simp only [LinearMap.comp_apply,LinearMap.smul_apply] at he
  rw [nsmul_eq_mul] at he
  exact he

lemma Live.transverse (h : Live F D) (hdeg : Safe F) (hf : F ∈ D) :
    ∃ f ∈ D, hasseDeriv 1 f ∉ D := by
  have hj := h.pos hf
  refine ⟨hasseDeriv (depth F D - 1) F,depth_lt _ _ _ (by omega),?_⟩
  rw [iter,show 1+(depth F D-1)=depth F D by omega,Nat.choose_one_right]
  intro hx
  obtain ⟨u,hu⟩ := hdeg _ hj h.le
  rw [← hu] at hx
  apply h.first
  simpa using D.mul_mem_left (↑u⁻¹ : R[X]) hx

lemma length_cut (hD : D.IsPrime) (h : Live F D) (hdeg : Safe F) (hf : F ∈ D)
    {p : R[X]} {r : ℕ} (hi : ∀ v ∈ I, ∀ i < r, hasseDeriv i v ∈ D)
    (hp : ∀ i < r, hasseDeriv i p ∈ D) :
    (r : ℕ∞) ≤ localLength (I ⊔ Ideal.span {p}) D hD := by
  obtain ⟨f,hf',hu⟩ := h.transverse hdeg hf
  refine length_at_contact hD hf' hu r ?_
  intro x hx j hj
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hx
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp hv
  rw [← e,map_add,hq,hasseDeriv_mul]
  refine D.add_mem (hi _ hu _ hj) (D.sum_mem fun ij hij => D.mul_mem_right _ (hp _ ?_))
  have := Finset.mem_antidiagonal.mp hij
  omega

lemma first_length (hT : T.IsPrime) (h : Live F T) (hdeg : Safe F)
    (hs : S.map C ≤ T) (hf : F ∈ T) :
    (depth F T : ℕ∞) ≤ localLength (S.map C ⊔ Ideal.span {F}) T hT := by
  refine length_cut hT h hdeg hf ?_ (depth_lt _ _)
  intro v hv i _
  apply hs
  rw [Ideal.mem_map_C_iff] at hv ⊢
  intro n
  rw [hasseDeriv_coeff]
  exact S.mul_mem_left _ (hv _)


end

end Koala7044.Seed
