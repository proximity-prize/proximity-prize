import ProximityPrize.SubmissionLower.BookShellProjection7065
import ProximityPrize.SubmissionLower.BookShellEliminate7065

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Persistent.Shell
noncomputable section
open Finset Module
open scoped Classical BigOperators Pointwise
open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (Poly4 BaseField p7000)
open Koala7000.StaticDiff (b7000 zCoeff hasCap4_zCoeff IsZFree isZFree_zCoeff exists_zCoeff_ne_zero)
open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.FloorBeforeFrob (coeff_zCoeff coeff_zCoeff_self zCoeff_coeff_sourceToPoly5
  embedL4_monomial)
open Koala7014.Bezout4Cap
open Koala7054.Columns
open Rect Rect.Ladder Rect.Ladder.LocalCount Motion Roof

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {D w A W d a r j k N : ℕ} {q : Poly4}
  {U : Submodule L Source2} {T G₀ B₀ : ℚ} {P : Source2}
  {ι : Type} [Fintype ι]

/-- The support bound for an actual source row, before clearing any coefficients.
    This is the monomial estimate used in StaticSurface.trueWeightLT_zvCoeff4. -/
lemma entry_weight (hk : 2 ≤ k) (hP : P ∈ Amb D w A k W) (i j : ℕ) :
    ∀ m ∈ (zvCoeff4 P i j).support,
      m 3 + k * m 0 + (k - 1) * m 1 + (k - 2) * m 2 < W := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, zvCoeff4, MvPolynomial.coeff_sum] at hm
  obtain ⟨e, he, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_sum] at hne1
  obtain ⟨a, ha, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  rw [MvPolynomial.coeff_monomial] at hne2
  split_ifs at hne2 with hm_eq
  · have hc_ne : Koala6971.Order2.coeffAt2 P e a (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := hne2
    by_contra hnot
    apply hc_ne
    apply hP e a (Finsupp.single 0 i + Finsupp.single 1 j)
    rintro ⟨_, _, hW⟩
    have hm0 : m 0 = e 0 := by rw [← hm_eq]; simp
    have hm1 : m 1 = e 1 := by rw [← hm_eq]; simp
    have hm2 : m 2 = e 2 := by rw [← hm_eq]; simp
    have hm3 : m 3 = a := by rw [← hm_eq]; simp
    simp only [Koala6971.Order2.grade2, Koala6971.Order2.jetOrder2, Fin.sum_univ_three] at hW
    rw [hm0, hm1, hm2, hm3] at hnot
    have h12 : e 1 + 2 * e 2 ≤ k * (e 0 + e 1 + e 2) := by nlinarith
    have hk1 : 1 ≤ k := by omega
    zify [hk, hk1, h12] at hW hnot
    nlinarith
  · exact (hne2 rfl).elim

def sectionZ (j : ℕ) : Poly4 →ₗ[BaseField] Poly4 where
  toFun := zCoeff j
  map_add' := by
    intro q₁ q₂
    ext m
    simp only [coeff_zCoeff,MvPolynomial.coeff_add]
    split <;> simp
  map_smul' := by
    intro c x
    ext m
    simp only [coeff_zCoeff,MvPolynomial.coeff_smul,RingHom.id_apply]
    split <;> simp

lemma coefficient_bound (hk : 2 ≤ k) (hP : P ∈ Amb D w A k W) (m : Fin 4 →₀ ℕ) :
    ∃ p : Polynomial L, p.natDegree ≤ W ∧
      (chooseQ P).coeff m = algebraMap (Polynomial L) BaseField p := by
  let Q := zvCoeff4 P (m 3) 0
  let t := m - Finsupp.single (3 : Fin 4) (m 3)
  let u := fun b : Fin 4 →₀ ℕ =>
    Finsupp.single (0 : Fin 4) (b 0) + Finsupp.single 1 (b 1) + Finsupp.single 2 (b 2)
  let a := fun b : Fin 4 →₀ ℕ =>
    if u b = t then Polynomial.monomial (b 3) (Q.coeff b) else 0
  refine ⟨∑ b ∈ Q.support, a b,?_,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro b hb
    have ht : b 3 < W := by have := entry_weight hk hP (m 3) 0 b hb; omega
    dsimp only [a]
    split
    · exact (Polynomial.natDegree_monomial_le _).trans ht.le
    · simp
  rw [← coeff_zCoeff_self,chooseQ,zCoeff_coeff_sourceToPoly5]
  change (embedL4 Q).coeff t = _
  conv_lhs => rw [Q.as_sum,map_sum,MvPolynomial.coeff_sum]
  rw [map_sum]
  apply sum_congr rfl
  intro b _
  rw [embedL4_monomial,MvPolynomial.coeff_monomial]
  dsimp [a,u]
  split <;> simp

def witness (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (D w A r : ℕ) : Prop :=
  ∃ q, Hold M F D w A r q ∧ ∃ i, zCoeff i q ≠ 0 ∧ Roof.weighted M (zCoeff i q)

lemma mixed_weight {f : ι → Source2} (b : ι → Polynomial L)
    (hf : ∀ i, f i ∈ Amb D w A (b7000+M.overhead.toNat) W)
    (hb : ∀ i, (b i).natDegree < N) (hN : W + N ≤ p7000)
    (he : q = ∑ i, (algebraMap (Polynomial L) BaseField (b i)) • chooseQ (f i))
    (hn : zCoeff j q ≠ 0) : Roof.weighted M (zCoeff j q) := by
  let k := b7000 + M.overhead.toNat
  have hk : 2 ≤ k := by have : b7000 = 131071 := rfl; unfold k; omega
  apply weighted_of_free hn (isZFree_zCoeff j q) hN
  let R := ∑ i, (zvCoeff4 (f i) j 0 * multi (b i) N)
  refine ⟨R,1,one_ne_zero,?_,?_⟩
  · rw [map_one,one_mul,he]
    change sectionZ j (∑ i, (algebraMap (Polynomial L) BaseField (b i)) • chooseQ (f i)) = _
    rw [map_sum,show R = ∑ i, (zvCoeff4 (f i) j 0 * multi (b i) N) from rfl,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,map_mul,multi_eq (b i) (hb i).le]
    change _ • zCoeff j (chooseQ (f i)) = _
    rw [chooseQ,zCoeff_coeff_sourceToPoly5,MvPolynomial.smul_eq_C_mul,mul_comm]
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  unfold R at hm
  rw [MvPolynomial.coeff_sum] at hm
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [multi,mul_sum,MvPolynomial.coeff_sum] at hi
  obtain ⟨t,ht,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hc := MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hne)
  obtain ⟨p,hp,z,hz,hpz⟩ := Finset.mem_add.mp hc
  have hz' := MvPolynomial.support_monomial_subset hz
  have hz0 := mem_singleton.mp hz'
  have hw := entry_weight hk (hf i) j 0 p hp
  have htn := mem_range.mp ht
  rw [←hpz,hz0]
  simp only [Finsupp.add_apply,Finsupp.single_apply,Fin.reduceEq,ite_false,ite_true,add_zero]
  unfold k at hw
  omega

lemma chooseQ_free {f : ι → Source2} (hf : ∀ i, f i ∈ Amb D w A k (W+1))
    (ht : ∀ c : ι → L, (∑ i, c i • f i) ∈ Amb D w A k W → ∀ i, c i = 0) :
    LinearIndependent BaseField (fun i => chooseQ (f i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp (free_col hf ht)
  funext j
  have hz := congrArg (sectionZ j) hc
  rw [map_sum,map_zero] at hz
  simp only [map_smul] at hz
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
  exact hz

/-- Restrict the polynomial coefficients to a range where they preserve the
    true weight of all projected columns. If the inner box has no such witness,
    the only combination falling inside is the trivial one. -/
theorem bounded_projection {f : ι → Source2}
    (hf : ∀ i, f i ∈ Amb D w A (b7000+M.overhead.toNat) W)
    (hf' : ∀ i, chooseQ (f i) ∈ rows M F D w A r)
    (ht : LinearIndependent BaseField (fun i => chooseQ (f i)))
    (hd : d ≤ D) (ha : a ≤ w) (hN : W + N ≤ p7000) (hn : 0 < N)
    (hw : ¬ witness M F d a A r) :
    Fintype.card ι * N + finrank BaseField (rows M F d a A r) * (W+N) ≤
      finrank BaseField (rows M F D w A r) * (W+N) := by
  haveI : Module.Finite BaseField (rows M F D w A r) := finite_rows
  rw [← rows_interior hd ha]
  let J := {m : Fin 4 →₀ ℕ // m ∉ support4 (Slim.box d a) A}
  let test : J → Poly4 →ₗ[BaseField] BaseField := fun j => MvPolynomial.lcoeff BaseField j.val
  refine polynomial_rank (K:=L) _ _ test ?_ ?_ (fun i => chooseQ (f i)) hf' hn ?_ ?_
  · intro x hx j
    change x.coeff j.val = 0
    by_contra he
    exact j.property (hx (MvPolynomial.mem_support_iff.mpr he))
  · intro x hx m hm
    by_contra he
    exact MvPolynomial.mem_support_iff.mp hm (hx ⟨m,he⟩)
  · intro i j
    exact coefficient_bound (by have : b7000 = 131071 := rfl; omega) (hf i) j.val
  intro b hb hc
  let x := ∑ i, (algebraMap (Polynomial L) BaseField (b i)) • chooseQ (f i)
  have hq : x ∈ rows M F D w A r :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf' i)
  have hzero : x = 0 := by
    by_contra hne
    have hh : Hold M F D w A r x := Or.resolve_left hq hne
    obtain ⟨i,hi⟩ := exists_zCoeff_ne_zero hne
    exact hw ⟨x,⟨hc,hh.deep⟩,i,hi,mixed_weight b hf hb hN rfl hi⟩
  intro i
  have he := Fintype.linearIndependent_iff.mp ht
    (fun i => algebraMap (Polynomial L) BaseField (b i)) hzero i
  exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp he

end
end Koala7054.Layer.Persistent.Shell
