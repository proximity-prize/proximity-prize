import ProximityPrize.SubmissionLower.P16Arc029

open Polynomial Module
open scoped Polynomial

namespace LabelBand

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]

open UniqueFactorizationMonoid
open scoped Classical

noncomputable section

private def chosen (δ : Derivation ℤ Φ[X] Φ[X]) (k : ℕ) (R : Φ[X] → Prop)
    (P : Φ[X]) : Finset Φ[X] :=
  (normalizedFactors P).toFinset.filter (fun f => δ f = 0 ∧ f^(k+1) ∣ P ∧ R f)

private theorem mem_chosen {δ : Derivation ℤ Φ[X] Φ[X]} {k : ℕ} {R : Φ[X] → Prop}
    {P f : Φ[X]} (hp : P ≠ 0) : f ∈ chosen δ k R P ↔
    Irreducible f ∧ f.Monic ∧ δ f = 0 ∧ f^(k+1) ∣ P ∧ R f := by
  rw [chosen, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hp]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩, fun h =>
    ⟨⟨h.1,h.2.1,(dvd_pow_self f (Nat.succ_ne_zero k)).trans h.2.2.2.1⟩, h.2.2⟩⟩

private def cross (δ : Derivation ℤ Φ[X] Φ[X]) (P Q : Φ[X]) :=
  δ P * Q - P * δ Q

private theorem exists_cross (δ : Derivation ℤ Φ[X] Φ[X])
    (hvar : ∃ x : E, δ (C (algebraMap E Φ x)) ≠ 0)
    {P Q : Φ[X]} (hp : P ≠ 0) (hq : Q ≠ 0) :
    ∃ b : E, b ≠ 0 ∧ cross δ P (b • Q) ≠ 0 := by
  by_cases h : cross δ P Q = 0
  · obtain ⟨b,hb⟩ := hvar
    refine ⟨b, fun hz => hb (by simp [hz]), ?_⟩
    rw [Algebra.smul_def,Polynomial.algebraMap_apply]
    have he : cross δ P (C (algebraMap E Φ b)*Q) =
        C (algebraMap E Φ b)*cross δ P Q - P*Q*δ (C (algebraMap E Φ b)) := by
      rw [cross,cross,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      ring
    rw [he,h,mul_zero,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hp hq) hb)
  exact ⟨1,one_ne_zero,by simpa⟩

private theorem cross_add (δ : Derivation ℤ Φ[X] Φ[X]) (P Q : Φ[X]) (c : E)
    (hc : δ (C (algebraMap E Φ c)) = 0) :
    cross δ (P+c • Q) Q = cross δ P Q := by
  rw [Algebra.smul_def,Polynomial.algebraMap_apply,cross,cross,map_add,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,hc]
  ring

private theorem common_pair (δ : Derivation ℤ Φ[X] Φ[X]) (k : ℕ) (R : Φ[X] → Prop)
    (hconst : Set.Infinite {x : E | δ (C (algebraMap E Φ x)) = 0})
    {P Q : Φ[X]} (hp : P ≠ 0) (hq : Q ≠ 0) (hw : cross δ P Q ≠ 0) :
    ∃ c : E, P+c • Q ≠ 0 ∧ chosen δ k R (P+c • Q) ⊆ chosen δ k R P ∩ chosen δ k R Q := by
  let F := (normalizedFactors (cross δ P Q)).toFinset
  let T (f : Φ[X]) : Set E :=
    {c | f^(k+1) ∣ P+c • Q ∧ ¬ (f^(k+1) ∣ P ∧ f^(k+1) ∣ Q)}
  have hT (f : Φ[X]) : (T f).Subsingleton := by
    intro c hc d hd
    by_contra hcd
    have hu : IsUnit (C (algebraMap E Φ (c-d))) :=
      isUnit_C.mpr ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hcd)).map _)
    have h : f^(k+1) ∣ Q := by
      have h := dvd_sub hc.1 hd.1
      rw [add_sub_add_left_eq_sub,←sub_smul,Algebra.smul_def,Polynomial.algebraMap_apply] at h
      exact hu.dvd_mul_left.mp h
    have h' : f^(k+1) ∣ c • Q := by
      rw [Algebra.smul_def]
      exact dvd_mul_of_dvd_right h _
    exact hc.2 ⟨by simpa using dvd_sub hc.1 h',h⟩
  obtain ⟨c,hc,hout⟩ := hconst.exists_notMem_finite
    (F.finite_toSet.biUnion (t:=T) (fun f _ => (hT f).finite))
  have hw' : cross δ (P+c • Q) Q ≠ 0 := by rw [cross_add δ P Q c hc]; exact hw
  have hn : P+c • Q ≠ 0 := fun he => hw' (by rw [he]; simp [cross])
  refine ⟨c,hn,fun f hf => ?_⟩
  obtain ⟨hi,hm,hδ,hf,hR⟩ := (mem_chosen hn).mp hf
  have hdvd : f ∣ P+c • Q := (dvd_pow_self f (Nat.succ_ne_zero k)).trans hf
  have hdf : f ∣ δ (P+c • Q) := by
    obtain ⟨r,hr⟩ := hdvd
    rw [hr,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hδ,mul_zero,add_zero]
    exact dvd_mul_right ..
  have hmem : f ∈ F := by
    rw [show F = _ from rfl, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hw]
    refine ⟨hi,hm,?_⟩
    rw [←cross_add δ P Q c hc,cross]
    exact dvd_sub (dvd_mul_of_dvd_left hdf _) (dvd_mul_of_dvd_left hdvd _)
  have he : f^(k+1) ∣ P ∧ f^(k+1) ∣ Q := by
    by_contra ht
    exact hout (Set.mem_biUnion hmem (show c ∈ T f from ⟨hf,ht⟩))
  exact Finset.mem_inter.mpr ⟨(mem_chosen hp).mpr ⟨hi,hm,hδ,he.1,hR⟩,
    (mem_chosen hq).mpr ⟨hi,hm,hδ,he.2,hR⟩⟩

theorem common (U : Submodule E Φ[X]) (δ : Derivation ℤ Φ[X] Φ[X]) (k : ℕ)
    (R : Φ[X] → Prop)
    (hconst : Set.Infinite {x : E | δ (C (algebraMap E Φ x)) = 0})
    (hvar : ∃ x : E, δ (C (algebraMap E Φ x)) ≠ 0)
    (hU : ∃ P ∈ U, P ≠ 0)
    (hbad : ∀ P ∈ U, P ≠ 0 → ∃ f : Φ[X], Irreducible f ∧ f.Monic ∧ δ f = 0 ∧
      f^(k+1) ∣ P ∧ R f) :
    ∃ f, R f ∧ ∀ P ∈ U, f^(k+1) ∣ P := by
  let F := chosen δ k R
  have hex : ∃ n : ℕ, ∃ P ∈ U, P ≠ 0 ∧ (F P).card = n := by
    obtain ⟨P,hP,hp⟩ := hU
    exact ⟨_,P,hP,hp,rfl⟩
  obtain ⟨P,hP,hp,hmin⟩ := Nat.find_spec hex
  obtain ⟨f,hf⟩ := hbad P hP hp
  refine ⟨f,hf.2.2.2.2,fun Q hQ => ?_⟩
  by_cases hq : Q = 0
  · rw [hq];exact dvd_zero _
  obtain ⟨b,hb,hw⟩ := exists_cross δ hvar hp hq
  have hq' := smul_ne_zero hb hq
  obtain ⟨c,hn,hsub⟩ := common_pair δ k R hconst hp hq' hw
  have hm : Nat.find hex ≤ (F (P+c • b • Q)).card :=
    Nat.find_min' hex ⟨_,U.add_mem hP (U.smul_mem _ (U.smul_mem b hQ)),hn,rfl⟩
  have he : F (P+c • b • Q) = F P := Finset.eq_of_subset_of_card_le
    (Finset.Subset.trans hsub Finset.inter_subset_left) (hmin.trans_le hm)
  have hf' : f ∈ F (P+c • b • Q) := he.symm ▸ (mem_chosen hp).mpr hf
  have hd := ((mem_chosen hq').mp (Finset.mem_inter.mp (hsub hf')).2).2.2.2.1
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at hd
  exact (isUnit_C.mpr ((isUnit_iff_ne_zero.mpr hb).map (algebraMap E Φ))).dvd_mul_left.mp hd

variable {W : Submodule E Φ[X]} {A B : Submodule E Φ}

private def blocks (r width : ℕ) : (Fin r → W) →ₗ[E] Φ[X] where
  toFun v := ∑ i, (Polynomial.X : Polynomial Φ)^(i.val*width) * (v i).val
  map_add' v w := by simp only [Pi.add_apply,Submodule.coe_add,mul_add,Finset.sum_add_distrib]
  map_smul' x v := by simp [Finset.smul_sum]

private theorem coeff_blocks {r width : ℕ} (v : Fin r → W) (n : ℕ) :
    (blocks r width v).coeff n =
      ∑ i, if i.val*width ≤ n then (v i).val.coeff (n-i.val*width) else 0 := by
  change Polynomial.lcoeff Φ n (∑ i, (Polynomial.X : Polynomial Φ)^(i.val*width) * (v i).val) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply,coeff_X_pow_mul']

private theorem blocks_mem {r width : ℕ} (v : Fin r → W)
    (ha : ∀ P ∈ W, ∀ i, P.coeff i ∈ A) (n : ℕ) : (blocks r width v).coeff n ∈ A := by
  rw [coeff_blocks]
  refine A.sum_mem fun i _ => ?_
  split
  · exact ha _ (v i).property _
  exact A.zero_mem

private theorem blocks_zero {r width hi : ℕ} (v : Fin r → W)
    (hhi : ∀ P ∈ W, P.natDegree ≤ hi)
    {n : ℕ} (hn : hi+r*width < n) : (blocks r width v).coeff n = 0 := by
  rw [coeff_blocks]
  apply Finset.sum_eq_zero
  intro i _
  split
  · apply natDegree_le_iff_coeff_eq_zero.mp (hhi _ (v i).property)
    have := Nat.mul_le_mul_right width i.isLt.le
    omega
  rfl

private theorem blocks_injective {r width lo hi : ℕ} (hwidth : hi+1 ≤ lo+width)
    (hlo : ∀ P ∈ W, P ≠ 0 → lo ≤ P.natDegree)
    (hhi : ∀ P ∈ W, P.natDegree ≤ hi) (v : Fin r → W)
    (he : blocks r width v = 0) : v = 0 := by
  by_contra hv
  let s := Finset.univ.filter fun i => (v i).val ≠ 0
  have hs : s.Nonempty := by
    by_contra hem
    apply hv
    ext1 i
    apply Subtype.ext
    exact by_contra fun hi => hem ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i := s.max' hs
  have hi' : (v i).val ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  let n := (v i).val.natDegree
  have hli : lo ≤ n := hlo _ (v i).property hi'
  have hz := coeff_blocks (width:=width) v (n+i.val*width)
  rw [he,coeff_zero,Finset.sum_eq_single i] at hz
  · rw [ite_eq_left (Nat.le_add_left ..),Nat.add_sub_cancel] at hz
    exact (leadingCoeff_ne_zero.mpr hi') hz.symm
  · intro j _ hji
    by_cases hj : (v j).val = 0
    · simp [hj]
    have hle : j ≤ i := Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    have hlt : j.val < i.val := (lt_of_le_of_ne (a:=j) hle hji)
    split
    · have hm := Nat.mul_le_mul_right width hlt
      rw [Nat.succ_mul] at hm
      exact natDegree_le_iff_coeff_eq_zero.mp (hhi _ (v j).property) _ (by omega)
    rfl
  · simp

private theorem block_bound [Module.Finite E W] [Module.Finite E A] (lo hi c : ℕ)
    (hlo : ∀ P ∈ W, P ≠ 0 → lo ≤ P.natDegree)
    (hhi : ∀ P ∈ W, P.natDegree ≤ hi)
    (ha : ∀ P ∈ W, ∀ i, P.coeff i ∈ A) (hb : B ≤ A)
    (hc : finrank E A ≤ finrank E B + c)
    (F : Φ[X]) (hdiv : ∀ P ∈ W, F ∣ P)
    (hnot : ∀ Q : Φ[X], Q ≠ 0 → (∀ i, Q.coeff i ∈ B) → ¬ F ∣ Q) :
    finrank E W ≤ (hi+1-lo)*c := by
  let D := B.mkQ.comp A.subtype
  let : Module.Finite E B := Submodule.finiteDimensional_of_le hb
  have hD : finrank E D.range ≤ c := by
    have hinc : LinearMap.range (Submodule.inclusion hb) ≤ LinearMap.ker D := by
      rintro _ ⟨x,rfl⟩
      rw [LinearMap.mem_ker]
      change B.mkQ x.val = 0
      rw [←LinearMap.mem_ker,Submodule.ker_mkQ]
      exact x.property
    have hk := Submodule.finrank_mono hinc
    rw [LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hb)] at hk
    have := D.finrank_range_add_finrank_ker
    omega
  let width := hi+1-lo
  have h (r : ℕ) : r*finrank E W ≤ (hi+1+r*width)*c := by
    let N := hi+1+r*width
    let G (i : Fin N) : (Fin r → W) →ₗ[E] Φ :=
      ((Polynomial.lcoeff Φ i).restrictScalars E).comp (blocks r width)
    let L (i : Fin N) : (Fin r → W) →ₗ[E] D.range :=
      D.rangeRestrict.comp ((G i).codRestrict A (fun v => blocks_mem v ha i))
    have hinj : Function.Injective (LinearMap.pi L) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      apply blocks_injective (lo:=lo) (hi:=hi) (width:=width) (by unfold width; omega) hlo hhi
      by_contra hne
      refine hnot _ hne (fun i => ?_) ?_
      · by_cases hi' : i < N
        · have eq := congrArg Subtype.val (congrFun hv (⟨i,hi'⟩ : Fin N))
          change B.mkQ ((blocks r width v).coeff i) = 0 at eq
          rw [←LinearMap.mem_ker,Submodule.ker_mkQ] at eq
          exact eq
        rw [blocks_zero v hhi (by unfold N at hi'; omega : hi+r*width < i)]
        exact B.zero_mem
      change F ∣ ∑ j : Fin r, (Polynomial.X : Polynomial Φ)^(j.val*width) * (v j).val
      apply Finset.dvd_sum
      exact fun j _ => dvd_mul_of_dvd_right (hdiv _ (v j).property) _
    have hh := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_pi_fintype,finrank_pi_fintype] at hh
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
    exact hh.trans (Nat.mul_le_mul_left N hD)
  by_contra! ht
  let r := (hi+1)*c+1
  have hl : r*(width*c+1) ≤ r*finrank E W := Nat.mul_le_mul_left _ ht
  have hr := hl.trans (h r)
  rw [mul_add,mul_one,←mul_assoc,add_mul (hi+1) (r*width) c] at hr
  unfold r at hr
  omega

/-- A band of label degrees has at most the quotient dimension per degree when
all nonzero witnesses are obstructed by stationary factors. -/
theorem bound (U V : Submodule E Φ[X]) [Module.Finite E U] (A B : Submodule E Φ)
    [Module.Finite E A] (δ : Derivation ℤ Φ[X] Φ[X]) (lo hi k c : ℕ)
    (hv : V ≤ U) (hlo : ∀ P ∈ U, P.degree < lo → P ∈ V)
    (hhi : ∀ P ∈ U, P.natDegree ≤ hi) (ha : ∀ P ∈ U, ∀ i, P.coeff i ∈ A)
    (hb : B ≤ A) (hc : finrank E A ≤ finrank E B + c)
    (hconst : Set.Infinite {x : E | δ (C (algebraMap E Φ x)) = 0})
    (hvar : ∃ x : E, δ (C (algebraMap E Φ x)) ≠ 0)
    (hbad : ∀ P ∈ U, P ≠ 0 → ∃ f : Φ[X], Irreducible f ∧ f.Monic ∧ δ f = 0 ∧
      f^(k+1) ∣ P ∧ ∀ Q : Φ[X], Q ≠ 0 → (∀ i, Q.coeff i ∈ B) → ¬ f^(k+1) ∣ Q) :
    finrank E U ≤ finrank E V + (hi+1-lo)*c := by
  by_cases hU : ∃ P ∈ U, P ≠ 0
  · obtain ⟨f,hn,hd⟩ := common U δ k
      (fun f => ∀ Q : Φ[X], Q ≠ 0 → (∀ i, Q.coeff i ∈ B) → ¬ f^(k+1) ∣ Q)
      hconst hvar hU hbad
    obtain ⟨W,hW⟩ := V.exists_isCompl
    let T := W ⊓ U
    have hTU : T ≤ U := inf_le_right
    let : Module.Finite E T := Submodule.finiteDimensional_of_le hTU
    let : Module.Finite E V := Submodule.finiteDimensional_of_le hv
    have hsum : V ⊔ T = U := by
      refine le_antisymm (sup_le hv hTU) (fun p hp => ?_)
      obtain ⟨v,hv',w,hw',rfl⟩ := Submodule.mem_sup.mp
        (show p ∈ V ⊔ W by rw [hW.sup_eq_top]; trivial)
      exact Submodule.mem_sup.mpr ⟨v,hv',w,⟨hw',by simpa using U.sub_mem hp (hv hv')⟩,rfl⟩
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq V T
    rw [hsum] at hdim
    have hl : ∀ P ∈ T, P ≠ 0 → lo ≤ P.natDegree := by
      intro P hP hp
      by_contra! h
      have hV := hlo P hP.2 (by rw [degree_eq_natDegree hp]; exact WithBot.coe_lt_coe.mpr h)
      exact hp (Submodule.disjoint_def.mp hW.disjoint P hV hP.1)
    have := block_bound (W:=T) lo hi c hl (fun P h => hhi P h.2)
      (fun P h => ha P h.2) hb hc _ (fun P h => hd P h.2) hn
    omega
  have : U = ⊥ := eq_bot_iff.mpr fun P hP => by
    rw [Submodule.mem_bot]
    exact by_contra fun h => hU ⟨P,hP,h⟩
  rw [this,finrank_bot]
  exact Nat.zero_le _

end
end LabelBand
