import ProximityPrize.SubmissionLower.ContactComplete
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {K E : Type} [Field K] [Field E]

theorem extract_prime {A D : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing D] [IsDomain D] (ψ : A →+* D) {F : D} (hF : Prime F)
    {f : A} (hn : ψ f ≠ 0) (hd : F ∣ ψ f) : ∃ G : A, Prime G ∧ G ∣ f ∧ F ∣ ψ G := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn (_root_.map_zero ψ)).elim
  | h₂ x hx => exact (hF.not_unit (isUnit_of_dvd_unit hd (hx.map ψ))).elim
  | h₃ _ p _ hp ih =>
    rw [_root_.map_mul] at hd hn
    rcases hF.dvd_or_dvd hd with h|h
    · exact ⟨p,hp,dvd_mul_right ..,h⟩
    obtain ⟨G,hG,h₁,h₂⟩ := ih (right_ne_zero_of_mul hn) h
    exact ⟨G,hG,dvd_mul_of_dvd_right h₁ _,h₂⟩

def transfer (φ : Polynomial K →+* E) : Global K →+* Global E :=
  eval₂Hom (C.comp (φ.comp Polynomial.C)) ![C (φ Polynomial.X),X 0,X 1,X 3,X 4]

theorem transfer_eval (φ : Polynomial K →+* E) (g : Polynomial K) (s t : K)
    (v : E) (F : Global K) :
    eval ![φ g,φ g.derivative,v,φ (Polynomial.C s),φ (Polynomial.C t)] (transfer φ F) =
    φ (sample g s t F) := by
  let x : Fin 5 → E := ![φ g,φ g.derivative,v,φ (Polynomial.C s),φ (Polynomial.C t)]
  have h : (eval x).comp (transfer φ) = φ.comp (sample g s t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [transfer,sample]
    intro i
    fin_cases i <;> simp [transfer,sample,x]
  exact DFunLike.congr_fun h F

theorem transfer_bound (φ : Polynomial K →+* E) (F : Global K) (j : Fin 5) :
    degreeOf j (transfer φ F) ≤
      degreeOf 1 F * unitAt j 0 + degreeOf 2 F * unitAt j 1 +
      degreeOf 3 F * unitAt j 3 + degreeOf 4 F * unitAt j 4 := by
  let x : Fin 5 → Global E := ![C (φ Polynomial.X),X 0,X 1,X 3,X 4]
  change degreeOf j (eval₂ (C.comp (φ.comp Polynomial.C)) x F) ≤ _
  rw [eval₂_eq']
  refine (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro i hi
  rw [show (∏ k, x k ^ i k) = C (φ Polynomial.X) ^ i 0 *
      (X 0 ^ i 1 * (X 1 ^ i 2 * (X 3 ^ i 3 * (X 4 ^ i 4 * 1)))) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
  have mul {f g : Global E} {a b : ℕ} (hf : degreeOf j f ≤ a) (hg : degreeOf j g ≤ b) :
      degreeOf j (f*g) ≤ a+b := (degreeOf_mul_le ..).trans (Nat.add_le_add hf hg)
  have hv (l r : Fin 5) : degreeOf j ((X r : Global E)^i l) ≤ degreeOf l F * unitAt j r := by
    exact (degreeOf_pow_le ..).trans
      (Nat.mul_le_mul (monomial_le_degreeOf l hi) (by simp [degreeOf_X,unitAt]))
  have hc : degreeOf j (C (φ Polynomial.X) ^ i 0 : Global E) ≤ 0 := by
    rw [←_root_.map_pow,degreeOf_C]
  rw [RingHom.comp_apply]
  refine (mul (degreeOf_C _ _).le (mul hc
    (mul (hv 1 0) (mul (hv 2 1) (mul (hv 3 3) (mul (hv 4 4) (degreeOf_one _).le)))))).trans ?_
  omega

theorem transfer_support (φ : Polynomial K →+* E) (F : Global K) {m : Exp}
    (hm : m ∈ (transfer φ F).support) :
    ∃ i ∈ F.support, m 0 ≤ i 1 ∧ m 1 ≤ i 2 ∧ m 3 ≤ i 3 ∧ m 4 ≤ i 4 := by
  let x : Fin 5 → Global E := ![C (φ Polynomial.X),X 0,X 1,X 3,X 4]
  change m ∈ (eval₂ (C.comp (φ.comp Polynomial.C)) x F).support at hm
  rw [eval₂_eq'] at hm
  obtain ⟨i,hi,hmi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rw [show (∏ k, x k ^ i k) = C (φ Polynomial.X) ^ i 0 *
      (X 0 ^ i 1 * (X 1 ^ i 2 * (X 3 ^ i 3 * (X 4 ^ i 4 * 1)))) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl] at hmi
  rw [RingHom.comp_apply] at hmi
  have hb (j : Fin 5) :
      m j ≤ i 1*unitAt j 0+i 2*unitAt j 1+i 3*unitAt j 3+i 4*unitAt j 4 := by
    have mul {f g : Global E} {a b : ℕ} (hf : degreeOf j f ≤ a) (hg : degreeOf j g ≤ b) :
        degreeOf j (f*g) ≤ a+b := (degreeOf_mul_le ..).trans (Nat.add_le_add hf hg)
    have hv (l r : Fin 5) : degreeOf j ((X r : Global E)^i l) ≤ i l * unitAt j r :=
      (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (by simp [degreeOf_X,unitAt]))
    have hc : degreeOf j (C (φ Polynomial.X) ^ i 0 : Global E) ≤ 0 := by
      rw [←_root_.map_pow,degreeOf_C]
    refine (monomial_le_degreeOf j hmi).trans ((mul (degreeOf_C _ _).le (mul hc
      (mul (hv 1 0) (mul (hv 2 1) (mul (hv 3 3) (mul (hv 4 4) (degreeOf_one _).le)))))).trans ?_)
    omega
  exact ⟨i,hi,by simpa [unitAt] using hb 0,by simpa [unitAt] using hb 1,
    by simpa [unitAt] using hb 3,by simpa [unitAt] using hb 4⟩

def polySlot : Polynomial K →+* Global K := Polynomial.eval₂RingHom C (X 0)

theorem polySlot_transfer (φ : Polynomial K →+* E) (f : Polynomial K) :
    transfer φ (polySlot f) = C (φ f) := by
  have h : (transfer φ).comp polySlot = C.comp φ := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [polySlot,transfer]
    simp [polySlot,transfer]
  exact DFunLike.congr_fun h f

theorem polySlot_degree (f : Polynomial K) {j : Fin 5} (hj : j ≠ 0) :
    degreeOf j (polySlot f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add _ _ ha hb =>
    rw [_root_.map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw [ha,hb];exact le_rfl))
  | monomial n c =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,_root_.map_mul,_root_.map_pow]
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_mul_le ..).trans ?_
    have hp := degreeOf_pow_le j (polySlot Polynomial.X : Global K) n
    simp [polySlot,degreeOf_X,hj] at hp ⊢
    exact hp

def inflated (d : Exp → Polynomial K) (s : Finset Exp) :=
  ∑ i ∈ s, polySlot (d i) * X 1 ^ i 0 * X 2 ^ i 1 * X 3 ^ i 3 * X 4 ^ i 4

theorem inflated_small {d : Exp → Polynomial K} {s : Finset Exp} {j : Exp}
    (hj : j ∈ (inflated d s).support) :
    ∃ i ∈ s, j 1 ≤ i 0 ∧ j 2 ≤ i 1 ∧ j 3 ≤ i 3 ∧ j 4 ≤ i 4 := by
  unfold inflated at hj
  obtain ⟨i,hi,hji⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hj)
  refine ⟨i,hi,?_⟩
  have hb (l : Fin 5) (hl : l ≠ 0) :
      j l ≤ i 0*unitAt l 1+i 1*unitAt l 2+i 3*unitAt l 3+i 4*unitAt l 4 := by
    have mul {f g : Global K} {a b : ℕ} (hf : degreeOf l f ≤ a) (hg : degreeOf l g ≤ b) :
        degreeOf l (f*g) ≤ a+b := (degreeOf_mul_le ..).trans (Nat.add_le_add hf hg)
    have hv (n : ℕ) (r : Fin 5) : degreeOf l ((X r : Global K)^n) ≤ n * unitAt l r :=
      (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (by simp [degreeOf_X,unitAt]))
    refine (monomial_le_degreeOf l hji).trans ((mul (mul (mul (mul
      (polySlot_degree (d i) hl).le (hv _ _)) (hv _ _)) (hv _ _)) (hv _ _)).trans ?_)
    omega
  exact ⟨by simpa [unitAt] using hb 1 (by decide),by simpa [unitAt] using hb 2 (by decide),
    by simpa [unitAt] using hb 3 (by decide),by simpa [unitAt] using hb 4 (by decide)⟩

theorem inflated_transfer (φ : Polynomial K →+* E) (d : Exp → Polynomial K)
    {F : Global E} (c : E) (hd : ∀ i ∈ F.support, φ (d i) = c * F.coeff i)
    (hw : degreeOf 2 F = 0) :
    transfer φ (inflated d F.support) = C c * F := by
  unfold inflated
  conv_rhs => rhs; rw [F.as_sum]
  rw [_root_.map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h₀ := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 hi).trans hw.le)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  rw [show (∏ k, (X k : Global E) ^ i k) = X 0 ^ i 0 *
      (X 1 ^ i 1 * (X 2 ^ i 2 * (X 3 ^ i 3 * (X 4 ^ i 4 * 1)))) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
  simp only [_root_.map_mul,_root_.map_pow,polySlot_transfer,h₀,hd i hi]
  simp [transfer]
  <;> ring

def jet (i : Exp) := i 1+i 2

theorem jets_add (i j : Exp) : jet (i+j) = jet i+jet j := by
  simp only [jet,Finsupp.add_apply]
  omega

theorem jets_dvd {f g : Global K} (hd : f ∣ g) (hg : g ≠ 0) :
    f.support.sup jet ≤ g.support.sup jet := by
  obtain ⟨u,rfl⟩ := hd
  rw [sup_weight_mul_field jet jets_add (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  omega

theorem deg_dvd {j : Fin 5} {f g : Global K} (hd : f ∣ g) (hg : g ≠ 0) :
    degreeOf j f ≤ degreeOf j g := by
  obtain ⟨u,rfl⟩ := hd
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  omega

theorem jet_floor (φ : Polynomial K →+* E) {F : Global E} {f : Global K}
    (hd : F ∣ transfer φ f) (hne : transfer φ f ≠ 0) :
    F.support.sup (fun i => i 0+i 1) ≤ f.support.sup jet := by
  let u (i : Exp) := i 0+i 1
  have ha : ∀ i j, u (i+j) = u i + u j := by
    intro i j
    simp only [u,Finsupp.add_apply]
    omega
  have hb : F.support.sup u ≤ (transfer φ f).support.sup u := by
    obtain ⟨g,hg⟩ := hd
    rw [hg] at hne ⊢
    rw [sup_weight_mul_field u ha (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]
    omega
  refine hb.trans (Finset.sup_le ?_)
  intro m hm
  obtain ⟨i,hi,h₀,h₁,_,_⟩ := transfer_support φ f hm
  exact (Nat.add_le_add h₀ h₁).trans (Finset.le_sup (f:=jet) hi)

theorem proportional {F G : Global E} {c : E} (hc : c ≠ 0) (hF : F ≠ 0)
    (hf : F ∣ G) (hg : G ∣ C c * F) : ∃ u : E, u ≠ 0 ∧ G = C u * F := by
  have hu : IsUnit (C c : Global E) := hc.isUnit.map _
  have hh := (IsUnit.dvd_mul_left hu).mp hg
  have hn := ne_zero_of_dvd_ne_zero hF hh
  have hd : G.totalDegree ≤ F.totalDegree := by
    obtain ⟨g,hg⟩ := hh
    rw [hg] at hF ⊢
    rw [totalDegree_mul_of_isDomain hn (right_ne_zero_of_mul hF)]
    omega
  obtain ⟨g,rfl⟩ := hf
  rw [totalDegree_mul_of_isDomain hF (right_ne_zero_of_mul hn)] at hd
  have he := totalDegree_eq_zero_iff_eq_C.mp (show g.totalDegree=0 by omega)
  refine ⟨g.coeff 0,?_,by rw [mul_comm]; exact congrArg (· * F) he⟩
  intro hz
  exact right_ne_zero_of_mul hn (he.trans (by rw [hz,map_zero]))

theorem primitive_of_cleared (φ : Polynomial K →+* E) (d : Exp → Polynomial K)
    {F : Global E} (c : E) (hc : c ≠ 0)
    (hd : ∀ i ∈ F.support, φ (d i) = c * F.coeff i)
    (hF : Prime F) (hw : degreeOf 2 F = 0) :
    ∃ f : Global K, Prime f ∧ F ∣ transfer φ f ∧ (∃ u : E, u ≠ 0 ∧ transfer φ f = C u * F) ∧
      degreeOf 2 f = degreeOf 1 F ∧ degreeOf 3 f = degreeOf 3 F ∧ degreeOf 4 f = degreeOf 4 F ∧
      f.support.sup jet = F.support.sup (fun i => i 0 + i 1) := by
  have ht := inflated_transfer φ d c hd hw
  have hn : transfer φ (inflated d F.support) ≠ 0 := by
    rw [ht]
    exact mul_ne_zero (by simpa using hc) hF.ne_zero
  obtain ⟨f,hf,h₁,h₂⟩ := extract_prime (transfer φ) hF hn
    (by rw [ht];exact dvd_mul_left ..)
  have hf₀ : transfer φ f ≠ 0 := ne_zero_of_dvd_ne_zero hn (map_dvd _ h₁)
  have hg : inflated d F.support ≠ 0 := fun h => hn (h ▸ _root_.map_zero _)
  have hlo (j : Fin 5) := (deg_dvd (j:=j) h₂ hf₀).trans (transfer_bound φ f j)
  have hprop := proportional hc hF.ne_zero h₂ (by rw [←ht]; exact map_dvd _ h₁)
  refine ⟨f,hf,h₂,hprop,le_antisymm ?_ (by simpa [unitAt] using hlo 1),
    le_antisymm ?_ (by simpa [unitAt] using hlo 3),
    le_antisymm ?_ (by simpa [unitAt] using hlo 4),le_antisymm ?_ (jet_floor φ h₂ hf₀)⟩
  · refine (deg_dvd h₁ hg).trans (degreeOf_le_iff.mpr ?_)
    intro j hj
    obtain ⟨i,hi,_,hi₂,_,_⟩ := inflated_small hj
    exact hi₂.trans (monomial_le_degreeOf 1 hi)
  · refine (deg_dvd h₁ hg).trans (degreeOf_le_iff.mpr ?_)
    intro j hj
    obtain ⟨i,hi,_,_,hi₃,_⟩ := inflated_small hj
    exact hi₃.trans (monomial_le_degreeOf 3 hi)
  · refine (deg_dvd h₁ hg).trans (degreeOf_le_iff.mpr ?_)
    intro j hj
    obtain ⟨i,hi,_,_,_,hi₄⟩ := inflated_small hj
    exact hi₄.trans (monomial_le_degreeOf 4 hi)
  refine (jets_dvd h₁ hg).trans (Finset.sup_le ?_)
  intro j hj
  obtain ⟨i,hi,hi₁,hi₂,_,_⟩ := inflated_small hj
  exact (Nat.add_le_add hi₁ hi₂).trans (Finset.le_sup (f:=fun i : Exp => i 0+i 1) hi)

theorem common_coeff {D : Type} [Field D] [Algebra (Polynomial K) D]
    [IsFractionRing (Polynomial K) D]
    (ρ : D →+* E) {F : Global E} {H : Global D} {u : E}
    (hu : u ≠ 0) (he : MvPolynomial.map ρ H = C u * F) :
    ∃ (d : Exp → Polynomial K) (c : E), c ≠ 0 ∧
      ∀ i ∈ F.support, (ρ.comp (algebraMap (Polynomial K) D)) (d i) = c * F.coeff i := by
  obtain ⟨v,hv⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial K))
    F.support (fun i => H.coeff i)
  choose! d hd using hv
  let ι := algebraMap (Polynomial K) D
  have hι : ι v.val ≠ 0 := by
    intro h₀
    exact nonZeroDivisors.ne_zero v.property
      ((IsFractionRing.injective (Polynomial K) D) (h₀.trans (_root_.map_zero _).symm))
  refine ⟨d,ρ (ι v.val)*u,mul_ne_zero ((map_ne_zero ρ).mpr hι) hu,?_⟩
  intro i hi
  have he' := congrArg (fun g : Global E => g.coeff i) he
  rw [coeff_map,coeff_C_mul] at he'
  have hd' : ι (d i) = ι v.val * H.coeff i := by
    simpa only [ι,Algebra.smul_def] using hd i hi
  rw [RingHom.comp_apply]
  change ρ (ι (d i)) = _
  rw [hd',_root_.map_mul,he',mul_assoc]

theorem primitive {D : Type} [Field D] [Algebra (Polynomial K) D]
    [IsFractionRing (Polynomial K) D]
    (ρ : D →+* E) {F : Global E} {H : Global D} {u : E}
    (hu : u ≠ 0) (he : MvPolynomial.map ρ H = C u * F)
    (hF : Prime F) (hw : degreeOf 2 F = 0) :
    ∃ f : Global K, Prime f ∧ F ∣ transfer (ρ.comp (algebraMap (Polynomial K) D)) f ∧
      (∃ c : E, c ≠ 0 ∧ transfer (ρ.comp (algebraMap (Polynomial K) D)) f = C c * F) ∧
      degreeOf 2 f = degreeOf 1 F ∧ degreeOf 3 f = degreeOf 3 F ∧ degreeOf 4 f = degreeOf 4 F ∧
      f.support.sup jet = F.support.sup (fun i => i 0 + i 1) := by
  obtain ⟨d,c,hc,hd⟩ := common_coeff (K:=K) ρ hu he
  exact primitive_of_cleared _ d c hc hd hF hw

end Koala29.Contact
end
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {K : Type} [Field K] {F : Global K} {a b q : ℕ}

def layer (r : ℕ) (F : Global K) : Global K :=
  ∑ i ∈ F.support.filter (fun i => i 2 = r), monomial (i-Finsupp.single 2 r) (F.coeff i)

theorem layer_support {r : ℕ} {i : Exp} (hi : i ∈ (layer r F).support) :
    ∃ j ∈ F.support, j 2 = r ∧ i = j - Finsupp.single 2 r := by
  unfold layer at hi
  obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hi)
  exact ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2,
    Finset.mem_singleton.mp (support_monomial_subset hij)⟩

theorem layer_shift (r : ℕ) (F : Global K) :
    X 2^r*layer r F = ∑ i ∈ F.support.filter (fun i => i 2=r), monomial i (F.coeff i) := by
  rw [layer,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have h : Finsupp.single 2 r ≤ i := by
    intro l
    by_cases hl : l=2
    · subst l
      simpa using (Finset.mem_filter.mp hi).2.ge
    simp [Finsupp.single_apply,hl,Ne.symm hl]
  rw [←monomial_single_add,add_tsub_cancel_of_le h]

theorem layer_eq (hz : degreeOf 2 F = 1) : F = X 2 * layer 1 F - (-layer 0 F) := by
  have h₀ := layer_shift 0 F
  have h₁ := layer_shift 1 F
  rw [pow_zero,one_mul] at h₀
  rw [pow_one] at h₁
  rw [h₀,h₁,sub_neg_eq_add]
  have h : F.support.filter (fun i => i 2=0) = F.support.filter (fun i => ¬ i 2=1) := by
    ext i
    simp only [mem_filter]
    by_cases hi : i ∈ F.support
    · have h : i 2 ≤ 1 := (monomial_le_degreeOf 2 hi).trans hz.le
      simp only [hi,true_and]
      omega
    simp [hi]
  rw [h,Finset.sum_filter_add_sum_filter_not]
  exact F.as_sum

theorem layer_within (h : F.support.sup jet ≤ q) (ha : degreeOf 3 F ≤ a)
    (hb : degreeOf 4 F ≤ b) (r : ℕ) :
    Within (q-r) 0 a b (layer r F) := by
  intro i hi
  obtain ⟨j,hj,he,rfl⟩ := layer_support hi
  have h₁ := (Finset.le_sup (f:=jet) hj).trans h
  unfold jet at h₁
  have h₃ := (monomial_le_degreeOf 3 hj).trans ha
  have h₄ := (monomial_le_degreeOf 4 hj).trans hb
  simp [Finsupp.tsub_apply,Finsupp.single_apply,he]
  <;> omega

theorem split_form (hz : degreeOf 2 F = 1) (h : F.support.sup jet ≤ q+1)
    (ha : degreeOf 3 F ≤ a) (hb : degreeOf 4 F ≤ b) :
    Within (q+2) 1 a b F ∧ F = X 2 * layer 1 F - (-layer 0 F) ∧
    Within (q+1) 0 a b (-layer 0 F) ∧ Within q 0 a b (layer 1 F) ∧ layer 1 F ≠ 0 := by
  have h₁ := layer_within h ha hb 1
  have h₀ := layer_within h ha hb 0
  refine ⟨?_,layer_eq hz,?_,h₁,?_⟩
  · intro i hi
    have hj := (Finset.le_sup (f:=jet) hi).trans h
    unfold jet at hj
    have hz' := (monomial_le_degreeOf 2 hi).trans hz.le
    exact ⟨by omega,hz',(monomial_le_degreeOf 3 hi).trans ha,(monomial_le_degreeOf 4 hi).trans hb⟩
  · intro i hi
    exact h₀ i (by simpa [mem_support_iff] using hi)
  intro he
  have he' := layer_eq hz
  rw [he,mul_zero,sub_neg_eq_add,zero_add] at he'
  have h₀' : degreeOf 2 (layer 0 F) ≤ 0 :=
    degreeOf_le_iff.mpr (fun i hi => (h₀ i hi).2.1)
  rw [←he',hz] at h₀'
  omega

theorem horizontal (hF : Prime F) (hz : degreeOf 2 F = 1) (β : K) :
    ¬ X 0-C β ∣ F := by
  rintro ⟨v,hv⟩
  have hne : X 0-C β ≠ (0 : Global K) :=
    left_ne_zero_of_mul (show (X 0-C β)*v ≠ 0 by rw [←hv]; exact hF.ne_zero)
  rcases hF.irreducible.isUnit_or_isUnit hv with hx|h
  · have h' := hx.map (eval (fun _ => β))
    simp at h'
  have hh : F ∣ X 0-C β := by
    obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp h
    exact ⟨w,by rw [hv,mul_assoc,hw,mul_one]⟩
  have h₁ := (deg_dvd (j:=2) hh hne).trans (degreeOf_sub_le ..)
  simp [hz,degreeOf_X] at h₁


theorem altitude_floor (hz : degreeOf 2 F = 1) (hq : F.support.sup jet = q)
    (k : ℕ) (hk : 0<k) : q*k-1 ≤ altitude k F := by
  have hn := ne_zero_of_degreeOf_ne_zero (i:=2) (p:=F) (by omega)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' (support_nonempty.mpr hn) jet
  rw [Finset.sup'_eq_sup,hq] at he
  have h₂ := (monomial_le_degreeOf 2 hi).trans hz.le
  have hc : k*i 2=(k-1)*i 2+i 2 := by
    conv_lhs => rw [show k=k-1+1 by omega]
    rw [add_mul,one_mul]
  rw [he,mul_comm]
  unfold jet
  rw [mul_add,hc]
  have hl := Finset.le_sup (f:=load k) hi
  change load k i ≤ altitude k F at hl
  unfold load at hl
  omega

end Koala29.Contact
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical

section
variable {A D : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
  {F : A} {ψ : A →+* D} {a b : D}

def comes (ψ : A →+* D) (F : A) (a : D) : Prop :=
  ∃ u v : A, ¬F ∣ v ∧ IsUnit (ψ v) ∧ ψ u = ψ v * a

theorem comes.self (hF : Prime F) (ψ : A →+* D) (u : A) : comes ψ F (ψ u) :=
  ⟨u,1,hF.not_dvd_one,by simp,by simp⟩

theorem comes.add (hF : Prime F) (ha : comes ψ F a) (hb : comes ψ F b) :
    comes ψ F (a+b) := by
  obtain ⟨u,v,hv,hu,he⟩ := ha
  obtain ⟨u',v',hv',hu',he'⟩ := hb
  refine ⟨u*v'+u'*v,v*v',fun h => (hF.dvd_or_dvd h).elim hv hv',?_,?_⟩
  · rw [map_mul]; exact hu.mul hu'
  rw [map_add,map_mul,map_mul,map_mul,he,he']
  ring

theorem comes.mul (hF : Prime F) (ha : comes ψ F a) (hb : comes ψ F b) :
    comes ψ F (a*b) := by
  obtain ⟨u,v,hv,hu,he⟩ := ha
  obtain ⟨u',v',hv',hu',he'⟩ := hb
  refine ⟨u*u',v*v',fun h => (hF.dvd_or_dvd h).elim hv hv',?_,?_⟩
  · rw [map_mul]; exact hu.mul hu'
  rw [map_mul,map_mul,he,he']
  ring

theorem comes.poly {R : Type} [CommRing R]
    (hF : Prime F) (ρ : R[X] →+* D)
    (hc : ∀ r, comes ψ F (ρ (C r))) (hx : comes ψ F (ρ X)) (p : R[X]) :
    comes ψ F (ρ p) := by
  induction p using Polynomial.induction_on with
  | C c => exact hc c
  | add p q hp hq => rw [map_add];exact comes.add hF hp hq
  | monomial n c ih => rw [pow_succ,←mul_assoc,map_mul]; exact comes.mul hF ih hx

theorem comes.of_dvd {u v : A} (h : F ∣ u) (hv : IsUnit (ψ v)) (he : ψ u = ψ v * a) :
    ψ F ∣ a := by
  have h' : ψ F ∣ ψ v * a := he ▸ _root_.map_dvd ψ h
  exact (IsUnit.dvd_mul_left hv).mp h'

theorem map_mem (hF : Prime F) (hψ : Function.Injective ψ) (hall : ∀ d, comes ψ F d)
    {u : A} (h : ψ F ∣ ψ u) : F ∣ u := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨c,v,hv,_,hc⟩ := hall d
  have he : v*u=F*c := by
    apply hψ
    rw [map_mul,map_mul,hd,hc]
    ring
  exact (hF.dvd_or_dvd (show F ∣ v*u from ⟨_,he⟩)).resolve_left hv

theorem map_prime (hF : Prime F) (hψ : Function.Injective ψ) (hall : ∀ d, comes ψ F d) :
    Prime (ψ F) := by
  refine ⟨fun h => hF.ne_zero (hψ (h.trans (map_zero ψ).symm)),?_,?_⟩
  · intro h
    exact hF.not_dvd_one (map_mem hF hψ hall (by rw [map_one]; exact h.dvd))
  intro a b hab
  obtain ⟨u,v,_,hv,ha⟩ := hall a
  obtain ⟨u',v',_,hv',hb⟩ := hall b
  have h : ψ F ∣ ψ (u*u') := by
    rw [map_mul,ha,hb,mul_mul_mul_comm]
    exact dvd_mul_of_dvd_right hab _
  exact (hF.dvd_or_dvd (map_mem hF hψ hall h)).imp
    (fun hu => comes.of_dvd hu hv ha) (fun hu => comes.of_dvd hu hv' hb)

end

abbrev Seeds (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev Param (K : Type) [Field K] := FractionRing (Seeds K)
abbrev Tris (D : Type) [CommRing D] := D[X][X][X]
abbrev Bis (D : Type) [CommRing D] := D[X][X]

variable {K : Type} [Field K] {D : Type} [CommRing D]

def put (D : Type) [CommRing D] : D →+* Tris D :=
  C.comp (C.comp C)

def place (ι : Seeds K →+* D) : Global K →+* Tris D :=
  MvPolynomial.eval₂Hom ((put D).comp (ι.comp MvPolynomial.C))
    ![C (C X), C X, X, put D (ι (MvPolynomial.X 0)), put D (ι (MvPolynomial.X 1))]

def seedMap (K : Type) [Field K] : Seeds K →+* Global K :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 3,MvPolynomial.X 4]

def back (K : Type) [Field K] : Tris (Seeds K) →+* Global K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (seedMap K) (MvPolynomial.X 0))
      (MvPolynomial.X 1)) (MvPolynomial.X 2)

theorem place_seed (ι : Seeds K →+* D) (f : Seeds K) :
    place ι (seedMap K f) = put D (ι f) := by
  have hh : (place ι).comp (seedMap K) = (put D).comp ι := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [seedMap,place]
    intro i
    fin_cases i <;> simp [seedMap,place]
  exact DFunLike.congr_fun hh f

theorem back_place (K : Type) [Field K] :
    Function.LeftInverse (back K) (place (RingHom.id (Seeds K))) := by
  have hh : (back K).comp (place (RingHom.id (Seeds K))) = RingHom.id (Global K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [place,put,back,seedMap]
    intro i
    fin_cases i <;> simp [place,put,back,seedMap]
  exact fun f => DFunLike.congr_fun hh f

def extend (ι : Seeds K →+* D) : Tris (Seeds K) →+* Tris D :=
  mapRingHom (mapRingHom (mapRingHom ι))

theorem extend_place (ι : Seeds K →+* D) :
    place ι = (extend ι).comp (place (RingHom.id (Seeds K))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [place,put,extend]
  intro i
  fin_cases i <;> simp [place,put,extend]

theorem place_injective (ι : Seeds K →+* D) (hι : Function.Injective ι) :
    Function.Injective (place ι) := by
  rw [extend_place]
  have h₁ : Function.Injective (mapRingHom ι) := Polynomial.map_injective _ hι
  have h₂ : Function.Injective (mapRingHom (mapRingHom ι)) := Polynomial.map_injective _ h₁
  have h₃ : Function.Injective (extend ι) := Polynomial.map_injective _ h₂
  exact h₃.comp (back_place K).injective

abbrev ι (K : Type) [Field K] := algebraMap (Seeds K) (Param K)
abbrev rationalize (K : Type) [Field K] := place (ι K)

theorem convert_inj (K : Type) [Field K] : Function.Injective (rationalize K) :=
  place_injective _ (IsFractionRing.injective ..)

theorem all_fractions {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) (r : Param K) :
    comes (rationalize K) F (put (Param K) r) := by
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective (Seeds K) r
  have hn : ι K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hu : IsUnit (rationalize K (seedMap K y)) := by
    rw [rationalize,place_seed]
    exact hn.isUnit.map _
  refine ⟨seedMap K x,seedMap K y,?_,hu,?_⟩
  · intro hd
    have h := natDegree_le_of_dvd (_root_.map_dvd (rationalize K) hd) hu.ne_zero
    rw [hz] at h
    simp [rationalize,place_seed,put] at h
  have hx : ι K x = ι K y * r := by
    rw [←he,mul_div_cancel₀ _ hn]
  rw [rationalize,place_seed,place_seed,←map_mul,hx]

theorem all_three {A D : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    {ψ : A →+* Tris D} {F : A} (hF : Prime F)
    (h₀ : ∀ r : D, comes (D:=Tris D) ψ F (put D r))
    (hx : comes (D:=Tris D) ψ F (C (C (X:D[X])))) (hy : comes (D:=Tris D) ψ F (C (X:Bis D))) (hz : comes (D:=Tris D) ψ F (X:Tris D))
    (p : Tris D) : comes (D:=Tris D) ψ F p := by
  have h₁ (f : D[X]) : comes (D:=Tris D) ψ F (C (C f)) := by
    refine comes.poly (D:=Tris D) (R:=D) (ψ:=ψ) hF (C.comp C) ?_ hx f
    intro r
    exact h₀ r
  have h₂ (g : Bis D) : comes (D:=Tris D) ψ F (C g) := by
    exact comes.poly (D:=Tris D) (R:=D[X]) (ψ:=ψ) hF C h₁ hy g
  exact comes.poly (D:=Tris D) (R:=Bis D) (ψ:=ψ) hF (RingHom.id _) h₂ hz p

theorem all_polynomials {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) (p : Tris (Param K)) :
    comes (rationalize K) F p := by
  refine all_three (D:=Param K) (ψ:=rationalize K) hF (all_fractions hF hz) ?_ ?_ ?_ p
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 0)
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 1)
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 2)

theorem rational_prime {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) :
    Prime (rationalize K F) :=
  map_prime hF (convert_inj K) (all_polynomials hF hz)

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical

variable {K : Type} [Field K] {F : Global K}
def biseed (K : Type) [Field K] : K →+* Bis (Param K) :=
  (C.comp C).comp ((ι K).comp MvPolynomial.C)

def T (K : Type) [Field K] : Fin 5 → Bis (Param K) :=
  ![C X,X,0,C (C (ι K (MvPolynomial.X 0))),C (C (ι K (MvPolynomial.X 1)))]

def bi (K : Type) [Field K] : Global K →+* Bis (Param K) :=
  MvPolynomial.eval₂Hom (biseed K) (T K)

def erase (K : Type) [Field K] : Global K →+* Global K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if j=2 then MvPolynomial.C 0 else MvPolynomial.X j)

theorem erase_spec (F : Global K) :
    rationalize K (erase K F) = C (bi K F) := by
  have he : (rationalize K).comp (erase K) = C.comp (bi K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [rationalize,place,put,erase,biseed,bi]
    intro i
    fin_cases i <;> simp [rationalize,place,put,erase,T,bi]
  exact DFunLike.congr_fun he F

theorem erase_free (hz : MvPolynomial.degreeOf 2 F = 0) :
    erase K F = F := by
  refine MvPolynomial.hom_congr_vars (f₁:=erase K) (f₂:=RingHom.id (Global K)) ?_ ?_ (rfl : F=F)
  · ext a
    simp [erase]
  intro i hi _
  have h : i ≠ 2 := fun he => MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi (he.symm ▸ hz)
  simp [erase,h]

theorem convert_free (hz : MvPolynomial.degreeOf 2 F = 0) :
    rationalize K F = C (bi K F) := by
  rw [←erase_spec,erase_free hz]

theorem bi_ne (hz : MvPolynomial.degreeOf 2 F = 0) (hn : F ≠ 0) : bi K F ≠ 0 := by
  intro he
  apply hn
  apply convert_inj K
  rw [convert_free hz,he,map_zero,map_zero]

theorem layer_zero (F : Global K) (r : ℕ) :
    MvPolynomial.degreeOf 2 (layer r F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro i hi
  obtain ⟨j,hj,h₂,rfl⟩ := layer_support hi
  simp [Finsupp.tsub_apply,h₂]

theorem convert_layer (hz : MvPolynomial.degreeOf 2 F=1) :
    rationalize K F = C (bi K (layer 1 F))*X+C (bi K (layer 0 F)) := by
  have he := layer_eq hz
  rw [sub_neg_eq_add] at he
  have he' := congrArg (rationalize K) he
  rw [map_add,map_mul,convert_free (layer_zero ..),convert_free (layer_zero ..)] at he'
  have hx : rationalize K (MvPolynomial.X 2) = X := by simp [rationalize,place]
  rw [he',hx]
  exact congrArg (fun t : Tris (Param K) => t + C (bi K (layer 0 F)))
    (mul_comm (X:Tris (Param K)) (C (bi K (layer 1 F))))

theorem linear_relprime {D : Type} [CommRing D] [IsDomain D] (P Q : D) (hQ : Q ≠ 0)
    (hF : Prime (C Q*X+C P)) : IsRelPrime P Q := by
  intro r hp hq
  have hd : C r ∣ C Q*X+C P :=
    dvd_add (dvd_mul_of_dvd_left (map_dvd C hq) _) (map_dvd C hp)
  obtain ⟨t,ht⟩ := hd
  rcases hF.irreducible.isUnit_or_isUnit ht with hu|hu
  · simpa using hu.map (Polynomial.evalRingHom 0)
  have hdiv : C Q*X+C P ∣ C r := by
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hu
    exact ⟨u,by rw [ht,mul_assoc,hu,mul_one]⟩
  have hr : r ≠ 0 := ne_zero_of_dvd_ne_zero hQ hq
  have h := natDegree_le_of_dvd hdiv (C_ne_zero.mpr hr)
  rw [natDegree_linear hQ,natDegree_C] at h
  omega

theorem relation (hF : Prime F) (hz : MvPolynomial.degreeOf 2 F=1) :
    bi K (layer 1 F) ≠ 0 ∧ IsRelPrime (bi K (layer 0 F)) (bi K (layer 1 F)) := by
  have hQ : layer 1 F ≠ 0 := by
    intro h
    have he := layer_eq hz
    rw [h,mul_zero,sub_neg_eq_add,zero_add] at he
    have h₀ := layer_zero F 0
    rw [←he,hz] at h₀
    omega
  have h₁ := bi_ne (layer_zero ..) hQ
  refine ⟨h₁,linear_relprime _ _ h₁ ?_⟩
  rw [←convert_layer hz]
  exact rational_prime hF (by rw [convert_layer hz,natDegree_linear h₁])

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {F : Global K} {k q H r : ℕ}

def weighted {D : Type} [Field D] (P : Bis D) (k H : ℕ) :=
  ∀ j : ℕ, P.coeff j ≠ 0 → (P.coeff j).natDegree+j*k ≤ H

theorem weighted_sum {D I : Type} [Field D] (s : Finset I) (g : I → Bis D)
    (hg : ∀ i ∈ s, weighted (g i) k H) : weighted (∑ i ∈ s, g i) k H := by
  intro j hj
  rw [finsetSum_coeff] at hj ⊢
  obtain ⟨i,hi,hni⟩ := exists_ne_zero_of_sum_ne_zero hj
  have ha : j*k ≤ H := (Nat.le_add_left ..).trans (hg i hi j hni)
  rw [←Nat.le_sub_iff_add_le ha]
  apply natDegree_sum_le_of_forall_le
  intro l hl
  by_cases hn : (g l).coeff j = 0
  · rw [hn,natDegree_zero]; exact Nat.zero_le _
  exact (Nat.le_sub_iff_add_le ha).mpr (hg l hl j hn)

def tag (u : K) (i : Exp) : Param K :=
  ι K (MvPolynomial.C u) * ι K (MvPolynomial.X 0) ^ i 3 * ι K (MvPolynomial.X 1) ^ i 4

theorem bi_monomial (u : K) (i : Exp) (hi : i 2=0) :
    bi K (MvPolynomial.monomial i u) = C (C (tag u i)*X^(i 0))*X^(i 1) := by
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  rw [show (∏ k, (MvPolynomial.X k : Global K)^i k) =
      MvPolynomial.X 0^(i 0)*(MvPolynomial.X 1^(i 1)*(MvPolynomial.X 2^(i 2)*
       (MvPolynomial.X 3^(i 3)*(MvPolynomial.X 4^(i 4)*1)))) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
  simp only [bi,biseed,T,tag,hi,pow_zero,_root_.map_mul,_root_.map_pow,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.comp_apply]
  simp
  <;> ring

theorem bi_weight (h2 : MvPolynomial.degreeOf 2 F = 0)
    (h : ∀ i ∈ F.support, i 0+i 1*k ≤ H) : weighted (bi K F) k H := by
  conv => arg 1; rw [congrArg (bi K) F.as_sum,_root_.map_sum]
  apply weighted_sum
  intro i hi
  rw [bi_monomial _ _ (Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans h2.le))]
  intro j hj
  rw [coeff_C_mul_X_pow] at hj ⊢
  split_ifs at hj ⊢ with he
  · subst j
    exact (Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
      ((Nat.add_le_add_right (natDegree_X_pow _).le _).trans (h i hi))
  exact (hj rfl).elim

theorem bi_depth (h2 : MvPolynomial.degreeOf 2 F = 0)
    (h : ∀ i ∈ F.support, i 1 ≤ q) : (bi K F).natDegree ≤ q := by
  rw [congrArg (bi K) F.as_sum,_root_.map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [bi_monomial _ _ (Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans h2.le))]
  exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow _).le.trans (h i hi))

theorem layer_degrees (F : Global K) (r k : ℕ) :
    (bi K (layer r F)).natDegree ≤ F.support.sup jet - r ∧
    weighted (bi K (layer r F)) k (altitude k F-(k-1)*r) := by
  constructor
  · apply bi_depth (layer_zero ..)
    intro i hi
    obtain ⟨j,hj,he,rfl⟩ := layer_support hi
    have hv := Finset.le_sup (f:=jet) hj
    change j 1+j 2 ≤ F.support.sup jet at hv
    simp [Finsupp.tsub_apply,Finsupp.single_apply]
    <;> omega
  apply bi_weight (layer_zero ..)
  intro i hi
  obtain ⟨j,hj,he,rfl⟩ := layer_support hi
  have hv := Finset.le_sup (f:=load k) hj
  change load k j ≤ altitude k F at hv
  unfold load at hv
  rw [he,mul_comm k (j 1)] at hv
  simp [Finsupp.tsub_apply,Finsupp.single_apply]
  <;> omega


theorem quintic_layers {x : ℕ} (hk : 0 < k) (hq : F.support.sup jet = 5)
    (hx : altitude k F = 5*k-1+x) :
    (bi K (layer 0 F)).natDegree ≤ 5 ∧ weighted (bi K (layer 0 F)) k (5*k+x) ∧
    (bi K (layer 1 F)).natDegree ≤ 4 ∧ weighted (bi K (layer 1 F)) k (4*k+x) := by
  obtain ⟨h₀,w₀⟩ := layer_degrees F 0 k
  obtain ⟨h₁,w₁⟩ := layer_degrees F 1 k
  rw [hq] at h₀ h₁
  refine ⟨h₀,?_,h₁,?_⟩
  · intro j hj
    exact (w₀ j hj).trans (by omega)
  intro j hj
  exact (w₁ j hj).trans (by omega)

theorem sextic_layers {x : ℕ} (hk : 0 < k) (hq : F.support.sup jet = 6)
    (hx : altitude k F = 6*k-1+x) :
    (bi K (layer 0 F)).natDegree ≤ 6 ∧ weighted (bi K (layer 0 F)) k (6*k+x) ∧
    (bi K (layer 1 F)).natDegree ≤ 5 ∧ weighted (bi K (layer 1 F)) k (5*k+x) := by
  obtain ⟨h₀,w₀⟩ := layer_degrees F 0 k
  obtain ⟨h₁,w₁⟩ := layer_degrees F 1 k
  rw [hq] at h₀ h₁
  refine ⟨h₀,?_,h₁,?_⟩
  · intro j hj
    exact (w₀ j hj).trans (by omega)
  intro j hj
  exact (w₁ j hj).trans (by omega)

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {F : Global K} {k q H r s : ℕ}

def includeK (K : Type) [Field K] := (ι K).comp MvPolynomial.C

def project (v : Bis (Param K)) : Space K →+* Bis (Param K) :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (biseed K) ![X,v,T K 3,T K 4]) (C X)

@[simp] theorem project_X (v : Bis (Param K)) : project v Polynomial.X = C X := by
  simp [project]

@[simp] theorem project_C (v : Bis (Param K)) (a : K) :
    project v (C (MvPolynomial.C a)) = biseed K a := by simp [project]

@[simp] theorem project_var (v : Bis (Param K)) (i : Fin 4) :
    project v (C (var K i)) = (![X,v,T K 3,T K 4] : Fin 4 → Bis (Param K)) i := by
  simp [project,var]

theorem project_smul (v : Bis (Param K)) (a : K) (G : Space K) :
    project v (a • G) = biseed K a * project v G := by
  rw [Algebra.smul_def,_root_.map_mul]
  have ha : algebraMap K (Space K) a = C (MvPolynomial.C a) := rfl
  rw [ha,project_C]

def ordinaryCenter (α b : K) : Center K :=
  ⟨X + C (MvPolynomial.C α), C (MvPolynomial.C b),1,0⟩

def fiberValues (α b : K) (v : Bis (Param K)) : Fin 5 → Bis (Param K) :=
  ![C X+biseed K α,biseed K b+C X*X,X+C X*v,T K 3,T K 4]

def fiber (α b : K) (v : Bis (Param K)) : Global K →+* Bis (Param K) :=
  MvPolynomial.eval₂Hom (biseed K) (fiberValues α b v)

theorem project_pull (α b : K) (v : Bis (Param K)) (H : ℕ) (F : Global K) :
    project v ((ordinaryCenter α b).pull 1 H F) = fiber α b v F := by
  change _ = MvPolynomial.eval₂ (biseed K) (fiberValues α b v) F
  rw [Center.pull_apply,_root_.map_sum,MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro i hi
  rw [project_smul,Center.column]
  simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty]
  simp [Center.first,Center.second,ordinaryCenter,seed,y,z,fiberValues]
  <;> ring_nf <;> simp

def shift (α b : K) : Bis (Param K) →+* Bis (Param K) :=
  (taylorAlgHom (C (includeK K b))).toRingHom.comp
    (Polynomial.mapRingHom (taylorAlgHom (includeK K α)).toRingHom)

def dilate (α b : K) : Bis (Param K) →+* Bis (Param K) :=
  (compRingHom (C X*X)).comp (shift α b)

theorem dilate_apply (α b : K) (P : Bis (Param K)) :
    dilate α b P = (shift α b P).comp (C X*X) := rfl

theorem fiber_free (α b : K) (v : Bis (Param K)) (hz : MvPolynomial.degreeOf 2 F = 0) :
    fiber α b v F = dilate α b (bi K F) := by
  refine MvPolynomial.hom_congr_vars (f₁:=fiber α b v)
    (f₂:=(dilate α b).comp (bi K)) ?_ ?_ (rfl : F=F)
  · apply RingHom.ext
    intro c
    simp [fiber,bi,biseed,dilate_apply,shift]
  intro i hi _
  have h : i ≠ 2 := fun he => MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi (he.symm ▸ hz)
  fin_cases i <;> simp [fiber,bi,h,fiberValues,T,dilate_apply,shift,biseed,includeK,add_comm] at *

theorem local_divides {α b : K} (hz : MvPolynomial.degreeOf 2 F = 1)
    (hd : X^s ∣ (ordinaryCenter α b).pull 1 H F) (v : Bis (Param K)) :
    (C X)^s ∣ dilate α b (bi K (layer 0 F)) + (X+C X*v)*dilate α b (bi K (layer 1 F)) := by
  have hh := _root_.map_dvd (project v) hd
  rw [_root_.map_pow,project_X,project_pull] at hh
  have he := layer_eq hz
  rw [sub_neg_eq_add] at he
  have he' := congrArg (fiber α b v) he
  rw [_root_.map_add,_root_.map_mul,fiber_free α b v (layer_zero ..),fiber_free α b v (layer_zero ..)] at he'
  have hx : fiber α b v (MvPolynomial.X 2) = X+C X*v := by simp [fiber,fiberValues]
  rw [hx,add_comm] at he'
  rw [he'] at hh
  exact hh

theorem ordinary_rows {α b : K} (hz : MvPolynomial.degreeOf 2 F = 1)
    (hd : X^s ∣ (ordinaryCenter α b).pull 1 H F) :
    (C X)^s ∣ (shift α b (bi K (layer 0 F))).comp (C X*X) +
      X*(shift α b (bi K (layer 1 F))).comp (C X*X) ∧
    (C X)^s ∣ C X * (shift α b (bi K (layer 1 F))).comp (C X*X) := by
  have h₀ := local_divides hz hd 0
  have h₁ := local_divides hz hd 1
  rw [mul_zero,add_zero] at h₀
  rw [mul_one,add_mul,←add_assoc] at h₁
  have h := dvd_sub h₁ h₀
  rw [add_sub_cancel_left] at h
  exact ⟨h₀,h⟩

theorem pole_divides {β : K} (hz : MvPolynomial.degreeOf 2 F=1)
    (hd : MvPolynomial.X 0 - MvPolynomial.C β ∣ F - erase K F) :
    C (X - C (includeK K β)) ∣ bi K (layer 1 F) := by
  have hx : rationalize K (MvPolynomial.X 0 - MvPolynomial.C β) =
      C (C (X - C (includeK K β))) := by
    rw [_root_.map_sub]
    simp [rationalize,place,put,includeK]
  have hh := _root_.map_dvd (rationalize K) hd
  rw [hx,_root_.map_sub (rationalize K),convert_layer hz,erase_spec,C_dvd_iff_dvd_coeff] at hh
  simpa [coeff_sub,coeff_add,coeff_C_mul_X,coeff_C] using hh 1

end Koala29.Contact.Rational
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Classical Polynomial
variable {K E : Type} [Field K] [Field E]

def mapSeed (φ : K[X] →+* E) : Seeds K →+* Param E :=
  (ι E).comp (MvPolynomial.map (φ.comp Polynomial.C))

theorem mapSeed_inj (φ : K[X] →+* E) : Function.Injective (mapSeed φ) :=
  (IsFractionRing.injective (Seeds E) (Param E)).comp
    (MvPolynomial.map_injective _ (φ.comp Polynomial.C).injective)

def scalarExtend (φ : K[X] →+* E) : Param K →+* Param E :=
  IsFractionRing.lift (mapSeed_inj φ)

theorem scalarExtend_seed (φ : K[X] →+* E) (s : Seeds K) :
    scalarExtend φ (ι K s) = mapSeed φ s := IsFractionRing.lift_algebraMap _ _

def coeffEmbed (φ : K[X] →+* E) : (Param K)[X] →+* Param E :=
  Polynomial.eval₂RingHom (scalarExtend φ) (ι E (MvPolynomial.C (φ X)))

def exchange (K : Type) [Field K] :
    (Seeds K)[X] →+* MvPolynomial (Fin 2) K[X] :=
  Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)

def unexchange (K : Type) [Field K] :
    MvPolynomial (Fin 2) K[X] →+* (Seeds K)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i))

theorem exchange_inj (K : Type) [Field K] : Function.Injective (exchange K) := by
  have h : (unexchange K).comp (exchange K) = RingHom.id ((Seeds K)[X]) := by
    apply Polynomial.ringHom_ext
    · have hc : (unexchange K).comp (MvPolynomial.map Polynomial.C) =
          Polynomial.C (R:=Seeds K) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [unexchange]
        intro i
        simp [unexchange]
      intro a
      rw [RingHom.comp_apply,RingHom.id_apply]
      rw [exchange,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      exact DFunLike.congr_fun hc a
    simp [unexchange,exchange]
  have hi : Function.LeftInverse (unexchange K) (exchange K) := fun p => DFunLike.congr_fun h p
  exact hi.injective

theorem coeffEmbed_exchange (φ : K[X] →+* E) :
    (coeffEmbed φ).comp (Polynomial.mapRingHom (ι K)) =
      ((ι E).comp (MvPolynomial.map φ)).comp (exchange K) := by
  apply Polynomial.ringHom_ext
  · intro s
    simp [coeffEmbed,exchange,scalarExtend_seed,mapSeed,MvPolynomial.map_map]
  simp [coeffEmbed,exchange]

theorem over_seed (f : (Param K)[X]) :
    ∃ (g : (Seeds K)[X]) (v : Seeds K), ι K v ≠ 0 ∧
      g.map (ι K) = C (ι K v)*f := by
  obtain ⟨v,hv⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Seeds K)) f.support f.coeff
  choose! d hd using hv
  let g := ∑ i ∈ f.support, Polynomial.monomial i (d i)
  have hn : ι K v.val ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors v.property
  refine ⟨g,v.val,hn,?_⟩
  have he (i : ℕ) (hi : i ∈ f.support) : ι K (d i) = ι K v.val * f.coeff i := by
    simpa only [ι,Algebra.smul_def] using hd i hi
  ext n
  unfold g
  rw [coeff_map,coeff_C_mul,finsetSum_coeff]
  by_cases h : n ∈ f.support
  · rw [Finset.sum_eq_single_of_mem n h,coeff_monomial,Finsupp.single_eq_same,he n h]
    intro i _ hn'
    simp [coeff_monomial,hn',Ne.symm hn']
  rw [notMem_support_iff.mp h,mul_zero,Finset.sum_eq_zero,map_zero]
  intro i hi
  have hne : i ≠ n := fun h' => h (h' ▸ hi)
  simp [coeff_monomial,hne,Ne.symm hne]

theorem coeffEmbed_inj (φ : K[X] →+* E) (hφ : Function.Injective φ) :
    Function.Injective (coeffEmbed φ) := by
  have hi : Function.Injective ((coeffEmbed φ).comp (Polynomial.mapRingHom (ι K))) := by
    rw [coeffEmbed_exchange]
    exact ((IsFractionRing.injective (Seeds E) (Param E)).comp
      (MvPolynomial.map_injective _ hφ)).comp (exchange_inj K)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨g,v,hv,hg⟩ := over_seed f
  have h₀ : g=0 := by
    apply hi
    rw [RingHom.comp_apply,Polynomial.coe_mapRingHom,hg,_root_.map_mul,hf,mul_zero,map_zero]
  rw [h₀,Polynomial.map_zero] at hg
  exact (mul_eq_zero.mp hg.symm).resolve_left (C_ne_zero.mpr hv)

@[simp] theorem bi_X (i : Fin 5) : bi E (MvPolynomial.X i) = T E i :=
  MvPolynomial.eval₂Hom_X' ..
@[simp] theorem bi_C (a : E) : bi E (MvPolynomial.C a) = C (C (ι E (MvPolynomial.C a))) :=
  MvPolynomial.eval₂Hom_C ..

theorem commute_bi (φ : K[X] →+* E) :
    (bi E).comp (transfer φ) =
      (mapRingHom (mapRingHom (coeffEmbed φ))).comp (rationalize K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [transfer,place,rationalize,put,coeffEmbed,scalarExtend_seed,mapSeed]
  intro i
  fin_cases i <;> simp [transfer,place,rationalize,put,T,coeffEmbed,scalarExtend_seed,mapSeed]

theorem bi_transfer (φ : K[X] →+* E) {f : Global K} (hz : MvPolynomial.degreeOf 2 f = 1) :
    bi E (transfer φ f) = C ((bi K (layer 1 f)).map (coeffEmbed φ))*X +
      C ((bi K (layer 0 f)).map (coeffEmbed φ)) := by
  have h := DFunLike.congr_fun (commute_bi φ) f
  rw [RingHom.comp_apply,RingHom.comp_apply,convert_layer hz] at h
  simpa only [coe_mapRingHom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X] using h

end Koala29.Contact.Rational
end
end
