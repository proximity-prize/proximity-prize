-- Ported from Harry0597 (65f503b22)
import ProximityPrize.SubmissionLower.ContactComplete
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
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
set_option linter.all false
set_option Elab.async false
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
