import ProximityPrize.SubmissionLower.North052
set_option Elab.async false
set_option linter.all false

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasConcave71 -/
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
variable {v₀ b₀ x₀ : ℚ}
omit [Infinite F] in
theorem LayerData.after (p : LayerData e lim D n R d) (he : 0 < v₀)
    (hl : j+1 ≤ n) (h : ratio d (j+1) < v₀ * ratio d j) :
    ∀ k, j ≤ k → k+1 ≤ n → ratio d (k+1) < v₀ * ratio d k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => h
  | succ k hk ih =>
    intro hk'
    have h₁ : 0 < ratio d k := div_pos (Nat.cast_pos.mpr (p.stage.positive _ (by omega)))
      (Nat.cast_pos.mpr (p.stage.positive 0 (Nat.zero_le _)))
    have h₂ : 0 < ratio d (k+1) := div_pos (Nat.cast_pos.mpr (p.stage.positive _ (by omega)))
      (Nat.cast_pos.mpr (p.stage.positive 0 (Nat.zero_le _)))
    apply lt_of_mul_lt_mul_left _ h₁.le
    exact lt_of_le_of_lt (p.hodge k hk') (by
      linarith only [mul_lt_mul_of_pos_right (ih (by omega)) h₂])
omit [Infinite F] in
theorem LayerData.interpolate (p : LayerData e lim D n R d) (he : 0 ≤ v₀) (hv : v₀^n ≤ R)
    (i : ℕ) (hi : i ≤ n) : v₀^i ≤ ratio d i := by
  induction i with
  | zero => rw [pow_zero,p.unit]
  | succ j ih =>
    by_contra! hc
    have he' : 0 < v₀ := by
      rcases he.eq_or_lt with h|h
      · rw [← h,zero_pow (by omega : j+1 ≠ 0)] at hc
        exact False.elim (hc.not_ge (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      exact h
    have hj := ih (by omega)
    have ht := p.after he' hi (lt_of_lt_of_le hc (by rw [pow_succ'];gcongr))
    have h : ∀ l, j+1 ≤ l → l ≤ n → ratio d l < v₀^l := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => exact fun _ => hc
      | succ l hl ih =>
        intro hn
        rw [pow_succ']
        exact (ht l (by omega) hn).trans (mul_lt_mul_of_pos_left (ih (by omega)) he')
    exact (h n hi le_rfl).not_ge (hv.trans p.bound)
def dropScale (y : ℚ) (j : ℕ) := y^(4-j)
theorem Factors.drop (hy : 0 ≤ x) : Factors 5 (dropScale x) (dropScale x) :=
  ⟨by simp [dropScale],fun _ _ => pow_nonneg hy _,fun _ _ => pow_nonneg hy _⟩
theorem Balance.drop (ha : x₀ < a) (hb : x₀ ≤ b₀)
    (hq : ∀ j < 5, l ≤ j → j < 4 → y (j+1) ≤ b₀) :
    Balance 5 a x₀ y l (dropScale ((b₀-x₀)/(a-x₀))) (dropScale ((b₀-x₀)/(a-x₀))) := by
  refine ⟨ha,?_,fun _ _ _ _ => le_rfl⟩
  intro j hj hl
  rcases (show j ≤ 4 by omega).eq_or_lt with hh|hh
  · subst j
    simp [dropScale]
  rw [dropScale,dropScale,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
  exact mul_le_mul_of_nonneg_left (sub_le_sub ((min_le_right _ _).trans (hq j hj hl hh)) le_rfl)
    (pow_nonneg (div_nonneg (sub_nonneg.mpr hb) (sub_pos.mpr ha).le) _)
end Atlas71.Multi
end
end

/- AtlasLeak71 -/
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
variable {v₀ b₀ x₀ : ℚ}
def shortSeries (s : ℚ) := 1+s+s^2+s^3+s^4
theorem shortSeries_bound (hx : 0 ≤ x) (hu : x ≤ 1)
    (hv : 0 ≤ v₀) (hw : v₀ ≤ 1) :
    (1-x*v₀)*((1-v₀)*shortSeries (x*v₀)) ≤ 1-v₀ := by
  rw [mul_left_comm]
  apply mul_le_of_le_one_right (sub_nonneg.mpr hw)
  rw [shortSeries,show (1-x*v₀)*(1+x*v₀+(x*v₀)^2+(x*v₀)^3+(x*v₀)^4) = 1-(x*v₀)^5 by ring]
  exact sub_le_self _ (by positivity)
omit [Infinite F] in
theorem LayerData.leak (p : LayerData e lim D 5 R d) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hv : 0 ≤ v₀) (hw : v₀ ≤ 1) (hr : v₀^5 ≤ R) :
    (1-x*v₀) * stream (dropScale x) 5 (ratio d) ≤ 1-v₀ := by
  have h := p.interpolate hv hr
  have h₀ := sub_nonneg.mpr hu
  apply le_trans _ (shortSeries_bound hx hu hv hw)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((mul_le_of_le_one_right hx hw).trans hu))
  norm_num [stream,dropScale,shortSeries,p.unit]
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  have h₅ := h 5 (by decide)
  linarith only [mul_le_mul_of_nonneg_left h₁ h₀,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ x*(1-x) by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ x^2*(1-x) by positivity),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ x^3*(1-x) by positivity),
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ x^4 by positivity)]
theorem leak_layer (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 5 R d)
    (he : (t:ℚ)/Λ = a) (hD : D = paddedBox e F lim)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ i ∈ U, Site N π D Λ (spaceMass 5 lim) 5 (L i) x₀ (q i) (k i) (low i))
    (hd : ∀ i ∈ U, ∀ j < 5, k i ≤ j → x₀ ≤ low i (j+1))
    (hy : ∀ i ∈ U, low i 5 ≤ a)
    (hq : ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → low i (j+1) ≤ b₀)
    (ha : x₀ ≤ b₀) (hb : b₀ < a)
    (hv : 0 ≤ v₀) (hw : v₀ ≤ 1) (hr : v₀^5 ≤ R) :
    (1-(b₀-x₀)/(a-x₀)*v₀) * (∑ i ∈ U, rise a x₀ (low i) (q i) (k i) 5) ≤ 1-v₀ := by
  subst D
  have hp := sub_pos.mpr (ha.trans_lt hb)
  have hu := div_nonneg (sub_nonneg.mpr ha) hp.le
  have hl : (b₀-x₀)/(a-x₀) ≤ 1 := (div_le_one hp).mpr (sub_le_sub hb.le le_rfl)
  have heq : d 0 = spaceMass 5 lim := p.volume
  have hc := H.sum (z:=fun _ => x₀) (q:=q) (k:=k) (low:=low) ht p.stage he hn
    (by rw [heq];exact hh) hd hy (Factors.drop hu)
    (fun i hi => Balance.drop (ha.trans_lt hb) ha (hq i hi))
  exact (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl))).trans (p.leak hu hl hv hw hr)
end Atlas71.Multi
end
end

/- AtlasFifth71 -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Iris71 Iris71.Certificate
open scoped Classical
variable {μ z x : ℚ} {rows : Layers μ}
def lowerFifth : ℕ → ℕ := entry 14 0x9c3a70c9c2a7089c1a7049c0a7009bfa6fc9bea6f89bda6f49bca6f09bba6ec9baa6e89b9a6e49b8a6e09b7a6dc9b6a6d89b5a6d49b4a6d09b3a6cc9b2a6c89b1a6c49b0a6c09afa6bc9aea6b89ada6b49aca6b09aba6ac9aaa6a89a9a6a49a8a6a09a7a69c9a6a6979a566939a4668f9a3668b9a266879a166839a0667f99f667b99e667699d267299c266e99b266a99a26669992662997e65d996e659995e655994e651993e64d992a648991a644990a64098fa63c98e663798d663398c662f98b662a98a26269892622988261e986e619985e615984e611983a60c982a608981a60498065ff97f65fb97e65f797d25f297c25ee97b25e9979e5e5978e5e1977a5dc976a5d897565d397465cf97365ca97225c697125c196fe5bd96ee5b896da5b496ca5af96b65ab96a65a696925a2968259d966e599965e594964a590963658b96265879612582960257d95ee57995da57495ca56f95b656b95a65669592562957e55d956e558955a554954654f953654a9522545950e54194fa53c94ea53794d653394c252e94ae529949e524948a51f947651b9462516944e511943e50c942a507941650394024fe93ee4f993da4f493ca4ef93b64ea93a24e5938e4e0937a4db93664d793524d2933e4cd932a4c893164c393024be92ee4b992da4b492c64af92b24aa929e4a5928a4a0927649b9262495924e490923a48b9226486921248191fa47c91e647791d247291be46c91aa4679196462918245d916a4589156452914244d912e4489116443910243e90ee43890da43390c242e90ae428909a423908241e906e418905a413904240e902e408901640390023fd8fee3f88fd63f28fc23ed8faa3e88f963e28f7e3dd8f6a3d78f523d28f3e3cc8f263c78f123c18efa3bb8ee63b68ece3b08eb63ab8ea23a58e8a39f8e7239a8e5e3948e4638e8e2e3898e1a3838e0237d8dea3778dd63728dbe36c8da63668d8e3608d7635b8d623558d4a34f8d323498d1a3438d0233d8cea3378cd23318cba32b8ca63268c8e3208c7631a8c5e3148c4630e8c2e3088c163018bfa2fb8be22f58bca2ef8bb22e98b9a2e38b822dd8b6a2d78b522d18b362ca8b1e2c48b062be8aee2b88ad22b18aba2ab8aa22a58a8a29e8a6e2988a562928a3e28b8a222858a0a27f89ee27889d627289ba26b89a2265898625e896e2588952251893a24b891e244890623d88ea23788ce23088b6229889a223887e21c8866215884a20f882e208881220187fa1fa87de1f387c21ed87a61e6878a1df876e1d887521d187361ca871a1c386fe1bc86e21b586c61ae86aa1a7868e1a086721998656191863a18a861e18385fe17c85e217585c616d85aa166858a15f856e15785521508532149851614184f613a84da13284ba12b849e123847e11c8462114844210c842610584060fd83e60f583ca0ee83aa0e6838a0de836a0d6834a0cf832e0c7830e0bf82ee0b782ce0af82ae0a7828e09f826e097824e08f822e087820e07f81ea07681ca06e81aa066818a05e8166055814604d8126045810203c80e203480c202b809e023807e01a805a012803600980160007ff1ff87fcdfef7fadfe67f89fdd7f65fd57f41fcc7f1dfc37ef9fba7ed5fb17eb1fa87e8df9f7e69f967e45f8c7e21f837dfdf7a7dd5f717db1f677d8df5e7d65f557d41f4b7d19f427cf5f387ccdf2f7ca9f257c81f1b7c59f117c35f087c0defe7be5ef47bbdeea7b95ee07b6ded67b45ecc7b1dec27af5eb87acdead7aa1ea37a79e997a51e8e7a25e8479fde7979d1e6f79a5e64797de597951e4f7925e4478f9e3978d1e2e78a5e237879e18784de0d781de0277f1df777c5deb7799de07769dd4773ddc9770ddbd76dddb276b1da67681d9a7651d8e7621d8275f1d7675c1d6a7591d5e7561d527531d4574fdd3974cdd2c7499d207465d137435d067401cf973cdced7399cdf7365cd27331cc572f9cb872c5caa7291c9d7259c8f7221c8271edc7471b5c66717dc587145c4a710dc3b70d1c2d7099c1f705dc107025c016fe9bf26fadbe36f71bd46f35bc56ef5bb66eb9ba66e79b976e3db876dfdb776dbdb676d7db576d39b466cf9b366cb5b256c75b146c31b036bedaf26ba9ae16b61acf6b19abe6ad5aac6a8da9a6a45a8769f9a7569b1a626965a4f6919a3c68cda29687da166831a0267e19ee67919da673d9c566ed9b0669999b664598665ed970659995b654194464e592e648d917643190063d18e963758d163158b962b18a0625188761ed86e6185854611d83a60b581f60498045fdd7e95f6d7cd5ef97b05e897935e117755d997575d1d7385ca17185c216f85b9d6d75b196b55a916925a0566f597564b58e162558495ff57ad5d857115af566958555c155a551152e545d50053a14d052e149f521946c5145436506d3ff4f893c44e993884da13474c993044b812bc4a5d270492121f47d11c7466116844d5100432108e413d00d3f18f7a3c9cecd39a4df935e4ce230a8b37270c000
def rootFifth (j : ℕ) := (lowerFifth j:ℚ)/10000
theorem lower_ok : allN 1024 (fun j => decide
    (lowerFifth j ^ 5 * 1024 ≤ 10000^5*j ∧ lowerFifth j ≤ 10000)) = true := by decide +kernel
theorem lower_sum : 8526957 ≤ sumN 1024 lowerFifth := by decide +kernel
theorem root_lower (j : ℕ) (hj : j < 1024) : (rootFifth j)^5 ≤ strip 1024 j ∧ rootFifth j ≤ 1 := by
  have h := of_decide_eq_true (allN_eq.mp lower_ok _ hj)
  rw [rootFifth,div_pow,strip]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm (j:ℚ)]
    exact_mod_cast h.1
  rw [div_le_one (by norm_num)]
  exact_mod_cast h.2
theorem add_divs (f : ℕ → ℚ) (x : ℚ) :
    (∑ j ∈ range 1024, f j / x) = (∑ j ∈ range 1024, f j) / x := by
  simp only [div_eq_mul_inv,sum_mul]
theorem root_total : ∑ j ∈ range 1024, (1-rootFifth j) ≤ 1024*(1673/10000:ℚ) := by
  have hh : (8526957:ℚ) ≤ ∑ j ∈ range 1024, (lowerFifth j:ℚ) := by
    have h := lower_sum
    rw [sumN_eq] at h
    exact_mod_cast h
  simp only [sum_sub_distrib,rootFifth,add_divs,sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith only [hh]
theorem fifth_integral {y : ℚ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ i < rows.n, z < rows.level i → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v^5 < rows.R i →
      (rows.level i-z)*x ≤ (1-v)*y) : (μ-z)*x ≤ 1673/10000*y := by
  rcases hx.eq_or_lt with h₀|h₀
  · rw [← h₀,mul_zero];positivity
  let width := fun j => z+(1-rootFifth j)*y/x
  have hh : ∀ j < 1024, rows.Width (strip 1024 j) (width j) := by
    intro j hj
    have hv := root_lower j hj
    have hp := div_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) hy) hx
    refine ⟨add_nonneg hz hp,?_⟩
    intro i hi hR
    rcases le_or_gt (rows.level i) z with he|he
    · exact he.trans (le_add_of_nonneg_right hp)
    exact sub_le_iff_le_add'.mp ((le_div_iff₀ h₀).mpr (h i hi he _ (by unfold rootFifth;positivity)
      hv.2 (hv.1.trans_lt hR)))
  have he := rows.integrate (by decide : 0 < 1024) hh
  simp only [width,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_divs] at he
  push_cast at he
  have hh' := (le_div_iff₀ h₀).mp (sub_le_iff_le_add'.mpr he)
  rw [← sum_mul] at hh'
  linarith only [hh',mul_le_mul_of_nonneg_right root_total hy]
end Atlas71.Multi
end
end

/- AtlasFifthTotal71 -/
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
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}
theorem Focus.fifth (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) x₀ (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → x₀ ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : x₀ ≤ b₀) (hb : 0 ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hg : ∀ a > b₀, ∀ i ∈ U, (a-x₀)*ℓ i ≤ rise a x₀ (y₀ i a) (q i) (k i) 5) :
    (μ-b₀) * ∑ i ∈ U, ℓ i ≤ 1673/10000 * max 0 (1-(b₀-x₀)*∑ i ∈ U, ℓ i) := by
  apply fifth_integral (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
  intro i hi h₀ v hv hw hr
  obtain ⟨t,d,ht,he,hs⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hp := leak_layer h.clock ht hs he rfl hn (hh _ h₀) (hd _ h₀) (hy _ h₀)
    (hq _ h₀) ha h₀ hv hw hr.le
  have h₁ := sub_pos.mpr (ha.trans_lt h₀)
  have hq₀ := div_nonneg (sub_nonneg.mpr ha) h₁.le
  have hq₁ := (div_le_one h₁).mpr (sub_le_sub h₀.le (le_refl x₀))
  have h₂ := sub_nonneg.mpr ((mul_le_of_le_one_right hq₀ hw).trans hq₁)
  have hc := (mul_le_mul_of_nonneg_left (sum_le_sum (hg _ h₀)) h₂).trans hp
  rw [← mul_sum,← mul_assoc] at hc
  have heq : (1-(b₀-x₀)/(rows.level i-x₀)*v)*(rows.level i-x₀) =
      rows.level i-x₀-(b₀-x₀)*v := by
    rw [sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ h₁.ne']
  rw [heq] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
  linarith only [hc]
end Atlas71.Multi
end
end

/- AtlasLate71 -/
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
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
def house : ℚ := 20*Dual.A*Dual.B*Dual.V
def area5 (P : Ideal R) (d : ℕ) := deg P wideBox/88024^d
def normal5 (b₁ G C d : ℕ) := C^b₁*G^(5-d-b₁)
def fiveCost (b₁ : ℕ) (E : ℚ) (P : Ideal R) (d : ℕ) :=
  area5 P d/(house*E^(5-d-b₁))
theorem house_pos : 0 < house := by norm_num [house,Dual.A,Dual.B,Dual.V]
theorem area5_nn (P : Ideal R) (d : ℕ) : 0 ≤ area5 P d :=
  div_nonneg (deg_nonneg (padded_good ..) _) (by positivity)
theorem fiveCost_nn (he : 0 < E) : 0 ≤ fiveCost b₁ E P d :=
  div_nonneg (area5_nn ..) (mul_pos house_pos (pow_pos he _)).le
theorem house_eq : (spaceMass 5 limits:ℚ) = house*88024^5 := by
  norm_num [spaceMass,Nat.factorial,Fin.prod_univ_two,house,Dual.A,Dual.B,Dual.V,limits]
theorem five_mass (hs : ScaleEq G C E) (hd : d+b₁ ≤ 5) :
    fiveCost b₁ E P d * (spaceMass 5 limits:ℚ) / (unitC C)^(5-d) * normal5 b₁ G C d =
      deg P wideBox := by
  rw [fiveCost,area5,normal5,house_eq,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio,mul_pow,mul_pow]
  have hc := hs.pos
  have he := hs.large
  have hm := house_pos
  have he₁ : (C:ℚ)^(5-d) = C^b₁*C^(5-d-b₁) :=
    by rw [←pow_add,show b₁+(5-d-b₁)=5-d by omega]
  have he₂ : (88024:ℚ)^5 = 88024^d * 88024^(5-d) :=
    by rw [← pow_add,show d+(5-d) = 5 by omega]
  rw [he₁,he₂]
  field_simp
def stair (τ a : ℚ) : ℕ → ℚ
| 1 => lastAt
| 2 => start
| 3 => τ
| 4 => minCut
| _ => a
def markAt : ℕ → ℚ
| 0 => 0
| 1 => lastAt
| _ => start
structure Late (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (d : ℕ) (τ : ℚ) : Prop where
  prime : P.IsPrime
  dimP : dim P = d
  lower : middle ≤ τ
  upper : τ ≤ minCut
  top : age N C P ≤ markAt d
  above : ∀ J : Ideal R, J.IsPrime → J < P → dim J < 5 → stair τ 0 (dim J) ≤ age N C J
theorem Late.site (hl : Late N C P d τ) (hs : ScaleEq G C E) (hd : d+b₁ ≤ 5)
    (hq : Nonempty (Probe N whole P 5 (normal5 b₁ G C d))) (a : ℚ) :
    Site N whole wideBox (unitC C) (spaceMass 5 limits) 5 P (markAt d) (fiveCost b₁ E P d) d
      (stair τ a) := by
  refine ⟨hl.dimP,fiveCost_nn hs.large,⟨_,hq,(five_mass hs hd).le⟩,hl.top,?_⟩
  intro J hj hJ hu
  have hv := hl.above J hj hJ hu
  have hd' := dim_strict hj hJ hl.prime.ne_top
  have hv' : 1 ≤ dim J := by omega
  change stair τ a (dim J) ≤ age N C J
  have he : stair τ a (dim J) = stair τ 0 (dim J) := by interval_cases he : dim J <;> rfl
  rw [he];exact hv
theorem Late.raw (hl : Late N C P d τ) (q : Weigh N G C) (hd : d ≤ 5) :
    Nonempty (Probe N whole P 5 (normal5 0 G C d)) := by
  letI := hl.prime.comap whole
  refine get_probe (u:=univ) (restriction_id ..) hl.prime q.valid (solves_all _ _) (fun i _ => q.high i)
    (by change dim P ≤ _;simp [hl.dimP,hd]) (r:=0) rfl (Fintype.card_fin _) ?_
  change normalProduct N.w univ * G ^ ((univ : Finset (Fin 5)).card - dim P) ≤ _
  simp [normalProduct,hl.dimP,normal5]
theorem Late.both (hl : Late N C P d τ) (q : Weigh N G C) (hd : d ≤ 3)
    (ht : TwoLight P) : Nonempty (Probe N whole P 5 (normal5 2 G C d)) := by
  obtain ⟨Q,_⟩ := q.two (restriction_id ..) hl.prime ht (hl.dimP.le.trans hd) (n:=5) (r:=0) rfl rfl
  change Probe N whole P 5 (C*C*G^(3-dim P)) at Q
  rw [normal5,pow_two,show 5-d-2=3-d by omega,← hl.dimP]
  exact ⟨Q⟩
end Iris71.Geo
end
end

/- AtlasNormalFive71 -/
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
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
theorem scale_prod (q : Weigh N G C) : normalProduct N.w ∅ = G^3*C*C := by
  have h₀ : N.w 0 = G := q.jet 0
  have h₁ : N.w 1 = G := q.jet 1
  have h₂ : N.w 2 = G := q.jet 2
  simp [normalProduct,Fin.prod_univ_succ,h₀,h₁,h₂,q.first,q.second]
  ring
theorem scale_one (q : Weigh N G C) (i : Fin 5) :
    normalProduct N.w {i} ≤ normal5 1 G C 1 := by
  have he := exp_erase N.w (show i ∈ ({i}:Finset (Fin 5)) by simp)
  rw [erase_singleton,scale_prod q] at he
  apply le_of_mul_le_mul_right _ q.pos
  apply (Nat.mul_le_mul_left _ (q.low i)).trans
  rw [← he,normal5,show 5-1-1=3 by decide,pow_one]
  exact le_of_eq (by ring)
theorem Late.threeJets (hl : Late N C P 1 τ) (q : Weigh N G C) :
    Nonempty (Probe N whole P 5 (normal5 1 G C 1)) := by
  let := hl.prime.comap whole
  obtain ⟨v,hv,hsize,_⟩ := Solves.complete p7000
    (solves_all (geomPoint (P.comap whole)) N.w) N.bound (fun i _ => q.high i)
    (by rw [ker_geomPoint];change dim P ≤ _;simp [hl.dimP])
  rw [ker_geomPoint] at hsize
  have hh : v.card = 1 := hsize.trans hl.dimP
  obtain ⟨i,he⟩ := card_eq_one.mp hh
  refine get_probe (restriction_id ..) hl.prime q.valid hv (fun i _ => q.high i) hsize.ge
    (r:=0) rfl (Fintype.card_fin _) ?_
  rw [hsize,Nat.sub_self,pow_zero,mul_one,he]
  exact scale_one q i
end Iris71.Geo
end
end

/- AtlasLadder71 -/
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
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
def width5 (d : ℕ) (τ : ℚ) :=
  match d with
  | 0 => lastAt*start*τ*minCut
  | 1 => (start-lastAt)*(τ-lastAt)*(minCut-lastAt)
  | _ => (τ-start)*(minCut-start)
theorem lastAt_pos : 0 < lastAt := by norm_num [lastAt]
theorem last_lt : lastAt < start := by norm_num [lastAt,start,Dual.val,Dual.unit,Certificate.rat]
theorem minCut_pos : 0 < minCut :=
  lastAt_pos.trans (last_lt.trans (start_lt.trans (middle_lt.trans stop_lt)))
theorem width5_pos (ht : middle ≤ τ) (d : ℕ) : 0 < width5 d τ := by
  have h₁ := lastAt_pos
  have h₂ := h₁.trans last_lt
  have h₃ := h₂.trans (start_lt.trans_le ht)
  have h₄ := minCut_pos
  have hv := sub_pos.mpr last_lt
  have hw := sub_pos.mpr (last_lt.trans (start_lt.trans_le ht))
  have hx := sub_pos.mpr (last_lt.trans (start_lt.trans (middle_lt.trans stop_lt)))
  have hy := sub_pos.mpr (start_lt.trans_le ht)
  have hz := sub_pos.mpr (start_lt.trans (middle_lt.trans stop_lt))
  unfold width5;split <;> positivity
theorem mark_le (hd : d ≤ 2) : markAt d ≤ minCut := by
  have h₀ := minCut_pos.le
  have h₁ := (start_lt.trans (middle_lt.trans stop_lt)).le
  have h₂ := last_lt.le.trans h₁
  interval_cases d <;> assumption
theorem reach (hd : d ≤ 2) (ht : middle ≤ τ) (ha : minCut < a)
    (j : ℕ) (hj : j < 5) (hl : d ≤ j) : markAt d ≤ stair τ a (j+1) := by
  have h₀ := lastAt_pos.le
  have h₁ := last_lt.le
  have h₂ := start_lt.le.trans ht
  have h₃ := start_lt.le.trans (middle_lt.le.trans stop_lt.le)
  have h₄ := ha.le
  interval_cases d <;> interval_cases j <;> simp [markAt,stair] <;> linarith
theorem under (ht : τ ≤ minCut) (j : ℕ) (hj : j < 4) : stair τ a (j+1) ≤ minCut := by
  have h₁ := (start_lt.trans (middle_lt.trans stop_lt)).le
  have h₂ := last_lt.le.trans h₁
  interval_cases j <;> first | exact ht | exact h₁ | exact h₂ | exact le_refl _
theorem stair_eq (hd : d ≤ 2) (ht : τ ≤ minCut) (ha : minCut < a) (x : ℚ) :
    (a-markAt d)*(x*width5 d τ) = rise a (markAt d) (stair τ a) x d 5 := by
  have h₁ := (start_lt.trans (middle_lt.trans stop_lt)).le.trans ha.le
  have h₂ := last_lt.le.trans h₁
  interval_cases d <;>
    simp [width5,markAt,stair,rise,min_eq_right h₁,min_eq_right h₂,
      min_eq_right (ht.trans ha.le),min_eq_right ha.le] <;> ring
end Iris71.Geo
end
end

/- AtlasLateSum71 -/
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
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
theorem Survey.late_sum (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hd : d ≤ 2) (hb : d+b₁ ≤ 5) (hn : Set.InjOn M U₀)
    (hl : ∀ i ∈ U₀, Late N C (M i) d (t i))
    (hp : ∀ i ∈ U₀, Nonempty (Probe N whole (M i) 5 (normal5 b₁ G C d))) :
    (∑ i ∈ U₀, area5 (M i) d*width5 d (t i)) ≤ 2310/1000 * (house*E^(5-d-b₁)) := by
  have hh (i) (hi : i ∈ U₀) := mul_nonneg (fiveCost_nn (b₁:=b₁) (d:=d) (P:=M i) ss.scale.large)
    (width5_pos (hl i hi).lower d).le
  have hk := ss.five.fifth (L:=M) (U:=U₀) (b₀:=minCut) (x₀:=markAt d)
    (q:=fun i => fiveCost b₁ E (M i) d) (k:=fun _ => d) (y₀:=fun i => stair (t i))
    (ℓ:=fun i => fiveCost b₁ E (M i) d * width5 d (t i))
    (by
      intro i hi j hj h
      exact hn hi hj (prime_eq_of_dim (hl i hi).prime (hl j hj).prime.ne_top h
        (by rw [(hl i hi).dimP,(hl j hj).dimP])))
    (fun a _ i hi => (hl i hi).site ss.scale hb (hp i hi) a)
    (fun _ ha i hi => reach hd (hl i hi).lower ha)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ i hi j _ _ => under (hl i hi).upper j)
    (mark_le hd) minCut_pos.le hh
    (fun _ ha i hi => (stair_eq hd (hl i hi).upper ha _).le)
  have hu := (mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl minCut))
    (sum_nonneg hh)).trans hk
  have hu' : (∑ i ∈ U₀, fiveCost b₁ E (M i) d * width5 d (t i)) ≤ 2310/1000 := by
    have he : val 12238600 - minCut = 6290140/100000000 := by
      norm_num [minCut,start,Dual.val,Dual.unit,Certificate.rat]
    have hx : 5698460/100000000 ≤ minCut-markAt d := by
      interval_cases d <;> norm_num [markAt,minCut,start,lastAt,Dual.val,Dual.unit,Certificate.rat]
    rw [he] at hu
    rcases max_choice (0:ℚ) (1-(minCut-markAt d)*∑ i ∈ U₀, fiveCost b₁ E (M i) d * width5 d (t i)) with h|h <;>
      rw [h] at hu <;> linarith only [hu,mul_le_mul_of_nonneg_right hx (sum_nonneg hh)]
  simp only [fiveCost,div_mul_eq_mul_div,← sum_div] at hu'
  exact (div_le_iff₀ (mul_pos house_pos (pow_pos ss.scale.large _))).mp hu'
theorem Survey.late_flat (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hd : d ≤ 2) (hb : d+b₁ ≤ 5) (hn : Set.InjOn M U₀)
    (hl : ∀ i ∈ U₀, Late N C (M i) d middle)
    (hp : ∀ i ∈ U₀, Nonempty (Probe N whole (M i) 5 (normal5 b₁ G C d))) :
    (∑ i ∈ U₀, area5 (M i) d) ≤ 2310/1000 * (house*Dual.E₁^(5-d-b₁)) / width5 d middle := by
  have h := ss.late_sum (t:=fun _ => middle) sd hd hb hn hl hp
  rw [←sum_mul] at h
  apply (le_div_iff₀ (width5_pos le_rfl d)).mpr
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ss.scale.large.le sd.high _) house_pos.le)
    (by norm_num))
end Iris71.Geo
end
end

/- AtlasLabel71 -/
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
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
open Algebra
open MvPolynomial (aeval)
variable {v v' : K}
def stamp (g : Decoders) (w v : K) : Ideal R := RingHom.ker (aeval (R:=Ω) (point g w v))
theorem stamp_prime (g : Decoders) (w v : K) : (stamp g w v).IsPrime := RingHom.ker_isPrime _
theorem stamp_dim (g : Decoders) (w v : K) : dim (stamp g w v) = 0 := by
  let φ := (aeval (R:=Ω) (point g w v) : R →ₐ[Ω] Ω)
  let J := RingHom.ker φ
  let f := Ideal.Quotient.liftₐ J φ (fun _ h => h)
  have hg : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have he := trdeg_le_of_injective f hg
  rw [quotient_dimension (RingHom.ker_isPrime φ), show trdeg Ω Ω = 0 from trdeg_eq_zero] at he
  exact Nat.eq_zero_of_le_zero (show dim J ≤ 0 by exact_mod_cast he)
def shiftCoord (i : Fin 5) (x : Fin 5 → Ω) := MvPolynomial.X i - MvPolynomial.C (x i)
theorem shiftCoord_in (x : Fin 5 → Ω) (i : Fin 5) :
    shiftCoord i x ∈ RingHom.ker (aeval (R:=Ω) x) := by
  simp [RingHom.mem_ker,shiftCoord]
theorem stamp_inj (g : Decoders) (w : K) : Function.Injective (stamp g w) := by
  intro v v' he
  have hv : shiftCoord 3 (point g w v) ∈ stamp g w v' := by rw [←he]; exact shiftCoord_in _ _
  apply seed_injective g w
  simp only [stamp,RingHom.mem_ker,shiftCoord,map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
    Algebra.algebraMap_self_apply,sub_eq_zero] at hv
  exact hv.symm
theorem stamp_light (g : Decoders) (w v : K) : TwoLight (stamp g w v) := by
  refine ⟨_,shiftCoord_in (point g w v) 3,_,shiftCoord_in (point g w v) 4,?_⟩
  norm_num [stamp,shiftCoord,RingHom.mem_ker,MvPolynomial.pderiv_X_of_ne]
theorem wide_ge (hp : P.IsPrime) : 1 ≤ deg P wideBox := by
  have hh : 0 < deg P wideBox := deg_positive hp.ne_top (padded_good ..) (padded_ample slots Ω limits)
  unfold deg mixed at hh ⊢
  have hcast : (0:ℤ) < symbol P (List.replicate (dim P) wideBox) := by exact_mod_cast hh
  exact_mod_cast (show (1:ℤ) ≤ symbol P (List.replicate (dim P) wideBox) by omega)
theorem Survey.points (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hl : ∀ v ∈ Γ, Late N C (stamp g w₀ v) 0 middle) :
    (Γ.card:ℚ) ≤ 5802/1000*Census.scale := by
  have hh := ss.late_flat (M:=stamp g w₀) (d:=0) (b₁:=2) sd (by decide) (by decide)
    (stamp_inj g w₀).injOn hl (fun v hv => (hl v hv).both ss.weights (by decide) (stamp_light ..))
  calc
    (Γ.card:ℚ) = ∑ _ ∈ Γ, (1:ℚ) := by simp
    _ ≤ ∑ v ∈ Γ, area5 (stamp g w₀ v) 0 := sum_le_sum fun i _ => by simpa [area5] using wide_ge (stamp_prime g w₀ i)
    _ ≤ _ := hh.trans (by norm_num [width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,
      lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat,Census.scale])
end Iris71.Geo
end
end

/- AtlasCurveFee71 -/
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
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
theorem Late.of_child (hp : Child P k)
    (ht : Later N C P k start (val p.gap) Dual.gap (τ-start))
    (sd : Schedule p c E) (hn : middle ≤ τ) (hm : τ ≤ stopAt) :
    Late N C P (k+1) τ := by
  refine ⟨hp.prime,hp.size,hn,hm.trans stop_lt.le,?_,?_⟩
  · have hh := ht.1
    have hk := hp.small
    interval_cases k
    · have he : baseTime start Dual.gap 0 = markAt 1 := by
        norm_num [baseTime,start,Dual.gap,markAt,lastAt,Dual.val,Dual.unit,Certificate.rat]
      exact hh.trans he.le
    exact hh
  intro J hj hJ hd
  have hd' := dim_strict hj hJ hp.prime.ne_top
  rw [hp.size] at hd'
  have he : 2 ≤ dim J := by omega
  interval_cases hj' : dim J
  · exact ht.2.2.2 _ hj hJ hj'
  · apply le_trans _ (ht.2.2.1 _ hj hJ hj')
    change τ ≤ start+(τ-start); linarith
  exact (add_le_add_right sd.first start).trans (ht.2.1 _ hj hJ hj')
theorem area5_line (hp : dim P = 1) :
    area5 P 1 = lineH P + Dual.A*lineN P + Dual.B*lineR P := by
  have h₀ : ProperList ([] : List System) := by simp [ProperList]
  rw [area5,deg,hp,List.replicate_succ,List.replicate_zero,full_face,
    mixed_plus h₀ hp.le (jet_good.mul (S_good.pow _)) T_good,
    mixed_plus h₀ hp.le jet_good S_good]
  unfold lineH lineN lineR Dual.A Dual.B
  push_cast;ring
theorem curve_debit (hp : dim P = 1) (hn : middle ≤ τ) :
    curveLoss P τ ≤ 600000000/(minCut-lastAt)*(area5 P 1*width5 1 τ) := by
  have h₁ : 0 ≤ lineN P := lineN_nn hp.le
  have h₂ : 0 ≤ lineR P := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hp.le
  have he := timeL_lo hn
  have hu := mul_le_mul_of_nonneg_right he h₁
  have hv := mul_le_mul_of_nonneg_right he h₂
  unfold curveLoss Census.error
  rw [area5_line hp]
  change _ ≤ _ * (_ * ((start-lastAt)*timeL τ*(minCut-lastAt)))
  norm_num [minCut,lastAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.A,Dual.B] at *
  linarith only [hu,hv,h₁,h₂]
theorem Survey.line_total (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : Set.InjOn M U₀)
    (hl : ∀ i ∈ U₀, Late N C (M i) 1 (t i))
    (hp : ∀ i ∈ U₀, TwoLight (M i)) :
    (∑ i ∈ U₀, curveLoss (M i) (t i)) ≤ 2048/1000*Census.scale := by
  have h := ss.late_sum (d:=1) (b₁:=2) sd (by decide) (by decide) hn hl
    (fun i hi => (hl i hi).both ss.weights (by decide) (hp i hi))
  have hh := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ss.scale.large.le sd.high _) house_pos.le)
    (by norm_num))
  apply (sum_le_sum (s:=U₀) (fun i hi => curve_debit (hl i hi).dimP (hl i hi).lower)).trans
  rw [←mul_sum]
  have he := last_lt.trans (start_lt.trans (middle_lt.trans stop_lt))
  exact (mul_le_mul_of_nonneg_left hh (div_nonneg (by norm_num) (sub_pos.mpr he).le)).trans
    (by norm_num [house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,lastAt,start,
      Dual.val,Dual.unit,Certificate.rat,Census.scale])
end Iris71.Geo
end
end

/- AtlasSurfaceFee71 -/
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
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R
theorem surface_debit (he : 0 < E) (hl : E ≤ Dual.E₁) (hp : Surface P) (hn : middle ≤ τ) :
    surfaceLoss P ≤ 50000000000 * secondPane.payment E Dual.gap (τ-start) P 1 := by
  change surfaceN P + 800000*surfaceJ P ≤ 50000000000 * ((τ-start)*
    ((surfaceJ P+Dual.A*surfaceN P)/(4*Dual.A*Dual.V*E)))
  rw [← mul_div_assoc,← mul_div_assoc]
  have h₀ := Dual.A_pos
  have h₁ := Dual.V_pos
  have h₂ := surfaceN_nn hp.size.le
  have h₃ := surfaceJ_nn hp.size.le
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*Dual.A*Dual.V by positivity)) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (step_size hn)
    (add_nonneg h₃ (mul_nonneg h₀.le h₂))) (by norm_num))
  norm_num [Dual.A,Dual.V,Dual.E₁]
  linarith only [h₂,h₃]
theorem Survey.surface_total (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Surface (M i))
    (hl : ∀ i ∈ U₀, Later N C (M i) 1 start (val p.gap) Dual.gap (t i-start))
    (ho : ∀ i ∈ U₀, middle ≤ t i) (hm : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, surfaceLoss (M i)) ≤ 3/1000*Census.scale := by
  have h := secondPane.pressure (d₀:=fun _ => 1) (t:=fun i => t i-start)
    (M:=M) (z:=start) (U₀:=U₀) ss.weights ss.scale ss.recipe.gap Dual.gap_pos.le ss.right
    (by
      intro i hi j hj he
      exact hn hi hj (prime_eq_of_dim (hp i hi).prime (hp j hj).prime.ne_top he
        (by rw [(hp i hi).size,(hp j hj).size])))
    (fun i hi => Or.inr ⟨rfl,hp i hi⟩) hl
    (fun i hi => le_trans (by norm_num) (step_size (ho i hi))) (fun i hi => sd.upper (hm i hi))
  apply (sum_le_sum (s:=U₀) (fun i hi => surface_debit ss.scale.large sd.high (hp i hi) (ho i hi))).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (sd.cap h) (by norm_num)).trans (by norm_num [Census.scale])
theorem Survey.late_lines (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : Set.InjOn M U₀) (hl : ∀ i ∈ U₀, Late N C (M i) 1 middle) :
    (∑ i ∈ U₀, area5 (M i) 1) ≤ 3394194809504 :=
  (ss.late_flat (d:=1) (b₁:=1) sd (by decide) (by decide) hn hl
    (fun i hi => (hl i hi).threeJets ss.weights)).trans (by
      norm_num [width5,lastAt,start,middle,minCut,Dual.val,Dual.unit,Certificate.rat,house,
        Dual.A,Dual.B,Dual.V,Dual.E₁])
theorem Survey.late_surfaces (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : Set.InjOn M U₀) (hl : ∀ i ∈ U₀, Late N C (M i) 2 middle) :
    (∑ i ∈ U₀, area5 (M i) 2) ≤ 9800914346 :=
  (ss.late_flat (d:=2) (b₁:=0) sd (by decide) (by decide) hn hl
    (fun i hi => (hl i hi).raw ss.weights (by decide))).trans (by
      norm_num [width5,lastAt,start,middle,minCut,Dual.val,Dual.unit,Certificate.rat,house,
        Dual.A,Dual.B,Dual.V,Dual.E₁])
end Iris71.Geo
end
end

/- AtlasGrove71 -/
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
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
def rankKid (J : Ideal R) := dim J - 1
def sheetPart (I₀ : Finset (Ideal R)) := I₀.filter fun J => rankKid J = 1
def curvePart (I₀ : Finset (Ideal R)) := I₀.filter fun J => rankKid J ≠ 1
def kidPay (E τ : ℚ) (J : Ideal R) :=
  firstPane.payment E Dual.gap (τ-start) J (rankKid J)
def kidLoss (τ : ℚ) (J : Ideal R) :=
  if rankKid J = 1 then surfaceLoss J else curveLoss J τ
def shOf (f : Ideal R → Finset K) (J : Ideal R) : Sheet :=
  if q : dim J ≤ 2 then surfaceSheet J q (f J).card else ⟨0,0,0,le_rfl,le_rfl,le_rfl⟩
def cvOf (f : Ideal R → Finset K) (τ : ℚ) (J : Ideal R) : Curve :=
  if q : dim J ≤ 1 then curveSheet J q τ (f J).card else ⟨0,0,le_rfl,le_rfl⟩
structure Terminals (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters)
    (g : Decoders) (w₀ : K) (Γ : Finset K) (I₀ : Finset (Ideal R)) (f : Ideal R → Finset K)
    (t : Ideal R → ℚ) : Prop where
  antichain : ∀ i ∈ I₀, ∀ j ∈ I₀, i ≤ j → i = j
  child : ∀ i ∈ I₀, Child i (rankKid i)
  later : ∀ i ∈ I₀, Later N C i (rankKid i) start (val p.gap) Dual.gap (t i-start)
  high : ∀ i ∈ I₀, t i ≤ stopAt
  low : ∀ i ∈ I₀, middle < t i
  samples : ∀ i ∈ I₀, On g w₀ i (f i)
  sub : ∀ i ∈ I₀, f i ⊆ Γ
variable {t₀ : Ideal R → ℚ}
theorem Terminals.trim (q : Terminals N C p g w₀ Γ I₀ f t₀) (hs : J₀ ⊆ I₀)
    {u : Ideal R → ℚ} (he : ∀ i ∈ J₀, t₀ i = u i) :
    Terminals N C p g w₀ Γ J₀ f u := by
  refine ⟨fun i hi j hj => q.antichain i (hs hi) j (hs hj),fun i hi => q.child i (hs hi),?_,?_,?_,
    fun i hi => q.samples i (hs hi),fun i hi => q.sub i (hs hi)⟩
  · intro i hi;rw [← he i hi];exact q.later i (hs hi)
  · intro i hi;rw [← he i hi];exact q.high i (hs hi)
  intro i hi;rw [← he i hi];exact q.low i (hs hi)
theorem Terminals.top (q : Terminals N C p g w₀ Γ I₀ f t₀) (h : J ∈ sheetPart I₀) :
    Surface J ∧ Later N C J 1 start (val p.gap) Dual.gap (t₀ J-start) := by
  obtain ⟨hi,hh⟩ := mem_filter.mp h
  have ht := q.later J hi
  have hc := q.child J hi
  rw [hh] at hc ht
  exact ⟨(hc.resolve_left (by omega)).2,ht⟩
theorem Terminals.bottom (q : Terminals N C p g w₀ Γ I₀ f t₀) (h : J ∈ curvePart I₀) :
    Line J ∧ Later N C J 0 start (val p.gap) Dual.gap (t₀ J-start) := by
  obtain ⟨hi,hh⟩ := mem_filter.mp h
  have ht := q.later J hi
  have hc := q.child J hi
  have he := (hc.resolve_right (fun h => hh h.1))
  rw [he.1] at ht
  exact ⟨he.2,ht⟩
theorem Terminals.pay_nn (q : Terminals N C p g w₀ Γ I₀ f t₀) (he : 0 < E) (h : J ∈ I₀) :
    0 ≤ kidPay E (t₀ J) J :=
  firstPane.pay_nn he Dual.gap_pos.le (sub_nonneg.mpr (start_lt.trans (q.low J h)).le) (q.child J h)
theorem curveLoss_nn (hd : dim J = 1) (hn : middle ≤ τ) : 0 ≤ curveLoss J τ := by
  have h₀ : 0 ≤ timeL τ := le_trans (by norm_num) (timeL_lo hn)
  have h₁ : 0 ≤ lineR J := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hd.le
  have h₂ := lineN_nn hd.le
  have h₃ := lineH_nn hd.le
  unfold curveLoss Census.error
  positivity
theorem Terminals.loss_nn (q : Terminals N C p g w₀ Γ I₀ f t₀) (h : J ∈ I₀) :
    0 ≤ kidLoss (t₀ J) J := by
  unfold kidLoss
  split
  next he => exact surfaceLoss_nn (q.top (h:=mem_filter.mpr ⟨h,he⟩)).1.size.le
  next he => exact curveLoss_nn (q.bottom (h:=mem_filter.mpr ⟨h,he⟩)).1.size (q.low J h).le
theorem Terminals.loss (q : Terminals N C p g w₀ Γ I₀ f t₀)
    (ss : Survey N G C E p tab) (sd : Schedule p c E) :
    (∑ i ∈ I₀, kidLoss (t₀ i) i) ≤ 2051/1000*Census.scale := by
  have hl := ss.line_total (U₀:=curvePart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
    (fun i hi => Late.of_child (k:=0) (.inl ⟨rfl,(q.bottom hi).1⟩) (q.bottom hi).2 sd
      (q.low i (mem_filter.mp hi).1).le (q.high i (mem_filter.mp hi).1))
    (fun i hi => (q.bottom hi).1.light)
  have hs := ss.surface_total (U₀:=sheetPart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
    (fun i hi => (q.top hi).1) (fun i hi => (q.top hi).2)
    (fun i hi => (q.low i (mem_filter.mp hi).1).le) (fun i hi => q.high i (mem_filter.mp hi).1)
  rw [show (∑ i ∈ I₀, kidLoss (t₀ i) i) =
    (∑ i ∈ sheetPart I₀, surfaceLoss i) + ∑ i ∈ curvePart I₀, curveLoss i (t₀ i) by
      simp only [sheetPart,curvePart,kidLoss,Finset.sum_filter,←sum_add_distrib]
      exact sum_congr rfl (by intro i _;by_cases hi : rankKid i = 1 <;> simp [hi])]
  exact (add_le_add hs hl).trans (by norm_num [Census.scale])
theorem Terminals.pressure (q : Terminals N C p g w₀ Γ I₀ f t₀)
    (ss : Survey N G C E p tab) (sd : Schedule p c E) :
    Pressure tab start (val p.gap) Dual.gap (∑ i ∈ I₀, kidPay E (t₀ i) i) :=
  firstPane.pressure (M:=id) (d₀:=rankKid) (t:=fun i => t₀ i-start) ss.weights ss.scale
    ss.recipe.gap Dual.gap_pos.le ss.left q.antichain q.child q.later
    (fun i hi => sub_nonneg.mpr (start_lt.trans (q.low i hi)).le)
    (fun i hi => sd.upper (q.high i hi))
end Iris71.Geo
end
end

/- AtlasTerminalSum71 -/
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
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
theorem split_terminal (I : Finset (Ideal R)) (F : Ideal R → ℚ) :
    (∑ i ∈ sheetPart I, F i) + (∑ i ∈ curvePart I, F i) = ∑ i ∈ I, F i :=
  sum_filter_add_sum_filter_not I (fun i => rankKid i = 1) F
theorem Terminals.pay (q : Terminals N C p g w₀ Γ I₀ f (fun _ => τ)) (E : ℚ) :
    ((∑ J ∈ sheetPart I₀, (shOf f J).q E τ)+(∑ J ∈ curvePart I₀, (cvOf f τ J).q E τ)) =
    ∑ J ∈ I₀, kidPay E τ J := by
  rw [← split_terminal I₀ (kidPay E τ)]
  congr 1
  · refine sum_congr rfl fun J h => ?_
    rw [shOf,dite_eq_left (q.top h).1.size.le,kidPay,show rankKid J = 1 from (mem_filter.mp h).2]
    change (τ-start)*(surfaceH J+Dual.B*surfaceN J)/(4*Dual.B*Dual.V*E) =
      (τ-start)*((surfaceH J+Dual.B*surfaceN J)/(4*Dual.B*Dual.V*E))
    rw [←mul_div_assoc]
  refine sum_congr rfl fun J h => ?_
  have hp := (q.bottom h).1.size
  rw [cvOf,dite_eq_left hp.le,kidPay,show rankKid J = 0 by rw [rankKid,hp]]
  change timeL τ * Dual.gap * lineN J / (4*Dual.B*Dual.V*E*E) =
    (τ-start+Dual.gap)*Dual.gap*(lineN J/(4*Dual.B*Dual.V*E^2))
  rw [timeL_eq,←mul_div_assoc,pow_two,mul_assoc (4*Dual.B*Dual.V)]
theorem Terminals.counted (q : Terminals N C p g w₀ Γ I₀ f (fun _ => τ)) :
    (∑ J ∈ I₀, ((f J).card:ℚ)) ≤
      ((∑ J ∈ sheetPart I₀, (shOf f J).N)+(∑ J ∈ curvePart I₀, (cvOf f τ J).N))*Census.scale +
      ∑ J ∈ I₀, kidLoss τ J := by
  rw [←split_terminal I₀ (kidLoss τ),←split_terminal I₀ (fun i => ((f i).card:ℚ)),add_mul,
    add_add_add_comm ( _*Census.scale),sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib]
  apply add_le_add <;> apply sum_le_sum
  · intro J h
    have hp := (q.top h).1.size.le
    rw [shOf,dite_eq_left hp,kidLoss,ite_eq_left (show rankKid J = 1 from (mem_filter.mp h).2)]
    exact sheet_count ..
  intro J h
  have hp := (q.bottom h).1.size.le
  rw [cvOf,dite_eq_left hp,kidLoss,ite_eq_right (show rankKid J ≠ 1 from (mem_filter.mp h).2)]
  exact curve_count ..
theorem Terminals.alloc (q : Terminals N C p g w₀ Γ I₀ f (fun _ => ρ.t))
    (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h) (ht : Tuning c h)
    (hQ : ρ.Q = ∑ J ∈ I₀, kidPay E ρ.t J)
    (hx : middle < ρ.t → ρ.N = 0 ∨
      ρ.N*Census.scale+(∑ J ∈ I₀, kidLoss ρ.t J) ≤ ∑ J ∈ I₀, ((f J).card:ℚ)) :
    Allocation c E ρ (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f ρ.t) := by
  refine ⟨?_,?_,?_,fun _ => ((q.pay E).trans hQ.symm).le⟩
  · intro J h ha
    have hi : J ∈ I₀ := (mem_filter.mp h).1
    obtain ⟨hs,hl⟩ := q.top h
    have hm := q.high J hi
    obtain ⟨hj,hz⟩ := ss.sizes sd hs hl hm ha.le
    rw [shOf,dite_eq_left hs.size.le]
    exact hs.cartesian (ss.reading sd hs hl hm ha) hj hz (q.samples J hi) pk ht (q.sub J hi) sd.price sd.high ha
  · intro J h ha
    have hi : J ∈ I₀ := (mem_filter.mp h).1
    obtain ⟨hs,hl⟩ := q.bottom h
    rw [cvOf,dite_eq_left hs.size.le]
    exact ss.curve sd hs hl (q.high J hi) ha.le (q.samples J hi) pk ht (q.sub J hi)
  intro ha
  rcases hx ha with h₀|hb
  · rw [h₀]
    exact add_nonneg (sum_nonneg fun i _ => (shOf f i).samples)
      (sum_nonneg fun i _ => (cvOf f ρ.t i).samples)
  exact le_of_mul_le_mul_right (le_of_add_le_add_right (hb.trans q.counted)) Census.scale_pos
end Iris71.Geo
end
end

/- AtlasGather71 -/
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
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
def activeTime (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) :=
  if P = ⊥ then stopAt else max start (age N C P)
def isAxis (P : Ideal R) : Bool := decide (dim (jetIdeal P) = 3)
def ratedG (E : ℚ) (P : Ideal R) :=
  if P = ⊥ then 0 else baseLens.bill E (isAxis P) P
def ratedH (l : Pane) (E : ℚ) (P : Ideal R) :=
  if P = ⊥ then 0 else l.actual E (isAxis P) P
def directFee (E : ℚ) (P : Ideal R) :=
  allowance (ratedH firstPane E P) (ratedH secondPane E P)
def retained (n loss : ℚ) := max 0 ((n-loss)/Census.scale)
def entryAt (P : Ideal R) (E τ : ℚ) (Γ' : Finset K) (I₀ : Finset (Ideal R)) : Entry :=
  ⟨.base,τ,retained Γ'.card (directFee E P+∑ i ∈ I₀, kidLoss τ i),
    ∑ i ∈ I₀, kidPay E τ i,ratedG E P,ratedH firstPane E P,ratedH secondPane E P⟩
structure Gathering (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters) (g : Decoders) (w₀ : K)
    (Γ : Finset K) (P : Ideal R) (τ : ℚ) (Γ' : Finset K)
    (I₀ : Finset (Ideal R)) (f : Ideal R → Finset K) : Prop where
  regular : P ≠ ⊥ → Parent P (isAxis P)
  early : P ≠ ⊥ → Early N C P start (val p.gap) τ
  age_eq : τ = activeTime N C P
  high : τ ≤ stopAt
  ground : On g w₀ P Γ'
  sub : Γ' ⊆ Γ
  all : Terminals N C p g w₀ Γ I₀ f (fun _ => τ)
  through : ∀ i ∈ I₀, P ≤ i
  covers : middle < τ → (Γ'.card:ℚ) ≤ ∑ i ∈ I₀, ((f i).card:ℚ)
theorem Parent.axis_eq (hp : Parent P axis) : isAxis P = axis := by
  cases axis <;> simp [isAxis,hp.jets]
theorem Parent.not_bottom (hp : Parent P axis) : P ≠ ⊥ := by
  intro h
  have hx := hp.size
  rw [h,dim_zero_ideal,Fintype.card_fin] at hx
  contradiction
theorem Pane.half (l : Pane) (hs : 0 < E) (hp : Parent P axis) :
    baseLens.bill E axis P / 2 ≤ l.actual E axis P := by
  change multiplier axis E*degreeG P / 2 ≤ multiplier axis E * (degreeG P/2+l.I P/(4*l.β))
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (mult_pos hs _).le
  have hi : 0 ≤ l.I P := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good l.gu).cons jet_good) hp.size.le) (by norm_num)
  exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) l.β_pos).le)
theorem retained_le {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    retained x y * Census.scale ≤ x := by
  apply (le_div_iff₀ Census.scale_pos).mp
  exact max_le (div_nonneg hx Census.scale_pos.le)
    (div_le_div_of_nonneg_right (sub_le_self _ hy) Census.scale_pos.le)
theorem retained_pos {x y : ℚ} (h : retained x y ≠ 0) : retained x y * Census.scale+y ≤ x := by
  have he : 0 < retained x y := lt_of_le_of_ne (le_max_left _ _) (Ne.symm h)
  have hp : 0 < (x-y)/Census.scale := (lt_max_iff.mp he).resolve_left (lt_irrefl _)
  rw [retained,max_eq_right hp.le,div_mul_cancel₀ _ Census.scale_pos.ne',sub_add_cancel]
theorem retained_cover (x y : ℚ) : x ≤ retained x y * Census.scale+y :=
  sub_le_iff_le_add.mp ((div_le_iff₀ Census.scale_pos).mp (le_max_right _ _))
end Iris71.Geo
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGatherBase71 -/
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
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
namespace Gathering
variable (q : Gathering N C p g w₀ Γ P τ Γ' I₀ f)
include q
theorem low : start ≤ τ := by
  rw [q.age_eq,activeTime];split
  · exact start_lt.le.trans middle_lt.le
  exact le_max_left _ _
theorem reaches (hne : P ≠ ⊥) (ha : middle < τ) : τ ≤ age N C P := by
  have he := q.age_eq
  rw [activeTime,ite_eq_right hne] at he
  rcases max_choice start (age N C P) with hm|hm
  · exact (ha.not_ge ((he.trans hm).le.trans start_lt.le)).elim
  exact (he.trans hm).le
theorem side_nn (he : 0 < E) (l : Pane) : 0 ≤ ratedH l E P := by
  unfold ratedH;split
  · exact le_rfl
  next hn => exact l.actual_nn he (q.regular hn)
theorem side_half (he : 0 < E) (l : Pane) : ratedG E P/2 ≤ ratedH l E P := by
  unfold ratedG ratedH;split
  · norm_num
  next hn => exact l.half he (q.regular hn)
theorem fee_nn (he : 0 < E) : 0 ≤ directFee E P :=
  allowance_nn (q.side_nn he _) (q.side_nn he _)
theorem loss_nn : 0 ≤ ∑ i ∈ I₀, kidLoss τ i :=
  sum_nonneg fun i hi => q.all.loss_nn hi
theorem take_le (he : 0 < E) : (entryAt P E τ Γ' I₀).N*Census.scale ≤ Γ'.card :=
  retained_le (Nat.cast_nonneg _) (add_nonneg (q.fee_nn he) q.loss_nn)
theorem stated (he : 0 < E) : Stated N C E (val p.gap) P (isAxis P) (entryAt P E τ Γ' I₀) := by
  refine ⟨⟨q.low,q.high,le_max_left _ _,sum_nonneg (fun i hi => q.all.pay_nn he hi),?_,
    q.side_nn he firstPane,q.side_nn he secondPane⟩,?_,q.regular,q.early,?_,?_,?_,q.side_half he firstPane,
    fun hn => (hn rfl).elim,Or.inl rfl⟩
  · change 0 ≤ ratedG E P;unfold ratedG;split
    · exact le_rfl
    next hn => exact baseLens.nn he (q.regular hn)
  · intro hh;simp [entryAt,ratedG,ratedH,hh]
  · intro hh;exact ite_eq_right hh
  · intro hh;exact ite_eq_right hh
  intro hh;exact ite_eq_right hh
theorem active (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (ht : Tuning c h) :
    Allocation c E (entryAt P E τ Γ' I₀) (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ) := by
  refine Terminals.alloc (ρ:=entryAt P E τ Γ' I₀) q.all ss sd pk ht rfl ?_
  intro ha
  refine or_iff_not_imp_left.mpr fun h₀ => le_trans ?_ (q.covers ha)
  have hx := retained_pos h₀
  exact (add_le_add (le_refl _) (le_add_of_nonneg_left (q.fee_nn ss.scale.large))).trans hx
end Gathering
end Iris71.Geo
end
end

/- AtlasGatherHost71 -/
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
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
namespace Gathering
variable (q : Gathering N C p g w₀ Γ P τ Γ' I₀ f)
include q
theorem inside (ss : Survey N G C E p tab) (sd : Schedule p c E) (hne : P ≠ ⊥) :
    val c.s * (entryAt P E τ Γ' I₀).Q ≤ (entryAt P E τ Γ' I₀).H := by
  have hs := q.stated ss.scale.large
  have hn := hs.basic.charge
  obtain h₀|⟨i,hi⟩ := I₀.eq_empty_or_nonempty
  · rw [show (entryAt P E τ Γ' I₀).Q = 0 by simp [entryAt,h₀],mul_zero]
    exact hs.basic.height
  have ha := q.reaches hne (q.all.low i hi)
  have hu := q.regular hne
  have hh := firstPane.inside (z:=start) (r:=τ-start) (d₀:=rankKid) (M:=id) (U₀:=I₀)
    ss.weights ss.scale ss.recipe.gap.le Dual.gap_pos.le (sub_nonneg.mpr q.low)
    ss.left.clock hu (by linarith only [ha]) q.all.antichain q.all.child q.all.later q.through
  rw [hs.height hne]
  refine le_trans (mul_le_mul_of_nonneg_right sd.frame.side hn) ?_
  rw [mul_comm Dual.V,mul_comm]
  exact (le_div_iff₀ (mul_pos ss.scale.large Dual.V_pos)).mp hh
theorem charged (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (hne : P ≠ ⊥) : Charged c (entryAt P E τ Γ' I₀) := by
  have hs := q.stated ss.scale.large
  refine ⟨hs.basic,q.inside ss sd hne,hs.front,q.side_half ss.scale.large secondPane,?_⟩
  have hh := (q.take_le ss.scale.large).trans (Nat.cast_le.mpr (card_le_card q.sub))
  obtain ⟨_,_,_,_,_,_,_,_,hc,_⟩ := pk
  rw [← hc] at hh
  apply le_of_mul_le_mul_right _ Census.scale_pos
  exact hh.trans (by norm_num [Census.scale])
theorem host (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (ht : Tuning c h) (hne : P ≠ ⊥) (hg : Grades P (entryAt P E τ Γ' I₀)) :
    Host c E P (isAxis P) (entryAt P E τ Γ' I₀) g w₀ Γ Γ' h
      (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ) := by
  have hs := q.stated ss.scale.large
  refine ⟨q.regular hne,pk,ht,sd.frame,sd.price,sd.high,q.ground,q.sub,q.take_le ss.scale.large,
    q.charged ss sd pk hne,hs.degree hne,hs.height hne,hs.reverse hne,hg,q.active ss sd pk ht,?_⟩
  intro i h ha
  have hi : i ∈ I₀ := (mem_filter.mp h).1
  obtain ⟨hj,hl⟩ := q.all.top h
  refine ⟨i,f i,hj,ss.panel sd hj hl q.high ha (q.all.samples _ hi) pk ht (q.all.sub _ hi),
    dite_eq_left hj.size.le,q.through i hi,?_⟩
  intro r hr
  rw [hs.degree hne]
  have he : start+r ≤ age N C P := (by
    have he' : r ≤ τ-start := hr.2.2
    linarith only [he',q.reaches hne ha])
  exact ss.surfaceN_bound (q.regular hne) hj hr.2.1.le he hl.1 (q.through i hi)
end Gathering
end Iris71.Geo
end
end

/- AtlasGatherResult71 -/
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
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
namespace Gathering
variable (q : Gathering N C p g w₀ Γ P τ Γ' I₀ f)
include q
theorem certify (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (ht : Tuning c h) (hd : Designed p) (hc : Invoice p.G P (entryAt P E τ Γ' I₀).N)
    (hp : ParentPrices c D₁ E g w₀ Γ h) :
    ∃ ρ : Entry, Stated N C E (val p.gap) P (isAxis P) ρ ∧ Dual.Local c D₁ ρ ∧
    ρ.N = (entryAt P E τ Γ' I₀).N ∧ ρ.Q = (entryAt P E τ Γ' I₀).Q ∧ ρ.t = τ := by
  let ρ := entryAt P E τ Γ' I₀
  have hs : Stated N C E (val p.gap) P (isAxis P) ρ := q.stated ss.scale.large
  have h₀ : c.Plain ρ := (q.active ss sd pk ht).plain sd.frame
  by_cases he : P = ⊥
  · have hx : ρ.t = stopAt := q.age_eq.trans (ite_eq_left he)
    exact ⟨ρ,hs,.free hx rfl h₀,rfl,rfl,rfl⟩
  by_cases hu : ρ.N ≤ smallFront*ρ.H
  · refine ⟨ρ,hs,.small (.front rfl ?_) h₀,rfl,rfl,rfl⟩
    intro x _
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.basic.height)
  by_cases hv : ρ.N ≤ smallBack*ρ.J
  · exact ⟨ρ,hs,.small (.back rfl hv) h₀,rfl,rfl,rfl⟩
  have hr := And.intro (le_of_not_ge hu) (le_of_not_ge hv)
  have hg := hs.grades ss hd hc he hr
  have hh := q.host ss sd pk ht he hg
  have hn : ρ.N ≠ 0 := fun h => hu (h.trans_le (mul_nonneg (Dual.val_nn _) hs.basic.height))
  have ha : ρ.N*Census.scale+(directFee E P + ∑ i ∈ I₀, kidLoss τ i) ≤ Γ'.card := retained_pos hn
  have hy : debit ρ ≤ directFee E P := direct_limit hh.charged hg.H hg.J
  obtain ⟨fam,hfam,hy'⟩ := hp hh (le_trans (add_le_add le_rfl
    (hy.trans (le_add_of_nonneg_right q.loss_nn))) ha)
  exact ⟨reclass ρ fam,hs.changed he hr hfam,hy',rfl,rfl,rfl⟩
end Gathering
end Iris71.Geo
end
end

/- IrisAxis880 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data
open Certificate
def a880c : ℕ → ℕ := entry 3 0x249249249200000000000000022492492240000000
def a880G : ℕ → ℕ := entry 34 0x3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b6108503b56d4be178211f3003b3e3326080fa3a94a65dd5f7be9d41b59547d1d4a535b69d82666da760999d6f7526075bdd4981d6f752607c664c105f02b33bc7d1d4a535f19930417c664c10611f3003b8ceeb32ea1360fcc02ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a3678312b4d9e0c4adb2277ef8e3528c940842140ed60f17072f75625576a108503b5744fd8121d13f60483e3326080f8cc9820
def a880H : ℕ → ℕ := entry 34 0x1c42ba9e07525729a1e4ffeaf07d5a82de205d42c00858f9322226a86d12f550674c1c42ba9e07525729a1e4ffeaf07d5a82de205d42c01b49cd76c784e72db6242031446d14caa0c8137d27587b1f15ae26bf9d2369a53a8e5a00b0f06700a14749562d7ca2690965ca1cd2ee87b72080a62d3c9a1509619de9db1a526edb372080a62db1394d8d6f80aaead7c9762171865402fee5da7d9252df54138f55025853832df36ce0cb7cdb372c3d2e4c411c3ee29d602c007619a968bd5419d3089aa1b445a1a6184d1eaeecc16fd04eb053d5e330883b5daa69d98ba09e97b1449e4ecba3846abd4091fc8080d432
def a880J : ℕ → ℕ := entry 33 0x36a080cf9b504067cda82033e6d41019f36a080cf9b504067cda82033e6d41019f43396432219cb21910ce590c88672c864433964324224c848de83451fb227be62a3e5b75ac9f5b7a67177f91d8aea5e4bf37d4599f7b6e7d81f1b73ec0f904fe0f3d827f079ec13f83cf5f23a6ed31197ffeb89de7d5a4493bf8ba249dfc5d094a1f6699afe63548ccb91b4bb962fca5dcb17e52ee58bf29772c5f94edf9bd545dcb17e52ee58bf29772c5f94bb962fca5dcb17e543396432219cb2192c93f3a751ae503e885008ed4c25287d99d79890f108932123747827b6ba3c13db4f96dd6b27cb6eb59
def a880g : ℕ → ℕ := entry 30 0x8aa35a423989ad092ea8a4233c2ac09301914266de0b089ebbec0de37db09cd42e42850b0c0a613d2c2ad4a800938aa304f44f0d0c8773a021c818708c0677430217c106796dec266c32f0d73ddc825ff94809ec57e0281e97909431bb024e230f099fb30c28f51a009cff73c26c41190965229826a2f1f0a42364026564d3ccf2f2f80beae580acfa428485901d13708c384e0df6615e5d6e892647aa22288318f11df210378df6c22a464c0b5b40302406adf086c310029c7c4c0781643c21c8187076a0fd02ae538203f70578313dec2
def a880h : ℕ → ℕ := entry 29 0x8fdc4804c8e44028e133e1445a5c0aeb1b085e3ac4c2b92756776d32b0a2bc87856b477c2e361b618a46300af5493905f06586e5472c22f0b6a1a8df8688aeab685dd29762d117d316b7efa8905e7784dde8021ee57d5108682c099187b04a9ac181c4514510619ff887da824444eb201e16788103b99f07733a73e7bd1467fb102d3d346d4194888f8bafdfc05dda19533b2b5fa661c9593693ed6c7f1eeb3bb69958578db1c2df2ef612464e50f000f28683df78473b1601f8a27314a3bc0071d8f58811585e26bc509
def a880j : ℕ → ℕ := entry 29 0x8b09f404765e5824d5d1211ab1f20936e5c84d14a2c229474206f6e280c18d5b86382ce8333dda61a6e14b0b6171509eba3fc37f7056128454008c61370669411819efff0133cb260d7833604c197fc284669a163b9770a43f71051c2164268b2a4168fff90acf51088980640296681413570a60b2fe3c053aaa73368ed8405fa9660aeadfc8922507062fa66e2728a4115fc86b125c579c8917e3e78f6f360449035055821142d7748012087aa08f2bdf853a7700200870610e92fe076ca1a055e60040fe65d21ab6ec2
def a880Z : ℕ → ℕ := entry 28 0x6e82240717e9d0751b5807057e20752db307a871206defc902c485207d02190808a7808461580888fb00759af50fcbdfa09fca8806bb59206f9d3309975cd052922e07a81b80ab91ab079276607e8e8107feabd0762026075997707abd0508296ae07d249607b99e2077d21d07b3045082d5a307a3be7a35d620025ff79089e15e0e6ac590f7ecdd0f8de7411746981d2c1f11b3a3f3300c6e602c485206e73f80000000072dd9306b6b30085365e05fb8a506bb59205e8f1b088c480032912b09d00b3
def a880R : ℕ → ℕ := entry 36 0x2d8be05de2e27855352ee10d6502debc33a22ee4b49e02ff2211c42d6dd66391ce364bab306d0cfab3119ffa2a31d3413023299ee7692efa6d65843c441e64361fdbc112c9310ce82d5d1cf37350f4c38a2718b50822f7e3cf2b380c6ef4c2f3beee57304282d713083b4ece2ea61c6112e8be1a552f898dbaa3102b85852ffe5e9de2fb399f4a2efa37d252f9f8385d310e581512f70e6de8d996410341ac69f24a32e096abc41b466d1e4419ab04d443a94954483f0d1a15d316bd7d5a101aab3774534f051ce364bab2d88f89cb0000000002e02986912c83e1b7d317e28e012a0e0a94f2c9310ce829cd596c232236f48d1ead884a235a8838d4
def catalog880 : Catalog :=
  ⟨56,fun i =>
    let f := match a880c i with
      | 0 => Family.full
      | 1 => Family.weak
      | 2 => Family.front
      | 3 => Family.back
      | _ => Family.base
    ⟨f,a880G i,a880H i,a880J i,a880g i,a880h i,a880j i,a880Z i,a880R i,true⟩⟩
theorem catalog880_valid : catalog880.valid = true := by decide +kernel
end Iris71.Dual.Data
end
end

section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisAxis1080 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data
open Certificate
def a1080c : ℕ → ℕ := entry 3 0x112491249249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def a1080G : ℕ → ℕ := entry 34 0xb104ceaf2c4133abcb104ceaf2c4133abcb104ceaf2c4133abcce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda728b6819e46171e04718570df1461468f430851a3d0c1f87c708e7e1f1c239f721e86e7dc87a1b9f721e86e7d1b360b1f46cd82c76cd59331db3564cc7676b72add880548a75c9731a9bdee59096f7b96425bc93d0e86ece52321b9dec0a767d3314999df23d0560816e58d80ab3143602acc50d7f50a9225fd42a4897f50a922592fab6856364258058d9096016364258058826757d62099d5f58826757d461d19be5187466f944c2919d5130a467544c2919d4a35837ed28d60dfb4a35837ed277b85da49dee1769277b85da49dee1769277b85da49dee17692620fdba49883f6e90b8f023842e3c08e10b8f023842e3c08e10b8f023842e3c08e10a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e86108d9f1f742367c7dd08d9f1f742367c7dd08d9f1f73b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e635
def a1080H : ℕ → ℕ := entry 34 0x5c6517b0af9acf8391ac8d8a846b2362a0aa1ade9d1bf4a25aecd0ec3ef9edd932a63585e66e7dd6b838dc0f53c0a64953df8d6b7a146c522078539296c5e89438e630746b089d9146acb90850f71b2914e60809415024e0535217dfe89597ec0965375abe31685c3de956345f2194d296b7c58c7c15bd15693e8252b6cead5338b18a15a50de5a96896355a5234dba114bc276364939e4b016e0d6544612c10d1d8bc85fe8647b34f8db055129866a65c059c4a9bfd4310e123e8cb50659b31db6d508c38b04e95e221e1e5dce11d6a2e5ddcdc4b977737182b5076052d5ad9c42e328bd86142dfdc4566b3b496b6b1a83f2a89aa600aa26a980a170ccd41d6ea33bb4edfa978523813fbd48e04fef4a348845026e0c8e789b83239e26e0c8e78ae43514925bccbcd69dfa90e58b5325b69dbb41f95618e3dfdd1d505e9d226a8c5d6996a9c7c8553cc2da154f30b6625b990fd6676312145376e7710170482035acad144d6b2b4512afd4820a2fd4bf128bf52fc499c2e91ea670ba47a93345f890a2b1c5a6e06abaad57411817f1a1a5c1d455f4aad0138bd287b476295838f2ccc23f3cb3308fce34200dc3203cb9c0c80f2e702f19c75989d519aa1275466a84958c39f0246a6265c89e428e61f8f05f707a5967831e9659e0edbb249d0a28674a2e05fe66c573e6307b1a0f87dc45e8766935572567304e03f91a91cdd11fe41633bfa8f21f7e2f38a52f330d309fb6a31d87a980a469b742272915a4498c1a638224db93548554347d205c610907d8ed3cb1e6b08dcc79ac2373
def a1080J : ℕ → ℕ := entry 33 0x1633af608b19d7b0470a9aacc2c675ec11633af608b19d7b04677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8e2e3913e70bdb5863918480cec2a03410a44b77b18fc8a8e718a32bdddbef75298603a80b6913b837ab892ed7c53ea0b0901e7bb87c705c1f5da769ce2404119db6e607745352f71e6ff97b8f37fcb7a58fa79c7bf6bc2dd3bb67e67f95c5eb3d15d2b5829e65b8c0a1eecc6050f76635f3e60157fe95576d7cf98055955d67dac7f9a3a96fea487ab1fe68ea58a8926d2c544936962a249b4a35ae30951ad7184a8ab67be55148b496a2ad9ef94a5bae94252dd74a1296eba50abe506614a050c8ba5028645d57ca0cc29a00d46a4a050c8ba4d73541d26b9aa0e8613d7464309eba32184f5d190c27ae8c8613d7464309eba322d753a253a8301008566933645aea744a159a4cd916ba9d128566933645aea744a159a4cd90acd266c9c943c70425ca79327250f1c109729e4c84b94f26474efd4f9f2e7229ced861aaa8e9dfa9f3e5ce4539db0c35551d3bf53e7cb9c8a73b6186aaa3a77ea7cf973914e76c30d55474efd4f9f2e7229ced861aaa8e9dfa9f3b6186aa9f2e7229ced861aaa8e9dfa9f3b6186aa9d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a7615c94546f85b479d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3d1be16d1e7615c945
def a1080g : ℕ → ℕ := entry 30 0x30837e4f02d22e20620c56218a0ce84643c61b3083850c0d267e11cc5d8c480948451b649fbc7a5325621b31b1c94f1193287147ccb0a22712e534ef4c29966f08e2f04c221c6e61628e1bc4eaca1b141600ac202891e11f4308020127ae12aa8bd44a1d05c10a142785f54de113a90da8531b9e0078d2d544218e001351f26c4741e0915478afc1c56efb071036301c2ac1d069e4a881a6313309d4ac1418854d917d35a1c60e10041907ead862d8cc70a85cda416a78801844ff88641bfed05a45c4047e77d61906f39c14c9c260ca73df014b3ab718e3080c64173db07a49b442b9232810ded9bc3e46f300f9576f4604b7821902dc04640b701190470cc63b15371913f8641caa4ab091a0aa02e2ecd90e4f19c03aa5d8c1903a3503e784ee13b388dc4fc3123156fe1a85ec8c40203c1a2888fbe7d28779f8ca2d91332d2bb7e45560ab91598532c78922341e8af28ca4882b3102baf885345b6111b17220506afaa191466706ecfac01d2d20b486c5c2f22f0d878920b64b2827fff4a190ed8295a9ac8aff77422c025394c396dd4310b16a0c865fa732314248cf39b323577d1440f0443b1d2d26346b551e21e051ab4891543925d03300a4c4c552ce7aad4bb5dae233f36ab8deb27993b32257cf08e6be3d47a61cfddbdca3edfc9dd169aa78474a701d229e374494d7a3131c26664c7ad6993be1a50
def a1080h : ℕ → ℕ := entry 29 0x654966d8598d2989ca15ed4eafa5d18148a88f52b1622db5779b142942d81ea1a616b43ff0a3670883723d4c19b129a0334f52fea84ff795cb3c193dbf68240a914114d9f41a07f8e0c6b0360631b59c16060a317c2f6f05be27bc66578ba311376b179a3bf0d3636f06d8176835c90ef0b83ae30c9c44a06bdf37235036bf1bf44f385d56074318dcd6193aab50ccf73e06e3c72c53a73721cdae26184e91e8cd8ac4c682ef06326ce741636738879984086552d2c343e61910a9f2a8f4d16dc6880d9821ec7e51a7cb730b122144684fb7a3470bec21412291147e2d46f833403d705561ebf8568d4d97c4694e91434a748a1a554e60ec42a0c66f65aa47c769425ea82814871030a6f3c603e919b419be4a4a709c0253bc0de89fcb2083f5d5cf1fe881b10c34b26847915e41465d0a0d5b4c8e96d828b477a925b4b0e6aee90f8d7c438ccbee2ac558d543bad92ef6d155dc248dc202a48ca3b9a4912be5194d2e68a1ce7f479d18ca30560ed0f42aca886cc6641c4c381d35d38ce9c651a7b748c63c4da841d2868a8d5f096a6b02d743738c3f8ba9169a8421ca4ec0252b7627bffbca8f499e58c376f0022bc76f85ed38a46a99cd6f8aae4e36cb71df4d0b5e02a399eec5eeb12cadb539d65aad2a30014c32806a47b8a2508e8f3a8bdd2093c02c92a3269a4
def a1080j : ℕ → ℕ := entry 29 0x615aab780b5273e3e66fd818b60c38c925aa0c2b571e06981cc2382a5d901e7598873adae3d56d6529973ef12abea68c7a67fe58926fc392c4ea98652d6423957ca111314e182a4a289d8662457a2312101926a13ac4b7040386c84c85f9a289d548123c3808bee3e7450b6caa2dc72e9078f9c3091b59a4553437e277cfd81795a9d838c15641d0d38c0e1a3ea06a0b96034d99d027623da0c4784817dccee8da2d06464478c637a6e670a8a4e782d6286c647fc6a322380305a6cb18900cfe86446fa00a69bee0d196488297acdc6762e3c322325b07a889985751370439e1c4243aaf70f9d8448c0fa728746681434247ca19115de8c7ca2586483f320e5d530091f3c305c924f8395d0fe1d63ebc1912580082d16005d1b07227f8687167210f0bdfe408870155644a53bf2a5f0171466cf10b5167f8327993315a4c5f91d1fbe47a72370527381a1377b820af5920c46f363630683641a67c838de2e2788c7ffba46f2c2e23075c695fa47e4a91d99a50fc85031c916f97289518b07abde75bbdd5312ab0f9a5fb984c94668c7cbcf51359a45881e1bfe475003b840abc951e188f594a62f8497a2d2863472d82d04c511c393090d05457c862e84c3b5882ba43c5038f5bd7487f403154bc463b22e9e6e11de2902af1b274497cfbeae0eaae970a6b129e572ea
def a1080Z : ℕ → ℕ := entry 28 0xa35d620025ff7914a2ad514bbb2f15188ba28d75e202c48521838ef61b0fb07170f93219bea931c5eb9c1f58bdd220be7b252cb8926ffc1128f4b0b0000000072dd9312a7b69108ed8810e8caf06c4a570f1d4ce06bfff50fb6d130f991ba0dfff8e14104e9108d12f117db7b065b71c0de93541043be50eff3ab11ea03005f6e4305f23e005ed97e0592569058db070846a8d052922e140ebcb1463ada151280b14cdb5708dbc6f04c4955146e68f1511bac04bfef20f2215a1511b09046007b0aa6f46045b61914f37341510ba9066f2b1092b8a00e33d290d1b6430d1e8781444351150e3ea150e3ea150f93614fb479151ca6406086f307a98b609b84160c0bc7a0c57d9a150ee670d25c791095e5c10c9726120bf8813f2d221b230761cd479c22113ea2245fb92606e9611f801e122e04a196029519b660b22a0b640d9cfe2118693a0ee51cb10ecc8f151d02e1752541188fe1e1c5d52d1d6a36f1ebca4021ce36c2200eb922d05432508cb9250c8d7292a08d29497f02a2d2332a4124c2b9cf7a2d03157032912b188fe671696e671945b3b1cd9d001fd545922ad77625cd9f8276ef8e2bbc1be2ede8fc31d583232a0c8d3396a42356d80634ee3bb3aa2bcb3c041fc3d2a06f3db5b5b4059d1740626ff427b2d8
def a1080R : ℕ → ℕ := entry 36 0xd003c84541aa2ffa334d4aee1384d789c5904e21223276bad443fb1cbca572f5392e2fbe58345af245198cac915617328fc5a40b1f845ebb78dc4629a97a7766e3fdbce694d563da6bd2934a40000000002e09c64244993bd1eb4568dc9c5462055d332cb823afb4260df8d12ca8fab4f43a7bb7524368fdbeb3feee87064c3d68db345653a3cc474bc98c92b5bcc4fe3fbbde1eb44ce1b1b542200f9714822492b72a03df04229f3b13ad29e37d2b228a01def8288f5ced331611ce64271dde2b04c3a7f4f14cd769a8a4e16364b94d996b80c330f98b78259dabff34ceb246c94e14d06db258b85ff8426b291034e14be025240cea55837e86c42f23f9f365d4dddfca7d4e13013502b9df813633efdf4d2406289a053de67aad83dedbf09e4c9d6eaec4e0e8326e4e0e8326e4e10eb69a4dec2de044e288c2362a40b17b62f8a49f8b357226a2c3b63857653c1a75d2a4e0fb2a873dfe85f90457751a1f45e09fb6e4865008004c06a131a5852fb64a5af5edb9b62a2155dc62ebf0b9868065f5f9483dd01a448a7a280d557cda7995609b7318636a738103f0fbc7c0475d6f8bc41e78e33946286ea194e29336d8520b8d1f1542470d5a5a3e872085bda3367d5dd56a9ba6243ddda1628b2c7c163ac924d366b3d6eb466b8e14b46c164e2e86c3e2a6316d5cb34736d75ba1186f24ee60470d96def41eb0b15cd54247871c50c796f0055516d01e5afe1b4235f714d7fc637c2e27267ba77fa169de0fe446f4b2f3627311dccfd76849e399776c364217881b84807a8d8372f7a00e96ba8025c53588195b7d4582c43e28d8352f0c4685fc1f7bc8604b520488168c7d6
def catalog1080 : Catalog :=
  ⟨135,fun i =>
    let f := match a1080c i with
      | 0 => Family.full
      | 1 => Family.weak
      | 2 => Family.front
      | 3 => Family.back
      | _ => Family.base
    ⟨f,a1080G i,a1080H i,a1080J i,a1080g i,a1080h i,a1080j i,a1080Z i,a1080R i,false⟩⟩
theorem catalog1080_valid : catalog1080.valid = true := by decide +kernel
end Iris71.Dual.Data
end

/- IrisDualPlan1080_0 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data.Plan1080_0
open Certificate Certificate.Data
def atRow : ℕ → ℕ := entry 2 0xfffffeaaaaaaa555555555550000000000000000
def wl : ℕ → ℕ := entry 23 0x925bf4e687790db4f83d090
def wt : ℕ → ℕ := entry 23 0xaa0b4124b7e9cd0ef21b69f
def wG : ℕ → ℕ := entry 34 0x9305fc4edbc7c883d53dd6ec44f77dd501
def wH : ℕ → ℕ := entry 33 0xf8fe97f6598a1781209042586b61300ac
def wg : ℕ → ℕ := entry 34 0xa470b9639dc4a1e315723f39a8f77dd501
def wh : ℕ → ℕ := entry 34 0x8746f728978cac5a2430c4cca0b85390e1
def wC : ℕ → ℕ := entry 35 0xd4fb286d920892022d83961fee1e3cc0e87
def wo : ℕ → ℕ := entry 5 0xde1e0
def wm : ℕ → ℕ := entry 4 0x139f
def ag : ℕ → ℕ := entry 36 0xd4fb286d890449011629f91e191166961d5660e587fb8150e4081d14ef7c4a014c1d01d2147c1df6f140d20676134feb7b311e583c800e7e1df513c7981d0e0f7bea5850f2aecbf30ed9c1db20e83382470e20b89350da8018780d06254420c115eae80a54fd8f70616511730356a1b13019aaca0c00a4ba22d0035aa1de
def av : ℕ → ℕ := entry 32 0x9c0a207c000000004579f0c032ee3b0600000000316338b8313f9d4f310a91e430b9308730367bec2f546b382d973222291bd96c000000002a76866a2a091c00299a53b42922ee6228995d6727ee3ed42704335f259774e322db42191b06ab5014694c7a0ec975960a707ec507b5f9b0
def ay : ℕ → ℕ := entry 49 0xe4c5384e67ce80000000000000f36deefe57004b718b764250000000000000064130acf6380322ddeb0f7a019325c0252700caeae797f38066938dec0d40345036843dc01b49aa6f1f000f71ab555d20000000000000016eb246a5ba00b74c1330b7005b9f1215ad002dcb91cec78016e35f0836600b700e1a389005b6cb923da802da46a035c8016893e5ca32005b6aa701eb0013cb54febd0003688e64de800070756120c0000a8249ee1
def plan : Plan :=
  ⟨⟨4, fun i => ⟨wl i,wt i,wG i,wH i,wg i,wh i,wC i⟩⟩, atRow,
    fun i => ⟨wm i, fun j =>
      let k := wo i + j
      ⟨ag k,av k,ay k⟩⟩,
    ⟨383363231, ⟨0,0⟩, ⟨598118708,2888009858⟩, ⟨0,396196035⟩, ⟨118385125,877291⟩⟩⟩
theorem checked : plan.check (bin1080 2).upper second params1080 catalog1080 = true := by decide +kernel
theorem bound0 : Bound second params1080 catalog1080 (bin1080 0) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
theorem bound1 : Bound second params1080 catalog1080 (bin1080 1) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
theorem bound2 : Bound second params1080 catalog1080 (bin1080 2) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
end Iris71.Dual.Data.Plan1080_0
end

/- AtlasTotal71 -/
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
open Iris71.Certificate.Data Iris71.Dual.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
def Accounted (N : Net Ω (Fin 5)) (C : ℕ) (E : ℚ) (p : Parameters) (tab : Layers (val p.mass))
    (c : Phase) (D₁ : Catalog) (Γ : Finset K) (loss : ℚ) : Prop :=
  ∃ (κ : Type) (U : Finset κ) (M : κ → Ideal R) (ax : κ → Bool) (u : κ → Entry) (x : ℚ),
    Board N C E (val p.gap) U M ax u ∧
    Lens.Invoices p.G U M (fun i => (u i).N) ∧
    (∀ i ∈ U, Dual.Local c D₁ (u i)) ∧ (∑ i ∈ U, (u i).Q) ≤ x ∧
    firstPane.FixedPressure N C tab (val 250000) (val p.gap) (val 205000) x ∧
    (Γ.card:ℚ) ≤ (∑ i ∈ U, (u i).N)*Census.scale + loss
def FirstRange : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 980 ≤ h) (hi : h ≤ 5433), h ≤ 1514 →
    Accounted ((scale_first lo hi).net g w Γ) (3*h*1000) Dual.E₁ params880 d.first
      Dual.first catalog880 Γ (890826954/100000000*Census.scale)
def SecondRange : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 1515 ≤ h) (hi : h ≤ 5433),
    Accounted ((scale_second lo hi).net g w Γ) (3*h*27) Dual.E₂ params1080 (d.second lo)
      Dual.second catalog1080 Γ (3500/100*Census.scale)
end Iris71.Geo
end
end

set_option autoImplicit false
/- AtlasFifthTotal71 -/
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
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}

/-- Use the common ratio b / a.  The local ceiling z may be different
    at each prime, provided that its height is nonnegative. -/
theorem Balance.commonDrop (ha : b₀ < a) (hb : x₀ ≤ b₀) (hz : 0 ≤ x₀)
    (hq : ∀ j < 5, l ≤ j → j < 4 → y (j+1) ≤ b₀) :
    Balance 5 a x₀ y l (dropScale (b₀/a)) (dropScale (b₀/a)) := by
  have h₀ := hz.trans hb
  have hp := h₀.trans_lt ha
  refine ⟨hb.trans_lt ha,?_,fun _ _ _ _ => le_rfl⟩
  intro j hj hl
  rcases (show j ≤ 4 by omega).eq_or_lt with hh|hh
  · subst j
    simp [dropScale]
  rw [dropScale,dropScale,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg h₀ hp.le) _)
  have h₁ := (min_le_right a _).trans (hq j hj hl hh)
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_one hp).mpr ha.le) hz
  rw [mul_sub,div_mul_cancel₀ _ hp.ne']
  linarith only [h₁,h₂]

theorem Focus.sharedFifth (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) (z i) (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → z i ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : ∀ i ∈ U, 0 ≤ z i ∧ z i ≤ b₀) (hb : 0 ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hg : ∀ a > b₀, ∀ i ∈ U, a*ℓ i ≤ rise a (z i) (y₀ i a) (q i) (k i) 5) :
    (μ-b₀) * ∑ i ∈ U, ℓ i ≤ 1673/10000 * max 0 (1-b₀*∑ i ∈ U, ℓ i) := by
  apply fifth_integral (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
  intro i hi h₀ v hv hw hr
  obtain ⟨t,d,ht,he,hs⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hp := hb.trans_lt h₀
  have hu := div_nonneg hb hp.le
  have hl := (div_le_one hp).mpr h₀.le
  have hx := h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j => y₀ j (rows.level i))
    ht hs.stage he hn (by rw [hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
    (fun j hj => Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
  have ht' := sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
  have hc := (mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
    (hs.leak hu hl hv hw hr.le)
  rw [← mul_sum,← mul_assoc] at hc
  have heq : (1-b₀/rows.level i*v)*rows.level i = rows.level i-b₀*v := by
    rw [sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ hp.ne']
  rw [heq] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
  linarith only [hc]
end Atlas71.Multi
end
end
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
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R

variable {U : Finset (Ideal R)} {ω : Ideal R → ℚ}

/-- A point pays for the full interval above zero.  The curve starts at
    lastAt; half its available interval suffices to pay its error term. -/
def jointShare (E : ℚ) (P : Ideal R) (d : ℕ) (x : ℚ) :=
  (if d = 0 then 1 else 1/2 : ℚ) * (fiveCost 2 E P d * width5 d x)

theorem joint_nonneg (he : 0 < E) (ht : middle ≤ τ) : 0 ≤ jointShare E P d τ := by
  have hh := mul_nonneg (fiveCost_nn (b₁:=2) (P:=P) (d:=d) he) (width5_pos ht d).le
  unfold jointShare
  split <;> exact mul_nonneg (by norm_num) hh

theorem joint_le (he : 0 < E) (hd : d ≤ 1) (ht : middle ≤ τ) (hu : τ ≤ minCut)
    (ha : minCut < a) : a*jointShare E P d τ ≤
      rise a (markAt d) (stair τ a) (fiveCost 2 E P d) d 5 := by
  rw [← stair_eq (by omega) hu ha, jointShare, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (fiveCost_nn he) (width5_pos ht _).le)
  have hx : 2*lastAt ≤ minCut := by
    norm_num [lastAt,minCut,start,Dual.val,Dual.unit,Certificate.rat]
  interval_cases d <;> simp [markAt] <;> linarith

theorem Survey.common (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : ∀ i ∈ U, ∀ j ∈ U, i ≤ j → i = j)
    (hd : ∀ i ∈ U, dim i ≤ 1)
    (hl : ∀ i ∈ U, Late N C i (dim i) (ω i))
    (hp : ∀ i ∈ U, TwoLight i) :
    (∑ i ∈ U, jointShare E i (dim i) (ω i)) ≤ 2297/1000 := by
  have hh (i) (hi : i ∈ U) := joint_nonneg (E:=E) (P:=i) (d:=dim i)
    ss.scale.large (hl i hi).lower
  have hk := ss.five.sharedFifth (L:=id) (U:=U) (b₀:=minCut) (z:=fun i => markAt (dim i))
    (q:=fun i => fiveCost 2 E i (dim i)) (k:=dim) (y₀:=fun i => stair (ω i))
    (ℓ:=fun i => jointShare E i (dim i) (ω i)) hn
    (fun a _ i hi => (hl i hi).site ss.scale (by have := hd i hi; omega)
      ((hl i hi).both ss.weights (by have := hd i hi; omega) (hp i hi)) a)
    (fun _ ha i hi => reach ((hd i hi).trans (by decide)) (hl i hi).lower ha)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ i hi j _ _ => under (hl i hi).upper j)
    (fun i hi => by
      refine ⟨?_,mark_le ((hd i hi).trans (by decide))⟩
      rcases (hd i hi).eq_or_lt with h|h
      · rw [h]; exact lastAt_pos.le
      rw [show dim i = 0 by omega];exact le_rfl)
    minCut_pos.le hh
    (fun _ ha i hi => joint_le ss.scale.large (hd i hi) (hl i hi).lower (hl i hi).upper ha)
  have hu := (mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl minCut))
    (sum_nonneg hh)).trans hk
  rcases max_choice (0:ℚ) (1-minCut*∑ i ∈ U, jointShare E i (dim i) (ω i)) with h|h <;>
    rw [h] at hu <;> norm_num [minCut,start,Dual.val,Dual.unit,Certificate.rat] at hu <;>
    linarith only [hu]

def jointPrice : ℚ := 251140095/100000000*Census.scale
theorem joint_point (ss : Survey N G C E p tab) (sd : Schedule p c E) (hP : P.IsPrime) :
    1 ≤ jointPrice * jointShare E P 0 middle := by
  have hh : 1 ≤ area5 P 0 := by simpa [area5] using wide_ge hP
  have hn := house_pos
  have he := ss.scale.large
  have hp : 0 < jointPrice := by norm_num [jointPrice,Census.scale]
  have hd : 0 < width5 0 middle := width5_pos le_rfl 0
  rw [jointShare,ite_eq_left rfl,one_mul,fiveCost,div_mul_eq_mul_div,← mul_div_assoc,
    le_div_iff₀ (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le sd.high _) hn.le) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hd.le) hp.le)
  norm_num [width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
    lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]

theorem joint_line (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hP : dim P = 1) (ht : middle ≤ τ) :
    curveLoss P τ ≤ jointPrice * jointShare E P 1 τ := by
  apply (curve_debit hP ht).trans
  have hn := house_pos
  have he := ss.scale.large
  rw [jointShare,ite_eq_right (by decide : ¬(1:ℕ)=0),fiveCost,div_mul_eq_mul_div (area5 P 1),
    ← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm,
    ← mul_assoc jointPrice]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (area5_nn _ _) (width5_pos ht _).le)
  have hh := last_lt.trans (start_lt.trans (middle_lt.trans stop_lt))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ he.le sd.high _) hn.le) (div_nonneg (by norm_num) (sub_pos.mpr hh).le))
  norm_num [house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
    lastAt,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]
end Iris71.Geo
end
end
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
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
def curveBill (I : Finset (Ideal R)) (t : Ideal R → ℚ) :=
  ∑ J ∈ curvePart I, curveLoss J (t J)

theorem Terminals.split_loss (q : Terminals N C p g w₀ Γ I₀ f t₀)
    (ss : Survey N G C E p tab) (sd : Schedule p c E) :
    (∑ i ∈ I₀, kidLoss (t₀ i) i) ≤ 3/1000*Census.scale + curveBill I₀ t₀ := by
  have hs := ss.surface_total (U₀:=sheetPart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
    (fun i hi => (q.top hi).1) (fun i hi => (q.top hi).2)
    (fun i hi => (q.low i (mem_filter.mp hi).1).le) (fun i hi => q.high i (mem_filter.mp hi).1)
  rw [show (∑ i ∈ I₀, kidLoss (t₀ i) i) =
    (∑ i ∈ sheetPart I₀, surfaceLoss i) + ∑ i ∈ curvePart I₀, curveLoss i (t₀ i) by
      simp only [sheetPart,curvePart,kidLoss,Finset.sum_filter,←sum_add_distrib]
      exact sum_congr rfl (by intro i _;by_cases hi : rankKid i = 1 <;> simp [hi])]
  exact add_le_add hs le_rfl
end Iris71.Geo
end
end
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Iris71 Finset
variable {a b m q x y d v μ : ℚ} {rows : Layers μ}

/-- A supporting line for the cost of a family with two starting times. -/
theorem rising_tangent (hb : 0 ≤ b) (hm : b < m) (ha : b < a) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 1-b*y > 0) (hd : 0 ≤ d)
    (hx' : a*x = a*y + (b*q/m)*(a-m))
    (hd' : d*(1-b*y) = (m-b)*b*q/m^2)
    (hv : v ≤ 1) (h : (a-b*v)*x ≤ 1-v) :
    (a-b)*(y+d) - (m-b)*d ≤ (1-v)*(1-b*y) := by
  have hp := hb.trans_lt ha
  have hn := hb.trans_lt hm
  have ht : (a-b)*x ≤ (1-v)*(1-b*x) := by linarith only [h]
  -- The residual denominator is positive.
  have hr : 0 < 1-b*x := by
    by_contra! hu
    have h₁ := ht.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) hu)
    have h₂ := nonpos_of_mul_nonpos_right h₁ (sub_pos.mpr ha)
    rw [le_antisymm h₂ hx] at hu
    norm_num at hu
  have hw : (1-b*x)*d*(a-m) ≤ (a-b)*(x-y) := by
    have he : a*((a-b)*(x-y)-(1-b*x)*d*(a-m)) =
        ((b^2*q/m^2)+(b^2*q/m)*d)*(a-m)^2 := by
      have he' : a*(x-y) = b*q/m*(a-m) := by linarith only [hx']
      calc
        _ = ((a-b)+b*d*(a-m))*(a*(x-y)) - a*(d*(1-b*y))*(a-m) := by ring
        _ = _ := by rw [he',hd']; field_simp;ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ (show 0 ≤
       ((b^2*q/m^2)+(b^2*q/m)*d)*(a-m)^2 by positivity)) hp)
  apply le_of_mul_le_mul_left _ hr
  linarith only [hw,mul_le_mul_of_nonneg_left ht hy.le]

theorem mixed_integral (hb : 0 ≤ b) (hm : b < m) (hu : m < μ)
    (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h : ∀ i < rows.n, b < rows.level i → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v^5 < rows.R i →
      (1-b/rows.level i*v)*(rows.level i*x+(rows.level i-b)*q) ≤ 1-v) :
    (m-b+1673/10000*b)*(x+((m-b)/m)*q) ≤ 1673/10000 := by
  have hp := hb.trans_lt hm
  let y := x+((m-b)/m)*q
  have hn : 0 ≤ y := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr hm.le) hp.le) hq)
  have hh : ∃ i < rows.n, 0 < rows.R i ∧ m < rows.level i := by
    by_contra! hs
    have he : ∀ j < 1, rows.Width (strip 1 j) m := by
      intro j hj
      have he' : j = 0 := by omega
      exact ⟨hp.le,fun i hi hr => hs i hi (by simpa [he',strip] using hr)⟩
    exact hu.not_ge (by simpa using rows.integrate (by decide : 0 < 1) he)
  obtain ⟨i,hi,hv,ha⟩ := hh
  have hy : 0 < 1-b*y := by
    have he := h i hi (hm.trans ha) 0 le_rfl (by norm_num) (by simpa using hv)
    simp only [mul_zero,sub_zero,one_mul] at he
    have h₀ : m*y ≤ 1 := by
      have h₁ : m*y = m*x+(m-b)*q := by unfold y;field_simp
      rw [h₁]
      linarith only [he,mul_le_mul_of_nonneg_right ha.le hx,
        mul_le_mul_of_nonneg_right ha.le hq]
    by_cases h' : y = 0
    · simp [h']
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hm (lt_of_le_of_ne hn (Ne.symm h'))).trans_le h₀)
  let d := (m-b)*b*q/m^2/(1-b*y)
  have hd : 0 ≤ d := by unfold d; have := sub_pos.mpr hm; positivity
  by_cases hz : y+d = 0
  · change _ * y ≤ _
    rw [show y = 0 by linarith only [hz,hn,hd]]
    norm_num
  have hs := lt_of_le_of_ne (add_nonneg hn hd) (Ne.symm hz)
  let z := b + (m-b)*d/(y+d)
  have hl : b ≤ z := le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hd) hs.le)
  have he (a : ℚ) : (a-z)*(y+d) = (a-b)*(y+d)-(m-b)*d := by
    unfold z
    rw [sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ hs.ne']
  have ht : (μ-z)*(y+d) ≤ 1673/10000*(1-b*y) := by
    apply fifth_integral (rows:=rows) (hb.trans hl) hs.le hy.le
    intro j hj h₀ v hv hw hr
    rw [he]
    let a := rows.level j
    have ha : b < a := hl.trans_lt h₀
    have h₁ := hb.trans_lt ha
    let u := x+((a-b)/a)*q
    have hu' : 0 ≤ u := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) h₁.le) hq)
    refine rising_tangent hb hm ha hq hu' hy hd ?_ (div_mul_cancel₀ _ hy.ne') hw ?_
    · unfold u y;field_simp;ring
    have hw' : (a-b*v)*u = (1-b/a*v)*(a*x+(a-b)*q) := by unfold u;field_simp
    rw [hw']
    exact h j hj ha v hv hw hr
  rw [he] at ht
  change _ * y ≤ _
  linarith only [ht,mul_le_mul_of_nonneg_right hu.le hs.le]
end Atlas71.Multi
end
end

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
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}

theorem Focus.blended {m₀ : ℚ} (L₁ : ι → ℚ) (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) (z i) (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → z i ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : ∀ i ∈ U, 0 ≤ z i ∧ z i ≤ b₀) (hb : 0 ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hp : ∀ i ∈ U, 0 ≤ L₁ i) (hm : b₀ < m₀) (hu : m₀ < μ)
    (hg : ∀ a > b₀, ∀ i ∈ U, a*ℓ i+(a-b₀)*L₁ i ≤ rise a (z i) (y₀ i a) (q i) (k i) 5) :
    (m₀-b₀+1673/10000*b₀)*((∑ i ∈ U, ℓ i)+((m₀-b₀)/m₀)*∑ i ∈ U, L₁ i) ≤ 1673/10000 := by
  apply mixed_integral (rows:=rows) hb hm hu (sum_nonneg ho) (sum_nonneg hp)
  intro i hi h₀ v hv hw hr
  obtain ⟨t,d,ht,he,hs⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hp := hb.trans_lt h₀
  have hu := div_nonneg hb hp.le
  have hl := (div_le_one hp).mpr h₀.le
  have hx := h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j => y₀ j (rows.level i))
    ht hs.stage he hn (by rw [hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
    (fun j hj => Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
  have ht' := sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
  have hc := (mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
    (hs.leak hu hl hv hw hr.le)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hc
  exact hc
end Atlas71.Multi
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Iris71 Finset
variable {a b m q x y d v μ : ℚ} {rows : Layers μ}

theorem offset_integral {s : ℚ} (hs₀ : 0 ≤ s) (hb : 0 ≤ b) (hm : b < m) (hu : m < μ-s)
    (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h : ∀ i < rows.n, b < (rows.level i-s) → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v^5 < rows.R i →
      (1-b/(rows.level i-s)*v)*((rows.level i-s)*x+((rows.level i-s)-b)*q) ≤ 1-v) :
    (m-b+1673/10000*b)*(x+((m-b)/m)*q) ≤ 1673/10000 := by
  have hp := hb.trans_lt hm
  let y := x+((m-b)/m)*q
  have hn : 0 ≤ y := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr hm.le) hp.le) hq)
  have hh : ∃ i < rows.n, 0 < rows.R i ∧ m < (rows.level i-s) := by
    by_contra! hs
    have he : ∀ j < 1, rows.Width (strip 1 j) (m+s) := by
      intro j hj
      have he' : j = 0 := by omega
      exact ⟨add_nonneg hp.le hs₀,fun i hi hr => sub_le_iff_le_add.mp (hs i hi (by simpa [he',strip] using hr))⟩
    exact hu.not_ge (sub_le_iff_le_add.mpr (by simpa using rows.integrate (by decide : 0 < 1) he))
  obtain ⟨i,hi,hv,ha⟩ := hh
  have hy : 0 < 1-b*y := by
    have he := h i hi (hm.trans ha) 0 le_rfl (by norm_num) (by simpa using hv)
    simp only [mul_zero,sub_zero,one_mul] at he
    have h₀ : m*y ≤ 1 := by
      have h₁ : m*y = m*x+(m-b)*q := by unfold y;field_simp
      rw [h₁]
      linarith only [he,mul_le_mul_of_nonneg_right ha.le hx,
        mul_le_mul_of_nonneg_right ha.le hq]
    by_cases h' : y = 0
    · simp [h']
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hm (lt_of_le_of_ne hn (Ne.symm h'))).trans_le h₀)
  let d := (m-b)*b*q/m^2/(1-b*y)
  have hd : 0 ≤ d := by unfold d; have := sub_pos.mpr hm; positivity
  by_cases hz : y+d = 0
  · change _ * y ≤ _
    rw [show y = 0 by linarith only [hz,hn,hd]]
    norm_num
  have hs := lt_of_le_of_ne (add_nonneg hn hd) (Ne.symm hz)
  let z := b + (m-b)*d/(y+d)
  have hl : b ≤ z := le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hd) hs.le)
  have he (a : ℚ) : (a-z)*(y+d) = (a-b)*(y+d)-(m-b)*d := by
    unfold z
    rw [sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ hs.ne']
  have ht : (μ-s-z)*(y+d) ≤ 1673/10000*(1-b*y) := by
    rw [sub_sub]
    apply fifth_integral (rows:=rows) (add_nonneg hs₀ (hb.trans hl)) hs.le hy.le
    intro j hj h₀ v hv hw hr
    rw [←sub_sub,he]
    let a := (rows.level j-s)
    have ha : b < a := hl.trans_lt (by unfold a;linarith only [h₀])
    have h₁ := hb.trans_lt ha
    let u := x+((a-b)/a)*q
    have hu' : 0 ≤ u := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) h₁.le) hq)
    refine rising_tangent hb hm ha hq hu' hy hd ?_ (div_mul_cancel₀ _ hy.ne') hw ?_
    · unfold u y;field_simp;ring
    have hw' : (a-b*v)*u = (1-b/a*v)*(a*x+(a-b)*q) := by unfold u;field_simp
    rw [hw']
    exact h j hj ha v hv hw hr
  rw [he] at ht
  change _ * y ≤ _
  linarith only [ht,mul_le_mul_of_nonneg_right hu.le hs.le]
end Atlas71.Multi
end
end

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
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}


theorem Focus.offset {m₀ : ℚ} (L₁ : ι → ℚ) (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) (z i) (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → z i ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : ∀ i ∈ U, z i = x₀ ∨ (z i = b₀ ∧ k i = 4))
    (hb : 0 ≤ x₀) (hs : x₀ ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hp : ∀ i ∈ U, 0 ≤ L₁ i) (hm : b₀ < m₀) (hu : m₀ < μ)
    (hg : ∀ a > b₀, ∀ i ∈ U, (a-x₀)*ℓ i+(a-b₀)*L₁ i ≤ rise a (z i) (y₀ i a) (q i) (k i) 5) :
    (m₀-b₀+1673/10000*(b₀-x₀))*((∑ i ∈ U, ℓ i)+((m₀-b₀)/(m₀-x₀))*∑ i ∈ U, L₁ i) ≤ 1673/10000 := by
  have hh' := offset_integral (rows:=rows) hb (sub_nonneg.mpr hs)
    (show b₀-x₀ < m₀-x₀ by linarith) (show m₀-x₀ < μ-x₀ by linarith) (sum_nonneg ho) (sum_nonneg hp)
  rw [sub_sub_sub_cancel_right] at hh'
  apply hh'
  intro i hi ht₀ v hv hw hr
  have h₀ : b₀ < rows.level i := by linarith only [ht₀]
  obtain ⟨t,d,ht,he,hw'⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hn' := sub_pos.mpr (hs.trans_lt h₀)
  have hu' := div_nonneg (sub_nonneg.mpr hs) hn'.le
  have hl := (div_le_one hn').mpr (sub_le_sub h₀.le (le_refl x₀))
  have hx := h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j => y₀ j (rows.level i))
    ht hw'.stage he hn (by rw [hw'.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu')
    (by
      intro j hj
      rcases ha j hj with h|⟨h,he⟩
      · rw [h]
        exact Balance.drop (hs.trans_lt h₀) hs (hq _ h₀ j hj)
      rw [h,he]
      refine ⟨h₀,?_,fun _ _ _ _ => le_rfl⟩
      intro l hl hl'
      rw [show l = 4 by omega]
      simp [dropScale])
  have ht' := sub_nonneg.mpr ((mul_le_of_le_one_right hu' hw).trans hl)
  have hc := (mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
    (hw'.leak hu' hl hv hw hr.le)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hc
  rw [sub_sub_sub_cancel_right]
  exact hc
end Atlas71.Multi
end
end
end

section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialSmall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def tinyFee : ℕ → ℕ → ℕ
  | 2,2 => 19
  | 3,2 => 57
  | 3,3 => 40
  | 4,3 => 168
  | 4,4 => 172
  | 5,3 => 6515
  | 5,4 => 3275
  | _,_ => 0
def TinyPrice : Prop :=
  ∀ {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {H : Raw}
    {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ}
    {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
    {k : ℕ},
    Host c E P true z g s t Γ h I D sh cv →
    ((c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂)) →
    dim (planeIdeal P) = 3 → PlaneLaw P F 1 → InGraph P F H →
    1 ≤ planeA F → 1 ≤ planeB F → planeA F ≤ 11000 → planeB F ≤ 2000 →
    k ∈ ([1,2,3,4,6,10,16,26,44,70] : List ℕ) →
    planeA F ≤ 500*k → planeB F ≤ 20*k →
    0 < tinyFee (planeX F) (planeY F) →
    Γ.card ≤ tinyFee (planeX F) (planeY F)*k^2*10^12
end Iris71.Geo.Radial
end
end

/- IrisAxisVote -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
def family (x y b : ℕ) : Family :=
  if y ≥ 2 ∨ x ≥ 6 then .full
  else if x = 5 then .weak
  else if b ≥ 6 then .front else .base
def floorG (E : ℚ) (x y : ℕ) := E * Plane.fee θ x y
def floorH (E : ℚ) (x y b : ℕ) :=
  floorG E x y/2 + E * Plane.a θ * b/(2*Dual.B)
def floorJ (E : ℚ) (x y a : ℕ) :=
  floorG E x y/2 + E * Plane.a θ * a/(2*Dual.A)
structure Vote (row : Axis) (E : ℚ) (x y a b : ℕ) (N : ℚ) : Prop where
  cls : row.family = family x y b
  G : val row.G ≤ floorG E x y
  H : val row.H ≤ floorH E x y b
  J : val row.J ≤ floorJ E x y a
  g : val row.g*N ≤ floorG E x y
  h : val row.h*N ≤ floorH E x y b
  j : val row.j*N ≤ floorJ E x y a
  paid : row.z = 0 ∨ (Plane.fee θ x y / θ + 1 ≤ row.tick ∧ val row.z*N ≤ Dual.B*Plane.fee θ x y)
def Voting (D₁ : Catalog) (E : ℚ) (lo hi : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K}
    {t Γ : Finset K} {h : ℕ} {N : ℚ},
    Packet g s t h → lo ≤ h → h ≤ hi → Γ ⊆ t → On g s P Γ →
    PlaneLaw P F 1 → InGraph P F H → TwoLight P →
    1 ≤ planeY F → (planeY F ≤ 2 → 4 ≤ planeX F) →
    1 ≤ planeA F → 1 ≤ planeB F → planeA F ≤ 11000 → planeB F ≤ 2000 →
    0 ≤ N → N ≤ 251 → N*Census.scale ≤ Γ.card →
    (planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 342500*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ 402820*(2130706433*planeB F+30100)) →
    ∃ i < D₁.size, Vote (D₁.item i) E (planeX F) (planeY F) (planeA F) (planeB F) N
def FirstVote := Voting Dual.Data.catalog880 E₁ 980 1514
def SecondVote := Voting Dual.Data.catalog1080 E₂ 1515 5433
end Radial
end Iris71.Geo
end
end

/- IrisAxisTicket -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
structure Ticket where
  x : ℕ
  y : ℕ
  al : ℕ
  ah : ℕ
  bl : ℕ
  bh : ℕ
  rate : ℕ
def Ticket.Valid (r : Ticket) (lo hi : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K}
    {t Γ : Finset K} {h : ℕ} {N : ℚ},
    Packet g s t h → lo ≤ h → h ≤ hi → Γ ⊆ t → On g s P Γ →
    PlaneLaw P F 1 → InGraph P F H → TwoLight P →
    planeX F = r.x → planeY F = r.y →
    r.al ≤ planeA F → planeA F ≤ r.ah → r.bl ≤ planeB F → planeB F ≤ r.bh →
    0 ≤ N → N ≤ 251 → N*Census.scale ≤ Γ.card →
    (planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 342500*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ 402820*(2130706433*planeB F+30100)) →
    N ≤ val r.rate
structure Book where
  size : ℕ
  row : ℕ → Ticket
def Book.Valid (b : Book) (lo hi : ℕ) : Prop := ∀ i < b.size, (b.row i).Valid lo hi
end Radial
end Iris71.Geo
end
end

/- AtlasVoteLink71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def firstColumn (y : ℕ) : ℕ := if y ≤ 2 then 4 else y
structure Site (x y a k : ℕ) : Prop where
  x0 : firstColumn y ≤ x
  x1 : x+2*y ≤ 18
  y0 : 1 ≤ y
  y1 : y ≤ 5
  a0 : 1 ≤ a
  a1 : a ≤ 11000
  k0 : 1 ≤ k
  k1 : k ≤ 2000
def Ticket.nextTo (u v : Ticket) : Bool :=
  decide ((u.y = v.y ∧ u.x = v.x ∧ u.al = v.al ∧ u.ah = v.ah ∧ v.bl = u.bh+1) ∨
    (u.bh = 2000 ∧ v.bl = 1 ∧
      ((u.y = v.y ∧ u.x = v.x ∧ v.al = u.ah+1) ∨
       (u.ah = 11000 ∧ v.al = 1 ∧
         ((u.y = v.y ∧ v.x = u.x+1) ∨
          (u.x+2*u.y = 18 ∧ v.y = u.y+1 ∧ v.x = firstColumn v.y))))))
def Ticket.beginAt (u : Ticket) : Bool :=
  decide (u.y = 1 ∧ u.x = 4 ∧ u.al = 1 ∧ u.bl = 1)
def Ticket.endAt (u : Ticket) : Bool :=
  decide (u.y = 5 ∧ u.x+2*u.y = 18 ∧ u.ah = 11000 ∧ u.bh = 2000)
def Ticket.pending (u : Ticket) (x y a k : ℕ) : Prop :=
  u.y < y ∨ (u.y = y ∧ (u.x < x ∨ (u.x = x ∧ u.al ≤ a ∧ (u.ah < a ∨ u.bl ≤ k))))
def Ticket.covers (u : Ticket) (x y a k : ℕ) : Prop :=
  x = u.x ∧ y = u.y ∧ u.al ≤ a ∧ a ≤ u.ah ∧ u.bl ≤ k ∧ k ≤ u.bh
theorem Site.start (p : Site x y a k) (h : u.beginAt = true) : u.pending x y a k := by
  obtain ⟨r,s,t,w⟩ := of_decide_eq_true h
  have hx := p.x0
  have ha := p.a0
  have hk := p.k0
  have hy := p.y0
  unfold firstColumn at hx
  unfold Ticket.pending
  split at hx <;> omega
theorem Site.stop (p : Site x y a k) (h : u.endAt = true) (he : u.pending x y a k) :
    u.covers x y a k := by
  obtain ⟨r,s,t,w⟩ := of_decide_eq_true h
  have hx := p.x1
  have ha := p.a1
  have hk := p.k1
  have hy := p.y1
  unfold Ticket.pending at he
  unfold Ticket.covers
  omega
theorem Site.step (p : Site x y a k) (h : u.nextTo v = true) (he : u.pending x y a k)
    (hn : ¬ u.covers x y a k) : v.pending x y a k := by
  have ha := p.a0
  have ha' := p.a1
  have hk := p.k0
  have hk' := p.k1
  unfold Ticket.pending at he ⊢
  unfold Ticket.covers at hn
  rcases of_decide_eq_true h with h|⟨h₁,h₂,h|⟨h₃,h₄,h|⟨a₀,b₀,c₀⟩⟩⟩
  · omega
  · omega
  · omega
  have hx := p.x1
  by_cases h' : v.y = y
  · rw [h'] at c₀
    have := p.x0
    omega
  omega
end Iris71.Geo.Radial
end
end

/- AtlasVoteCover71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def Book.linked (b : Book) : Bool :=
  decide (0 < b.size) && (b.row 0).beginAt && (b.row (b.size-1)).endAt &&
    allN (b.size-1) (fun i => (b.row i).nextTo (b.row (i+1)))
theorem Book.cover (h : b.linked = true) (p : Site x y a k) :
    ∃ i < b.size, (b.row i).covers x y a k := by
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at h
  obtain ⟨⟨⟨hn,h₀⟩,hf⟩,hs⟩ := h
  by_contra! he
  have hu : ∀ i < b.size, (b.row i).pending x y a k := by
    intro i hi
    induction i with
    | zero => exact p.start h₀
    | succ i ih =>
      exact p.step (hs i (by omega)) (ih (by omega)) (he i (by omega))
  exact he _ (by show b.size-1 < b.size; omega) (p.stop hf (hu _ (by omega)))
theorem Ticket.covers.cls (hc : u.covers x y a k)
    (hf : family u.x u.y u.bl = family u.x u.y u.bh) :
    family x y k = family u.x u.y u.bl := by
  obtain ⟨rfl,rfl,_,_,hk,hk'⟩ := hc
  unfold family at *
  by_cases h : u.y ≥ 2 ∨ u.x ≥ 6
  · simp [h]
  simp only [ite_eq_right h] at *
  by_cases h₅ : u.x = 5
  · simp [h₅]
  simp only [ite_eq_right h₅] at *
  split_ifs at * <;> first | rfl | contradiction | omega
end Iris71.Geo.Radial
end
end

/- AtlasVoteRat71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def entryOK (fixed unitCost rate top bottom : ℕ) : Bool :=
  decide (max (fixed * Dual.unit) (unitCost * rate) * bottom ≤ top * Dual.unit^2)
theorem entryOK_spec {f z : ℕ} (hc : entryOK f z n m d = true) (hd : 0 < d) :
    val f ≤ (m:ℚ)/d ∧ val z*val n ≤ (m:ℚ)/d := by
  have hu := Dual.unit_pos
  have h₀ := of_decide_eq_true hc
  have h₁ := (Nat.mul_le_mul_right d (le_max_left ..)).trans h₀
  have h₂ := (Nat.mul_le_mul_right d (le_max_right ..)).trans h₀
  have ha := Nat.cast_le (α:=ℚ) |>.mpr (Nat.le_of_mul_le_mul_right
    (show f*d*Dual.unit ≤ m*Dual.unit*Dual.unit by
      rw [mul_right_comm, mul_assoc m,←sq]
      exact h₁) hu)
  have hb := Nat.cast_le (α:=ℚ) |>.mpr h₂
  push_cast at ha hb
  unfold val rat
  constructor
  · exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr ha
  rw [div_mul_div_comm]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw [←sq];exact hb)
def numeratorF (x y : ℕ) := 28896*x+59128*y
def numeratorSide (x y s b : ℕ) := 2*s*numeratorF x y+28896*147152*b
def denominatorSide (s : ℕ) := 4*88024*s
theorem fee_num (x y : ℕ) : Plane.fee θ x y = (numeratorF x y:ℚ)/88024 := by
  unfold Plane.fee θ numeratorF
  push_cast
  ring
theorem g_num (n d x y : ℕ) :
    floorG ((n:ℚ)/d) x y = (↑(n*numeratorF x y):ℚ)/↑(d*88024) := by
  rw [floorG,fee_num,div_mul_div_comm]
  push_cast
  rfl
theorem h_num (n d x y k : ℕ) :
    floorH ((n:ℚ)/d) x y k =
      (↑(n*numeratorSide x y 277200 k):ℚ)/↑(d*denominatorSide 277200) := by
  unfold floorH floorG Plane.fee Plane.a θ B numeratorSide numeratorF denominatorSide
  push_cast
  ring
theorem j_num (n d x y a : ℕ) :
    floorJ ((n:ℚ)/d) x y a =
      (↑(n*numeratorSide x y 3612000 a):ℚ)/↑(d*denominatorSide 3612000) := by
  unfold floorJ floorG Plane.fee Plane.a θ A numeratorSide numeratorF denominatorSide
  push_cast
  ring
end Iris71.Geo.Radial
end
end

/- AtlasVoteVerify71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def rowValid (r : Axis) (u : Ticket) (n d : ℕ) : Bool :=
  decide (r.family = family u.x u.y u.bl ∧ family u.x u.y u.bl = family u.x u.y u.bh) &&
  entryOK r.G r.g u.rate (n*numeratorF u.x u.y) (d*88024) &&
  entryOK r.H r.h u.rate (n*numeratorSide u.x u.y 277200 u.bl) (d*denominatorSide 277200) &&
  entryOK r.J r.j u.rate (n*numeratorSide u.x u.y 3612000 u.al) (d*denominatorSide 3612000) &&
  (decide (r.z = 0) ||
    (decide (numeratorF u.x u.y + 28896 ≤ r.tick*28896) &&
      entryOK 0 r.z u.rate (277200*numeratorF u.x u.y) (88024*88024)))
theorem rowValid_vote (h : rowValid r u n d = true) (hd : 0 < d) :
    Vote r (↑n/d) u.x u.y u.al u.bl (val u.rate) ∧
    family u.x u.y u.bl = family u.x u.y u.bh := by
  simp only [rowValid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hc,hf⟩,hg⟩,hh⟩,hj⟩,hz⟩ := h
  have hg' := entryOK_spec hg (by positivity)
  have hh' := entryOK_spec hh (by unfold denominatorSide;positivity)
  have hj' := entryOK_spec hj (by unfold denominatorSide;positivity)
  rw [←g_num] at hg'
  rw [←h_num] at hh'
  rw [←j_num] at hj'
  refine ⟨⟨hc,hg'.1,hh'.1,hj'.1,hg'.2,hh'.2,hj'.2,?_⟩,hf⟩
  rcases hz with hz|⟨hz,hk⟩
  · exact .inl hz
  refine .inr ⟨?_,?_⟩
  · rw [fee_num]
    have h₀ := Nat.cast_le (α := ℚ) |>.mpr hz
    norm_num [θ] at h₀ ⊢
    linarith only [h₀]
  have he := (entryOK_spec hk (by decide)).2
  rw [fee_num,B,div_mul_div_comm]
  push_cast at he
  norm_num
  exact he
end Iris71.Geo.Radial
end
end

/- AtlasVoteCertified71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def Book.certified (b : Book) (C : Catalog) (n d : ℕ) (idx : ℕ → ℕ) : Bool :=
  b.linked && allN b.size (fun i =>
    decide (idx i < C.size) && rowValid (C.item (idx i)) (b.row i) n d)
/-- At degree six on both axes, the usual width argument still gives a
payment. On the wider phase this payment extends through weighted degree 22. -/
def smallEdgeRow : Ticket := ⟨6,6,1,1,1,1,25100000000⟩
def smallGuardRow (wide : Bool) : Ticket := ⟨if wide then 21 else 17,1,1,1,1,1,25100000000⟩
def edgeRow : Ticket := ⟨6,6,1,1,1,1,26500000000⟩
def guardRow (wide : Bool) : Ticket := ⟨if wide then 21 else 17,1,1,1,1,1,26500000000⟩
def Outside (C : Catalog) (n d j e : ℕ) : Bool :=
  decide (j < C.size) && rowValid (C.item j) (smallGuardRow (C.item e).wide) n d && decide ((C.item j).z = 0) &&
  decide (e < C.size) && rowValid (C.item e) smallEdgeRow n d
theorem Book.gather {idx : ℕ → ℕ} (hc : b.certified C n d idx = true) (hd : 0 < d)
    (p : Site x y a k) :
    ∃ i < b.size, ∃ j < C.size, (b.row i).covers x y a k ∧
      Vote (C.item j) ((n:ℚ)/d) (b.row i).x (b.row i).y
        (b.row i).al (b.row i).bl (val (b.row i).rate) ∧
      (C.item j).family = family x y k := by
  simp only [certified,Bool.and_eq_true,allN_eq] at hc
  obtain ⟨hl,hu⟩ := hc
  obtain ⟨i,hi,hs⟩ := Book.cover hl p
  obtain ⟨hq,hr⟩ := hu i hi
  obtain ⟨hv,hf⟩ := rowValid_vote hr hd
  exact ⟨i,hi,_,of_decide_eq_true hq,hs,hv,hv.cls.trans (hs.cls hf).symm⟩
end Iris71.Geo.Radial
end
end

/- AtlasVoteWide71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
variable {x' y' a' k' : ℕ} {N' : ℚ}
theorem Vote.relax (h : Vote r E x' y' a' k' N') (he : 0 ≤ E)
    (hp : r.family = family x y k)
    (hf : Plane.fee θ x' y' ≤ Plane.fee θ x y) (ha : a' ≤ a) (hk : k' ≤ k) (hn : N ≤ N')
    (hz : r.z = 0 ∨ Plane.fee θ x y ≤ Plane.fee θ x' y' ∨ Plane.fee θ x y / θ + 1 ≤ r.tick) : Vote r E x y a k N := by
  have hg : floorG E x' y' ≤ floorG E x y := mul_le_mul_of_nonneg_left hf he
  have hq := div_le_div_of_nonneg_right hg (by norm_num : (0:ℚ) ≤ 2)
  have hu := mul_nonneg he Dual.slope.ap.le
  have hh : floorH E x' y' k' ≤ floorH E x y k :=
    add_le_add hq (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hu)
      (mul_pos (by norm_num) Dual.B_pos).le)
  have hj : floorJ E x' y' a' ≤ floorJ E x y a :=
    add_le_add hq (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hu)
      (mul_pos (by norm_num) Dual.A_pos).le)
  refine ⟨hp,h.G.trans hg,h.H.trans hh,h.J.trans hj,
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.g.trans hg),
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.h.trans hh),
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.j.trans hj),?_⟩
  rcases h.paid with hz'|⟨h₁,h₂⟩
  · exact .inl hz'
  rcases hz with hz'|hz'
  · exact .inl hz'
  have hb : Plane.fee θ x y / θ + 1 ≤ r.tick := by
    rcases hz' with hz'|hz'
    · exact (add_le_add_left (div_le_div_of_nonneg_right hz' Dual.slope.pos.le) _).trans h₁
    exact hz'
  exact .inr ⟨hb,(mul_le_mul_of_nonneg_left hn (val_nn _)).trans
    (h₂.trans (mul_le_mul_of_nonneg_left hf Dual.B_pos.le))⟩
theorem exterior_vote {e : ℕ} (h : Outside C n d j e = true) (hd : 0 < d)
    (he : 19 ≤ x+2*y ∨ 6 ≤ y) (hxy : y ≤ x) (hn : N ≤ 251) (hy : 1 ≤ y)
    (ha : 1 ≤ a) (hk : 1 ≤ k) :
    ∃ i < C.size, Vote (C.item i) (↑n/d) x y a k N := by
  simp only [Outside,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hj,hr⟩,hz⟩,hi⟩,ht⟩ := h
  have hf : family x y k = Family.full := by
    unfold family
    rw [ite_eq_left (by omega : y ≥ 2 ∨ x ≥ 6)]
  by_cases he₁ : x+2*y < (if (C.item e).wide then 23 else 19)
  · refine ⟨e,hi,(rowValid_vote ht hd).1.relax (by positivity) ?_ ?_ ha hk ?_ (.inr (.inr ?_))⟩
    · rw [hf]
      exact (rowValid_vote ht hd).1.cls
    · change Plane.fee θ (↑(6 : ℕ)) (↑(6 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 6 6 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [smallEdgeRow,val,rat,unit])
    rw [fee_num]
    have ha : 5*numeratorF x y ≤ (if (C.item e).wide then 37 else 30)*88024 := by
      unfold numeratorF
      split at he₁ <;> rename_i h' <;> simp [h'] <;> omega
    have h₀ := Nat.cast_le (α := ℚ) |>.mpr ha
    have hfull : (C.item e).family = Family.full := (rowValid_vote ht hd).1.cls
    cases hb : (C.item e).wide <;> norm_num [hb,hfull,Axis.tick,θ] at h₀ ⊢ <;>
      linarith only [h₀]
  refine ⟨j,hj,(rowValid_vote hr hd).1.relax (by positivity) ?_ ?_ ha hk ?_ (.inl hz)⟩
  · rw [hf]
    refine (rowValid_vote hr hd).1.cls.trans ?_
    cases hb : (C.item e).wide <;> rfl
  · rw [fee_num,fee_num]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Nat.cast_le.mpr
    unfold numeratorF smallGuardRow
    cases hb : (C.item e).wide <;> simp [hb] at he₁ ⊢ <;> omega
  exact hn.trans (by norm_num [smallGuardRow,val,rat,unit])
end Iris71.Geo.Radial
end
end

/- IrisBook880 -/
section
namespace Iris71.Geo.Radial
open Iris71.Certificate
def book880 : Book := ⟨2211, fun i => ⟨
    Iris71.Certificate.entry 5 0x21084210842108421084210842108421084210842108421084210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52a94a5294a5294a5294a5294a5294a5294a5294a5294a5294a525294a5294a5294a5294a5294a5294a5294a52842108421084210842108421084210842108421084210842108421084210841ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6314a5210846318c6318c6318c6318c6318c6318c6318c6318c5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a94a5294a5294a5294a5294a5294a5294a5294a529294a5294a5294a5294a5294a5294a5294a5294a5294a5294210842108421084210842108421084210842108421084210842108421084210842108421084210839ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6314a5294a529084210842106318c6318c6318c6e739ce739ce739ce739ce6b5ad6b5ad6b5ad6b5ad6b5ad6b18c6318c6318c6318c6318c6318c62d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6a5294a5294a5294a5294a5294a5294a5294a5294a529494a5294a5294a5294a5294a5294a529421084210842108421084210842108421084210842108421084210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5290842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108484210842107bdef7bdef739ce739ce735ad6b5ad6b5ad6b5ad6318c6318c6318c6318b5ad6b5ad6b5ad6b5ad6a5294a5294a5294a5294a5294a5294a5294a5294a5294a529294a5294a5294a5294a5294a5294a5294a5294a5294a528421084210842108421084210842108421084210839ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 i,
    Iris71.Certificate.entry 3 0x16db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249246db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249 i,
    Iris71.Certificate.entry 14 0x22618986261898626189862618986261898626101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100062618986261898626189862618986261898626189840510144051014405101440510144051014405101440510144051014405101440010004001000400100040010004001000400100040010004001000400189862618986261898626189862618986261898626189862618986261898405101440510144051014405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040018986261898626189862618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150054015005401500540010004001000400100040010004001000400100040010004001000400100040010004001000400100040510144051014405101440510144051014405101440510144051014401500540150054015005401500540150054015005400100040010004001000400100040010004001000405101440510144051014405101440510144051014405101440510004001000400100040010004001000400100040010004001000405101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005401500540150004001000400100040010004001000400100040010004001000400100062618986261898626189862618986261898626189862618986261898626189862618984051014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100062618986261898626189862618986261898626189862618986261898626189862618986261898405101440510144051014405101440510144051014405101440510144051014405101440510144051014401500540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001898626189862618986261898626189862610144051014405101440510144051014405101440010004001000400100040010004001000400189862618986261898626189862618984051014405101440510144051014405101440010004001000400100040010004001000626189862618986261898626189862618984051014405101440510144051014405101440010004001000400100040010004001000400100040018986261898626189862618986261898626189862610144051014405101440510144051014405101440510144001000400100040010004001000400100040010004001014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510144051014405101440150054015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010006261898626189862618986261014405101440510144001000400100040018986261898626189862610144051014405101440510144001000400100040010004001000626189862618986261898626101440510144051014405101440510004001000400100040010004001000626189862618986261898626189862618984051014405101440510144051014405101440010004001000400100040010004001000626189862618986261898626189862618984051014405101440510144051014405101440510144051000400100040010004001000400100040010004001000405101440510144051014405101440510144051014400100040010004001000400100040010004001000400101440510144051014405101440510144051014405101440510144051014405101440150054015005401500540150054015005401500540150054015005401500540010004001000400100040010004001000400100040010004001000400100040510144051014405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100062618986261898626189862618986261898626189862618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010144051014405100040010004001014405101440510004001000400101440510144051000400100040010006261898626189862610144051014405101440010004001000400101440510144051014405101440010004001000400100040010004051014405101440510144051014400100040010004001000400100062618986261898626189862618986261898626189862610144051014405101440510144051014405101440510144001000400100040010004001000400100040010004001898626189862618986261898626189862618986261014405101440510144051014405101440510144051000400100040010004001000400100040010004001000626189862618986261898626189862618986261014405101440510144051014405101440510144001000400100040010004001000400100040018986261898626189862618986261898626189862618986261898626189840510144051014405101440510144051014405101440510144051014405100040010004001000400100040010004001000400100040010004001000626189862618986261898626189862618986261898626189862618986261898626189862618986261898626189862618986261898626101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000405101440510144051014405101440510144051014405101440510144051014403d00f403d00f403d00f403d00f403d00f403d00f403d00f403d00f403d00f403d00c003000c003000c003000c003000c003000c003000c003000c003000c003000c0025009402500940250094025009402500940250094025009402500940250094025007001c007001c007001c007001c007001c007001c007001c007001c007001c007001500540150054015005401500540150054015005401500540150054015005401500400100040010004001000400100040010004001000400100040010004001000400100040010003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c00200080020008002000800200080020008002000800200080020008002000800200080020008001000400100040010004001000400100040010004001000400100040010004001000400100040008002000800200080020008002000800200080020008002000800200080020008002000800200040010004001000400100040010004001000400100040010004001000400100040010004001898626189862618986261898626189862618986261898626189862618986261898626189862618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 i,
    Iris71.Certificate.entry 14 0x2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898226089822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050014005001400500140050014005001400500140014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0050014005001400500140050014005001400500140014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608980050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822608980050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af80140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af80140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00500140050014005001400500140050014005001400500140050014005001400500140050014001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898005001400500140050abe2af8abe2af8abe2af889822608982260898226089800500140050014005001400500142af8abe2af8abe2af8abe2af8898226089822608982260898226001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822600140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0050014005001400500140050014005001400500140050014005001400500140014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8014005001400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050014005001400500050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af801400500140050abe2af8abe2af801400500140050abe2af8abe2af8014005001400500142af8abe2af8abe2af889822608982260898005001400500140050abe2af8abe2af8abe2af8abe00500140050014005001400500142af8abe2af8abe2af8abe2af8abe00500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822608980050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822600140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089800500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe005001400500140050014005001400500140050014005001400500140050014005000f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f002f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f009002400900240090024009002400900240090024009002400900240090024009001b006c01b006c01b006c01b006c01b006c01b006c01b006c01b006c01b006c01b00500140050014005001400500140050014005001400500140050014005001400500140050014003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b001c007001c007001c007001c007001c007001c007001c007001c007001c007001c007001c007000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c00300040010004001000400100040010004001000400100040010004001000400100040010004001abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014 i,
    Iris71.Certificate.entry 10 0x2e07c140340a0200601403008010c8280801a054110380b024070140400c020042f09c20068110380b024070140400c020042f09c20068110380b024070140400c02004320a41c04c0d02c0901c0500c02004380b82607c19050100340b0240801c060140400c020043d0c8290881c05c130400d02c0901c05010030080112c3f0b8220701704c100340b020060140400c020044f1103d0c8290881c05c130400d02c09020070180501003008011644a0f4320a4220701704c100340b0240801c060140400c02004591283d0c8290881c05c130400d02c090200701805010030080118c5611c400c4290881c05c1303c0c0280901c0501003008011805c14c4b1103d0dc2d0a42507c1a0581203c0c028090200701805010030080119c63158470fc390d02c0941f068160480f0300a0240801c060140400c020046718c5611c450f0320a8230741804c0f0300a0240801c060140400c02004330a02006817050100340b0240801c0500c020042f090170400d02c0901c06010020042f090170400d02c0901c06010020044a0d0260701704c100340b0240701403008011242e0881c05c130400d02c090200500c020044c0e0290881c05c130400d024070140400c02004530f8330a8220701704c100340b0200601003008011844c0cc2a0881c05c100340b024070180400c02004701744d100340a8220701704c100380c0280901c0500c020046c1744d100340a8220701704c100380c0280901c0501003008011dc7219c5d134400d02a0881c05c130400e0300a0200601003008011dc7219c5d134340a8220701704c100380c028080180400c02004871e86e16c490ec3009c2006815048100380c0280901c0500c0200487204751a8581243b0c0270801a054120400e0300a024070140400c020048d21c7a1b85b1243b0c0270801a054120400e0300a020060100300801234871e86e16c490ec3009c2006815048100380c028080180400c02004ce18c013f8bf158010e02705c100340b0240700c010e02305c130400d02c09014020043008c1704c100340b024050080111429070130340801002004450a41c05c130340801002004380a4220701303408010020045d0fc2a0701302c07010020044c0d02205c1002c0701002004611303f0d02a0881c0400b01c04008011e8611383f0a41b0480c01c04008012046b13833084160400c02807010020047a1844e0cc2906c120300a01c04008012508e1d86213c400d02a0881c06015048100380a01c04008012989f240821d86213c400d02a0881c06015048100380a01c04008012989f240821d86213c400d02a0881c06015048100380a01c04008012b8a7280851b85b1243b0c0270801c06015048100380a01c04008012e4b1280851b85b1243b0c0270801c06015048100380a01c04008012e4b1280851b85b1243b0c0270801c06015048100380a01c0400801324c12e49a2006a160470e42e0942007018054120400c0240601002004d5330b9268801a85811c390b8250801c060150400c0240601002004d8310b22507b19852108350ac250801c060150400c02406010020050c3a4ca2bc98210560051a3d4d52e4a022c6812801485193d0d42e0aa24c7f1b85f148400043208c140400d0100118c2603404004630980d010010cc2205c0900c01174330881702403004540cc2a08817024030044c0d01c02c04008011703f0a81702c040080120c4c0d02205c09010020049316c3b09c1502c07010020048516c3b09c1502c07010020049316c3b09c1502c0701002004c12145b0ec270601001c03004c9280851b8490ec30080150380700c01324a02146e1243b0c0200540e01c03004e82e49a1a8470b8200540b01803004e82e49a200580e4250701502c0600c013e0e12ec9b2046b164480e8320ac250801c0600e01c03004f8384bb26c811ac591203a0c82b094200600e01c03004f8384bb26c811ac591203a0c82b094200600e01c030050335cb32547c19c5310c3a0c82b094200540e020040080140cd72cc951f06714c430e8320ac250801c0601503808010020050335cb32547c19c5310c3a0c82b09420070180540e020040080141cdb2d8971f459134430e8320ac25080180480c01c040080141cdb2d8971f459134430e8320ac25080180400a01c040080141cdb2d8971f459134430e8320ac25080180400a01c04008015e957464e62f09a1f8671644d10c3a0c82b09420060120380a01c0500c020057a55d19398bc2687e19c59134430e8320ac25080180480e028080180400c02005764dd0335cb32547c19c59134430e8320ac25080180480e028080180400c020059f5651f3bcc7294891dc671644d10c3a0c82b0941c054100300901c0501003008015dd333eccd2a0891dc671644d10c3a0c82b09420060120380c0280901c060140400c02005774ccfb334a82247719c59134430e8320ac25080180480e0300a0200701805010030080167d5947cef31ca52247719c59134430e8320ac25080180480e0300a02007018050100300801204290200120429020011ac2201c011641c01c0117c170180129c4f05c060048d0fc16014012343f048050048d0cc12014012c87b10823034040050c2c87b1082303404004dc2605b0c01802c04004dc2605b0c01802c04005413c8c929c8b18c500f4270600b01001538f2324a722c631403d09c1802c04005413c8c929c8b18c500f4270600b01001518e12ec9b170480bc1b03c0800c01518e12ec9b170480bc1b03c0800c01518e12ec9b2045c1202f06c0f020030051c310871803d09c180340700c01470c421c600f4270600d01c030051c310871803d09c180340700c016f9734d501358941ec600f4270641102c07010020059c54514388b925c7b1803d09c190440b01c040080167151450e22e4971ec600f4270641102c0701002005de6394b44ce52f89e2247719c59134430e8320ac25070150480e0300a020070180501003008016b960480ec3049e2247719c59134430e8320ac2508018054120400e0300a0240801c060140400c02005ae581203b0c1278891dc671644d10c3a0c82b0942006015048100380c0280902007018050100300801839de6394b44ce52f89e2247719c59134430e8320ac2508018054120400e0300a0240801c060140400c02005ae581203b0c1278770e8190440c028070140400c02005ae581203b0c1278770e8190440c024070180501003008016b960480ec3049e1dc3a064110300901c060140400c02005ae581203b0c1278770e8190440c024070180501003008016b960480ec3049e1dc3a064110300901c060140400c02005ae581203b0c1278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c02407018050100300801b829d8b5d06094142cde278891dc671644d10c3a0c82b0942007c1d064150480f0340b02407018050100300801b829d8b5d06094142cde278891dc671644d10c3a0c82b0942007c1d064150480f0340b02407018050100300801b829d8b5d06094142cde278891dc671644d10c3a0c82b0942007c1d064150480f0340b02407018050100300801b829d8b5d06094142cde278891dc671644d10c3a0c82b0942007c1d064150480f0340b02407018050100300801 i,
    Iris71.Certificate.entry 11 0x1f401681e0260300480700a01001001fa00c41381f0320500800d0140200300400600800fd005c0980f8190200340500800c01001802003f401702603e0640800d0140200300400600800fd00620a00d8120180280400600800800fd006e0b41281e03004c0780c0140200380600a01001802003f401e0310500840d81602403c0600a01001802003004007e804a07c0b41081b02c0480780c01401c0280400600800fd009c10c1e0310500840d81602403c0600a01001c0300500800c01001fa01602483c0620a01081b02c0480780c0140200380600a01001802003f402c0490780c4140210360580900f0180280400700c01402003004007e80620aa1181f8300500840d8160240380580901001802003004007e805f0b6148250430780d8160280480780c8150220380580901001c0300500800c01001fa01983105508c0f81c0330560900f01902a0440700b0120200380600a01001802003f40330620aa1182203b0620a41101c02e0480700b0120200380600a01001802003f401902703e0640b01301e0300500800e01802002003f401702302c03c0600a01001802803003f401702302c03c0600a01001802803003f402483304a06c0b01201e0300500800c01001001fa0120168210360580900f0180280400700800800fd00960dc140210360580900f0180200300400600800fd00a40f41902904206c0b01201e0300500700a00c01001fa0180258320520840d81601e0300500800c01401802003f403785c0980fc1982904206c0b01201e0340580901001802002003f403585c0980fc1982904206c0b01201e0340580901001802003004007e80760e21982e04c07e0cc148210360580900f01a02c0480700a00c01001fa01d8388660b81301982904206c0b01201e0340580900e01401802003f40430790da1682403a05e0980f8190280440780d0160240400600800800fd010c2003a0690ae1201d02f04c07c0c81402203c0680b0120200300400600800fd01182183c86d0b41201d02f04c07c0c81402203c0680b01201c02803004007e808c10c1e43685a0900e81782603e0640a01101e0340580900e01401802003f4066862fa03f45f055fa00dc1301601e0300500800c00be80370440580900f01802804004003f401782202c0480780c01402002001fa01101401b02403003803003f40220280360580900c00e00c00fd006e0a01081b02403003803003f402e03e05206c0900a00c00c00fd00960cc1081601e02803003003f403004b07c0cc1482103603c05006006007e80790c01341f02803404405806006007e80800d41341902002a03c0580900c00c00fd00f2180268320500680880b01201801801fa024c468750c21381f8330520840d8170280440780d01201801801fa02944f08f1021d43084e07e0cc1482103605c0a01101e03404806006007e80a513c23c408750c21381f8330520840d8170280440780d01201801801fa02b45309f1081b42d0480740bc1301f03605c0a01101e03404806006007e80b816027c4206d0b41201d02f04c07c0d8170280440780d01201801801fa02e05809f1081b42d0480740bc1301f03605c0a01101e03404806006007e80c81802e04c87f0d215c2303805a0900f81b02e0500880f01602002803003f406a0cb1702643f8690ae1181c02d04807c0d81702803c0580800a00c00fd01ae30c588930f4194288410680a81201f03605c0a00f01602002803003f40858e81922b84b8830abf408c8f41a82e04f88a0ce127e81202303cc698b71522483f06d0bc1441ffd00620880980f01800fe806204a03001fd00c409406003fa00c81081601000be805c0640840b008005f40298320520840b008005f402583303602801801fa016c1f02902c02801801fa02082583304205804003003f404905a0740980a00a00c00c00fd01081681d02602802803003003f404905a0740980a00a00c00c00fd01802102d03a04c05c07806005f406409f1081b42403a05e07c0a00d00c00be80c813e210368480740bc0f81401a018017d01ce2e04c86908c0b40f814014014017d01ce2e04c87f0ae0e01201b02802802802fa03dc700ba1342003505808e0e41882a04807c0d81701a018017d01ee3805d09a1001a82c0470720c41502403e05c06806005f407b8e01742684006a0b011c1c8310540900f81701a018017d0204358590940f6198290420720c41502403e05006807006007e81021ac2c84a07b0cc148210390620a81201f03605c0a00d00e00c00fd0204358590940f6198290420720c41502403e06c0b81401a01c01801fa04186d0b512c1f02c04c0840e41882a04807c0b81101601801801fa04186d0b512c1f02c04c0840e41882a04807c0b80f01201801801fa04186d0b512c1f02c04c0840e41882a04807c0b80f01201801801fa05e4ab1181ca2ec4c87d0cc160260420720c41502403e05c0880d01201802002003f40bc9562303945d8990fa1982c04c0840e41882a04807c0b81101a0240380500600800fd02ea4d8810d61642503d8660b0130210390620a81201f02e0440680900e01401802003f40cf15823c3b8630a41101d8330580981081c8310540900d81401e02c0400600800c01001fa05d8990fa19829c440760cc160260420720c41502403e05c0880d0160240400600a01001802003f40bb1321f4330538880ec1982c04c0840e41882a04807c0b81101a02c0480700c01402003004007e819e2b0478770c61482203b0660b0130210390620a81201f02e0440680b01201c0300500800c01001fa020014007fa020014007fa01a810806fa01600d806fa01780b005fa02982701600bf404603e02a013e808c07c044027d01180c808804fa02c43d04104403001fd02162c43d04104403001fd01b625c2d02f02e02801fd01b625c2d02f02e02801fd02803c4640a61141882783c04c05c05003fa0534788c814c2283104f0780980b80a007f40a00f11902984506209e0f01301701400fe81451c02e84d05b08e0b80d00e00e00be81451c02e84d05b08e0b80d00e00e00be81451c02e84d0800b611c1701a01c01c017d023630c4305f0780980b80c00c00be811b1862182f83c04c05c06006005f408d8c310c17c1e02602e03003002fa06f4b91342003544987a0be0f01301802002803003003f40cd9502263845c0960f417c1e02603004005006006007e819b2a044c708b812c1e82f83c04c0600800a00c00c00fd03ba634a51121c82f44e8880ec1982c04c0840e41882a04806c0a01101a02c0480700c01402003004007e81ad2be47c758c013a2203b0660b0130210390620a81201f02e0500880f01a02c0480800e0180280400600800fd035a57c8f8eb180274440760cc160260420720c41502403e05c0a01101e0340580901001c0300500800c01001fa0834ee98d294448720bd13a2203b0660b0130210390620a81201f02e0500880f01a02c0480800e0180280400600800fd035a57c8f8eb1802743b0390300400580900c01001802003f40d695f23e3ac6009d0ec0e40c0100160200300500800c01001fa06b4af91f1d63004e8760720600800b0100180280400600800fd035a57c8f8eb1802743b0390300400580800c01402003004007e81ad2be47c758c013a1d81c81802002c0400600a01001802003f40d695f23e3ac6009d0ec0e40c0100160200300500800c01001fa09dd1e9dd31a528890e417a2743b0390300400580800c01402003004007e827747a774c694a2243905e89d0ec0e40c0100160200300500800c01001fa09dd1e9dd31a528890e417a2743b0390300400580800c01402003004007e827747a774c694a2243905e89d0ec0e40c0100160200300500800c01001fa09dd1e9dd31a528890e417a2743b0390300400580800c01402003004007e827747a774c694a2243905e89d0ec0e40c0100160200300500800c01001fa0b7d4e22c39e604a010a1ba274440760cc160260420720c41502403e0780e0180280440700c0140200300500800c01001fa0b7d4e22c39e604a010a1ba274440760cc160260420720c41502403e0780e0180280440700c0140200300500800c01001fa0b7d4e22c39e604a010a1ba274440760cc160260420720c41502403e0780e0180280440700c0140200300500800c01001fa0b7d4e22c39e604a010a1ba274440760cc160260420720c41502403e0780e0180280440700c0140200300500800c01001 i,
    Iris71.Certificate.entry 35 0x17604e6c028771323ece8a7722f93a37066cef0bf893596571c50318a5c6e2522a1fbaecbe16439d8db807b7b016967ccbb02736014789a205673a3e4dfcad9c239892c9c4db11e973508e288a49dd41d6ee65c75fc3752ee77681cadcda73b4caec7cb16c5ae346f0ec6dc03dbd80b4b3e65d8139b008f25b466d17618e7c2248cb8e44fd80a8d17fd5cdb49071d20b5dbcfaef55b6a4740a26d30402dab1399bcd958c057a729dafacf2512cbe6237604e6c023c96d19b45d8639f089232e39141b0e8085ff5736d241c7482d76f3ebbd56da91d0289b4c100b6ac4e66f36563015e9ca76beb3c944b2f988dd8139b00894a9f14731106d74e4398e5e043e69267f61087303cbbd87f9ed6d8ee5a2ad21ece7e5dab3b38c875401a9103f9f4a05d8139b00a034deab131d302e7656ecebcec9b37b3f69152a5a011d1ca1da9e87362cfb78bf99636c96e49f2bf42c680d75facb562da909638591a89008adaded8695218346fa91320e1e4fb5be70d7604e6c025bf75c2b47719db2488a9f8d1f0c58844020fdaaf56c0a39f4027d3c67c5ce5e067c9da2e3501233454aabb651c49c86cadd58c0549fdc267283676a924e4e1ed5a984322d72ec09cd804b87057289a55f2e331c25ff1ddeadd4606bbae8545173af4c71ecac5b6a0d8703bc822c3173f575e0df7b4ca62540c55147900db217d5150640c80b4027d08f03d8f0b5a53e5d8139b00a853e33c533d2a087a7cd1f3784c379582f92107b97b1f04ec416347eeeb53e48bf6fd7321b96f6e0af164e999e7cfa23239c61585898b0368ad81cadad537f6792a97a575c950fe633ee9df79ee3d33ae5d9325660e923bb02736015818a3b3e6daeaf9cc8c7c37d68b7a5dfe10be7c6dc61035adf4c132abc8d78a535302d87e38f199c369cf330644edc05f16d5588a7f2f5621495d94dba856d475c4efb8e0fe9a808ad012deb87d324d5296f347cd5855f7604e6c02b0314767cdb5d5f39918f86fad16f4bbfc217cf8db8c206b5be982655791af14a6a605b0fc71e333d2f18e560c89db80be2daab114fe5eac4292bb29b750ada8eb89df71c1fd350115a025bd70fa649aa52de68f9ab0abeec09cd8051f5c57b4997c709d10bbe3de5a43915b553f4a3acc97ae0ff0e0ef7cde849b93e5019320bb2179608e414a0b0c8f40313f07eb9ba36ac131e4d036016a991319598f7a225999dfda1ee739fe560dc6fdf00d82ec09cd80535dba3b8a752ff7073dec8484e60df8eb4ca4f7ecb68fa44c6712f14abf8a15ee096fc24e865268bf0d5a66fb2b96a71d1c8ba59b8a7b027d695ad881acecfdbf7978cfd5e62a0d3c5d9528a1501aa1e3a82a53d44175526d371c984bf289c8a9465e4409219ba56e234682693bb02736014ac916e229bfec0214ecd7e4a987a40becb0104641a9f180c423c0bea18527ebb2b456f95e6cd15dc372540355be427a67b181d42c1328c2557c24f9322b5eb042d4d853f3ba9853b67652b20153725dcb5cae4a4766410919a117cd1d26150f22ddf82e8442338aeb7604e6c0295922dc4537fd80429d9afc95302b77b30e2307ff8a43f99e63982397a002ffc196305f922b891392e8229a6da615790cdc5c2d0d7e7c96062ba51de8c4e05147bc9952ef7592d1da6ad25dcb5cae4a4766410919a117cd1d26150f22ddf82e8442338aeb7604e6c022002dcf03eb49f2ff7624ea204d38cc4171a4ccf536378f0de4a6a589c55cc734891a99238f0dc2b770fb2d54843bd9ebfab936b99022f78ca442ea9c845f3e4f217604e6c01ed8adf85432aa417e7575e18aac2ea82e796e3016a2ad11071855ade697789ae11332d6e0114a23399c961b42869d4057604e6c01ed8adf85432aa417e7575e18aac2ea82e796e3016a2ad5706b085ade697789ae11332d6e0114a23399c961b42869d4057604e6c029673d5284591f00b6810e13682df1a648a9af58d97233ab08ac468aac8a96c46d8d1796d48532cacbc8f9e2591afcb1ebacdec2c10f7e498da0d12d9b5bb02736014376d1f49e4abb967b435a4810658d6678ec520657117b3c8ffab03bedb8a5ad5cc5e8aca6fcb2d2e470f2231331882658cf71e12816baf4d8fb10fc3a5d8139b009778d1531124955975ce5344dcb81492f906d11e2830d3896efc19679b5e7b262d9bcc6573cb466a63c32b4d4c5c344121b8b3c2d4199f09b87f6c37e44f7110a825d8139b00980d81c58ee697fd4dbb7a1d7eb5bb878fa66121e03ac762a938179ff72dcad94de6be5fbff7460a2b1fdf2957a150d7265eca676505def9787d71405acf47380809dbb5c03cbb02736015313d54ae4b6678abb76f43afd6b770f1f4cc243c0758ec55270380b98cc35fbff7460a2b1fdf2939553e49a6a0407b9421c346bea0bbdf2f0fae280b59e8e701013b76b80797604e6c0299fc02adc7fce373e7cfe3953ae1b197ca1e38fd9c232432c8695f1e604d0b8fe4686566ee423aab21c2fc34e162e8ac908b3044d19a578a22358d051f4457408b48874021391ecc84dc9e02b61703a56445517604e6c02966bedc34a5c8678982dbfa7b8f21023889e38fd9c2369dafb0667f4df22ccb59a98218ca2ced02ed90a7685009083c09c6bdf98d325d42b12358d051f4b028a71496d634088f5a54bcb1df84faef3c056c2e074ac88aa2ec09cd8054f999433a7bf7b95b356bcfb4e46b59f26be9ea71557147eb1bedb526c18d983bebcab1f4c8342620c2b31ebfed9d0e16965b554a70dd6ff84aa37c3b695d0fb89527ab592e24e33890f4bd831a0c76b57e830e801d8e31c4e90964bb0273601549f5c1fa9efdee56cd5af3ed391ad67c9b126eb0df1b6a4d831b34e725bc63e990684c4185663d7fdb3a1c2d7351e434e215416a95fac7b852ba1f712a4f56b25c49c67121e97b063418ed6afd061d003b1c6389d212c97604e6c029fa57de8cd562e2e89181f839f0285a5531c82f7c1034da043f7642691d76be591d4ad7418f609ad98a02014e7b9a4da8c512d6e933c03a4a215f1eb7c413d2c11c83ee6eb64feaad46d9fe9328eb436188c3e719315f28dd54b2cddd8139b00ab4d5f6534d7ab0e0a69f2607649bf8369883baa02a6f47804dfdc7decb4ab6514fe0567e40b6c8cc78f97a988b516ed28c22e2a64bc36e2b499e01d25122eeb791a3bc6b68841f7375b28ccabcb591c52e7a51d01a75c538c2dcc10719315f28dd54b2cddd8139b00ac5a1368b5020cfd8671aa2630c9c8cad3581912e8b8e9fe514c1aa08b72332c66ad3361421ac6abff2575c57c472cc8a77e458c54827742088d8cca271161288f7231044d1a457e081888b5b2de6d186a25621c3fa28a0375ed49aa6c6d3fb5eec09cd80565b07685a86aed08938d5131864e46569ac10170e4674ff28a60d618b2509985e137030e68a2ce60880aca8bf48685913d4762f1a43ee4696471db8cba8bba662f11882268d22bf040c445ad96f368d04229ece1fd14501baf6a4d536369fdaf7604e6c020c5ef7fb1f5598f69bb0273601439343d41e6009b151b2d82196bb0273600e4e20ca2dbe8e0950ab98ca9274cd72729c845ab1de91e63e35b217f9ea9b64c13dff2b929ea202ec09cd803de5b515869076db949eff7b3c92d3e5735266b9394e461968b868f31f1ad96c00a986b31326d0a3106819bd7604e6c019de18934337afbb4a4e09833ca9409b22fd28ae2292228a74ce44559b6426b496ee26996de4ba8987237a7dbb02736010df951c11a30d21e42d11e86085a76a0d90ab52db49571037cb224ed3cb8d2f69b2c117604e6c021bf2a3823461a43c8510c400b49b13fae3969da83642bce2470b5c40df2c893b4f2e34bda6cb045d8139b0068afef436ad8c086a14bce81b02ec9373bd579fd0fa0adb1581d56b12e1d1247b1c1752ef4bd8677604e6c0236d480983687602d960e1480e2afe0370ad8078f61da6c19b0264b1031d948d256459cb5ec929add8139b007bc48772eda2e30c4d81b9f1ddac315818653f6ef4d89b066c0992c40c7652349591672d7b24a6b7604e6c023aa4a39f3a51a92e8655387518b7997496557b334c7a83f04f416b1724e64a780147c930992c24a516eb2a0461843f805a9de924aec09cd804cc5075cf7fa5109d6d7864ffc1aa345747af2779c8456e34392a9eb9500452db8bdffa3c08ce1943b03812a579630c96ec09cd805127335bb8fa73aa02ef62ccb71a6d716ae2f679f30453083fae28c60004f0ed4e2c89a094b0721478119c32876070254af2c6192dd8139b009ad65d83b018829d51d4b472122c0c7f32761be962ceb650976d53d8f3e079d77ee87640fffc8ca8e188c6f10eaa0dc895f79ce7abb0273601423901fd27e8cc481c4ab05e91775523aeacffb66bf17aaafae22c3f1cbfe5373eb53c9d8118b6526856f1b23593b7b146dc24c6082946a710eb73f6fa216256cb43e66ca4f088983a02904611a051523a7238bb027360159cf93d2ea0d0120c4d71876ff8e29256cd0d631c735d06d08cfb1736f2385972a521aa7018788d3b0f78d5254060d1f47507c0d889629de9914782a7ea09f2042d398fb64c4838377494f78972d4a2296128841962c6d6558bf58feec09cd8056962634fa87776e4936434f6f6398bdb6dc358c71cd744c8c97cc6512a4c5670ac3fe29e995b454f168fb3095a6414291d41f0362258a77a6451e0a9fa827c810b4e63ed93120e0ddd253de25cb5288a584a210658b1b59562fd63fbb027360149d882b767d41edc3ceaf2890b875049d2ee9ee49319a82edf5b2ffcfd12c580fbc51ea5926874539b5915123e11de3a47cf9357a8a776bc6cf7c96ab49c159c5c1371ccb58c7e16ec0f4ed73fb7ca0c62224d3ee8bf2b4520959a4aec09cd8054b138ae5a48827b7b327fc07620ef52360390c5ad206482e241eb520ea3654d4436b7a7263c6854a36865128ad909285113e71bca1c587e4c3deeffaa06dd7229a8d854d4df9f358682c3b442e414843b686a8ffebcb8894f4bdca2bb02736015349403f693245b17ccbebd7d183f2ec8a0e4316b4819334bfb92d71aaefd539afaf269d21bcbfd2a10b48f22b6424a1449f7cbba87161f930f7bbfea81b75c8a6a36153537e7cd61a0b0ed10b905210eda1aa3ffaf2e2253d2f728aec09cd805267bc5089f346a3d13a2502b021f0826f33b89ea3526a63b6a72c5a19f4b16b7758bf2a0efef2e4f930913c8fa927f7d16d32718a09068f4339f76b77470993d210d286b2019d83f625b3783badde740f23520d2ec241e1e94583042808839397604e6c02a3bd110a5205a259b98faafe5506f53f745c96dc73132829c4ac5d672c538ab9892ea53e513627a5b3946204425cee808475d65e904b84a9f9c2208d0e3cc9a488275028ce9cde063ecd9d5148b7635b84608a7ae86ff68a58ac204dd8139b00ac8db120d3d74d306e51717e33bfd37704c6f6e978f2c969be7cd6bfd78a5a9f16671e4dee5309c8d46aad6511c2971821477437541243b1e470c2bb7b8f32692209d40a33a737818fb36754522dd8d6e118229ee28254a2962b08137604e6c02aaf611904a2de71998088eb008de89b5989823e765929e2bf4f7365b0432d7604e6c02cec59b77ce042396f8791af3bceb53d48fd96b50e4b2c1fb7edf41ddb9ab05d5d16702ec09cd805c15ac0d7b30db21e736c924dce1bb7e9f13a831ac436c12530e6baba2bb0d424bdb8422d9fb1433c1c5eeee679862690a125eef1dd8139b00591dcc73eb3c18883ced3d1bbe9b89ffa28693c126cab432b8106ec09cd8056faa4b518c12a61ccd27824d9568657020dd8139b00ac9c346bb1700cf1fda27bf2c6ace99312fbb0273600b7c5216c53c6436e6314d70f985624e5ba474da524caec09cd80420ef06645be290b629e321b7318a6b87cc2b1272dd23a6d292657604e6c01d8f2f53327bda27494a3e036a29c329814987932abfaaf691ebc3a6d657f97604e6c018e8efe76b18d927aa60ae70d249d7a9c7c0b3fd6d600e4bbea84bb0273600e038247ed7c81a11caf3a75d6250d358c92a282a8640b3fd6d600e4bbea84bb02736012253b27399476c57a2c65dd08e4bb76d8e6bb272964104e9061a168ce05d11cb4dd3137604e6c0236f2e27336dc870865a0c1bf24b7a73be5d19b6499f98eec1ecf2f9ddf1b0585223fd470d694c8dd8139b00821ab5088db721c21968306fc92de9cef97466d9267e63bb07b3cbe777c6c161488ff51c35a53237604e6c023b196486b5fcdb57958d6c61f0b62185f1d187d033898ec78e4b2fca8d70a58f469c0c71e3c49bdd8139b009ed9fbb78efd540a1192b7dc13a9b0308334db0018f071b7ecec517b419721e2e22426383f837137604e6c028932e8064273f0ecd722b93f6adf84b12b149ecc6f3a573f3e584fbd2b9a2913660460e0069a739f581e51f3c5c4484c707f06e26ec09cd8050ca8cda6845251282e33b21e8dbb551258a8e9a5b654a60834ec9eca23a01226750681c04944693f1f5dd207a1af9bece4b2a075dd8139b00a73439c5f11bff7869f8c6eb1533d33f38a58af29d90938cb1df0fb979529a08c627d13600b08746457c9afce34e78e6dd8139b00a5d8d13f30f876af55d2384f9ab7b59b0905f3447644a2dd91b55046d74981b641da8141543c1426d5e8ef6cccb2acce9d28a5f3fbb027360139b84cf6e476fd311bed3473b06e5f10a98c4d21bea1606cae79a87d798ba4991c816e815938bf0f60b3c3a1d6b1520a3889cc0c86a4feed68b983860a1dde150cf3ce4a40e279ea9d5dce97c91755d8139b009b9add4f11fff7d535ed24484236535bcc260dda5266ad6fbf0413b85f8dd23d3d6ae23f019e530796e65478e8b25eb49c023ffd2352a063fa77ee9c2b4f854b74b9ef0a698f3cafac0277604e6c026e6b753c48128724b7b7466552d94d6f30983769499ab5befc104f0fe8e428fa8b5580fcab513b9e5b9951e3a2c97ad27008fff48d4b95c059dfba70ad3e152dd2e7c36d7c08f2beb009dd8139b00941e1184300b6a748dc42123c6321cb4b21599a0332ea3c3c89b925e62374201fbbbfd3cf7b9fd4746d4e7a8dfadbe5119854a17437804cd1a653dce8ccd87299681bd6d5b9b2e802302e3d218c252ec09cd80493ff2a5b7e841a18adc8d985e586f3b5a3ac1a7b0f74fc7e14ae8f2777cf0fd4d11cc1e1068f3a38c5d0bb26ea71c790cc1be39d9628c0d222b09d09985218fd810cc72e33e1bd13eb9d391d7a11e61ea0c5a081565f0add8139b00927fe54b6fd0834315b9f8e9b530f7eb63c5834f61ee9fea9e6bd1efb48ac1fa9a23983c20d1e7471d9d17a4dd4e38f219837c73b2c5181a445613a1330a431fb02198e5c67c37a27d73a72adacc9cc3d418b4102acbe15bb027360112c146195e18ddf6c3500e68025df3657aeb343207611147728e1fd0641043c3662bfc7299ee850db9d6895982b524842b588ef8c5da7c1514b45bb48d186e9888d34e0003ea638710e4cc513ee631055822b5bb02736010eb0a56e5da55a9d5b4331a6545ba255404aeb5cdd310a4b9b9d1f56478bd3aae649a66fbae0d88d653d039980ab99662b011a7ee5d414820ccc7d32aa9a763a35a2d563bcba69e83d518d3f7fedb91ab260eabb02736010eb0a56e5da55a9d5b4331a6545bd1f3110af1517dfd0ae202be1f56478bd3ad4ec4f87005d2e74d6ec3ee0980ab99662b011a7ee5d414820ccc7d32aa9a763a35a2d563bcba69e83d518d3f7fedb91ab260eabb02736014a28be06a71b1e33fc3477f327746e1d3d6ca8ff39796455d898a724ee54a445349f167ee18f420ecdf67bf1c14ee7f2340dc3ea25b2bdf6dca814bd79140b3ca002c32b35fc5704aa380a7237c5a1678708cf2cb4cf9fe53e69b108bb9ee0b791a5be43923690ec917604e6c028c94bb0fcc705e3728373966f4e35e612458b77933bab7746e2c4c58057d08699f1c38f754e6e09d2e2312f36c661eb068a2f9480b6aa8bd69497c1131272bc5f905842e7134b070a0f1157ed25a72f285bc8652ecda974af13d1c297e57414e269b644e64df9f27d89d81d2fcdd8139b00a34b584251b0766345ee2ab8feb602af72c5f563aa34a982271652d0d2d7321a67c70e3dfcc603274b88c4bcdbb229d299f0b7be62daaa2f5a528a4f4bc9d22cad29610b9c4d2c1c283c455fb4969cbca16f2194bb36a5d2bc4f470a5f95d05389a6d9139937e7c9f6276074bf37604e6c028b358888c66e8f0317a81774b2d6702b7d57a1302fb29c2f11fa4a6aa8bea859e8b550f755aabd9cbdcbdf9352ca965a5ed23b1e0ab45220893dd539672564fbe585096d437ca027c1831405ef0f3297d59cf4532877320a74834eb9533a1a2b25db640b24c9f86c809b1ab5eb139fdfd1bbb027360132bb6a4720ec4d7dd38d63b93d629e813d8ad6aa645129aaa2faa21acbf413f2fa16a0759a406e4d67c358598155a3f72b9454b2a5080010cc99b15d3b9281b81a729a6ee504549871e7ca7e6b8a613153f5d427935eb0048cb0384ca74834eb92e77ba2326533d3304bb6c8164993f0d90136356bd6273fbfa377604e6c025bb1c9a8c0c74ba4b6fcb9b5bac1eb1a58d54e34541a4a7257f243af82b947c23caf08e707c1809abf986142f35aed565612446249e6b421992e1e64e824ec25db053c10e9aca98cdf3615510198827d9b674a53a17b58cad9f851594143b87128ef18a805377e56b4aa3a68cd15b353cec2c43b96a65837e7b3eec09cd8051983a1418d397639ef5b19cc05ae32593f2f6c8413153dbd8af2929c95fc90ebe0ae51f1a610bc39e3a9e606b3f6386cbe9b6b82158de3ff327b1776aa4bbaa17ec93b0976c14f043a6b2a8d4911c559bc046c9f66d9d294e85ed632b9e68b205050ee1c4a3bc62a014ddf95ad2a8e9a33456cd4f3b0b10ee5a9962d62847bb02736014fb58259dca050c51afcecb2fcbb02736014eb39a251c99a0f132fd7e1162bb02736011dfc782f98e4d6d50a86ac8aa0bb027360100f8e1c9945f0ba61288058885bb027360120d38c8891e8b607e217278f0bbb027360134cb55ca9dee75aa723e096c6c4326201277604e6c02187a1c12ae7f955a04b25fba726b43e2936ec09cd80430f4382567cdf2a2a7b71f4a84d687c526dd8139b0091f55f6e4a7c12c734f80277ca9afa9b4a1bb0273600f89f3d5d5aeae64fe262c23199427fa363c6653979f4a34539e35d8139b00b14ae221cf77a68eedad4b9bb02627e687a42b4d2e6c670294574a4c1c6c25d8139b0087d3b9bf8dae66d541594064fea025e8a8031594ef2e566b14584a8946bb35d8139b0087c437ca6d9f846bd558ac13cc203c27fb731a5963ce574c929c0aad35407dd8139b00a714c5aaf09de04929bb30dacc30220c325599a4b7d08a4ff9674fbda12299e54e079e32ac1faea635bd5cd8b2f944df164de3965bb02736015e855390213bc092537661b59860441864ab33496fa1149ff2ce9f7b424533ca9c0f3c65583f5d4c6b7ab9b165f289be2c9bc72cb7604e6c029fdbed14c245f4d566ea8ba45cbfa8b7fa564e44d01a274187633ec8456ea795bcfc7ccba926cb1918188512d6b117985af2868b6ec09cd804ec61623e6e2b5e69abff48b69d7af366e49f1061ef93baacbd3a6f9131750b9c00081138980eeb2a87b23be414ae654aec09cd804ec61623e6e2b5e69abff48b69d7af366e49f1061ef93c60c2bd26f9131750b9c00081138980eeb2a87b23be414ae654aec09cd804ec2086f46dd3dbee4bf0c8ec154e7be8eea73a8442f3deec099678cb2d38ce07197e99784bed4a27ccc3392571f898c88650d029dd8139b007e6684642c184f00912882b53c9ffda878335a914378623eaa704bd6f622994262a659293b708244bd0e6af2ec09cd803f334232160c278048959c23d5502b879261ad48a1bc311f553825eb7b114ca131532c949db841225e8735797604e6c01f73e7d64b02b1182a4aab0dc24815372108d6d0d49018d12bd1c306a3b04452fb34a98ab10b3f793c5e44e3bb027360144491050625bd69a4baa0c79d46552fa018ba3223751110586319f62cedfb3b388995463d9b5808b8fcf00c1523b229729b03d7dc4de1f78809ad8bf1d928608ee8181802d857604e6c025bf179ccbfabb480a6d55fff5cba2d4565942cc22e623202af683ec59dbf677cf18518c7b36b01171f9e0182a476452e53607afb89bc3ef10135b17e3b250c11dd0303005b0aec09cd804b46754737f2b00520da2210c3d7376fb1ca8340e73a461d0e6747d13a642cefde6f0618feb1fc02ebbd67f056c9a186cad6a040494630e3da28ec1c94c4ee90d6746709f150dd8139b0098f4532d706b0f0871c2e53770b0a260a5354933054093451b12102492c059d0110163351c3968661c0c711cb29f1b9694c9d209926f1ebc1a4aa489cec8d21babc9100ff40724913f0fc4bcb61d448bdba87f93d6ddb6b2511c80ac4c64c0cb899c9e39011ab577782380bd344474aad7009cd0b00493ad5e96f277823a5a4f1813d72ec09cd80460cbdba07a03a9bcecbeb9d8a95df6347da5b4c31fb40924b01675090bbc0d6ca58e718a86311d2d1b8b5125406143b09db36ec592a92273b23486eaf24403fd01c831f211d12fa09aaf210a6d2a045edd43fc8bc457729222156912511c80ac4c64c0cb88dcce96891d9d438f2356aeef047017a6888e955ae0139a16009275abd2de4ef0474b49e3027ae5d8139b008b71ab5b8f4075379d951b36caab744d74e4ae487d28807d1157ce86f1b4e9a9ce8a0830fb682b459846f4d4a661e651137f2d819253d3c59e46eb78ba4885927e390819ccee25ea527504302a2fa48fd38a5d920d53b3325b3098fa4e70a393ca16c518192cd3bcfd2608cd46a4ce25fff89b46eab113313527227342c0124eb57a5bc9de08e9693c604f5cbb0273601490b6b41e65542eecc1bdd7f7b70e1858a6c2d6f8db152e69f0c24e54b357403e88abe7455ff0b8d520caf61884ae11f2ccfc3402534b973109c29f7ed929e9e2cf2375bc5d2442c93f1c840ce67712fe9a4872181517d247e9c52ec906a9d9992d984c7d273851c9e50f50ea389669de7e930466a3526712fffc4da3755889989a9391386db1bc275373c804c057ae80979f13115d8139b00810ad2dfadb384478175dba4d9282516195453f26b387c0d2bae50634ae9c1fb2a33aa2f2760b2e78b549fd8de6dda29257cd82ff466a674d67948570fcfa39ea23a03667aa3423ee4de57604e6c01ffdfc61eb6580d7a05cab007a09f32f32e912971c6e1ee1fb400411b28ef68028ec48cc31c9bca215a3640a4b2b2467a96a7abb9d0e58e7f7a35607a8249b6bc5c48d6e45e3523dd3f4425780984ebb0273600ffefe30f5b2c06bd02e55803d04f9979974894b8e370f70fda00208d9477b401476246618e4de510ad1b20525959233d4b53d5dce872c73fbd1ab03d4124db5e2e246b722f1a91ee9fa212bc04c275d8139b007ff7f187ad96035e8172ac01e827ccbccba44a5c71b87b87ed001046ca3bda00a3b12330c726f288568d90292cac919ea5a9eaee7439639fde8d581ea0926daf171235b9178d48f74fd1095e02613aec09cd803ffbf8c3d6cb01af40b95600f413e65e65d2252e38dc3dc3f6800823651ded0051d89198639379442b46c814965648cf52d4f5773a1cb1cfef46ac0f504936d78b891adc8bc6a47ba7e884af01309d7604e6c01ffdfc61eb6580d7a05cab007a09f32f32e912971c6e1ee1fb400411b28ef68028ec48cc31c9bca215a3640a4b2b2467a96a7abb9d0e58e7f7a35607a8249b6bc5c48d6e45e3523dd3f4425780984ebb027360154421cdce7a7ac1c4c5bd3b10b77d465ef2ce723c601649bda2fa6cdaab8343a3158127b87ed001046ca3bda00a3b12330c726f288568d90292cac919ea5a9eaee7439639fde8d581ea0926daf171235b9178d48f74fd1095e02613aec09cd805510873739e9eb071316f4ec42ddf5197bcb39c8f1805926f68be9b36aae0d0e8c56049ee1fb400411b28ef68028ec48cc31c9bca215a3640a4b2b2467a96a7abb9d0e58e7f7a35607a8249b6bc5c48d6e45e3523dd3f4425780984ebb027360154421cdce7a7ac1c4c5bd3b10b77d465ef2ce723c601649bda2fa6cdaab8343a3158127b87ed001046ca3bda00a3b12330c726f288568d90292cac919ea5a9eaee7439639fde8d581ea0926daf171235b9178d48f74fd1095e02613aec09cd805510873739e9eb071316f4ec42ddf5197bcb39c8f1805926f68be9b36aae0d0e8c56049ee1fb400411b28ef68028ec48cc31c9bca215a3640a4b2b2467a96a7abb9d0e58e7f7a35607a8249b6bc5c48d6e45e3523dd3f4425780984ebb027360154421cdce7a7ac1c4c5bd3b10b77d465ef2ce723c601649bda2fa6cdaab8343a3158127b87ed001046ca3bda00a3b12330c726f288568d90292cac919ea5a9eaee7439639fde8d581ea0926daf171235b9178d48f74fd1095e02613aec09cd805510873739e9eb071316f4ec42ddf5197bcb39c8f1805926f68be9b36aae0d0e8c56049ee1fb400411b28ef68028ec48cc31c9bca215a3640a4b2b2467a96a7abb9d0e58e7f7a35607a8249b6bc5c48d6e45e3523dd3f4425780984ebb02736015975463b682fdcdd244acfb31175cb8c3caca759dc955d2748e925ceb340444b99658866582dc94b9bfb6b09552b28c92784e115e489c8c96c86eb064f0fe5e11831e6f04f663aa1bb4c071f27a270e0cc128718efab2c2209f8620c3ce5830a86864e1370adfd78b4127c882d01e72c28703432729f056fec06208b3137080d0c9da9815bfb21c022cc51ca034327eb404598b3b004598d3fbb02736015ba67dca287251e38c5207352a7695a5784cbd930af95f9d1a212614e22e64541e76c067131757cbcd6a08b95858b3b827c905cda493d01d888934c6e6901b302021ece2e2d83b67d849073a9db620e54b53e01971be5c4209f8620c3ce5830a86864e1370adfd78b4127c882d01e72c28703432729f056fec06208b3137080d0c9da9815bfb21c022cc51ca034327eb404598b3b004598d3fbb0273601598d0a0b28331dcb0c4b36f41375d8ca6ceca91b46b95d633dfc25d69587f44cf92e7e6650c2770bbd37d111567a840a2772f25ea48c91eefc87062119901df70481ea0fc2443aa94fb00735955968e41a207d195ece8b8209f8620c3ce5830a86864e1370adfd78b4127c882d01e72c28703432729f056fec06208b3137080d0c9da9815bfb21c022cc51ca034327eb404598b3b004598d3fbb027360159d1e57f683b48fa344c19be4b75f15b78ccabccb8215dafa5df25df1310644dfe16c0666a02d1cbbd37d11156d61556277d8913e48dd872dc887daeb010242263a1e9a47e823b401155c73925cd00e46cbd9d196d586a2209f8620c3ce5830a86864e1370adfd78b4127c882d01e72c28703432729f056fec06208b3137080d0c9da9815bfb21c022cc51ca034327eb404598b3b004598d3f i⟩⟩
end Iris71.Geo.Radial
end

/- AtlasVoteEarlier71 -/
section
set_option maxHeartbeats 54000000
set_option maxRecDepth 46000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
open Iris71.Dual.Data
def select880 : ℕ → ℕ := Iris71.Certificate.entry 6 0x75861860820820821d75961861861820820820876061861861820820820876061861861820820820876161860820820820841d65861861820820820820820841d818618608208208208208215969b71c09c08208208208208515965b71c70270208208208208208214575d08208208208208208208208208515d74208208208208208208208208214515e7e082008208208208208208214514579e79f8208200820820820820820820820c31458618620820820820820820820820820830c51618620820820820820820820820820876165861861861820820820871861861860820820871861861860820820851d658618618208208208214718618608208208208208565b71c70208208208208208575d8c20820820820820820820c57630820820820820820820830c58610820820820820820820820831458610820820820820820820820820c30c39218420820820820820820820820c30c39210820820820820820820820a59659618629a69a69a69809a69a69a69a59659658618a69a69a69a60269a69a69a69a59659658618a69a69a69a69a69a69a69a69659659618629a69a69a60269a69a69a69819e60419e61d61861861820821d6186186186082087186186186182082a181861820820a860618618208208460218608208208565a70208208208565c70208208208315d7420820820820820c39210820820820820c39220820820820820830e48820820820820829659659690000000000009a69a69a69659659659670000000000269a69a69a69659659659670000000000269a69a69a69659659679e70000000000009a69a69a69659659679e70000000000009a69a69a69659659679e70000000000009a69a69a60410659659e70000000000009a69a69a69810419659679c00000000009a69a69a69810419659679c00000000009a69a69a69810410419e79810410419e79e60410410410679e79c09875861860820d61820836020821c618208214718608208512a08208208565c08208215969c0820820c57420820820830e10820820820830e10820820820830e10820820820a59679c00009a69819659679c00009a69a60659659e70000269a69819659670000269a69810659679c00009a69a60410419e79e70000269a69a69a69810410679e79c00009a69a69a69810410679e79c00009a69a69a69810410679e79c00000269a69a69a60410679e79e70000009a69a69a69a69810419e79e79c00000269a69a69a69a60410419e79c00000009a69a69a69a60410419e79c00000009a69a69a69a60410419e79c00000009a69a69a69a60410410419e79e70000000009a69a69a69a69810410410679e79c00000000269a69a69a69a69810410410679e79c00000000269a69a69a69a69810410410419e79e70000000269a69a69a69a69a60410410419e79e70000000269a69a69a69a69a69a69810410410679e79c00000009a69a69a69a69a69a69a60410410410679e79c00000009a69a69a69a69a69a69a60c70820c70820c608214208215c0820c50820838420820e10820838820829659c09a69819659c09a69819670009a69819670009a69810410679e79c09a69a60410419e79e70269a69810410679e79e69a69a60410419e70269a69a60410419e70269a69a60410419e79c09a69a69810679c00269a69a60419e70009a69a69810679c00269a69a60410410419e70009a69a69a69810410410679c00269a69a69a60410410419e70009a69a69a69810410419e79e79e79c00000000000000000000000000000410410679e79e79c00000000000000000000000000000000010410419e79e79e70000000000000000000000000000000000410410419e79e79e79c000000000000000000000000000000000b2cb2cb2ca28a28a28aaecb6ebf0c30c30c31c71c71c71cb3d35db7c30c30c30c71c71c71c72cf4d76df0c30c30c31c71c71c71cb3d35db7c30c30c30c71c71c71c72cf4d76df0c30c30c31c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db75145145145145134d34d34d34924913cd38d34c30c30c3155555555145145145145134d34d34d34924913cd38d34c30c30c3155555555145145145145134d34d34d34924903cd38d34c30c30c3155555555145145145145134d34d34d34924903cd38d34c30c30c315555555
theorem outside880 : Outside catalog880 15803 1000 9 8 = true := by decide +kernel
theorem verified880 : book880.certified catalog880 15803 1000 select880 = true := by decide +kernel
end Iris71.Geo.Radial
end
end
end
