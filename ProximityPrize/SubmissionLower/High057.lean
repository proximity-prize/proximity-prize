-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.High056

set_option autoImplicit false
set_option Elab.async false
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
    (1-x)*((1-v₀)*shortSeries (x*v₀)) ≤ 1-v₀ := by
  have hp : 0 ≤ shortSeries (x*v₀) := by unfold shortSeries;positivity
  have hl := mul_le_mul_of_nonneg_right (sub_le_sub (le_refl (1:ℚ)) (mul_le_of_le_one_right hx hw)) hp
  rw [mul_left_comm]
  apply mul_le_of_le_one_right (sub_nonneg.mpr hw)
  apply hl.trans
  rw [shortSeries,show (1-x*v₀)*(1+x*v₀+(x*v₀)^2+(x*v₀)^3+(x*v₀)^4) = 1-(x*v₀)^5 by ring]
  exact sub_le_self _ (by positivity)
omit [Infinite F] in
theorem LayerData.leak (p : LayerData e lim D 5 R d) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hv : 0 ≤ v₀) (hw : v₀ ≤ 1) (hr : v₀^5 ≤ R) :
    (1-x) * stream (dropScale x) 5 (ratio d) ≤ 1-v₀ := by
  have h := p.interpolate hv hr
  have h₀ := sub_nonneg.mpr hu
  apply le_trans _ (shortSeries_bound hx hu hv hw)
  apply mul_le_mul_of_nonneg_left _ h₀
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
    (1-(b₀-x₀)/(a-x₀)) * (∑ i ∈ U, rise a x₀ (low i) (q i) (k i) 5) ≤ 1-v₀ := by
  subst D
  have hp := sub_pos.mpr (ha.trans_lt hb)
  have hu := div_nonneg (sub_nonneg.mpr ha) hp.le
  have hl : (b₀-x₀)/(a-x₀) ≤ 1 := (div_le_one hp).mpr (sub_le_sub hb.le le_rfl)
  have heq : d 0 = spaceMass 5 lim := p.volume
  have hc := H.sum (z:=fun _ => x₀) (q:=q) (k:=k) (low:=low) ht p.stage he hn
    (by rw [heq];exact hh) hd hy (Factors.drop hu)
    (fun i hi => Balance.drop (ha.trans_lt hb) ha (hq i hi))
  exact (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hl)).trans (p.leak hu hl hv hw hr)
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
def lowerFifth : ℕ → ℕ := entry 14 0x9c227009be26f09ba26e09b626d09b226c09ae26b09aa26a09a5e68f9a1e67f99da66e999a65d995664d991263c98ce62a988a619984660897fe5f797ba5e597725d3972a5c196e25af969a59d965258b960a57995be5669576554952a54194de52e949251b944650793fa4f493aa4e0935e4cd930e4b992be4a5926e490921a47c91ca4679176452912243e90ce428907a41390223fd8fca3e88f763d28f1e3bb8ec23a58e6a38e8e0e3778db23608d563498cf63318c9a31a8c3a3018bd62e98b762d18b122b88aae29e8a4a28589e226b897a251891223788a621c883e20187ce1e687621ca86f21ae8682191860e175859a157852613a84ae11c84320fd83ba0de833e0bf82be09f823e07f81ba05e813603c80ae01a8025ff87f99fd57f0dfb17e7df8c7de9f677d55f427cbdf1b7c21ef47b81ecc7ae1ea37a39e797991e4f78e5e237835df77781dc976c9d9a7609d6a7549d397481d0673b5cd272e1c9d7209c667129c2d7041bf26f51bb66e5db776d5db366c51af26b3daac6a1da6268f1a1667b99c5666d970651191763a58b9621d854607d7e95ec17755ce16f85ad566f58955d8561552e534146c4ffd3884c11270471d1004034ecd3388000
def rootFifth (j : ℕ) := (lowerFifth j:ℚ)/10000
theorem lower_ok : allN 256 (fun j => decide
    (lowerFifth j ^ 5 * 256 ≤ 10000^5*j ∧ lowerFifth j ≤ 10000)) = true := by decide +kernel
theorem lower_sum : 2124800 ≤ sumN 256 lowerFifth := by decide +kernel
theorem root_lower (j : ℕ) (hj : j < 256) : (rootFifth j)^5 ≤ strip 256 j ∧ rootFifth j ≤ 1 := by
  have h := of_decide_eq_true (allN_eq.mp lower_ok _ hj)
  rw [rootFifth,div_pow,strip]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm (j:ℚ)]
    exact_mod_cast h.1
  rw [div_le_one (by norm_num)]
  exact_mod_cast h.2
theorem add_divs (f : ℕ → ℚ) (x : ℚ) :
    (∑ j ∈ range 256, f j / x) = (∑ j ∈ range 256, f j) / x := by
  simp only [div_eq_mul_inv,sum_mul]
theorem root_total : ∑ j ∈ range 256, (1-rootFifth j) ≤ 256*(17/100:ℚ) := by
  have hh : (2124800:ℚ) ≤ ∑ j ∈ range 256, (lowerFifth j:ℚ) := by
    have h := lower_sum
    rw [sumN_eq] at h
    exact_mod_cast h
  simp only [sum_sub_distrib,rootFifth,add_divs,sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith only [hh]
theorem fifth_integral (hz : 0 ≤ z) (hx : 0 ≤ x)
    (h : ∀ i < rows.n, z < rows.level i → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v^5 < rows.R i →
      (rows.level i-z)*x ≤ 1-v) : (μ-z)*x ≤ 17/100 := by
  rcases hx.eq_or_lt with h₀|h₀
  · rw [← h₀,mul_zero];norm_num
  let width := fun j => z+(1-rootFifth j)/x
  have hh : ∀ j < 256, rows.Width (strip 256 j) (width j) := by
    intro j hj
    have hv := root_lower j hj
    have hp := div_nonneg (sub_nonneg.mpr hv.2) hx
    refine ⟨add_nonneg hz hp,?_⟩
    intro i hi hR
    rcases le_or_gt (rows.level i) z with he|he
    · exact he.trans (le_add_of_nonneg_right hp)
    exact sub_le_iff_le_add'.mp ((le_div_iff₀ h₀).mpr (h i hi he _ (by unfold rootFifth;positivity)
      hv.2 (hv.1.trans_lt hR)))
  have he := rows.integrate (by decide : 0 < 256) hh
  simp only [width,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_divs] at he
  push_cast at he
  have hh' := (le_div_iff₀ h₀).mp (sub_le_iff_le_add'.mpr he)
  linarith only [hh',root_total]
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
    (μ-b₀) * ∑ i ∈ U, ℓ i ≤ 17/100 := by
  apply fifth_integral (rows:=rows) hb (sum_nonneg ho)
  intro i hi h₀ v hv hw hr
  obtain ⟨t,d,ht,he,hs⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hp := leak_layer h.clock ht hs he rfl hn (hh _ h₀) (hd _ h₀) (hy _ h₀)
    (hq _ h₀) ha h₀ hv hw hr.le
  have h₁ := sub_pos.mpr (ha.trans_lt h₀)
  have h₂ := sub_nonneg.mpr ((div_le_one h₁).mpr (sub_le_sub h₀.le (le_refl x₀)))
  have heq : rows.level i-b₀ = (1-(b₀-x₀)/(rows.level i-x₀))*(rows.level i-x₀) := by
    rw [sub_mul,one_mul,div_mul_cancel₀ _ h₁.ne'];ring
  rw [heq,mul_assoc,mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum (hg _ h₀)) h₂).trans hp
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
def area5 (P : Ideal R) (d : ℕ) := deg P wideBox/11003^d
def normal5 (b₁ G C d : ℕ) := C^b₁*G^(5-d-b₁)
def fiveCost (b₁ : ℕ) (E : ℚ) (P : Ideal R) (d : ℕ) :=
  area5 P d/(house*E^(5-d-b₁))
theorem house_pos : 0 < house := by norm_num [house,Dual.A,Dual.B,Dual.V]
theorem area5_nn (P : Ideal R) (d : ℕ) : 0 ≤ area5 P d :=
  div_nonneg (deg_nonneg (padded_good ..) _) (by positivity)
theorem fiveCost_nn (he : 0 < E) : 0 ≤ fiveCost b₁ E P d :=
  div_nonneg (area5_nn ..) (mul_pos house_pos (pow_pos he _)).le
theorem house_eq : (spaceMass 5 limits:ℚ) = house*11003^5 := by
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
  have he₂ : (11003:ℚ)^5 = 11003^d * 11003^(5-d) :=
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
    (∑ i ∈ U₀, area5 (M i) d*width5 d (t i)) ≤ 27/10 * (house*E^(5-d-b₁)) := by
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
  have hu' : (∑ i ∈ U₀, fiveCost b₁ E (M i) d * width5 d (t i)) ≤ 27/10 := by
    have he : val 13611000 - minCut = 635/10000 := by
      norm_num [minCut,start,Dual.val,Dual.unit,Certificate.rat]
    rw [he] at hu
    linarith only [hu]
  simp only [fiveCost,div_mul_eq_mul_div,← sum_div] at hu'
  exact (div_le_iff₀ (mul_pos house_pos (pow_pos ss.scale.large _))).mp hu'
theorem Survey.late_flat (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hd : d ≤ 2) (hb : d+b₁ ≤ 5) (hn : Set.InjOn M U₀)
    (hl : ∀ i ∈ U₀, Late N C (M i) d middle)
    (hp : ∀ i ∈ U₀, Nonempty (Probe N whole (M i) 5 (normal5 b₁ G C d))) :
    (∑ i ∈ U₀, area5 (M i) d) ≤ 27/10 * (house*Dual.E₁^(5-d-b₁)) / width5 d middle := by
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
    (Γ.card:ℚ) ≤ 437/100*Census.scale := by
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
    (∑ i ∈ U₀, curveLoss (M i) (t i)) ≤ 147/100*Census.scale := by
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
    surfaceLoss P ≤ 40000000000 * secondPane.payment E Dual.gap (τ-start) P 1 := by
  change surfaceN P + 800000*surfaceJ P ≤ 40000000000 * ((τ-start)*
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
    (∑ i ∈ U₀, surfaceLoss (M i)) ≤ 2/1000*Census.scale := by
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
    (∑ i ∈ U₀, area5 (M i) 1) ≤ 46500000000000 :=
  (ss.late_flat (d:=1) (b₁:=1) sd (by decide) (by decide) hn hl
    (fun i hi => (hl i hi).threeJets ss.weights)).trans (by
      norm_num [width5,lastAt,start,middle,minCut,Dual.val,Dual.unit,Certificate.rat,house,
        Dual.A,Dual.B,Dual.V,Dual.E₁])
theorem Survey.late_surfaces (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : Set.InjOn M U₀) (hl : ∀ i ∈ U₀, Late N C (M i) 2 middle) :
    (∑ i ∈ U₀, area5 (M i) 2) ≤ 7050000000 :=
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
    (∑ i ∈ I₀, kidLoss (t₀ i) i) ≤ 148/100*Census.scale := by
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
