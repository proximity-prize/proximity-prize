-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky064

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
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
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial Finset
open Iris71.Geo
open scoped Classical
variable {h a b G C n r d l : ℕ} {N : Net Ω (Fin 5)} {P : Ideal R}
variable {τ F : Type} [Field F] [Algebra Ω F] [Finite τ]
variable {π : R →ₐ[Ω] MvPolynomial τ F} {J : Ideal (MvPolynomial τ F)}
variable {axis : Bool}
theorem Weigh.one4 (q : Weigh N G C) (hπ : Restriction π) (hj : J.IsPrime)
    (h : OneLight (J.comap π)) (hd : dim (J.comap π) = 4)
    (hn : dim J+r = dim (J.comap π)) (hn' : 5 = n+r) :
    ∃ Q : Probe N π J n C, Accounts Q r := by
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨i,hi,hw⟩ : ∃ i, pderiv i f ∉ J.comap π ∧ N.w i = C := by
    rcases hg with ht|ht
    · exact ⟨3,ht,q.first⟩
    · exact ⟨4,ht,q.second⟩
  have he : (univ.erase i).card = 4 := by simp
  refine get_exact_probe (u:=univ.erase i) hπ hj q.valid ?_ (fun j _ => q.high j)
    (by omega) hn ((Fintype.card_fin _).trans hn') ?_
  · let := hj.comap π
    apply exp_one (f:=f) N.bound
    · rwa [ker_geomPoint]
    · rwa [ker_geomPoint]
  · erw [exp_erase N.w (mem_univ i)]
    rw [he,hd,hw,show normalProduct N.w univ = 1 by simp [normalProduct],one_mul,
      show 4-4=0 by decide,pow_zero,mul_one]
end Atlas71.Physical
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
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last

def divLevel (P : Ideal R) := if OneLight P then 1 else 0
def divWeight (E : ℚ) (P : Ideal R) := fiveCost (divLevel P) E P 4

theorem Pick.divSite (h : Pick N C p P) (ss : Survey N G C E p tab) (hd : dim P = 4)
    (hb : gate p ≤ b) (a : ℚ) :
    Site N whole wideBox (unitC C) (spaceMass 5 limits) 5 P b (divWeight E P) 4 (fun _ => a) := by
  have hv : 4+divLevel P ≤ 5 := by unfold divLevel; split <;> decide
  have hp : Nonempty (Probe N whole P 5 (normal5 (divLevel P) G C 4)) := by
    unfold divLevel
    split
    · obtain ⟨Q,_⟩ := ss.weights.one4 (π:=whole) (restriction_id ..) h.prime (by assumption) hd
        (n:=5) (r:=0) rfl rfl
      simp only [normal5,show 5-4-1=0 from rfl,pow_zero,pow_one,mul_one]
      exact ⟨Q⟩
    letI := h.prime.comap whole
    refine get_probe (u:=univ) (restriction_id ..) h.prime ss.weights.valid
      (solves_all _ _) (fun i _ => ss.weights.high i)
      (by change dim P ≤ _;simp [hd]) (r:=0) rfl (Fintype.card_fin _) ?_
    change normalProduct N.w univ * G ^ ((univ : Finset (Fin 5)).card - dim P) ≤ _
    simp [normalProduct,hd,normal5]
  refine ⟨hd,fiveCost_nn ss.scale.large,⟨_,hp,(five_mass ss.scale hv).le⟩,?_,?_⟩
  · have ht := h.small
    rw [hd,cutoff,if_pos rfl] at ht
    exact ht.trans hb
  intro J hj hJ hu
  have := dim_strict hj hJ h.prime.ne_top
  omega

def seedCharge (F : R) : ℚ := 444/100*staticFee slots F + 636/10000*wt (seedF slots 1) F
theorem seedCharge_base (F : R) : 444/100*staticFee slots F ≤ seedCharge F :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
theorem seedCharge_nn (F : R) : 0 ≤ seedCharge F :=
  le_trans (mul_nonneg (by norm_num) (area_pos _ _)) (seedCharge_base _)
theorem DivisorBox.principal_cost (hf : F ≠ 0) (hd : dim (Ideal.span {F}) = 4) :
    seedCharge F ≤ area5 (Ideal.span {F}) 4/house := by
  have hs : Sharp wideBox (envelope slots F) F :=
    box_sharp slots (D:=88024) (m:=14448) (by decide) _ hf
  have he : Multi.price slots wideBox 4 F = deg (Ideal.span {F}) wideBox := by
    unfold Multi.price deg mixed
    rw [hd,hs.symbol (n:=4) (padded_ample slots Ω limits) (padded_good ..)
      (envelope_good ..) (by rw [dim_zero_ideal];decide)]
  have hu := unit5 (E:=slots) limits hf
  rw [Multi.normalized,house_eq,he,spaceVolume] at hu
  have hn := area_pos (wt (jetF slots) F) (wt (idxF slots) F)
  norm_num [seedCharge,area5,staticFee,limits,house,Dual.A,Dual.B,Dual.V] at hu ⊢
  linarith only [hu,hn,Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 0) F),
    Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) F)]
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
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last

variable {ω : Ideal R → ℚ} {m₀ : ℚ}

theorem Survey.blended_total (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hm : gate p < m₀) (hu : m₀ < val p.mass)
    (hp : ∀ i ∈ I₀, Pick N C p i)
    (hl : ∀ i ∈ I₀, dim i ≠ 4 → dim i ≤ 1 ∧ TwoLight i ∧ Late N C i (dim i) (ω i)) :
    (m₀ - gate p + 1673/10000*gate p) *
      ((∑ i ∈ I₀, if dim i = 4 then 0 else jointShare E i (dim i) (ω i)) +
      ((m₀-gate p)/m₀)*∑ i ∈ I₀, if dim i = 4 then divWeight E i else 0) ≤ 1673/10000 := by
  have hb : minCut ≤ gate p := by
    have h := sd.first
    unfold gate minCut
    linarith
  refine Focus.blended (L:=id) (U:=I₀) (b₀:=gate p)
    (z:=fun i => if dim i = 4 then gate p else markAt (dim i))
    (q:=fun i => if dim i = 4 then divWeight E i else fiveCost 2 E i (dim i))
    (k:=dim)
    (y₀:=fun i a j => if dim i = 4 then a else stair (ω i) a j)
    (ℓ:=fun i => if dim i = 4 then 0 else jointShare E i (dim i) (ω i))
    (fun i => if dim i = 4 then divWeight E i else 0) ss.five
    (fun i hi j hj => (hp i hi).antichain (hp j hj)) ?_ ?_ ?_ ?_ ?_
    (minCut_pos.le.trans hb) ?_ ?_ hm hu ?_
  · intro a ha i hi
    by_cases hd : dim i = 4
    · simp only [hd,ite_true]
      exact (hp i hi).divSite ss hd le_rfl a
    simp only [if_neg hd]
    obtain ⟨hn,hq,ht⟩ := hl i hi hd
    exact ht.site ss.scale (by omega) (ht.both ss.weights (by omega) hq) a
  · intro a ha i hi j hj hk
    by_cases hd : dim i = 4
    · simpa only [hd,ite_true] using ha.le
    simp only [if_neg hd]
    obtain ⟨hn,hq,ht⟩ := hl i hi hd
    exact reach (by omega) ht.lower (hb.trans_lt ha) j hj hk
  · intro a _ i _;split <;> exact le_rfl
  · intro a ha i hi j hj hk hx
    by_cases hd : dim i = 4
    · omega
    simp only [if_neg hd]
    exact (under (hl i hi hd).2.2.upper j hx).trans hb
  · intro i hi
    split
    · exact ⟨minCut_pos.le.trans hb,le_rfl⟩
    rename_i hd
    have he := (hl i hi hd).1
    refine ⟨?_,(mark_le (by omega)).trans hb⟩
    rcases he.eq_or_lt with h|h
    · rw [h];exact lastAt_pos.le
    rw [show dim i = 0 by omega];exact le_rfl
  · intro i hi;split
    · exact le_rfl
    rename_i hd
    exact joint_nonneg ss.scale.large (hl i hi hd).2.2.lower
  · intro i _;split
    · exact fiveCost_nn ss.scale.large
    exact le_rfl
  intro a ha i hi
  by_cases hd : dim i = 4
  · simp only [hd,ite_true,mul_zero,zero_add]
    simp [rise,mul_comm]
  simp only [if_neg hd,mul_zero,add_zero]
  obtain ⟨hn,_,ht⟩ := hl i hi hd
  exact joint_le ss.scale.large hn ht.lower ht.upper (hb.trans_lt ha)
theorem Regular.mixed_bill {p₁ : ℚ} (q : Regular N C p g w₀ Γ Δ cut)
    (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hm : gate p < m₀) (hu : m₀ < val p.mass)
    (hc : p₁*Census.scale ≤ jointPrice*((m₀-gate p)/m₀))
    (hmax : jointPrice*(1673/10000) ≤ x*Census.scale*(m₀-gate p+1673/10000*gate p)) :
    ((pointsOnly Γ cut).card:ℚ) + curveBill (kids Δ cut)
      (fun i => activeTime N C (seating N C i)) +
      p₁*Census.scale*(∑ i ∈ (divOnly Γ cut).image cut, divWeight E i) ≤ x*Census.scale := by
  let picks₀ := (pointsOnly Γ cut).image cut
  let picks₁ := curvePart (kids Δ cut)
  let t' := fun i => activeTime N C (seating N C i)
  let ω := fun i => if dim i = 0 then middle else t' i
  have hs (v) (hv : v ∈ pointsOnly Γ cut) : cut v = stamp g w₀ v := by
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact prime_eq_of_dim (q.has v h).prime (stamp_prime g w₀ v).ne_top (q.onMark v h)
      (by rw [h'];exact Nat.zero_le _)
  have hx (i) (hi : i ∈ picks₀) : Pick N C p i ∧ dim i = 0 ∧ TwoLight i := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact ⟨q.has v h,h',by rw [hs v hv];exact stamp_light ..⟩
  have hy (i) (hi : i ∈ picks₁) : Pick N C p i ∧ dim i = 1 ∧ TwoLight i ∧ Late N C i 1 (t' i) := by
    obtain ⟨h₀,h₁⟩ := q.terminals.bottom hi
    have hv : i ∈ kids Δ cut := (mem_filter.mp hi).1
    have hl := Late.of_child (k:=0) (.inl ⟨rfl,h₀⟩) h₁ sd
      (q.terminals.low i hv).le (q.terminals.high i hv)
    exact ⟨(q.kid hv).1,hl.dimP,h₀.light,hl⟩
  have pick (i) (hi : i ∈ picks₀ ∪ picks₁) : Pick N C p i ∧ dim i ≤ 1 ∧ TwoLight i ∧
      Late N C i (dim i) (ω i) := by
    dsimp only [ω]
    rcases mem_union.mp hi with h|h
    · obtain ⟨hp,hd,hl⟩ := hx i h
      rw [ite_eq_left hd]
      exact ⟨hp,by omega,hl,hp.late sd (by omega)⟩
    obtain ⟨hp,hd,hl,ht⟩ := hy i h
    rw [hd,ite_eq_right (by decide : ¬(1:ℕ)=0)]
    exact ⟨hp,le_rfl,hl,ht⟩
  let divs := (divOnly Γ cut).image cut
  have hv (i) (hi : i ∈ divs) : Pick N C p i ∧ dim i = 4 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact ⟨q.has v h,h'⟩
  have ha (i) (hi : i ∈ picks₀ ∪ picks₁) : dim i ≠ 4 := by
    have := (pick i hi).2.1
    omega
  have hd : Disjoint (picks₀ ∪ picks₁) divs :=
    disjoint_left.mpr (fun i hi hj => ha i hi (hv i hj).2)
  have hh := ss.blended_total (I₀:=(picks₀ ∪ picks₁) ∪ divs) (ω:=ω) sd hm hu
    (fun i hi => (mem_union.mp hi).elim (fun h => (pick i h).1) (fun h => (hv i h).1))
    (fun i hi hn => (pick i ((mem_union.mp hi).resolve_right (fun h => hn (hv i h).2))).2)
  have split_sum (u w : Ideal R → ℚ) :
      (∑ i ∈ (picks₀ ∪ picks₁) ∪ divs, if dim i = 4 then u i else w i) =
      (∑ i ∈ picks₀ ∪ picks₁, w i) + ∑ i ∈ divs, u i := by
    rw [sum_union hd]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => if_neg (ha i hi))
      (sum_congr rfl fun i hi => if_pos (hv i hi).2)
  rw [split_sum (fun _ => 0) (fun i => jointShare E i (dim i) (ω i)),
    split_sum (divWeight E) (fun _ => 0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hh
  have hn : 0 ≤ jointPrice := by norm_num [jointPrice,Census.scale]
  have hx' : 0 < gate p := by
    have hh' := Dual.val_nn p.gap
    unfold gate
    have hs' : 0 < start := by norm_num [start,Dual.val,Dual.unit,Certificate.rat]
    positivity
  have hb : jointPrice*((∑ i ∈ picks₀ ∪ picks₁, jointShare E i (dim i) (ω i))+
        ((m₀-gate p)/m₀)*∑ i ∈ divs, divWeight E i) ≤ x*Census.scale := by
    apply le_of_mul_le_mul_right _ (show 0 < m₀-gate p+1673/10000*gate p from
      add_pos (sub_pos.mpr hm) (by positivity))
    linarith only [hmax,mul_le_mul_of_nonneg_left hh hn]
  have hdis : Disjoint picks₀ picks₁ := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have h := (hx i hi).2.1
    have h' := (hy i hj).2.1
    omega
  have hcard : picks₀.card = (pointsOnly Γ cut).card := by
    apply card_image_of_injOn
    intro i hi j hj he
    rw [hs i hi,hs j hj] at he
    exact stamp_inj g w₀ he
  rw [mul_add,mul_sum,←mul_assoc] at hb
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hc
    (sum_nonneg (s:=divs) (fun i _ => show 0 ≤ divWeight E i from fiveCost_nn ss.scale.large)))) hb
  rw [sum_union hdis]
  refine add_le_add ?_ ?_
  · rw [← hcard,show (picks₀.card:ℚ) = ∑ _ ∈ picks₀, (1:ℚ) by simp]
    refine sum_le_sum fun i hi => ?_
    have hd := (hx i hi).2.1
    rw [show ω i = middle by exact ite_eq_left hd,hd]
    exact joint_point ss sd (hx i hi).1.prime
  unfold curveBill
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,hd,_,hl⟩ := hy i hi
  rw [show ω i = t' i by exact ite_eq_right (by omega),hd]
  exact joint_line ss sd hd hl.lower
end Iris71.Geo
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
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last

variable {ω : Ideal R → ℚ} {m₀ : ℚ}


def quickStep (p : Parameters) (a : ℚ) (j : ℕ) := if j = 4 then gate p else a

structure Quick (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters) (P : Ideal R)
    : Prop extends Fast N C p P where
  clear : ∀ J : Ideal R, J.IsPrime → J < P → dim J = 4 → gate p < age N C J

theorem Quick.advance (hf : Quick N C p P) (ss : Survey N G C E p tab) (a : ℚ) :
    Site N whole wideBox (unitC C) (spaceMass 5 limits) 5 P stopAt (fiveCost (divLevel P) E P 3)
      3 (quickStep p a) := by
  have hb : 3+divLevel P ≤ 5 := by unfold divLevel; split <;> decide
  have hq : Nonempty (Probe N whole P 5 (normal5 (divLevel P) G C 3)) := by
    unfold divLevel
    split
    · exact hf.toFast.advance_one ss.weights (by assumption)
    exact hf.toFast.advance_raw ss.weights
  refine ⟨hf.dimP,fiveCost_nn ss.scale.large,⟨_,hq,(five_mass ss.scale hb).le⟩,hf.early.1,?_⟩
  intro J hj hJ hu
  have hd := dim_strict hj hJ hf.prime.ne_top
  rw [hf.dimP] at hd
  have he : dim J = 4 := by omega
  rw [he]
  exact (hf.clear J hj hJ he).le

theorem Survey.speed (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hm : gate p < m₀) (hu : m₀ < val p.mass)
    (h₃ : ∀ i ∈ I₀, Quick N C p i)
    (h₄ : ∀ i ∈ J₀, Pick N C p i ∧ dim i = 4) :
    (m₀-gate p+1673/10000*(gate p-stopAt))*
      ((∑ i ∈ I₀, fiveCost (divLevel i) E i 3 * (gate p-stopAt))+
      ((m₀-gate p)/(m₀-stopAt))*∑ i ∈ J₀, divWeight E i) ≤ 1673/10000 := by
  have hs : stopAt ≤ gate p := by
    apply stop_lt.le.trans
    have h := sd.first
    unfold gate minCut
    linarith
  have hn : ∀ i ∈ I₀ ∪ J₀, ∀ j ∈ I₀ ∪ J₀, i ≤ j → i = j := by
    intro i hi j hj h
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact prime_eq_of_dim (h₃ i hi).prime (h₃ j hj).prime.ne_top h
        (by rw [(h₃ i hi).dimP,(h₃ j hj).dimP])
    · exact prime_eq_of_dim (h₃ i hi).prime (h₄ j hj).1.prime.ne_top h
        (by rw [(h₃ i hi).dimP,(h₄ j hj).2];decide)
    · by_contra hh
      obtain ⟨hp,hd⟩ := h₄ i hi
      have ht := hp.small
      rw [hd,cutoff,if_pos rfl] at ht
      exact ht.not_gt ((h₃ j hj).clear _ hp.prime (lt_of_le_of_ne h hh) hd)
    exact (h₄ i hi).1.antichain (h₄ j hj).1 h
  have hd : Disjoint I₀ J₀ := by
    refine disjoint_left.mpr (fun i hi hj => ?_)
    have := (h₃ i hi).dimP
    have := (h₄ i hj).2
    omega
  have hh (i) (hi : i ∈ I₀ ∪ J₀) (h : i ∉ J₀) := h₃ i ((mem_union.mp hi).resolve_right h)
  have split_sum (u w : Ideal R → ℚ) :
      (∑ i ∈ I₀ ∪ J₀, if i ∈ J₀ then u i else w i) =
      (∑ i ∈ I₀, w i) + ∑ i ∈ J₀, u i := by
    rw [sum_union hd]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => if_neg (disjoint_left.mp hd hi))
      (sum_congr rfl fun i hi => if_pos hi)
  have hv := Focus.offset (L:=id) (U:=I₀ ∪ J₀) (b₀:=gate p) (x₀:=stopAt)
    (z:=fun i => if i ∈ J₀ then gate p else stopAt)
    (q:=fun i => if i ∈ J₀ then divWeight E i else fiveCost (divLevel i) E i 3)
    (k:=fun i => if i ∈ J₀ then 4 else 3)
    (y₀:=fun i a j => if i ∈ J₀ then a else quickStep p a j)
    (ℓ:=fun i => if i ∈ J₀ then 0 else fiveCost (divLevel i) E i 3 * (gate p-stopAt))
    (fun i => if i ∈ J₀ then divWeight E i else 0) ss.five hn
    (by
      intro a ha i hi
      by_cases hj : i ∈ J₀
      · simp only [if_pos hj]
        exact (h₄ i hj).1.divSite ss (h₄ i hj).2 le_rfl a
      simp only [if_neg hj]
      exact (hh i hi hj).advance ss a)
    (by
      intro a ha i hi j hj hk
      split
      · exact ha.le
      unfold quickStep
      split
      · exact hs
      exact hs.trans ha.le)
    (by intro a _ i _;split <;> exact le_rfl)
    (by
      intro a ha i hi j hj hk hx
      split <;> rename_i hv
      · rw [if_pos hv] at hk
        omega
      rw [if_neg hv] at hk
      rw [show j = 3 by omega]
      rfl)
    (by intro i _;split <;> simp [*])
    (by norm_num [stopAt,Dual.val,Dual.unit,Certificate.rat]) hs
    (by intro i _;split;exact le_rfl;exact mul_nonneg (fiveCost_nn ss.scale.large) (sub_nonneg.mpr hs))
    (by intro i _;split;exact fiveCost_nn ss.scale.large;exact le_rfl)
    hm hu (by
      intro a ha i _
      by_cases hj : i ∈ J₀ <;> simp [hj,quickStep,rise,min_eq_right ha.le] <;> exact le_of_eq (by ring))
  rw [split_sum (fun _ => 0) (fun i => fiveCost (divLevel i) E i 3 * (gate p-stopAt)),
    split_sum (divWeight E) (fun _ => 0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hv
  exact hv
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
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last

variable {ω : Ideal R → ℚ} {m₀ : ℚ}


theorem Selection.quick_bill (sel : Selection N C p g w₀ Γ cut)
    (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h) (ht : Tuning c h)
    (hm : gate p < m₀) (hu : m₀ < val p.mass)
    {u w : ℚ} (hp : 0 ≤ u)
    (hq : 371882391 * (house*Dual.E₁) ≤ u*Census.scale*(gate p-stopAt))
    (hr : 6700000 * (house*Dual.E₁^2) ≤ u*Census.scale*(gate p-stopAt))
    (hc : w ≤ u*((m₀-gate p)/(m₀-stopAt)))
    (hx : u*(1673/10000) ≤ x*(m₀-gate p+1673/10000*(gate p-stopAt))) :
    ((drops N C Γ cut).card:ℚ) +
      w*Census.scale*(∑ i ∈ (divOnly Γ cut).image cut, divWeight E i) ≤ x*Census.scale := by
  let B₀ := drops N C Γ cut
  let R₀ := B₀.image (home N C cut)
  have hh (P) (hP : P ∈ R₀) : Quick N C p P ∧ ¬∃ axis, Parent P axis := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hne,hbad⟩ := mem_filter.mp hz
    have h₀ := seated N C (cut z)
    obtain ⟨hp,hd,hv⟩ := h₀.real hne
    refine ⟨⟨⟨hp,hd,hv,(h₀.early (sel.has z hz) hne).2⟩,?_⟩,?_⟩
    · intro J hj hJ he
      exact (sel.has z hz).above hj (hJ.trans_le h₀.cover) he
    rintro ⟨axis,h⟩
    exact hbad (by rw [h.axis_eq];exact h)

  let V₀ := (divOnly Γ cut).image cut
  have hv (i) (hi : i ∈ V₀) : Pick N C p i ∧ dim i = 4 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact ⟨sel.has v h,h'⟩
  have hh' := ss.speed sd hm hu (fun i hi => (hh i hi).1) hv
  have hg : stopAt ≤ gate p := by
    apply stop_lt.le.trans
    have h := sd.first
    unfold gate minCut
    linarith
  have hs : 0 ≤ Census.scale := by norm_num [Census.scale]
  have he : u*Census.scale*((∑ i ∈ R₀, fiveCost (divLevel i) E i 3 * (gate p-stopAt))+
      ((m₀-gate p)/(m₀-stopAt))*∑ i ∈ V₀, divWeight E i) ≤ x*Census.scale := by
    apply le_of_mul_le_mul_right _ (show 0 < m₀-gate p+1673/10000*(gate p-stopAt) from
      add_pos_of_pos_of_nonneg (sub_pos.mpr hm) (mul_nonneg (by norm_num) (sub_nonneg.mpr hg)))
    linarith only [mul_le_mul_of_nonneg_left hh' (mul_nonneg hp hs),mul_le_mul_of_nonneg_right hx hs]
  rw [mul_add,mul_sum] at he
  refine le_trans (add_le_add ?_ ?_) he
  swap
  ·
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (s:=V₀) (fun _ _ => fiveCost_nn ss.scale.large))
    linarith only [mul_le_mul_of_nonneg_right hc hs]
  rw [← fiber_sum (I₀:=R₀) B₀ (home N C cut) (fun i hi => mem_image_of_mem _ hi)]
  refine le_trans (b:=∑ i ∈ R₀, extra3 i) (sum_le_sum ?_) (sum_le_sum ?_)
  ·
    intro P hP
    apply (hh P hP).1.toFast.others ss sd pk ht _ _ (hh P hP).2
    · exact fun _ hz => (mem_filter.mp (fiber_mem.mp hz).1).1
    intro z hz f hf
    obtain ⟨hz,he⟩ := fiber_mem.mp hz
    rw [←he] at hf
    exact sel.onMark z (mem_filter.mp hz).1 ((seated N C (cut z)).cover hf)
  let y := u*Census.scale
  intro i hi
  rw [fiveCost,div_mul_eq_mul_div (area5 i 3),mul_div_assoc' y]
  apply (le_div_iff₀ (mul_pos house_pos (pow_pos ss.scale.large _))).mpr
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ss.scale.large.le sd.high _) house_pos.le) ?_) ?_
  · unfold extra3; split <;> exact mul_nonneg (by norm_num) (area5_nn _ _)
  have ha := area5_nn i 3

  have ht₁ := mul_le_mul_of_nonneg_left hq ha
  have ht₀ := mul_le_mul_of_nonneg_left hr ha
  by_cases hv' : OneLight i <;>
    norm_num [divLevel,hv',extra3,y] <;> linarith only [ht₁,ht₀]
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
variable {w count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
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
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last
def DivCost (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters) (g : Decoders) (w₀ : K)
    (Γ : Finset K) (x : ℚ) : Prop :=
  ∀ cut : K → Ideal R, Selection N C p g w₀ Γ cut →
    ∀ {G : ℕ} {E : ℚ} {c : Phase} {tab : Layers (val p.mass)},
    Survey N G C E p tab → Schedule p c E → ∀ {h}, Packet g w₀ Γ h → Tuning c h →
    ((drops N C Γ cut).card:ℚ) + ((divOnly Γ cut).card:ℚ) + ((pointsOnly Γ cut).card:ℚ) + curveBill (kids (keepOnly N C Γ cut) cut)
      (fun i => activeTime N C (seating N C i)) ≤ (x+581/100)*Census.scale
namespace DivisorBox
variable {t : ℚ} {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
def LightPrice (g : Decoders) (w₀ : K) (Γ : Finset K) :=
  ∀ Δ ⊆ Γ, ∀ F : R, F ≠ 0 → Slim F → (∀ z ∈ Δ, MvPolynomial.aeval (point g w₀ z) F = 0) →
    (Δ.card:ℚ) ≤ (if 2373/1000 ≤ seedCharge F then 3623/1000 else if 2055/1000 ≤ seedCharge F then 2899/1000 else 617/1000)*Census.scale
theorem Roots.fixed_count (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Tight N t G C)
    (sel : Selection N C p g w₀ Γ cut) (hs₀ : Δ ⊆ Γ) (hm : ∀ z ∈ Δ, cut z ∈ A₀)
    (hf : ∀ P ∈ A₀, Fixed (φ P)) (hq : StaticPrices p.G g w₀ Γ) (hl : p.G.L = 11)
    (ha : 0 ≤ p.G.A) : (Δ.card:ℚ) ≤ p.G.A*(8649/100)*staticFee slots (∏ P ∈ A₀, φ P)*Census.scale := by
  have hx := hs.stationary he th
  rw [hs.total] at hx
  have hh (P : Ideal R) (_hP : P ∈ A₀) : 0 ≤ staticFee slots (φ P) := area_pos _ _
  rw [← fiber_sum Δ cut hm]
  calc
    _ ≤ ∑ P ∈ A₀, (p.G.A * (8649/100) * staticFee slots (φ P) * Census.scale) := by
      refine sum_le_sum fun P hP => ?_
      have hz := hh P hP
      have hb := (single_le_sum hh hP).trans_lt hx
      have hsmall := (he _ hP).small th (hs.span _ hP)
      have he' : φ P ∈ P := by
        have he'' : φ P ∈ Ideal.span ({φ P}:Set R) := Ideal.subset_span (Set.mem_singleton _)
        rwa [← hs.span _ hP] at he''
      refine (hq.2 _ (hs.prime _ hP) (hf _ hP) hsmall (by rw [hl];exact hb.trans (by norm_num)) _
        ((filter_subset _ Δ).trans hs₀) (fun z hz => sel.fiber_on hs₀ z hz _ he')).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by norm_num [Census.scale])
      rw [pow_succ,mul_assoc]
      exact mul_le_mul le_rfl (mul_le_mul_of_nonneg_right (by nlinarith) hz)
        (by positivity) ha
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      rw [hs.total]

theorem Roots.seed_sum (hs : Roots A₀ φ) :
    seedCharge (∏ P ∈ A₀, φ P) = ∑ P ∈ A₀, seedCharge (φ P) := by
  induction A₀ using Finset.induction_on with
  | empty =>
    simp [seedCharge,staticFee,area_formula,wt,MvPolynomial.support_one,jetF,idxF,seedF]
  | @insert a s ha ih =>
    have hr := hs.sub (subset_insert a s)
    have hn := (hs.prime a (mem_insert_self _ _)).ne_zero
    rw [prod_insert ha,sum_insert ha,← ih hr]
    simp only [seedCharge,staticFee,area_formula,wt,
      sup_weight_mul_field _ (jetF_add slots) hn hr.prod_ne,
      sup_weight_mul_field _ (idxF_add slots) hn hr.prod_ne,
      sup_weight_mul_field _ (seedF_add slots 1) hn hr.prod_ne,Nat.cast_add]
    ring
theorem Roots.fee_budget (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P)
    (th : Tight N t G C) (sd : Schedule p c E) (hh : 0 < E) (hr : Dual.E₁ ≤ 17)
    (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hn : 1/20 < r → ∀ P ∈ A₀, ¬ Fixed (φ P)) :
    r * seedCharge (∏ P ∈ A₀, φ P) ≤ ∑ P ∈ A₀, divWeight E P := by
  rw [hs.seed_sum,mul_sum]
  refine sum_le_sum fun P hP => ?_
  have hsp := hs.span P hP
  have hdim := (he P hP).2.1
  have hl : seedCharge (φ P) ≤ area5 P 4/house := by
    rw [hsp] at hdim
    have hi := principal_cost (hs.prime P hP).ne_zero hdim
    rwa [← hsp] at hi
  have hg : 0 ≤ seedCharge (φ P) := seedCharge_nn _
  rw [divWeight,fiveCost,divLevel]
  split
  · simp only [show 5-4-1=0 from rfl,pow_zero,mul_one]
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right h1 hg).trans (by simpa only [one_mul] using hl : 1 * seedCharge (φ P) ≤ _)
  rename_i hL
  have hr' : r ≤ 1/20 := by
    by_contra! h
    have hm := hn h P hP
    have hu := (he P hP).small th hsp
    have hv (i : Fin 5) (hd : degreeOf i (φ P) ≠ 0) : pderiv i (φ P) ∉ P := by
      have hi := small_deriv hu hd
      intro hq
      have hdv : φ P ∣ pderiv i (φ P) := by
        apply Ideal.mem_span_singleton.mp
        rwa [←hsp]
      exact (partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdv hi)
    apply hL
    have hz : φ P ∈ P := by
      have hi : φ P ∈ Ideal.span ({φ P}:Set R) := Ideal.subset_span (Set.mem_singleton _)
      rwa [←hsp] at hi
    refine ⟨φ P,hz,?_⟩
    by_cases h₃ : degreeOf 3 (φ P) = 0
    · exact .inr (hv 4 (fun h₄ => hm ⟨h₃,h₄⟩))
    exact .inl (hv 3 h₃)
  rw [show 5-4-0=1 from rfl,pow_one,←div_div]
  apply (le_div_iff₀ hh).mpr
  have hlt := mul_le_mul hr' (sd.high.trans hr) hh.le (by norm_num)
  linarith only [hl,hg,mul_le_mul_of_nonneg_right hlt hg]

theorem Roots.moving_count (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Tight N t G C)
    (sel : Selection N C p g w₀ Γ cut) (hs₀ : Δ ⊆ Γ) (hm : ∀ z ∈ Δ, cut z ∈ A₀)
    (hf : ∀ P ∈ A₀, ¬ Fixed (φ P)) (hq : LightPrice g w₀ Γ) :
    (Δ.card:ℚ) ≤ (if 2373/1000 ≤ seedCharge (∏ P ∈ A₀, φ P) then 3623/1000 else if 2055/1000 ≤ seedCharge (∏ P ∈ A₀, φ P) then 2899/1000 else 617/1000)*Census.scale := by
  refine hq Δ hs₀ _ hs.prod_ne (hs.travel he th hf) ?_
  intro z hz
  apply sel.onMark z (hs₀ hz)
  have hp := hm z hz
  have hd : (∏ P ∈ A₀, φ P) ∈ Ideal.span ({φ (cut z)} : Set R) :=
    Ideal.mem_span_singleton.mpr (dvd_prod_of_mem _ hp)
  rwa [← hs.span _ hp] at hd
theorem priced (th : Tight N (gate p*unitC C) G C) (hq : StaticPrices p.G g w₀ Γ)
    (hl : p.G.L = 11) (ha : 0 ≤ p.G.A) (hb : LightPrice g w₀ Γ)
    (m₀ : ℚ) (hm : gate p < m₀) (hu : m₀ < val p.mass)
    (r₀ p₁ p₂ y₁ y₂ z : ℚ)
    (hc : p₁*Census.scale ≤ jointPrice*((m₀-gate p)/m₀))
    (hx : jointPrice*(1673/10000) ≤ y₁*Census.scale*(m₀-gate p+1673/10000*gate p))
    (hp : 0 ≤ r₀)
    (hp₁ : 371882391 * (house*Dual.E₁) ≤ r₀*Census.scale*(gate p-stopAt))
    (hp₂ : 6700000 * (house*Dual.E₁^2) ≤ r₀*Census.scale*(gate p-stopAt))
    (hc₂ : p₂ ≤ r₀*((m₀-gate p)/(m₀-stopAt)))
    (hx₂ : r₀*(1673/10000) ≤ y₂*(m₀-gate p+1673/10000*(gate p-stopAt)))
    (hcost : 95/100 ≤ p₁+p₂) (hlo : 617/1000 ≤ z)
    (hhi : 3623/1000 ≤ (p₁+p₂)*(2373/1000)+z)
    (hmi : 2899/1000 ≤ (p₁+p₂)*(2055/1000)+z)
    (htotal : y₁+y₂+z ≤ x+581/100)
    (hcheap : CheapStatic p) (hr : Dual.E₁ ≤ 17) : DivCost N C p g w₀ Γ x := by
  intro cut sel G₀ E₀ c₀ tab ss sd h₀ pk ht
  let S₀ := divOnly Γ cut
  let I₀ := S₀.image cut
  have hs : S₀ ⊆ Γ := filter_subset _ _
  have he (P : Ideal R) (hP : P ∈ I₀) : Early N (gate p*unitC C) P := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hP
    have h := sel.has _ (hs hv)
    have hd := (mem_filter.mp hv).2
    have hb := h.small
    rw [cutoff,ite_eq_left hd] at hb
    exact ⟨h.prime,hd,(div_le_iff₀ (by unfold Atlas71.Physical.factor;have := th.weights.pos;positivity)).mp hb⟩
  obtain ⟨φ,hφ⟩ := early_roots he
  let A₁ := I₀.filter (fun P => Fixed (φ P))
  let A₂ := I₀.filter (fun P => ¬Fixed (φ P))
  have hs₁ : A₁ ⊆ I₀ := filter_subset _ _
  have hs₂ : A₂ ⊆ I₀ := filter_subset _ _
  let f := fun z => Fixed (φ (cut z))
  have h₁ := (hφ.sub hs₁).fixed_count (fun _ h => he _ (hs₁ h)) th sel
    ((filter_subset f S₀).trans hs) (fun z hz => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    (fun _ h => (mem_filter.mp h).2) hq hl ha
  have h₂ := (hφ.sub hs₂).moving_count (fun _ h => he _ (hs₂ h)) th sel
    ((filter_subset (fun z => ¬ f z) S₀).trans hs) (fun z hz => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    (fun _ h => (mem_filter.mp h).2) hb
  have hf := (hφ.sub hs₁).fee_budget (fun _ h => he _ (hs₁ h)) th sd ss.scale.large hr
    (1/20) (by norm_num) (by norm_num) (by intro h; norm_num at h)
  have hg := (hφ.sub hs₂).fee_budget (fun _ h => he _ (hs₂ h)) th sd ss.scale.large hr
    1 (by norm_num) le_rfl (fun _ _ h => (mem_filter.mp h).2)
  have hf₀ : 0 ≤ staticFee slots (∏ P ∈ A₁, φ P) := area_pos _ _
  have hg₀ := seedCharge_nn (∏ P ∈ A₂, φ P)
  have hj := sel.keep.mixed_bill ss sd hm hu hc hx
  have hfast := sel.quick_bill ss sd pk ht hm hu hp hp₁ hp₂ hc₂ hx₂
  have h₃ : (S₀.card:ℚ) ≤ (p₁+p₂)*Census.scale*(∑ P ∈ I₀, divWeight E₀ P)+z*Census.scale := by
    have hw : (∑ P ∈ A₁, divWeight E₀ P) + (∑ P ∈ A₂, divWeight E₀ P) = ∑ P ∈ I₀, divWeight E₀ P :=
      sum_filter_add_sum_filter_not _ _ _
    have hk := mul_le_mul_of_nonneg_right
      (show p.G.A ≤ 15355/10000000 from hcheap) hf₀
    rw [←hw]
    have hb := add_le_add h₁ h₂
    rw [← Nat.cast_add,card_filter_add_card_filter_not] at hb
    unfold Census.scale at hb ⊢
    have hnn : 0 ≤ p₁+p₂ := by linarith only [hcost]
    have hf' := mul_le_mul_of_nonneg_left hf hnn
    have hg' := mul_le_mul_of_nonneg_left hg hnn
    have hk' := mul_le_mul_of_nonneg_right hcost hf₀
    have hf'' := mul_le_mul_of_nonneg_left (seedCharge_base (∏ P ∈ A₁, φ P)) hnn
    split at hb
    · rename_i hth
      have ht' := mul_le_mul_of_nonneg_left hth hnn
      linarith only [hb,hf',hf'',hg',hk,hk',hf₀,ht',hhi]
    split at hb
    · rename_i hth
      have ht' := mul_le_mul_of_nonneg_left hth hnn
      linarith only [hb,hf',hf'',hg',hk,hk',hf₀,ht',hmi]
    linarith only [hb,hf',hg',hk,hk',hf'',hf₀,hlo,mul_nonneg hnn hg₀]
  unfold I₀ S₀ at h₃
  unfold Census.scale at h₃ hj hfast ⊢
  linarith only [hj,h₃,hfast,htotal]
end DivisorBox
end Iris71.Geo
end
end

/- AtlasJoin71 -/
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
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
theorem Survey.account (ss : Survey N G C E p tab) (hd : Designed p) (sd : Schedule p c E)
    (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hl : c.late ≤ 10) (hc : CheapStatic p)
    (hz : ∀ z ∈ Γ, N.top (stamp g w₀ z) = 0)
    (hq : StaticPrices p.G g w₀ Γ) (hp : ParentPrices c D₁ E g w₀ Γ h)
    (hv : DivCost N C p g w₀ Γ x)
    (hy : 791/100+x ≤ τ) :
    Accounted N C E p tab c D₁ Γ (τ*Census.scale) := by
  obtain ⟨cut,sel⟩ := selection (C:=C) p hz
  have hs := sel.irregular
  refine sel.keep.finish ss hd sd pk ht hl hq hp ?_ (hs.joint sel.keep ss sd)
    (cost:=(6960/1000+x)*Census.scale) ?_ ?_
  · exact sum_nonneg fun i hi => (hs.left hi).rent_nn ss.scale.large
  · linarith only [sel.cover,sel.lines ss sd pk ht,
      sel.surfaces ss sd hc hq pk ht,hv cut sel ss sd pk ht]
  unfold Census.scale
  linarith only [hy]
def Laws (p : Parameters) (c : Phase) (D₁ : Catalog) (E : ℚ) : Prop :=
  ∀ {g w₀ Γ h}, Packet g w₀ Γ h → Tuning c h → (c.L₀ ≤ 37936 ∨ 1486 ≤ h) →
    StaticPrices p.G g w₀ Γ ∧ ParentPrices c D₁ E g w₀ Γ h
def FirstDiv : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 972 ≤ h) (hi : h ≤ 5391), h ≤ 1485 →
    DivCost ((scale_first lo hi).net g w Γ) (3*h*1000) params880 g w Γ (87/100)
def SecondDiv : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 1486 ≤ h) (hi : h ≤ 5391),
    DivCost ((scale_second lo hi).net g w Γ) (3*h*27) params1080 g w Γ (1992/100)
open Iris71.Dual.Data
theorem all_high (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂)
    (a : FirstDiv) (b : SecondDiv) : GoalPacket7101.ExcludeAt 250500000000000000 972 5391 := by
  apply high_ranges
  · intro g w Γ h U₁ pk d lo hi hm
    have ht := tuning_first lo hm
    obtain ⟨hq,hp⟩ := l pk ht (Or.inl le_rfl)
    exact (first_survey d lo hi).account designed880 sched880 pk ht (by norm_num [Dual.first])
      cheap_first (fun _ hz => (scale_first lo hi).sample hz) hq hp (a pk d lo hi hm) (by norm_num)
  intro g w Γ h U₁ pk d lo hi
  have ht := tuning_second lo hi
  obtain ⟨hq,hp⟩ := l' pk ht (Or.inr lo)
  exact (second_survey d lo hi).account designed1080 sched1080 pk ht (by norm_num [Dual.second])
    cheap_second (fun _ hz => (scale_second lo hi).sample hz) hq hp (b pk d lo hi) (by norm_num)
end Iris71.Geo
end
end

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Iris71.Geo.DivisorBox
open Finset Iris71.Certificate
variable {μ : ℚ} {N k S : ℕ} {xx : ℕ → ℕ}

lemma upperBandSum (hk : k ≤ N) (f : ℕ → ℚ) :
    Iris71.Certificate.segment k N f = ∑ j ∈ range (N-k), f (k+j) := by
  unfold Iris71.Certificate.segment
  have h := sum_range_add f k (N-k)
  rw [Nat.add_sub_of_le hk] at h
  rw [h,add_sub_cancel_left]

lemma splitBand (hN : 0 < N) (hk : k ≤ N) {r : ℚ} (hr : r ≤ 1) :
    (N:ℚ)*r ≤ min (k:ℚ) (N*r) +
      ∑ j ∈ range (N-k), (if strip N (k+j) < r then (1:ℚ) else 0) := by
  rcases le_total (N*r) (k:ℚ) with h|h
  · rw [min_eq_right h]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> norm_num)
  rw [min_eq_left h]
  have h₀ := strips_lower hN hr
  have h₁ := sum_range_add (fun j => if strip N j < r then (1:ℚ) else 0) k (N-k)
  rw [Nat.add_sub_of_le hk] at h₁
  rw [h₁] at h₀
  refine h₀.trans (add_le_add_left ?_ _)
  simpa using (sum_le_sum (s := range k) (f := fun j => if strip N j < r then (1:ℚ) else 0)
    (g := fun _ => (1:ℚ)) (fun _ _ => by split <;> norm_num))

theorem clippedMass {L : Layers μ} (hm : 0 ≤ μ) (hN : 0 < N) (hk : k ≤ N)
    (H : PayTable L N S xx) :
    ((N:ℚ)*μ - rat S (diff xx k N)) * L.scale ≤
      ∑ i ∈ range L.n, min (k:ℚ) (N*L.R i) := by
  have hp := H.segment hk le_rfl
  rw [upperBandSum hk] at hp
  have nn : ∀ j, 0 ≤ L.density N j := by
    intro j
    exact le_min (mul_nonneg (Nat.cast_nonneg _) hm)
      (div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) L.pos.le)
  by_cases hh : (N:ℚ)*μ ≤ rat S (diff xx k N)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) L.pos.le).trans
      (sum_nonneg fun i hi => le_min (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (L.lower i (mem_range.mp hi))))
  have hs (j) (hj : j ∈ range (N-k)) :
      L.density N (k+j) = L.count N (k+j) := by
    have hu := (single_le_sum (f:=fun a => L.density N (k+a))
      (fun i _ => nn (k+i)) hj).trans hp
    apply min_eq_right
    by_contra! h
    exact hh ((min_eq_left h.le).ge.trans hu)
  have ht := mul_le_mul_of_nonneg_right hp L.pos.le
  rw [sum_mul] at ht
  have he : ∀ j ∈ range (N-k), L.density N (k+j)*L.scale =
      ∑ i ∈ range L.n, (if strip N (k+j) < L.R i then (1:ℚ) else 0) := by
    intro j hj
    rw [hs j hj, Layers.count,div_mul_cancel₀ _ L.pos.ne']
  rw [sum_congr rfl he, sum_comm] at ht
  rw [sub_mul, sub_le_iff_le_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left L.total (Nat.cast_nonneg N)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i hi => splitBand hN hk (L.upper i (mem_range.mp hi))

end Iris71.Geo.DivisorBox
end

/- AtlasDivJoin71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Iris71.Certificate.Data Iris71.Dual.Data
def Slender : Prop :=
  ∀ {g w Γ h}, Packet g w Γ h → 972 ≤ h → h ≤ 5391 → LightPrice g w Γ
/-- For the first pass the residual mass pays the entire rank sum.
If its pressure reaches the eighth boundary, clipping the rank below
that boundary permits a later divisor cutoff in the second pass. -/
theorem raised_reserve {L : Layers (Dual.val paramsBase.mass)}
    (hp : Certificate.PayTable L 1024 100000000 XBase_8) :
    Reserve L (gate paramsMid) := by
  have h := clippedMass (Dual.val_nn _) (by decide) (k:=776) (by decide) hp
  have he : Certificate.diff XBase_8 776 1024 = 1439396855 := by decide +kernel
  rw [he] at h
  refine ⟨by norm_num [gate,start,paramsBase,paramsMid,Dual.val,Dual.unit,Certificate.rat],
    776,6171249,Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩
  push_cast at h ⊢
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right
    (by norm_num [gate,start,paramsBase,paramsMid,Dual.val,Dual.unit,Certificate.rat]) L.pos.le

theorem final_reserve {L : Layers (Dual.val paramsMid.mass)}
    (hp : Certificate.PayTable L 1024 100000000 XMid_12) :
    Reserve L (gate params880) := by
  have h := clippedMass (Dual.val_nn _) (by decide) (k:=638) (by decide) hp
  have he : Certificate.diff XMid_12 638 1024 = 2613242211 := by decide +kernel
  rw [he] at h
  refine ⟨by norm_num [gate,start,paramsMid,params880,Dual.val,Dual.unit,Certificate.rat],
    638,5782479,Or.inr (Or.inr ⟨rfl,rfl⟩),?_⟩
  push_cast at h ⊢
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right
    (by norm_num [gate,start,paramsMid,params880,Dual.val,Dual.unit,Certificate.rat]) L.pos.le

theorem first_cost (l : Laws params880 Dual.first catalog880 Dual.E₁) (sl : Slender) :
    FirstDiv := by
  intro g w Γ h U₁ pk d lo hi hm
  have ht := tuning_first lo hm
  obtain ⟨hq,hp⟩ := l pk ht (Or.inl le_rfl)
  have hv : DivCost ((scale_first lo hi).net g w Γ) (3*h*1000) paramsBase g w Γ (87/100) := by
    have th := tight d (scale_first lo hi) d.pattern_first (z:=gate paramsBase)
      (by norm_num [gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
      (reserve_full _ (by norm_num [gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])) (by decide)
    exact priced th hq rfl (by norm_num [paramsBase,cfg880G]) (sl pk lo hi)
      (Dual.val paramsBase.mass-1/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (3344/10000) (11290/10000) (3078/10000) (49481/10000) (8577/10000) (6170/10000)
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num [CheapStatic,paramsBase,cfg880G]) (by norm_num [Dual.E₁])
  have ss := survey d (scale_first lo hi) d.pattern_first recipeBase
  have hh := ss.account designedBase schedBase pk ht (by norm_num [Dual.first])
    (show CheapStatic paramsBase from cheap_first) (fun _ hz => (scale_first lo hi).sample hz)
    hq hp hv (τ:=878/100) (by norm_num)
  have hc : 250500000000000000 = Γ.card := by
    obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := pk
    exact hc
  have hvMid : DivCost ((scale_first lo hi).net g w Γ) (3*h*1000) paramsMid g w Γ (87/100) := by
    have th := tight d (scale_first lo hi) d.pattern_first (z:=gate paramsMid)
      (by norm_num [gate,start,paramsMid,Dual.val,Dual.unit,Certificate.rat])
      (raised_reserve (accounted_base ss hh hc)) (by decide)
    exact priced th hq rfl (by norm_num [paramsMid,cfg880G]) (sl pk lo hi)
      (Dual.val paramsMid.mass-1/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,paramsMid,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,paramsMid,Dual.val,Dual.unit,Certificate.rat])
       (1856/10000) (10510/10000) (1590/10000) (52067/10000) (5047/10000) (7517/10000)
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsMid,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsMid,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsMid,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsMid,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsMid,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsMid,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsMid,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num [CheapStatic,paramsMid,cfg880G]) (by norm_num [Dual.E₁])
  have ssMid := survey d (scale_first lo hi) d.pattern_first recipeMid
  have hhMid := ssMid.account designedMid schedMid pk ht (by norm_num [Dual.first])
    (show CheapStatic paramsMid from cheap_first) (fun _ hz => (scale_first lo hi).sample hz)
    hq hp hvMid (τ:=878/100) (by norm_num)
  have th := tight d (scale_first lo hi) d.pattern_first (z:=gate params880)
    (by norm_num [gate,start,params880,Dual.val,Dual.unit,Certificate.rat])
    (final_reserve (accounted_mid ssMid hhMid hc)) (by decide)
  exact priced th hq rfl (by norm_num [params880,cfg880G]) (sl pk lo hi)
    (Dual.val params880.mass-1/100000000)
     (by norm_num [jointPrice,Census.scale,gate,start,params880,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,params880,Dual.val,Dual.unit,Certificate.rat])
     (1540/10000) (10149/10000) (1274/10000) (53356/10000) (4308/10000) (9124/10000)
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num [CheapStatic,params880,cfg880G]) (by norm_num [Dual.E₁])
theorem second_cost (l : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender) :
    SecondDiv := by
  intro g w Γ h U₁ pk d lo hi
  have th := tight d (scale_second lo hi) (d.pattern_second lo) (z:=gate params1080)
    (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
    (reserve_full _ (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])) (by decide)
  exact priced th (l pk (tuning_second lo hi) (Or.inr lo)).1 rfl
    (by norm_num [params1080,cfg1080G]) (sl pk (by omega) hi) (Dual.val params1080.mass-1/100000000)
     (by norm_num [jointPrice,Census.scale,gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
     (787/10000) (9888/10000) (576/10000) (47440/10000) (1924/10000) (11399/10000)
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num [CheapStatic,params1080,cfg1080G]) (by norm_num [Dual.E₁])
theorem high (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender) :
    GoalPacket7101.ExcludeAt 250500000000000000 972 5391 :=
  all_high l l' (first_cost l sl) (second_cost l' sl)
end DivisorBox
end Iris71.Geo
end
end

/- AtlasDivOffset71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable {Δ : Finset K} {z₀ : K}
open Slope Flow
open Quartz71 (Law jetDegree Counts)
theorem extract_law (hn : F ≠ 0) (hs : Slim F)
    (hz : ∀ z ∈ Δ, aeval (point g w₀ z) F = 0) :
    ∃ G : Law, G ≠ 0 ∧ jetDegree G ≤ wt (jetF slots) F ∧
      degreeOf 1 G ≤ wt (idxF slots) F ∧ degreeOf 2 G ≤ wt (seedF slots 0) F ∧
      degreeOf 3 G ≤ wt (seedF slots 1) F ∧ Counts g Δ G := by
  obtain ⟨H,l⟩ := choose_lift hn
  have hd (i : Fin 5) : degreeOf i (includeRaw H) ≤ degreeOf i F :=
    degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp le_rfl m (l.small hm)
  have hv : degreeOf 1 F ≤ wt (idxF slots) F := by
    apply degreeOf_le_iff.mpr
    intro m hm
    exact (Nat.le_add_right _ (2*m 2)).trans (Finset.le_sup (f:=idxF slots) hm)
  have hw : degreeOf 2 H = 0 := by
    rw [← raw_var]
    apply Nat.eq_zero_of_le_zero
    apply (hd 2).trans
    apply degreeOf_le_iff.mpr
    intro m hm
    have he : m 1 + 2*m 2 ≤ 1 := (Finset.le_sup (f:=idxF slots) hm).trans hs.y
    omega
  obtain ⟨G,hG⟩ := physical_pre hw
  have hg : G ≠ 0 := by
    intro hh
    exact l.ne (by rw [← hG,hh,map_zero])
  refine ⟨offset (moveSeeds w₀) G,(map_ne_zero_iff _ (translate (moveSeeds w₀)).injective).mpr hg,
    ?_,?_,?_,?_,?_⟩
  · rw [offset_width,← embed_width,hG]
    exact Finset.sup_mono l.small
  · rw [offset_degree,← embed_degree,hG]
    exact (hd 1).trans hv
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 3
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 4
  intro z hz'
  apply coeffIn.injective
  rw [← embed_eval,hG,raw_eval,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end DivisorBox
end Iris71.Geo
end
end

/- AtlasSlender71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable {Δ : Finset K} {z₀ : K}
open Quartz71 (Law jetDegree Counts Input seedDegree)
open Iris71.Certificate.Data Iris71.Dual.Data
def Four : Prop :=
  ∀ {r : I → K} {g : Decoders} {Γ Δ : Finset K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
    {w₀ : K} {q : Law},
    Input r g Γ B₁ V₁ J a w₀ → (∃ h ≤ 5391, Packet g w₀ Γ h) → Δ ⊆ Γ → q ≠ 0 → jetDegree q ≤ 4 →
    degreeOf 1 q ≤ 1 → degreeOf 2 q ≤ 300 → degreeOf 3 q ≤ 5 → Counts g Δ q →
    Δ.card ≤ 3623000000000000 ∧ (degreeOf 3 q ≤ 4 → Δ.card ≤ 2899000000000000)
theorem slender (h4 : Four) : Slender := by
  intro g w Γ h pk lo hi Δ hs F hn ht hz
  obtain ⟨r,B₁,V₁,J,a,hI,_⟩ := pk.input lo hi
  obtain ⟨q,hq,hx,hy,ha,hb,hc⟩ := extract_law hn ht hz
  have hu := ha.trans ht.a
  have hv := hb.trans ht.b
  have small : Δ.card ≤ 617000000000000 →
      (Δ.card:ℚ) ≤ (if 2373/1000 ≤ seedCharge F then 3623/1000 else if 2055/1000 ≤ seedCharge F then 2899/1000 else 617/1000)*Census.scale := by
    intro h₁
    have h₂ : (Δ.card:ℚ) ≤ 617000000000000 := by exact_mod_cast h₁
    exact h₂.trans (by split;norm_num [Census.scale];split <;> norm_num [Census.scale])
  by_cases h₀ : wt (idxF slots) F = 0
  · have hE : seedDegree q ≤ 63921222997 := by unfold seedDegree Soft.Twist.p;omega
    have h₁ := hI.value_small hs hq ((Quartz71.degree0_jetDegree q).trans (hx.trans ht.x))
      (Nat.eq_zero_of_le_zero (hy.trans h₀.le)) (hu.trans_lt (by decide)) hE
      (by decide) (by decide) hc
    apply small
    omega
  by_cases h3 : wt (jetF slots) F ≤ 3
  · apply small
    exact (hI.general_cubic30 hs hq (hx.trans h3) (hy.trans ht.y)
      (hu.trans (by decide)) (hv.trans (by decide)) hc).trans (by decide)
  obtain ⟨hx',hb'⟩ := (ht.rate (Nat.pos_of_ne_zero h₀)).resolve_left h3
  have hx₁ : (4:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast (show 4 ≤ wt (jetF slots) F by omega)
  have hx₂ : (1:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast (show 1 ≤ wt (idxF slots) F by omega)
  have hc' := h4 hI ⟨_,hi,pk⟩ hs hq (hx.trans hx') (hy.trans ht.y) hu (hb.trans hb') hc
  have he : 2055/1000 ≤ seedCharge F := by
    rw [seedCharge,staticFee,area_formula]
    linarith only [hx₁,hx₂,Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) F)]
  rw [if_pos he]
  split
  · rw [show (3623/1000)*Census.scale = 3623000000000000 by norm_num [Census.scale]]
    exact_mod_cast hc'.1
  rename_i hlow
  have hξ : degreeOf 3 q ≤ 4 := by
    by_contra! ha'
    have hi : (5:ℚ) ≤ wt (seedF slots 1) F := by
      exact_mod_cast (show 5 ≤ wt (seedF slots 1) F by omega)
    apply hlow
    rw [seedCharge,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  rw [show (2899/1000)*Census.scale = 2899000000000000 by norm_num [Census.scale]]
  exact_mod_cast hc'.2 hξ
theorem high_four (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂) (q : Four) : GoalPacket7101.ExcludeAt 250500000000000000 972 5391 :=
  high l l' (slender q)
end DivisorBox
end Iris71.Geo
end
end
