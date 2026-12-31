import ProximityPrize.SubmissionLower.Sky030
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Atlas71.Multi
open Finset

private theorem scale_exact {ρ : ℚ} (hρ : 0 ≤ ρ) :
    (ρ.den : ℚ) * ρ = (ρ.num.toNat : ℚ) := by
  rw [Rat.den_mul_eq_num,←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hρ)]

private theorem scale_le_nat {ρ : ℚ} (hρ : 0 ≤ ρ) {a b : ℕ}
    (h : (a : ℚ) ≤ ρ * (b : ℚ)) : ρ.den * a ≤ ρ.num.toNat * b := by
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg ρ.den)
  rw [←mul_assoc,scale_exact hρ] at hh
  exact_mod_cast hh

private theorem scale_price_le {ρ u v : ℚ} (hρ : 0 ≤ ρ)
    (h : (ρ.den : ℚ) * u ≤ (ρ.num.toNat : ℚ) * v) : u ≤ ρ*v := by
  apply (mul_le_mul_iff_right₀ (show (0:ℚ) < ρ.den from Nat.cast_pos.mpr ρ.den_pos)).mp
  rwa [←mul_assoc,scale_exact hρ]

theorem price_normal_scaled {D H ρ : ℚ} {k : ℕ} {q : ℕ → ℚ}
    (hD : 0 < D) (h : (∑ i ∈ range k, q i) + H ≤ ρ*D) :
    (∑ i ∈ range k, 1/88024 * normalized (q i) D) ≤ ρ-H/D := by
  have hs : (∑ i ∈ range k, 1/88024 * normalized (q i) D) = (∑ i ∈ range k, q i) / D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold normalized
    ring
  rw [hs,le_sub_iff_add_le,←add_div,div_le_iff₀ hD]
  exact h

end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ]
variable (E : (Fin 3 ⊕ ι) ≃ σ) {A A' : ι → ℕ} {ρ : ℚ} {D w : ℕ}
variable {V : Submodule K (MvPolynomial σ K)}

/-- Enlarge the one-step exponents before comparing with the rational box. -/
theorem enlarge_scaled_bounds (hv : V ≤ boxSpace E K D w A')
    (hj : (D:ℚ)+3 ≤ ρ*88024) (hi : (w:ℚ)+3 ≤ ρ*28896)
    (hs : ∀ i, (A' i:ℚ)+1 ≤ ρ*((A i : ℚ)+1)) :
    (∀ g ∈ enlarge V, (wt (jetF E) g : ℚ) ≤ ρ*88024) ∧
    (∀ g ∈ enlarge V, (wt (idxF E) g : ℚ) ≤ ρ*28896) ∧
    (∀ g ∈ enlarge V, ∀ i, (wt (seedF E i) g : ℚ) ≤ ρ*((A i : ℚ)+1)) := by
  have he : enlarge V ≤ boxSpace E K (D+3) (w+3) (fun i => A' i + 1) :=
    box_enlarge E hv le_rfl le_rfl (fun _ => le_rfl)
  refine ⟨fun g hg => le_trans ?_ hj, fun g hg => le_trans ?_ hi, fun g hg i => le_trans ?_ (hs i)⟩
  · exact_mod_cast ((box_mem E).mp (he hg)).1
  · exact_mod_cast ((box_mem E).mp (he hg)).2.1
  · exact_mod_cast ((box_mem E).mp (he hg)).2.2 i

end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ] [Fintype ι]
local notation "R" => MvPolynomial σ K
variable (E : (Fin 3 ⊕ ι) ≃ σ) {A : ι → ℕ} {ρ : ℚ} {f : MvPolynomial σ K}

theorem envelope_power_scaled (hρ : 0 ≤ ρ)
    (hj : (wt (jetF E) f : ℚ) ≤ ρ*88024)
    (hi : (wt (idxF E) f : ℚ) ≤ ρ*28896)
    (hs : ∀ i, (wt (seedF E i) f : ℚ) ≤ ρ*((A i : ℚ)+1)) :
    (envelope E f)^ρ.den ≤ (paddedBox E K A)^ρ.num.toNat := by
  have hj' := scale_le_nat hρ (b:=88024) (a:=wt (jetF E) f) (by simpa using hj)
  have hi' := scale_le_nat hρ (b:=28896) (a:=wt (idxF E) f) (by simpa using hi)
  have hs' (i : ι) : ρ.den * wt (seedF E i) f ≤ ρ.num.toNat * (A i + 1) :=
    scale_le_nat hρ (by simpa only [Nat.cast_add,Nat.cast_one] using hs i)
  change _ ≤ (boxSpace E K 88024 (2*14448) (fun i => A i+1))^ρ.num.toNat
  rw [box_power_eq E (by decide)]
  intro g hg
  exact box_incl E hj' hi' hs' (box_pow E hg)

variable [Infinite K] {n : ℕ}
theorem price_scaled (hdim : dim (⊥ : Ideal R) ≤ n+2) (hρ : 0 ≤ ρ)
    (hj : (wt (jetF E) f : ℚ) ≤ ρ*88024)
    (hi : (wt (idxF E) f : ℚ) ≤ ρ*28896)
    (hs : ∀ i, (wt (seedF E i) f : ℚ) ≤ ρ*((A i : ℚ)+1)) :
    price E (paddedBox E K A) (n+1) f ≤
      ρ * mixed (⊥ : Ideal R) (paddedBox E K A :: List.replicate (n+1) (paddedBox E K A)) := by
  have hb := padded_good E K A
  have he := envelope_good E f
  have hl := ProperList.replicate hb (n+1)
  have hd : dim (⊥ : Ideal R) ≤ (List.replicate (n+1) (paddedBox E K A)).length+1 := by
    simpa using hdim
  have hh := mixed_mono hl hd (he.pow ρ.den) (hb.pow ρ.num.toNat)
    (envelope_power_scaled E hρ hj hi hs)
  rw [mixed_pow hl hd he,mixed_pow hl hd hb] at hh
  exact scale_price_le hρ hh

end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ] [Fintype ι] [Infinite K]
local notation "R" => MvPolynomial σ K
variable {M : Submodule K (MvPolynomial σ K)}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {A : ι → ℕ} {n : ℕ} {d : ℕ → ℕ} {ρ : ℚ}

/-- Shrinking the input system changes only the budget for common factors.
The index inequality continues to use the ambient padded box. -/
theorem separated_scaled
    (p : Stage (paddedBox E K A) M ⊥ (n+2) d)
    (hM : M ≠ ⊥) (hinc : M ≤ paddedBox E K A)
    (hI : IndexTwo (paddedBox E K A) n)
    (hρ : 0 ≤ ρ)
    (hρj : ∀ g ∈ M, (wt (jetF E) g : ℚ) ≤ ρ*88024)
    (hρi : ∀ g ∈ M, (wt (idxF E) g : ℚ) ≤ ρ*28896)
    (hρs : ∀ g ∈ M, ∀ i, (wt (seedF E i) g : ℚ) ≤ ρ*((A i : ℚ)+1)) :
    ∃ c : R, c ≠ 0 ∧ (∀ g ∈ M, c ∣ g) ∧
      price E (paddedBox E K A) (n+1) c + (d 1:ℚ) ≤ ρ*d 0 ∧
      ∃ S, Removed (discount M c) n S ∧
        (d 0:ℚ)*(fee (paddedBox E K A) S + (d 2:ℚ)) ≤ (d 1:ℚ)^2 := by
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hM
  let B := paddedBox E K A
  let N := discount M c
  have hN : N ≠ ⊥ := discount_ne hM hdiv
  have hsub : N ≤ B := fun _ hx => divide_box E hc (hinc hx)
  have := p.good.2
  have : Module.Finite K N := Submodule.finiteDimensional_of_le hsub
  have q : Stage B N ⊥ (n+2) d :=
    Stage.initial p.good p.ample hN p.dim_le (p.motion.discounted hc hdiv) p.positive
  obtain ⟨⟨f,hf⟩,ht,hz,hu⟩ := ((general_attain E hN).and
    (general_filtered q.ample q.good q.free)).choose
  have hfree := hpr.free ht.1
  have hstep := hu.rank hz hf
  rw [bot_sup_eq] at hstep
  have hcap := box_sharp E (m:=14448) (D:=88024) (by decide) (fun i => A i+1) ht.1
  refine ⟨c,hc,hdiv,?_,q.second hI (envelope_good E _) ht.2 hcap hf hstep hfree⟩
  have hb := hz.cut_dim q.dim_le
  rw [bot_sup_eq] at hb
  obtain ⟨htd,hval⟩ := (q.advance hfree hb hstep).dim_deg
  have he : price E B (n+1) f = (d 1:ℚ) := by
    rw [deg,htd,mixed] at hval
    rw [price,mixed,hcap.symbol q.ample q.good (envelope_good E _) q.dim_le]
    exact hval
  change price E B (n+1) c + (d 1:ℚ) ≤ _
  rw [← he]
  refine (price_add E B q.good q.dim_le hc ht.1).trans ?_
  obtain ⟨h0,hm⟩ := q.dim_deg
  rw [deg,h0,List.replicate_succ] at hm
  have hcf : c*f ∈ M := hf
  exact (price_scaled E (n:=n) (A:=A) q.dim_le hρ
    (hρj _ hcf) (hρi _ hcf) (hρs _ hcf)).trans_eq (congrArg (ρ * ·) hm)
end Atlas71.Multi
end
end
