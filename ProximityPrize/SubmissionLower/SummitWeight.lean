import ProximityPrize.SubmissionLower.QuinticCurve
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
open Koala7014.IsolatedJet22J (Kcost172 lamMode172 n7014)
def jetRateBound (h : ℕ) := if h ≤ 1124 then 9849 else if h ≤ 1200 then 9864 else 9882
def weight72_b (h : ℕ) : ℚ := ((jetRateBound h)+h)/((129/1000)*p7000:ℚ)
theorem weight_nn72_b (h : ℕ) : 0 ≤ weight72_b h := by unfold weight72_b; positivity
theorem lam_d72_b (lo : 970 ≤ h) (hi : h ≤ 5516) (d : ℕ) :
    lamMode172 178324 (131071+h) (d,0,0,0) ≤ max 18720360 (((jetRateBound h)+h)*d) := by
  have hh : lamMode172 178324 (131071+h) (d,0,0,0) = (9766+h)*d+140839 := by
    simp [lamMode172, show 131071+h-121305=9766+h by omega]
  unfold jetRateBound
  split
  · rw [hh, show 9849+h=9766+h+83 by omega, add_mul (9766+h) 83 d]
    have hu := Nat.mul_le_mul_right d (show 9766+h ≤ 10890 by omega)
    omega
  split
  · rw [hh, show 9864+h=9766+h+98 by omega, add_mul (9766+h) 98 d]
    have hu := Nat.mul_le_mul_right d (show 9766+h ≤ 10966 by omega)
    omega
  · simpa using Koala7014.IsolatedJet22J.lam_upper72 (s:=(d,0,0,0)) (Nat.zero_le d) lo hi
theorem weight_eps72_b (hl : weight72_b h*d < 1) :
    1000*(((jetRateBound h)+h)*d) < 129 * p7000 := by
  rw [weight72_b,div_mul_eq_mul_div] at hl
  have hp : (0:ℚ) < p7000 := by norm_num [p7000]
  have hr : (1000:ℚ)*(((jetRateBound h)+h)*d) < 129*p7000 := by
    have hv := (div_lt_iff₀ (by positivity)).mp hl
    norm_num [p7000] at hv ⊢
    linarith
  exact_mod_cast hr
theorem eps72_b (lo : 970 ≤ h) (hi : h ≤ 5516) (hl : weight72_b h*d < 1) :
    1000 * lamMode172 178324 (131071+h) (d,0,0,0) < 129 * p7000 := by
  have ha := lam_d72_b lo hi d
  have hb := weight_eps72_b hl
  unfold p7000 at *
  omega
theorem below_p72_b (hl : weight72_b h*d < 1) : d < p7000 := by
  have hx := weight_eps72_b hl
  have ha : 9849 ≤ jetRateBound h := by unfold jetRateBound; split_ifs <;> decide
  nlinarith
theorem val_price72_b (lo : 970 ≤ h) (hi : h ≤ 5516) (hl : weight72_b h*d < 1) :
    (Kcost172 178324 (131071+h) (d,0,0,0):ℚ) ≤ 10000*cost (weight72_b h*d) := by
  have hx := eps72_b lo hi hl
  have hm := cost_lower (mul_nonneg (weight_nn72_b h) (Nat.cast_nonneg d)) hl
  have hr := lam_d72_b lo hi d
  rcases le_max_iff.mp hr with hd|hd
  · have hc := (Quartz71.Curve.cost_low72 hd).2
    exact (Nat.cast_le.mpr hc).trans (by push_cast; linarith only [hm])
  unfold Kcost172
  dsimp only
  rw [Nat.cast_max]
  refine max_le ?_ (ceil_price_of hx hl ?_)
  · push_cast
    linarith only [hm]
  · have hd' := Nat.cast_le (α:=ℚ) |>.mpr hd
    rw [weight72_b]
    push_cast at hd' ⊢
    norm_num [p7000]
    linarith only [hd']
end Iris71.Geo.Radial
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
open Quartz71.Curve (Model Family72 selectedJet72 value)
open Koala7014.IsolatedJet22J (Kcost172 lamMode172)
theorem num_bound72_b (lo : 970 ≤ h) (hi : h ≤ 5516) (hl : weight72_b h*d < 1)
    (h₀ : 10000 * Δ.card ≤ 10000*d + 10000*e + Kcost172 178324 (131071+h) (d,0,0,0)*d*e) :
    (Δ.card:ℚ) ≤ cost (weight72_b h*d)*(e*(d:ℚ)) + (e+(d:ℚ)) := by
  have hn : 10000 * (Δ.card:ℚ) ≤ 10000*d + 10000*e +
      (Kcost172 178324 (131071+h) (d,0,0,0):ℚ)*d*e := by exact_mod_cast h₀
  have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (val_price72_b lo hi hl)
    (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
  linarith only [hd,hn]
theorem simple_bound72_b {r : I → K} {B V : Polynomial K} {G₀ : Decoders} {a : ℕ}
    (q : Chord r g Γ B V G₀ a w) (hits : ∀ z ∈ Γ, 178324 ≤ (marks r (g z)).card)
    (heq : a+h=B.natDegree) (lo : 970 ≤ h) (hi : h ≤ 5516)
    (hs : Δ ⊆ Γ) (hf : f ≠ 0) (hl : weight72_b h*depth f < 1)
    (hv : ∀ z ∈ Δ, aeval (pair g w z) f = 0) :
    (Δ.card:ℚ) ≤ cost (weight72_b h*depth f)*area f + (length f+depth f) := by
  rcases Nat.eq_zero_or_pos (degreeOf 1 f) with he|he
  · simpa [area,depth,he] using horizontal hf he hv
  let M : Model := ⟨r,h,w⟩
  let G : Family72 M Γ := ⟨g,fun z hz =>
    { bad := ⟨marks r (g z),hits z hz⟩
      scalar_degree := by
        right
        have h₀ := q.degree z hz
        have h₁ := heq
        simp only [M]
        omega
      scalar_hits := fun i hi => (Finset.mem_filter.mp hi).2 },q.inj⟩
  obtain ⟨F,hn,h₁,h₂,hd,ha,hf⟩ := descend hf
  have hy (z : K) : ((algebraMap BaseField Ω) ∘ selectedJet72 value M G z ∘ vmap) = pair g w z := by
    funext i
    fin_cases i <;> rfl
  refine num_bound72_b (d:=degreeOf 1 f) (e:=degreeOf 0 f) lo hi hl ?_
  have hp : 1000 * lamMode172 178324 (131071 + M.overhead.toNat) (degreeOf 1 f,0,0,0) < 129*p7000 := by
    simpa only [M,Int.toNat_natCast] using eps72_b (d:=degreeOf 1 f) lo hi hl
  have ht := Quartz71.Curve.value_plane72 M G (by simp [M]) (by simp [M]; omega) hs hn h₁ h₂ hd ha
    he (Nat.le_succ _) (below_p72_b hl) hp le_rfl (fun z hz => hf _ (by rw [hy];exact hv z hz))
  simpa only [M,Int.toNat_natCast] using ht
theorem samples72_b {r : I → K} {B V : Polynomial K} {G₀ : Decoders} {a : ℕ}
    (q : Chord r g Γ B V G₀ a w) (hits : ∀ z ∈ Γ, 178324 ≤ (marks r (g z)).card)
    (heq : a+h=B.natDegree) (lo : 970 ≤ h) (hi : h ≤ 5516)
    (hs : Δ ⊆ Γ) : PointPrice (pair g w) Δ (weight72_b h) := by
  intro f hf hl
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact simple_bound72_b q hits heq lo hi ((filter_subset _ _).trans hs) hf.ne_zero hl
    (fun z hz => (ord_pos hf.ne_zero).mp (mem_filter.mp hz).2)
end Iris71.Geo.Radial
end
end
