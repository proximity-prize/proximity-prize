import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.Sky057
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
variable {N : Net Ω (Fin 5)} {J P : Ideal R} {G C : ℕ} {z : ℚ}
variable {g : Decoders} {w : K} {Γ : Finset K} {cut : K → Ideal R}

def atDim (z : ℚ) : ℕ → ℚ
  | 1 => value 45000
  | 2 => value 215000
  | 3 => value 900000
  | 4 => z
  | _ => 0
structure Pick (N : Net Ω (Fin 5)) (C : ℕ) (z : ℚ) (J : Ideal R) : Prop where
  prime : J.IsPrime
  proper : dim J < 5
  small : age N C J ≤ atDim z (dim J)
  pure : ∀ P : Ideal R, P.IsPrime → P < J → dim P < 5 → atDim z (dim P) < age N C P
structure Assignment (N : Net Ω (Fin 5)) (C : ℕ) (z : ℚ)
    (g : Decoders) (w : K) (Γ : Finset K) (cut : K → Ideal R) : Prop where
  has : ∀ v ∈ Γ, Pick N C z (cut v)
  onMark : ∀ v ∈ Γ, cut v ≤ stamp g w v

theorem chooseCut (C : ℕ) (z : ℚ) (hz : ∀ v ∈ Γ, N.top (stamp g w v) = 0) :
    ∃ cut, Assignment N C z g w Γ cut := by
  have there (v) (h : v ∈ Γ) : ∃ J, Pick N C z J ∧ J ≤ stamp g w v := by
    let U := (Finset.range 5).filter fun d =>
      ∃ J : Ideal R, J.IsPrime ∧ J ≤ stamp g w v ∧ dim J = d ∧ age N C J ≤ atDim z d
    have h₀ : 0 ∈ U := by
      refine mem_filter.mpr ⟨mem_range.mpr (by decide),_,stamp_prime ..,le_rfl,stamp_dim ..,?_⟩
      simp [age,hz v h,atDim]
    have hh : U.Nonempty := ⟨_,h₀⟩
    obtain ⟨hd,J,hj,hle,he,ht⟩ := mem_filter.mp (max'_mem U hh)
    refine ⟨J,⟨hj,he.trans_lt (mem_range.mp hd),by rw [he];exact ht,?_⟩,hle⟩
    intro P hp hl hu
    by_contra! hg
    have hm : dim P ∈ U := mem_filter.mpr ⟨mem_range.mpr hu,P,hp,hl.le.trans hle,rfl,hg⟩
    have hs := dim_strict hp hl hj.ne_top
    exact hs.not_ge ((le_max' _ _ hm).trans he.symm.le)
  choose! u hu hv using there
  exact ⟨u,hu,hv⟩

theorem Pick.antichain (q : Pick N C z J) (r : Pick N C z P) (h : J ≤ P) : J = P := by
  by_contra h₀
  exact q.small.not_gt (r.pure J q.prime (lt_of_le_of_ne h h₀) q.proper)

theorem Pick.over (h : Pick N C z J) (d : ℕ) (hd : d < 5) : Over N C J d (atDim z d) := by
  intro P hp hj he
  exact he ▸ (h.pure P hp hj (he ▸ hd)).le

theorem Pick.divisor {E : ℚ} (p : Pick N C z J) (s : ScaleEq G C E) (hd : dim J = 4) :
    DivisorBox.Early N (z*Atlas71.Physical.factor C) J := by
  have h := p.small
  rw [hd] at h
  exact ⟨p.prime,hd,(div_le_iff₀ s.fac).mp h⟩

def divisors (Γ : Finset K) (cut : K → Ideal R) := Γ.filter fun v => dim (cut v) = 4

theorem Assignment.divisors {E : ℚ} (h : Assignment N C z g w Γ cut)
    (s : ScaleEq G C E) :
    ∀ P ∈ (Section.divisors Γ cut).image cut, DivisorBox.Early N (z*Atlas71.Physical.factor C) P := by
  intro P hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  obtain ⟨hs,hd⟩ := mem_filter.mp hv
  exact (h.has v hs).divisor s hd

theorem Assignment.product {A : Finset (Ideal R)} {φ : Ideal R → R} {Δ : Finset K}
    (h : Assignment N C z g w Γ cut) (hs : Δ ⊆ Γ) (hc : ∀ v ∈ Δ, cut v ∈ A)
    (hr : DivisorBox.Roots A φ) :
    ∀ v ∈ Δ, MvPolynomial.aeval (point g w v) (∏ P ∈ A, φ P) = 0 := by
  intro v hv
  apply h.onMark v (hs hv)
  rw [hr.span _ (hc v hv)]
  exact Ideal.mem_span_singleton.mpr (dvd_prod_of_mem _ (hc v hv))
end Iris71.Certificate.Corridor.Section
end
end
