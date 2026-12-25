import ProximityPrize.SubmissionLower.Arc177
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor up to index 10. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

theorem Trace.further {md : Mode} (τ : Trace ρ fam D S)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 10)
    (hμ : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071 + D.natDegree) (altitude (131071 + D.natDegree) H) m e)
    (hy : y ∈ towerSpace φ (grid ρ) (word ρ fam) (fun i => m - e * μ i) H D
      (S.swap l) l a w (131071 + D.natDegree)
      (limitAt (131071 + D.natDegree) (altitude (131071 + D.natDegree) H) m e + D.natDegree * a) r)
    (hz : z ∈ clearSet (toE H) jets (hits fam jets H))
    (h₁ : 47360 * j + D.natDegree * i ≤ r) (h₂ : hazard md (Raw.index H) * j ≤ e) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j + 1) := by
  obtain ⟨hz', hr⟩ := mem_filter.mp hz
  obtain ⟨hl, hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J, δ, hc, ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard md (Raw.index H) = 1 ∧ Raw.index H ≤ 5 ∨ hazard md (Raw.index H) = 2 := by
    cases md <;> dsimp only [hazard] <;> (try split_ifs) <;> omega
  have hzero : φ (toE H) = 0 := (hφ _).mpr dvd_rfl
  have hne := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  by_cases hh8 : Raw.index H ≤ 8
  · exact ctx.triangle hne hzero hh8 hε τ.nonzero
      (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
      (τ.cost_eq ha hc a) h₁ h₂ hy
  have hhaz2 : hazard md (Raw.index H) = 2 := by
    cases md <;> dsimp only [hazard] <;> (try split_ifs) <;> omega
  rw [hhaz2] at h₂
  exact ctx.triangle_three hne hzero hu τ.nonzero
    (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy

end Aster71.Swell
end
end

/- AsterCoastClosure71 -/
section
/-! Fund the simultaneous interpolant and eliminate all possible tails across single and u = 6 split plans. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

theorem full_width (hh : PrimeCase fam jets R H) :
    start .std (Raw.index H) ≤ Banner.width (toE H) := by
  dsimp only [start]
  split_ifs with h
  · exact Plane.mixed_width (hh.mixed h)
  · exact Plane.partial_width hh.full.derivative

theorem Trace.finish (τ : Trace ρ fam D S) (g : Source ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 10)
    (hp : Plan H.totalDegree (Raw.index H)) : False := by
  let d := 131071 + D.natDegree
  have hd : d ≤ 131996 := Nat.add_le_add_left τ.short 131071
  have hL : altitude d H ≤ (H.totalDegree + Raw.index H) * 178431 := by
    by_contra! he
    exact hh.high.not_ge (tall_cost hh.toRich g he.le hd τ.fits).le
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨L, hL', hAL, φ, hφ, hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  cases hp with
  | single hstd =>
    obtain ⟨a, w, l, d₀, c, p, hfund⟩ := hstd
    obtain ⟨m, e, δ, he, hallow, hF⟩ := hfund D.natDegree (altitude d H)
      τ.short (altitude_degree d hh.prime.ne_zero) hL
    obtain ⟨r, hr, hs⟩ := p.supply _ (full_width hh) hq
    obtain ⟨n, hn, y, hy, hroof, h₀⟩ := Banner.interpolate hh.toAtom τ.positive
      (π := S.swap l) (fun P hv => S.stable P hv) hμ IRSProfile.card_index hφ hF hr
    exact reject hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)
  | u6Split hu6 hb₁ hb₂ hlin hm2 hnorm =>
    have hh_full6 : Full fam jets (toE H) H.totalDegree 6 (hits fam jets H) := hu6 ▸ hh.full
    have hh_large6 : income H.totalDegree 6 < (hits fam jets H).card := hu6 ▸ hh.large
    have hh_band6 : core H.totalDegree 6 := hu6 ▸ hh.band
    have hh_idx6 : weightedTotalDegree Fin.val (toE H) = 6 := hh_full6.index
    rcases U6Norm.u6_deg3_split hh_idx6 hh_full6.active with
      ⟨hdeg3, hlin_eq⟩ | ⟨hdeg3, _⟩
    · by_cases hmix : pderiv 2 (pderiv 3 (toE H)) = 0
      · exact u6_nonmixed_reject hh_full6 table hh_large6 hb₁ hb₂
          (hh.toAtom.short g.seed) hdeg3 hmix
      · obtain ⟨δ, hδ⟩ := Deck.has_shift hφ hf table.d
        obtain ⟨a, w, l, d₀, c, p, hfund⟩ := hlin
        obtain ⟨m, e, δ₀, he, hallow, hF⟩ := hfund D.natDegree (altitude d H)
          τ.short (altitude_degree d hh.prime.ne_zero) (hu6 ▸ hL)
        have hF' : Banner.Funding H.totalDegree (Raw.index H) (altitude d H) D.natDegree
            l a w m e δ₀ c := hu6.symm ▸ hF
        obtain ⟨r, hr, hs⟩ := p.supply _ (Plane.mixed_width hmix) (hu6 ▸ hq)
        obtain ⟨n, hn, y, hy, hroof, h₀⟩ := Banner.interpolate hh.toAtom τ.positive
          (π := S.swap l) (fun P hv => S.stable P hv) hμ IRSProfile.card_index hφ hF' (hu6.symm ▸ hr)
        exact reject_u6LinMix hh_full6 table hh_large6 hh_band6 hb₁ hb₂ hdeg3 hlin_eq hmix
          hφ hf hδ ρ h₀ hroof p (hs n hn) τ.short he
          (fun z hz i j h₁ h₂ => τ.further (md := .u6LinMix) hh hu hμ hφ hallow hy hz h₁ (hu6.symm ▸ h₂))
    · obtain ⟨δ, hδ⟩ := Deck.has_shift hφ hf table.d
      by_cases hmult : Plane.Multiplicity φ δ 2
      · obtain ⟨a, w, l, d₀, c, p, hfund⟩ := hm2
        obtain ⟨m, e, δ₀, he, hallow, hF⟩ := hfund D.natDegree (altitude d H)
          τ.short (altitude_degree d hh.prime.ne_zero) (hu6 ▸ hL)
        have hF' : Banner.Funding H.totalDegree (Raw.index H) (altitude d H) D.natDegree
            l a w m e δ₀ c := hu6.symm ▸ hF
        obtain ⟨r, hr, hs⟩ := p.supply _ (quad_width hdeg3) (hu6 ▸ hq)
        obtain ⟨n, hn, y, hy, hroof, h₀⟩ := Banner.interpolate hh.toAtom τ.positive
          (π := S.swap l) (fun P hv => S.stable P hv) hμ IRSProfile.card_index hφ hF' (hu6.symm ▸ hr)
        exact reject_u6Mult2 hh_full6 table hh_large6 hh_band6 hb₁ hb₂ (hh.toAtom.short g.seed)
          hφ hf hδ hmult ρ h₀ hroof p (hs n hn) τ.short he
          (fun z hz i j h₁ h₂ => τ.further (md := .u6Mult2) hh hu hμ hφ hallow hy hz h₁ (hu6.symm ▸ h₂))
      · obtain ⟨a, w, l, d₀, c, p, hfund⟩ := hnorm
        obtain ⟨m, e, δ₀, he, hallow, hF⟩ := hfund D.natDegree (altitude d H)
          τ.short (altitude_degree d hh.prime.ne_zero) (hu6 ▸ hL)
        have hF' : Banner.Funding H.totalDegree (Raw.index H) (altitude d H) D.natDegree
            l a w m e δ₀ c := hu6.symm ▸ hF
        obtain ⟨r, hr, hs⟩ := p.supply _ (quad_width hdeg3) (hu6 ▸ hq)
        obtain ⟨n, hn, y, hy, hroof, h₀⟩ := Banner.interpolate hh.toAtom τ.positive
          (π := S.swap l) (fun P hv => S.stable P hv) hμ IRSProfile.card_index hφ hF' (hu6.symm ▸ hr)
        exact reject_u6Norm hh_full6 table hh_large6 hh_band6 hb₁ hb₂ hdeg3
          hφ hf hδ hmult ρ h₀ hroof p (hs n hn) τ.short he
          (fun z hz i j h₁ h₂ => τ.further (md := .u6Norm) hh hu hμ hφ hallow hy hz h₁ (hu6.symm ▸ h₂))

end Aster71.Swell
end
end
