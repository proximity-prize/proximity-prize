import ProximityPrize.SubmissionLower.CommonStep
import ProximityPrize.SubmissionLower.CommonScan
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async true
set_option autoImplicit false
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests





theorem Seed.small_start (hr : Seed f y R) (g : Concrete k f y)
    (hb : R.totalDegree ≤ 209) (hu : index R ≤ 90) :
    ∃ H, Excess f y R 1 H primary ∧ (index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (index H)) := by
  by_contra! no
  have cap (H) (hH : Atom R H) : paid H.totalDegree (index H) (locus y f.labels H).card := by
    by_cases he : (locus y f.labels H).card ≤ 2720 * index H * 1000000000000
    · exact Or.inl he
    have hg : Excess f y R 1 H focusOnly := by
      refine ⟨hH,by simpa using hH.divides,?_⟩
      rw [sites_one]
      change 2240 * index H * 1000000000000 < (locus y f.labels H).card
      omega
    have hd := Reserve.one (W:=focusOnly) f y R rfl rfl
    have hq := fun x hx => (site_mem.mp (show x ∈ sites f y 1 H from hx)).1.2
    have hx := (degree_factor hr.ne hH.divides).trans hb
    have hi := (index_factor hr.ne hH.divides).trans hu
    obtain ⟨hf,ha,_⟩ := PassfocusOnly.valid.focus g hg.incidence hd.prior hq hg.positive
      (by change H.totalDegree+0≤209;omega) (by change index H+0≤90;omega)
      (hg.toAtom.box hr) (by decide) hg.large.le
    have low := hf.low
    have fee {p : ℕ} (hp : 0<p) (hs : Afford H.totalDegree (index H) 0 0 0 p) :
        (locus y f.labels H).card ≤ p := by
      have hh := hf.afford g hd.prior hq ha (hg.toAtom.box hr) (by decide) hp hs
      rw [sites_one] at hh
      exact hh.le
    by_cases hh : index H = 3 ∧ 181 ≤ H.totalDegree
    · refine Or.inr (Or.inr (Or.inl ⟨hh.1,hh.2,fee (by omega) ?_⟩))
      rw [hh.1]
      exact covered (b:=H.totalDegree) Opening.peak (by decide) hh.2 hx
    by_cases hw : index H = 3 ∧ 173 ≤ H.totalDegree
    · refine Or.inr (Or.inl ⟨hw.1,hw.2,fee (by omega) ?_⟩)
      rw [hw.1]
      exact covered (b:=H.totalDegree) Opening.shelf (by decide) hw.2 (by omega)
    by_cases hl : 11 ≤ index H ∧ index H ≤ 15 ∧ 200 ≤ H.totalDegree
    · exact Or.inr (Or.inr (Or.inr ⟨hl.2.1,hl.2.2,
        fee (by omega) (Opening.rim hl.1 hl.2.1 hl.2.2 hx)⟩))
    have gap : index H ≤ 12 → broad.limit (index H) < H.totalDegree := by
      intro hl
      have hn := no H ⟨hg.toAtom,hg.joint,hg.large⟩
      omega
    exact Or.inl (fee (by change 0 < 2720*index H*1000000000000; omega) (Opening.along low hi hx (index_le_degree _) gap (by omega) (by omega)))
  have lim := step958 hr.ne g.jets.values hb hu cap
  have hx : locus y f.labels R = f.labels := filter_true_of_mem fun z hz => hr.vanishes z hz
  rw [hx,←hr.count] at lim
  exact lt_irrefl _ lim

end Aster71.Raw
end
end
