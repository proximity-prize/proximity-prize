import ProximityPrize.SubmissionLower.Arc180
set_option Elab.async true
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




def ShortPick (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k)) :=
  ∀ G,Atom R G → index G ≤ 11 → priority H.totalDegree (index H) < priority G.totalDegree (index G) →
    (hits f y G).card ≤ primary.price (index G)

theorem Seed.small_start (hr : Seed f y R) (g : Concrete k f y)
    (hb : R.totalDegree ≤ 194) (hu : index R ≤ 83) :
    ∃ H,Excess f y R 1 H primary ∧ index H ≤ 11 := by
  by_contra! h
  have cap (H) (hH : Atom R H) : (locus y f.labels H).card ≤ bay.price (index H) := by
    by_contra! he
    have hg : Excess f y R 1 H broad := by
      refine ⟨hH,by simpa using hH.divides,?_⟩
      rw [sites_one]
      exact lt_of_le_of_lt (by unfold Trial.price broad bay;dsimp;omega) he
    have hd := Reserve.one (W:=broad) f y R rfl rfl
    obtain ⟨h₁,h₂⟩ := hg.focus g hr broad_checked hd
    have hh : First f y R H := ⟨h₁,h₁.possible (W:=broad) hr h₂,fun hsmall =>
      False.elim ((h H ⟨hg.toAtom,hg.joint,hg.large⟩).not_ge (by omega))⟩
    have hq := fun x hx => (site_mem.mp (show x ∈ sites f y 1 H from hx)).1.2
    have hh' := h H ⟨hg.toAtom,hg.joint,hg.large⟩
    have ha := ((hh.remaining hr g).2.resolve_left hh'.not_ge).1
    have hx := (degree_factor hr.ne hH.divides).trans hb
    have hi := (index_factor hr.ne hH.divides).trans hu
    obtain ⟨hf,ha',_⟩ := broad_checked.focus g hg.incidence hd.prior hq hg.positive
      (by change H.totalDegree+0≤194;omega) (by change index H+0≤83;omega)
      (hg.toAtom.box hr) (by decide) hg.large.le
    have hs : Afford H.totalDegree (index H) 0 0 0 (bay.price (index H)) :=
      bay_allowed ha hi (index_le_degree _) hx
    have hp : 0 < bay.price (index H) := by
      unfold Trial.price bay
      dsimp
      omega
    have hl := hf.afford g hd.prior hq ha' (hg.toAtom.box hr) (by decide) hp hs
    rw [sites_one] at hl
    exact he.le.not_gt hl
  have hlim := spread bay hr.ne g.jets.values cap
  have hx : locus y f.labels R = f.labels := filter_true_of_mem fun z hz => hr.vanishes z hz
  rw [hx,←hr.count] at hlim
  have hq := hlim.trans (Nat.add_le_add hb (bay.price_mono hu))
  exact (by decide +kernel : ¬245350000000000000 ≤ 194 + bay.price 83) hq

theorem Seed.start_max (hr : Seed f y R) (g : Concrete k f y)
    (hb : R.totalDegree ≤ 194) (hu : index R ≤ 83) :
    ∃ H,Rich f y R H (primary.price (index H)) ∧ possible broad H.totalDegree (index H) ∧
      index H ≤ 11 ∧ ShortPick f y R H := by
  classical
  let grade := fun (G : MvPolynomial Coord (Polynomial k)) => priority G.totalDegree (index G)
  let s := (range 16380).filter fun n => ∃ H,Excess f y R 1 H primary ∧ index H ≤ 11 ∧ grade H = n
  have inside {G} (h : Excess f y R 1 G primary) (hl : index G ≤ 11) : grade G ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,G,h,hl,rfl⟩
    have := h.toAtom.degree hr
    unfold grade priority
    omega
  obtain ⟨J,hJ,hj⟩ := hr.small_start g hb hu
  have hs : s.Nonempty := ⟨_,inside hJ hj⟩
  obtain ⟨H,hH,hi,he⟩ := (mem_filter.mp (max'_mem s hs)).2
  have hh : ShortPick f y R H := by
    intro G hG hgg hlt
    by_contra! h
    have hg : Excess f y R 1 G primary := ⟨hG,by simpa using hG.divides,by rwa [sites_one]⟩
    exact hlt.not_ge ((le_max' s _ (inside hg hgg)).trans he.ge)
  obtain ⟨h₁,h₂⟩ := (show Excess f y R 1 H broad from ⟨hH.toAtom,hH.joint,hH.large⟩).focus g hr broad_checked (Reserve.one _ _ _ rfl rfl)
  exact ⟨H,h₁,h₁.possible (W:=broad) hr h₂,hi,hh⟩
end Aster71.Raw
end
end
