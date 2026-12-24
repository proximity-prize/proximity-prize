import ProximityPrize.SubmissionLower.Arc035
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 13000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def ridge68 : List Window := [⟨23,133,4323,5280,17423291507,1,1⟩,⟨134,193,5320,7680,22102289758,1,1⟩]
theorem check68 : coverI broad false 68 193 23 ridge68 = true := by decide +kernel
def ridge69 : List Window := [⟨23,130,4389,5160,17478461193,1,1⟩,⟨131,191,5200,7600,22884139706,1,1⟩]
theorem check69 : coverI broad false 69 191 23 ridge69 = true := by decide +kernel
def ridge70 : List Window := [⟨24,131,4455,5200,18018365721,1,1⟩,⟨132,189,5240,7520,23321081936,1,1⟩]
theorem check70 : coverI broad false 70 189 24 ridge70 = true := by decide +kernel
def ridge71 : List Window := [⟨24,126,4521,5000,17795569047,1,1⟩,⟨127,187,5040,7440,24311711496,1,1⟩]
theorem check71 : coverI broad false 71 187 24 ridge71 = true := by decide +kernel
def ridge72 : List Window := [⟨24,122,4587,4840,17672870627,1,1⟩,⟨123,184,4880,7320,25116461621,1,1⟩,⟨185,185,7360,7360,21961617005,1,1⟩]
theorem check72 : coverI broad false 72 185 24 ridge72 = true := by decide +kernel
def ridge73 : List Window := [⟨25,121,4653,4800,17933823938,1,1⟩,⟨122,182,4840,7240,25752327207,1,1⟩,⟨183,183,7280,7280,22267160347,1,1⟩]
theorem check73 : coverI broad false 73 183 25 ridge73 = true := by decide +kernel
def ridge74 : List Window := [⟨25,112,4719,4719,17645780330,1,1⟩,⟨113,180,4719,7160,26615312553,1,1⟩]
theorem check74 : coverI broad false 74 180 25 ridge74 = true := by decide +kernel
def ridge75 : List Window := [⟨25,99,4785,4785,17396285503,1,1⟩,⟨100,177,4785,7040,26813358069,1,1⟩,⟨178,178,7080,7080,22736407041,1,1⟩]
theorem check75 : coverI broad false 75 178 25 ridge75 = true := by decide +kernel
def ridge76 : List Window := [⟨26,91,4851,4851,17416527513,1,1⟩,⟨92,175,4851,6960,27143115774,1,1⟩]
theorem check76 : coverI broad false 76 175 26 ridge76 = true := by decide +kernel
def ridge77 : List Window := [⟨26,76,4917,4917,16975015677,1,1⟩,⟨77,172,4917,6840,27311567339,1,1⟩,⟨173,173,6880,6880,23217563267,1,1⟩]
theorem check77 : coverI broad false 77 173 26 ridge77 = true := by decide +kernel
def ridge78 : List Window := [⟨26,59,4983,4983,16353682986,1,1⟩,⟨60,170,4983,6760,27618757176,1,1⟩]
theorem check78 : coverI broad false 78 170 26 ridge78 = true := by decide +kernel
def ridge79 : List Window := [⟨27,48,5049,5049,16077650087,1,1⟩,⟨49,158,5049,6280,26311820057,1,1⟩,⟨159,167,6320,6640,24808214992,1,1⟩]
theorem check79 : coverI broad false 79 167 27 ridge79 = true := by decide +kernel
def ridge80 : List Window := [⟨27,29,5115,5115,15203335462,1,1⟩,⟨30,46,5115,5115,16393475981,1,1⟩,⟨47,139,5115,5520,23758424810,1,1⟩,⟨140,164,5560,6520,26735204245,1,1⟩]
theorem check80 : coverI broad false 80 164 27 ridge80 = true := by decide +kernel
def ridge81 : List Window := [⟨27,58,5647,5181,17712388269,1,1⟩,⟨59,161,5181,6400,27973016274,1,1⟩]
theorem check81 : coverI broad false 81 161 27 ridge81 = true := by decide +kernel
def ridge82 : List Window := [⟨28,57,5981,5247,18350490336,1,1⟩,⟨58,143,5247,5680,25454972771,1,1⟩,⟨144,157,5720,6240,26701653747,1,1⟩,⟨158,158,6280,6280,25641600406,1,1⟩]
theorem check82 : coverI broad false 82 158 28 ridge82 = true := by decide +kernel
def ridge83 : List Window := [⟨33,60,6375,5313,19567837612,1,1⟩,⟨61,134,5313,5320,24383032621,1,1⟩,⟨135,153,5360,6080,27634412346,1,1⟩,⟨154,154,6120,6120,26027079344,1,1⟩]
theorem check83 : coverI broad false 83 154 33 ridge83 = true := by decide +kernel
def edge (u : ℕ) := ([194, 192, 190, 188, 186, 184, 181, 179, 176, 174, 171, 168, 165, 162, 159, 155] : List ℕ)[u-68]?.getD 0

def remaining (b u : ℕ) :=
  possible broad b u ∧ (u ≤ 11 ∨ (68 ≤ u ∧ (edge u ≤ b ∨ (u=83 ∧ b≤32))))

theorem residual {b u : ℕ} (p : possible broad b u)
    (h : ¬ allowed broad false u b) : remaining b u := by
  refine ⟨p,?_⟩
  obtain ⟨h₀,h₁,h₂,h₃⟩ := p
  by_cases h₄ : u ≤ 11
  · exact Or.inl h₄
  have hn : 68 ≤ u := by
    by_contra! h'
    have hz : broad.limit u = 0 := by
      interval_cases u <;> decide +kernel
    omega
  refine Or.inr ⟨hn,?_⟩
  by_contra! hd
  apply h
  interval_cases u
  · have hu : edge 68 = 194 := by decide +kernel
    exact covered check68 (by decide) (by omega) (by omega)
  · have hu : edge 69 = 192 := by decide +kernel
    exact covered check69 (by decide) (by omega) (by omega)
  · have hu : edge 70 = 190 := by decide +kernel
    exact covered check70 (by decide) (by omega) (by omega)
  · have hu : edge 71 = 188 := by decide +kernel
    exact covered check71 (by decide) (by omega) (by omega)
  · have hu : edge 72 = 186 := by decide +kernel
    exact covered check72 (by decide) (by omega) (by omega)
  · have hu : edge 73 = 184 := by decide +kernel
    exact covered check73 (by decide) (by omega) (by omega)
  · have hu : edge 74 = 181 := by decide +kernel
    exact covered check74 (by decide) (by omega) (by omega)
  · have hu : edge 75 = 179 := by decide +kernel
    exact covered check75 (by decide) (by omega) (by omega)
  · have hu : edge 76 = 176 := by decide +kernel
    exact covered check76 (by decide) (by omega) (by omega)
  · have hu : edge 77 = 174 := by decide +kernel
    exact covered check77 (by decide) (by omega) (by omega)
  · have hu : edge 78 = 171 := by decide +kernel
    exact covered check78 (by decide) (by omega) (by omega)
  · have hu : edge 79 = 168 := by decide +kernel
    exact covered check79 (by decide) (by omega) (by omega)
  · have hu : edge 80 = 165 := by decide +kernel
    exact covered check80 (by decide) (by omega) (by omega)
  · have hu : edge 81 = 162 := by decide +kernel
    exact covered check81 (by decide) (by omega) (by omega)
  · have hu : edge 82 = 159 := by decide +kernel
    exact covered check82 (by decide) (by omega) (by omega)
  · have hu : edge 83 = 155 := by decide +kernel
    exact covered check83 (by decide) (by omega) (by omega)
end Aster71.Tests
end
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
theorem First.remaining (hh : First f y R H) (hr : Seed f y R) (g : Concrete k f y) :
    Tests.remaining H.totalDegree (index H) := by
  apply residual hh.cap
  intro hc
  have hd := Reserve.one (W:=broad) f y R rfl rfl
  have he : Excess f y R 1 H broad :=
    ⟨hh.toAtom,by simpa using hh.divides,by rw [sites_one];exact hh.large⟩
  have hb := (degree_factor hr.ne he.joint).trans hr.degree
  have hu := (index_factor hr.ne he.joint).trans hr.order
  have hq := fun x hx => (site_mem.mp (show x ∈ sites f y 1 H from hx)).1.2
  obtain ⟨hf,ha,_⟩ := broad_checked.focus g he.incidence hd.prior hq he.positive
    (by simpa only [one_mul,show broad.r=0 by rfl,Nat.add_zero] using hb)
    (by simpa only [one_mul,show broad.t=0 by rfl,Nat.add_zero] using hu)
    (he.toAtom.box hr) (by decide) he.large.le
  exact he.large.le.not_gt (hf.afford g hd.prior hq ha (he.toAtom.box hr) (by decide)
    (broad_checked.positive he.positive) hc)
end Aster71.Raw
end
end
