import ProximityPrize.SubmissionLower.Arc219
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! Numerical requirements on an entire test. The clipWidth limits specify exactly where a further argument may be needed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

open Factors

namespace Trial
variable {W : Trial}

def clipWidth (W : Trial) := 184-W.r

def ClipConditions (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 3*b ∧ b+W.r ≤ 184 ∧ u+W.t ≤ 77

structure Clipped (W : Trial) : Prop where
  rate : 0 < W.c
  project : ∀ u : ℕ,0 < u → u+W.t ≤ 77 →
    2*u-1 < 2*(W.clipWidth-1) ∧
    projectedCost W.clipWidth u (↑(2*(W.clipWidth-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u
  localPrice : ∀ b u, W.ClipConditions b u → W.limit u < b →
    GroveAfford b u W.r W.t W.z (W.price u)
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 184 → 2*u+W.t ≤ 77 →
    discard b u < W.price (2*u) ∨ GrovePlain b u W.r W.t W.z (W.price (2*u))

theorem Clipped.positive (h : Clipped W) (hu : 0 < u) : 0 < W.price u := by
  have := h.rate
  unfold price
  positivity

theorem Clipped.full (h : Clipped W) (g : Setup f y)
    (hh : Incidence f y H b u T) (hu : 0 < u)
    (hb : b+W.r ≤ 184) (hw : u+W.t ≤ 77) (hx : W.price u ≤ T.card) :
    Full f y H b u T := by
  refine ⟨hh,?_,by omega⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := h.project u hu hw
  exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hu hn
    (show b ≤ W.clipWidth by unfold clipWidth;omega) (by unfold clipWidth;omega) h₁))

end Trial
end Aster71.Layers
end
end

/- AsterFocus71 -/
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional clipWidth. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

open Factors
namespace Trial.Clipped
variable {W : Trial}
  {L : Type} [Field L] [Algebra E L] [IsGalois E L] [IsSepClosed L]
  [CharP L 2130706433] [Infinite L]

local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

theorem descent (h : W.Clipped) (stock : Supply f.labels y 15988 6891 15988 (fun _ _ => True) Contact.Grove.fund) (g : Setup f y) (hh : Full f y H b u T)
    (hp : Prior D f.labels y 15988 6891 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hb : b+W.r ≤ 184) (hw : u+W.t ≤ 77) (hx : W.price u ≤ T.card) :
    Prime (ρ H) := by
  by_contra hn
  obtain ⟨P,hP,hp'⟩ := first_factor (L:=L) hh.toTypeCap
  have ht : TypeCap P P.totalDegree (idx P) := ⟨hP,rfl,rfl⟩
  obtain ⟨hb',hu',Q,hQ,hq,hq'⟩ := paired hh.toTypeCap ht hp' hn
  have hg := Factors.full hh ht hp' hb'
  have hx' := (W.price_mono hu').trans hx
  rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) with he|he
  · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
  obtain ⟨g'⟩ := setup_lift L g
  have hd' (x) (h₀ : x ∈ T) : eval (extended L y x) (ρ D) ≠ 0 := by
    rw [extended,eval_base]
    exact (map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
  exact hx'.not_gt (hg.grove_plain (long_lift L stock) g' (lift_prior hp) hd'
    (accessible hP hg.derivative) (h.positive (by have := hg.low;omega)) he)

theorem focus (h : W.Clipped) (stock : Supply f.labels y 15988 6891 15988 (fun _ _ => True) Contact.Grove.fund) (g : Concrete k f y) (hh : Incidence f y H b u T)
    (hp : Prior D f.labels y 15988 6891 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hu : 0 < u) (hb : b+W.r ≤ 184) (hw : u+W.t ≤ 77)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : W.price u ≤ T.card) :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) ∧ b ≤ W.limit u := by
  have hf := h.full g.toSetup hh hu hb hw hx
  let L := SeparableClosure E
  let _ : Infinite L := Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
  let _ : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap E L).injective _
  have hL := h.descent (L:=L) stock g.toSetup hf hp hd hb hw hx
  have ha := Accessible.of_map hh.prime hL hf.derivative
  refine ⟨hf,ha,le_of_not_gt fun hn => ?_⟩
  exact hx.not_gt (hf.grove_afford stock g hp hd ha hF hm (h.positive hu)
    (h.localPrice _ _ ⟨hf.low,hh.index_le,hb,hw⟩ hn))

end Trial.Clipped
end Aster71.Layers
end
end
/- AsterWindowScan71 -/
section
/-! Index scans certify the two price obligations for a complete trial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests.Grove
open Aster71.Tests
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

variable {foreign : Bool} {L M : List (List Window)}

def checkProjection (W : Trial) :=
  check (fun i =>
    let u := i+1
    let s := 2*(W.clipWidth-1)
    let v := 2*u-1
    decide (v < s ∧ projectedI W.clipWidth u s v (W.price u))) (77-W.t)

theorem projection_sound (h : checkProjection W = true)
    (hu : 0 < u) (hv : u+W.t ≤ 77) :
    2*u-1 < 2*(W.clipWidth-1) ∧
    projectedCost W.clipWidth u (↑(2*(W.clipWidth-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u := by
  obtain ⟨i,rfl⟩ : ∃ i,u=i+1 := ⟨u-1,by omega⟩
  have hh := checked h (show i < 77-W.t by omega)
  dsimp only at hh
  exact ⟨(of_decide_eq_true hh).1,projected_sound (of_decide_eq_true hh).2⟩
def weightI (foreign : Bool) (u : ℕ) := if foreign then 2*u else u
def upperI (W : Trial) (foreign : Bool) := if foreign then (184-W.r)/2 else 184-W.r
def lowerI (W : Trial) (foreign : Bool) (u : ℕ) :=
  if foreign then (u+2)/3 else max ((u+2)/3) (W.limit u+1)

def scanI (W : Trial) (foreign : Bool) : ℕ → List (List Window) → Bool
  | i,[] => decide (77 < weightI foreign i+W.t)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanI W foreign (i+1) M

def scanChunk (W : Trial) (foreign : Bool) (stop : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (i=stop)
  | i,L::M => coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
    scanChunk W foreign stop (i+1) M

theorem scanJoin {j : ℕ}
    (h : scanChunk W foreign j i L=true) (g : scanI W foreign j M=true) :
    scanI W foreign i (L++M)=true := by
  induction L generalizing i with
  | nil =>
    rw [scanChunk,decide_eq_true_eq] at h
    rwa [List.nil_append,h]
  | cons x xs ih =>
    rw [scanChunk,Bool.and_eq_true] at h
    rw [List.cons_append,scanI,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem scan_ok (h : scanI W foreign i L = true)
    (hi : i ≤ u) (hu : 3 ≤ u) (hw : weightI foreign u + W.t ≤ 77)
    (hl : lowerI W foreign u ≤ b) (hv : b ≤ upperI W foreign) :
    allowed W foreign u b := by
  induction L generalizing i with
  | nil =>
    rw [scanI,decide_eq_true_eq] at h
    unfold weightI at hw h
    split_ifs at hw h <;> omega
  | cons L M ih =>
    rw [scanI,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact covered h.1 hu hl hv
    exact ih h.2 he

def scans (W : Trial) (L M : List (List Window)) :=
  decide (0 < W.c) && scanI W false 3 L && scanI W true 3 M

theorem verify_trial (hp : checkProjection W = true) (h : scans W L M = true) : W.Clipped := by
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound hp hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Aster71.Tests.Grove
end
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

theorem Excess.clipFocus (h : Excess f y R D H W) (hA : R.totalDegree ≤ 184) (hI : index R ≤ 77) (stock : Supply f.labels y 15988 6891 15988 (fun _ _ => True) Contact.Grove.fund) (g : Concrete k f y) (hr : Seed f y R) (hw : W.Clipped)
    (hd : Reserve f y R D W) :
    Rich f y R H (W.price (index H)) ∧ H.totalDegree ≤ W.limit (index H) := by
  have hx := (degree_factor hr.ne h.joint).trans hA
  have ht := (index_factor hr.ne h.joint).trans hI
  have hn := ne_zero_of_dvd_ne_zero hr.ne hd.divides
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
  rw [index_mul hn h.prime.ne_zero] at ht
  have hb := hd.prior.degree
  have hu := hd.prior.index
  rw [base_degree] at hb
  rw [base_index] at hu
  obtain ⟨hf,_,hl⟩ := hw.focus stock g h.incidence hd.prior
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by omega) (by omega)
    (h.toAtom.box hr) (by decide) h.large.le
  have he := sites_subset f y D H
  exact ⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
    fun _ hz => (mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
    h.large.trans_le (card_le_card he)⟩,hl⟩


end Aster71.Raw
end
end
