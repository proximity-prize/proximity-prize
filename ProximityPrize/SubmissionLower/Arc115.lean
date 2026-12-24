import ProximityPrize.SubmissionLower.Arc064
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

def priority (b u : ℕ) := 195*u+b

def MaximalHit (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k)) :=
  ∀ G,Atom R G → priority H.totalDegree (index H) < priority G.totalDegree (index G) →
    (hits f y G).card ≤ primary.price (index G)

theorem Seed.choose_maximum (hr : Seed f y R) (g : Concrete k f y) :
    ∃ H,First f y R H ∧ MaximalHit f y R H := by
  classical
  let grade := fun (G : MvPolynomial Coord (Polynomial k)) => priority G.totalDegree (index G)
  let s := (range 16380).filter fun n => ∃ H,Excess f y R 1 H primary ∧ grade H = n
  have inside {G} (h : Excess f y R 1 G primary) : grade G ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,G,h,rfl⟩
    have := h.toAtom.degree hr
    have := h.toAtom.bound hr
    unfold grade priority
    omega
  obtain ⟨J,hJ⟩ := hr.initial g.toSetup
  have hs : s.Nonempty := ⟨_,inside hJ⟩
  obtain ⟨H,hH,he⟩ := (mem_filter.mp (max'_mem s hs)).2
  have hh : MaximalHit f y R H := by
    intro G hG hlt
    by_contra! h
    have hg : Excess f y R 1 G primary := ⟨hG,by simpa using hG.divides,by rwa [sites_one]⟩
    exact hlt.not_ge ((le_max' s _ (inside hg)).trans he.ge)
  have hc : Favored f y R H := by
    intro hu G hG hg
    apply hh G hG
    have := hH.toAtom.degree hr
    unfold priority
    omega
  obtain ⟨h₁,h₂⟩ := (show Excess f y R 1 H broad from ⟨hH.toAtom,hH.joint,hH.large⟩).focus g hr broad_checked (Reserve.one _ _ _ rfl rfl)
  exact ⟨H,⟨h₁,h₁.possible (W:=broad) hr h₂,hc⟩,hh⟩
end Aster71.Raw
end
end

section
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def goodLast (V : Trial) := V.Checked ∧ limits V (fun e v => decide (graphI e v (V.price v) true)) = true
def secondI (W V : Trial) (b u n e v : ℕ) :=
  let burden := n+194+V.price (83-u-v)
  let m := target-burden-1
  decide (graphI e v (W.price v) true ∨
    (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u (primary.price u) V.z ∧ Ahead e v (W.price v) V.z ∧
     burden < target ∧
     (graphI e v m true ∨ (v≤4 ∧ e≤22 ∧ due v ≤ m) ∨
       (priority b u < priority e v ∧ primary.price v ≤ m))))

def passesI (W : Trial) (next : ℕ → ℕ → Trial) (b u n : ℕ) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
      n+194+W.price (83-u) < target) &&
    limits W (fun e v => secondI W (next e v) b u n e v)
end Aster71.Tests
end
end
/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]


open Tests
local notation "jets" => fieldJet E ρ fam
theorem amplify (src : Source ρ fam R E)
    (h : First fam jets R H) (pick : MaximalHit fam jets R H)
    {W : Trial} {next : ℕ → ℕ → Trial}
    (hw : W.Checked) (hv : ∀ e v,goodLast (next e v))
    (ok : passesI W next H.totalDegree (Raw.index H) n = true) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  rw [passesI,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hd := h.toRich.reserve q.toSetup h₁ h₂ h₃.sound
  obtain ⟨G,hG⟩ := src.seed.retry q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 194) _) h₄)
  obtain ⟨h',hk⟩ := hG.focus q src.seed hw hd
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  unfold secondI at ht
  rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,fee,choice⟩
  · exact h'.reject q src.seed (graph_sound he)
  let V := next G.totalDegree (Raw.index G)
  have hm : (hits fam jets G).card ≤ target-(n+194+V.price (83-Raw.index H-Raw.index G))-1 := by
    rcases choice with he|⟨hl,hu,he⟩|⟨ha,hb⟩
    · exact h'.graph q src.seed (graph_sound he) (fun _ => rfl)
    · exact (early_bound src h' hl hu).trans he
    exact (pick G h'.toAtom ha).trans hb
  have hp := hG.reserve q.toSetup h.toRich h' hd₁ hd₂ hf₁.sound hf₂.sound
  have cut : n+(target-(n+194+V.price (83-Raw.index H-Raw.index G))-1)+194+
        V.price (83-Raw.index H-Raw.index G) < target := by
    unfold V
    omega
  obtain ⟨Q,hQ⟩ := src.seed.retry_two q.toSetup hG h.toRich hn hm cut
  obtain ⟨hq,hq'⟩ := hQ.focus q src.seed (hv _ _).1 hp
  exact hq.reject q src.seed (stopped (hv _ _).2 (hq.possible src.seed hq'))

end Aster71.Contact
end
end
