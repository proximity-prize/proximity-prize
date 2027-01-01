import ProximityPrize.SubmissionLower.MoveY13
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.MarkMove18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
open Contact Contact.DiscDone18 Contact.DiscMark18 Disc18
open Scalar7109.Discs
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
  {fam : Family} {ρ : K →+* k} {R H : Form k} {ν : Shape} {μ : I → ℕ}
  {b N i j L h n t u s r : ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {v v' : MarkRate}
def QuadPlans (b u N L h n s U r : ℕ) :=
  Plain 2 b u N L h n s U r ∧ Plan b u N L h n s U r
def QuadScope (b u N r i j m n : ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => QuadPlans b u N L h x s U r)
theorem quad_scope {m : ℕ} {z : Rule}
    (h₂ : Scope 2 b u N r i j m n z) (h₃ : Scope 3 b u N r i j m n z) :
    QuadScope b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  exact ⟨h₂ L h x s U hf hh hl hr hm hn hd hg,h₃ L h x s U hf hh hl hr hm hn hd hg⟩
def QuadSupply (ρ : K →+* k) (fam : Family) (b N L h s : ℕ) :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i,χ i≤r) ∧ Mark ρ fam χ n ∧ QuadPlans b 6 N L h n s (∑ i,χ i) r
def QuadStart (b N i j t u : ℕ) (v : MarkRate) :=
  ∀ (k : Type) [Field k] [CharP k 2130706433] (ρ : K →+* k) (fam : Family)
    (P : Scalar7109.Discs.Biv k) (L h s : ℕ), Contact.Fits fam 132145 →
    953≤h → h≤1074 → i≤L → L≤j → (131071+h)*b≤L →
    (∀ x : MarkRate, x.Valid b t u → x.Cap ρ fam P → x.Price b t u L h s) →
    v.Cap ρ fam P → QuadSupply ρ fam b N L h s
theorem quadStart (hv : v.Valid b t u)
    (hs : QuadScope b 6 N 0 i j 0 0 (v.rule b t u 0 0)) : QuadStart b N i j t u v := by
  intro k _ _ ρ fam P L h s _ hf hh hi hj hd hq hc
  exact ⟨0,0,fun _ => 0,fun _ => le_rfl,unmarked ρ fam,
    hs _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp [MarkRate.rule]⟩⟩
theorem QuadStart.step (hprev : QuadStart b N i j t u v) (hden : v.a+v.b=10000)
    (hb : 10000*262144+v.w*132145≤v.c+v.w*(n+1))
    (hv : v'.Valid b t u)
    (hs : QuadScope b 6 N 1 i j 132145 n (v'.rule b t u v.c v.w)) :
    QuadStart b N i j t u v' := by
  intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
  by_cases hcap : v.Cap ρ fam P
  · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
  obtain ⟨Q,hQ,hg,hr⟩ := marked_fail hcap
  rw [hden] at hr
  have ho : 132145≤height 132145 Q := by
    simpa only [hg,mul_one] using height_floor hQ.ne_zero 132145
  have hu := agree_total_le IRSProfile.card_index hQ hg (grid ρ) (word ρ fam)
  have hn : height 132145 Q≤n := by
    by_contra! h
    have hy := Nat.mul_le_mul_left v.w (show n+1≤height 132145 Q from h)
    omega
  exact ⟨1,_,_,agree_le hQ hg _ _,linear_mark hQ hg fit ρ,
    hs _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩
def QuadDone (b N i j t u : ℕ) :=
  ∀ (k : Type) [Field k] [CharP k 2130706433] (ρ : K →+* k) (fam : Family)
    (P : Scalar7109.Discs.Biv k) (L h s : ℕ), Contact.Fits fam 132145 →
    953≤h → h≤1074 → i≤L → L≤j → (131071+h)*b≤L →
    (∀ x : MarkRate, x.Valid b t u → x.Cap ρ fam P → x.Price b t u L h s) →
    QuadSupply ρ fam b N L h s
theorem QuadStart.done (hprev : QuadStart b N i j t u v)
    (hw : v.a+v.b≤v.w) (hc : (v.a+v.b)*215994≤v.c) : QuadDone b N i j t u := by
  intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
  exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
    ((fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index hw hc P)
theorem QuadDone.join (h₁ : QuadDone b N i n t u) (h₂ : QuadDone b N (n+1) j t u) : QuadDone b N i j t u := by
  intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
  by_cases hx : L≤n
  · exact h₁ k ρ fam P L h s fit hf hh hi hx hd hq
  exact h₂ k ρ fam P L h s fit hf hh (by omega) hj hd hq
end Aster71.Swell.MarkMove18
end
