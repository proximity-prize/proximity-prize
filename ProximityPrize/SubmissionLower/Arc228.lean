import ProximityPrize.SubmissionLower.Arc221
import ProximityPrize.SubmissionLower.Arc222
import ProximityPrize.SubmissionLower.Arc223
import ProximityPrize.SubmissionLower.Arc224
import ProximityPrize.SubmissionLower.Arc225
import ProximityPrize.SubmissionLower.Arc226
import ProximityPrize.SubmissionLower.Arc227
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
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

theorem Seed.grovePrunedSearch (h : Seed f y R) (hi : index R ≤ 77) (g : Setup f y) (hd : D ∣ R)
    (hl : 194 + W.price (77-index D) < (rest f y D).card) :
    ∃ H, Excess f y R D H W := by
  obtain ⟨F,rfl⟩ := hd
  have hn := h.ne
  have ht := right_ne_zero_of_mul hn
  have hx : locus y (rest f y D) F = rest f y D := by
    refine filter_true_of_mem fun z hz => ?_
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    have he := h.vanishes z hz
    rw [map_mul,map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have hb := (degree_factor hn (dvd_mul_left F D)).trans h.degree
  
  rw [index_mul (left_ne_zero_of_mul hn) ht] at hi
  have hu := W.price_mono (show index F ≤ 77-index D by omega)
  by_contra! hh
  have ht' : ∀ H,Atom F H → (locus y (rest f y D) H).card ≤ W.price (index H) := by
    intro H hH
    apply le_of_not_gt
    intro he
    exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
      mul_dvd_mul_left _ hH.divides,he⟩
  have hm := spread (T:=rest f y D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
  rw [hx] at hm
  exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))
theorem Seed.grovePrunedRetry (h : Seed f y R) (hi : index R ≤ 77) (g : Setup f y) (hd : D ∣ R)
    (hl : (hits f y D).card + 194 + W.price (77-index D) < target) :
    ∃ H, Excess f y R D H W := by
  apply h.grovePrunedSearch hi g hd
  have he := sum_rest f y D
  unfold target at hl
  omega
theorem Seed.grovePrunedRetry_two {V : Trial}
    (hr : Seed f y R) (hi : index R ≤ 77) (g : Setup f y)
    (h : Excess f y R D H W) (hD : Rich f y R D n)
    (hl : (hits f y D).card ≤ i) (hh : (hits f y H).card ≤ j)
    (he : i+j+194+V.price (77-index D-index H) < target) :
    ∃ G,Excess f y R (D*H) G V := by
  apply hr.grovePrunedRetry hi g h.joint
  rw [hits,locus_mul,index_mul hD.prime.ne_zero h.prime.ne_zero,←Nat.sub_sub]
  have hb := (card_union_le (hits f y D) (hits f y H)).trans (Nat.add_le_add hl hh)
  unfold hits at hb
  omega

end Aster71.Raw
end
end
section
noncomputable section
namespace Aster71.Tests.Grove
open Layers Raw Census Finset

def goodStem (V : Trial) := V.Clipped ∧ limits V (fun e v => decide (graphI e v (V.price v) true)) = true
def stem226 : {V : Trial // goodStem V} := ⟨sprout226,Pass226.sprout226_checked,by decide +kernel⟩
def stem227 : {V : Trial // goodStem V} := ⟨sprout227,Pass227.sprout227_checked,by decide +kernel⟩
def lastStem (b _v : ℕ) : {V : Trial // goodStem V} :=
  if 15 ≤ b then stem227 else stem226

def follow (b e v : ℕ) := (lastStem (b+e) v).val
def lastI (W V : Trial) (b u n e v : ℕ) :=
  let burden := n+194+V.price (77-u-v)
  let m := target-burden-1
  decide (graphI e v (W.price v) true ∨
    (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u (primary.price u) V.z ∧ Ahead e v (W.price v) V.z ∧
     burden < target ∧
     (graphI e v m true ∨ (v≤4 ∧ e≤22 ∧ due v ≤ m) ∨
       (priority b u < priority e v ∧ primary.price v ≤ m))))

def grovePrunedI (W : Trial) (next : ℕ → ℕ → Trial) (b u n : ℕ) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (income b u) W.z ∧
      n+194+W.price (77-u) < target) &&
    limits W (fun e v => lastI W (next e v) b u n e v)
end Aster71.Tests.Grove
end
end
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

namespace Inlet
variable {δ : ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests Tests.Grove
theorem grovePruned (fit : Fits fam 131961) (hA : R.totalDegree ≤ 184) (hi : Raw.index R ≤ 77) (src : Inlet ρ fam R E)
    (h : First fam jets R H) (pick : ShortPick fam jets R H)
    (fullPrice : PrimeCase fam jets R H)
    {W : Trial} {next : ℕ → ℕ → Trial}
    (hlow : limits W (fun _ v => decide (v≤11)) = true) (hw : W.Clipped) (hv : ∀ e v,goodStem (next e v))
    (ok : grovePrunedI W next H.totalDegree (Raw.index H) n = true) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  rw [grovePrunedI,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  have hd := fullPrice.toRich.reserve q.toSetup h₁ h₂ h₃.sound
  obtain ⟨G,hG⟩ := src.seed.grovePrunedRetry hi q.toSetup h.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 194) _) h₄)
  obtain ⟨h',hk⟩ := hG.clipFocus hA hi (Contact.Grove.supply ρ fam fit) q src.seed hw hd
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  unfold lastI at ht
  rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,fee,choice⟩
  · exact h'.reject q src.seed (graph_sound he)
  let V := next G.totalDegree (Raw.index G)
  have hm : (hits fam jets G).card ≤ target-(n+194+V.price (77-Raw.index H-Raw.index G))-1 := by
    rcases choice with he|⟨hl,hu,he⟩|⟨ha,hb⟩
    · exact h'.graph q src.seed (graph_sound he) (fun _ => rfl)
    · exact (early_bound src h' hl hu).trans he
    exact (pick G h'.toAtom (of_decide_eq_true (limits_sound hlow (h'.possible src.seed hk))) ha).trans hb
  have hp := hG.reserve q.toSetup h.toRich h' hd₁ hd₂ hf₁.sound hf₂.sound
  have cut : n+(target-(n+194+V.price (77-Raw.index H-Raw.index G))-1)+194+
        V.price (77-Raw.index H-Raw.index G) < target := by
    unfold V
    omega
  obtain ⟨Q,hQ⟩ := src.seed.grovePrunedRetry_two hi q.toSetup hG h.toRich hn hm cut
  obtain ⟨hq,hq'⟩ := hQ.clipFocus hA hi (Contact.Grove.supply ρ fam fit) q src.seed (hv _ _).1 hp
  exact hq.reject q src.seed (stopped (hv _ _).2 (hq.possible src.seed hq'))

theorem grove_branch (ρ : K →+* k) (fam : Family) (ht : Fits fam 131961) :
    ∃ R H, Inlet ρ fam R E ∧ First fam (fieldJet E ρ fam) R H ∧
      ShortPick fam (fieldJet E ρ fam) R H ∧ R.totalDegree ≤ 184 ∧ Raw.index R ≤ 77 ∧ PrimeCase fam (fieldJet E ρ fam) R H := by
  obtain ⟨R,hr,hb,hu⟩ := groveseed_seed (E:=E) ρ fam ht
  obtain ⟨q⟩ := realized (E:=E) Biv.sources ρ fam
  have src : Inlet ρ fam R E := ⟨hr,⟨q⟩⟩
  obtain ⟨H,h,cap,hi,pick⟩ := hr.start_max q (by omega) (by omega)
  rcases routes (b:=H.totalDegree) (u:=Raw.index H) ⟨cap,Or.inl hi⟩ with hg|hg|hg|hg
  · have hlo := beyond_four src h pick hg
    have hh : First fam (fieldJet E ρ fam) R H := ⟨h,cap,fun h => False.elim (by omega)⟩
    rcases reduce_pairs hg hlo with hn|hc
    · exact ⟨R,H,src,hh,pick,hb,hu,priced_prime src hh pick hn⟩
    exact (grid_reject src (improve src hh hlo hg) hc le_rfl (fun _ hz => fam.degree hz)).elim
  · exact (by have := hg.1;omega)
  · exact (h.reject q hr (graph_sound hg)).elim
  exact (grid_reject src h hg le_rfl (fun _ hz => fam.degree hz)).elim
end Inlet
end Aster71.Contact
end
end
