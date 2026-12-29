import ProximityPrize.SubmissionLower.RevisedCount
import ProximityPrize.SubmissionLower.RevisedRuling
import ProximityPrize.SubmissionLower.Sky044
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
/- AtlasStaticPlane71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7014.Bezout4Cap (HasCap4 Support4Cap)
open MvPolynomial (aeval eval support_rename_of_injective degreeOf_le_iff)
open Atlas71.Static72
variable {Q : Poly4} {H₀ : Flow.Raw}
structure Span72 (h : ℕ) : Prop where
  low : 1004 ≤ h
  high : h ≤ 5485
theorem packet72 (pk : Ruling.Tuned.Agreement g w₀ Γ h) :
    ∃ M : Data71, ∃ D : Decode M Γ, M.overhead = h ∧ D.scalar = g := by
  obtain ⟨r,B,V,F,a,hC,hR,he⟩ := pk
  have hd : ∀ z ∈ Γ, (g z).natDegree ≤ 131071 + h := by
    intro z hz
    have hb := hC.degree z hz
    omega
  exact ⟨⟨h,r⟩,⟨g,hC.inj,hd,hR⟩,rfl,rfl⟩
theorem eval_static72 (M : Data71) (D : Decode M Γ) (hd : D.scalar = g)
    (w₀ z : K) (hs : ∀ m ∈ Q.support, m 3 = 0) :
    eval (staticJetPoint M D z) Q = eval (physicalPoint g w₀ z) (rename Fin.castSucc Q) := by
  rw [eval_four,MvPolynomial.eval_eq',MvPolynomial.eval_eq',←hd]
  refine sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · rfl
  change _ ^ m 3 = _ ^ m 3
  rw [hs m hm,pow_zero,pow_zero]
theorem static_plane_count72 (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hs : Γ' ⊆ Γ)
    (hn : F ≠ 0) (hw : degreeOf 2 F = 0) (hf : Fixed F) (hd : planeX F < p7000)
    (hz : ∀ z ∈ Γ', aeval (point g w₀ z) F = 0) :
    (Γ'.card:ℚ) ≤ 548084*(planeX F:ℚ)^2 := by
  obtain ⟨H,q⟩ := Flow.choose_lift hn
  obtain ⟨Q,hQ⟩ := q.four hf.2
  have he : Q ≠ 0 := by intro hh;rw [hh,map_zero] at hQ;exact q.live hQ.symm
  have hc := q.fourCap hQ le_rfl hw hf.1
  obtain ⟨M,D,hm,hD⟩ := packet72 pk
  apply static_lower_count M D (hm.symm ▸ (show 983 ≤ h by have := ht.low;omega)) (hm.symm ▸ ht.high) hd he hc hs
  intro z h'
  rw [eval_static72 M D hD w₀ z (Koala7000.StaticDiff.isZFree_of_hasCap4 hc),hQ]
  exact q.zeros _ _ _ (hz z h')
end Iris71.Geo
end
end
