-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart026

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open PolynomialDifferential
variable {d H B W H' B' W' : ℕ} {A : Type*} [CommRing A]
  {p q : MvPolynomial (JetVariable d) A}
namespace Limits
theorem mono (h : Limits H B W p) (hz : H ≤ H') (hb : B ≤ B') (hw : W ≤ W') :
    Limits H' B' W' p := ⟨h.label.mono hz,h.jets.mono hb,h.index.mono hw⟩
theorem mul (h : Limits H B W p) (g : Limits H' B' W' q) :
    Limits (H+H') (B+B') (W+W') (p*q) :=
  ⟨h.label.mul g.label,h.jets.mul g.jets,h.index.mul g.index⟩
theorem pow (h : Limits H B W p) (j : ℕ) :
    Limits (j*H) (j*B) (j*W) (p^j) :=
  ⟨h.label.pow j,h.jets.pow j,h.index.pow j⟩
theorem scal (h : Limits H B W p) (a : A) :
    Limits H B W (C a*p) :=
  ⟨h.label.scal a,h.jets.scal a,h.index.scal a⟩
theorem sub (h : Limits H B W p) (g : Limits H B W q) :
    Limits H B W (p-q) := ⟨h.label.sub g.label,h.jets.sub g.jets,h.index.sub g.index⟩
theorem add (h : Limits H B W p) (g : Limits H B W q) :
    Limits H B W (p+q) := ⟨h.label.add g.label,h.jets.add g.jets,h.index.add g.index⟩
theorem sum {τ : Type*} {S : Finset τ} {g : τ → MvPolynomial (JetVariable d) A}
    (h : ∀ i ∈ S, Limits H B W (g i)) : Limits H B W (∑ i ∈ S, g i) :=
  ⟨WeightCap.sum fun i hi => (h i hi).label,WeightCap.sum fun i hi => (h i hi).jets,
    WeightCap.sum fun i hi => (h i hi).index⟩
theorem pd (h : Limits H B W p) (i : JetVariable d) :
    Limits H B W (pderiv i p) :=
  ⟨(h.label.pd i).mono (Nat.sub_le ..),(h.jets.pd i).mono (Nat.sub_le ..),
    (h.index.pd i).mono (Nat.sub_le ..)⟩
theorem const (a : A) : Limits H B W (C a : MvPolynomial (JetVariable d) A) :=
  ⟨(WeightCap.const a).mono (Nat.zero_le _),(WeightCap.const a).mono (Nat.zero_le _),
    (WeightCap.const a).mono (Nat.zero_le _)⟩
theorem label_var [Nontrivial A] :
    Limits 1 0 0 (X none : MvPolynomial (JetVariable d) A) :=
  ⟨WeightCap.var _,WeightCap.var _,WeightCap.var _⟩
theorem jet_var [Nontrivial A] (i : Fin (d+1)) :
    Limits 0 1 i.val (X (some i) : MvPolynomial (JetVariable d) A) := by
  constructor <;> refine (WeightCap.var _).mono ?_ <;> simp [fee]
theorem total (h : Limits H B W p) : p.totalDegree ≤ H+B := by
  refine Finset.sup_le fun a ha => ?_
  have he : Finsupp.degree a =
      Finsupp.weight (fee d 1 0 0) a + Finsupp.weight (fee d 0 1 0) a := by
    rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,
      Finsupp.weight_eq_sum,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro (_|i) _ <;> simp [fee]
  change Finsupp.degree a ≤ _
  rw [he]
  exact Nat.add_le_add (h.label _ ha) (h.jets _ ha)
end Limits
end Koala73.Geometry
end
end
