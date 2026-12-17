import ProximityPrize.SubmissionLower.Jet91Basis

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open K1_13 (Row)
open K1_13_6 K1_13_6_2 K1_13_6_2_2

def delta (p : Shape) : Shape := ⟨p.b-2,p.j-6,p.t-2⟩

def lam (p : Shape) (k : ℕ) : Wide :=
  ⟨(Contact83Low48BentSupport.lifted p k).1,1+k-k/2,k/2⟩

def gamma (p : Shape) : Wide := ⟨(Contact83Low48BentSupport.graph p).1,1,0⟩

def caps (p q r : Shape) : Fin 5 → Wide :=
  ![⟨q,0,0⟩,⟨r,0,0⟩,gamma p,
    lam p (K1_13.taylorLength - 4),lam p (K1_13.taylorLength - 3)]

noncomputable def shadow (g : Row 4) (p : Shape) (a : GeoJets5) (C : Ideal GeoJets5) (k : ℕ) :
    Submodule GeoField GeoJets5 :=
  Submodule.span GeoField (band (delta p) a (lam p k)) ⊔
    (C ⊔ Ideal.span {generic5 (rawGraph g)} : Ideal GeoJets5).restrictScalars GeoField

def Support (g : Row 4) (p : Shape) (a : GeoJets5) (C : Ideal GeoJets5) : Prop :=
  Base (delta p) a ∧ a ∉ C ∧
  ∀ k : ℕ, generic5 (K1_13_6_2_2.denominator g k) ∈ shadow g p a C k ∧
    ∀ i ≤ k + 4, generic5 (padded g k i) ∈ shadow g p a C k

end Jet91
