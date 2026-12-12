import ProximityPrize.SubmissionLower.Jet4_Low77Cover
import ProximityPrize.SubmissionLower.Jet4_Low77Store
import ProximityPrize.SubmissionLower.Jet4_Subcase2bGeom
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k

set_option Elab.async false

namespace Koala6977.Low.Primary
open Finset MvPolynomial
open K1 (I K)
open K1_13 (Shape InBox)
open K1_13_6 (GenericField GeoJets)
open Koala6978.Jet4.Descent (Messages6977)
open Koala6978.Jet4.Subcase2b Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound24k
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000)

abbrev Bent {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι) :=
  ∀ T' : Finset ι, T' ⊆ ctx.T → ∀ (box : Shape) (g : MvPolynomial (Fin 4) k),
    Irreducible g → 1 ≤ (shape4 g).t → (shape4 g).t < K1.p →
    (∀ i ∈ T', g ∈ ctx.P i) → InBox (shape4 g) box →
    box.j ≤ box.b → 1 ≤ box.t → 3*box.t+3 ≤ box.j →
    ∀ f₁ f₂ : MvPolynomial (Fin 4) k, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
      1920*(∑ i ∈ T', ctx.vP i f₁*ctx.vP i f₂*ctx.w i) ≤ B_A box (chShape (shape4 f₁)) (chShape (shape4 f₂))

abbrev Claim [Infinite GenericField] : Prop :=
  ∀ {w : I → K} {Γ : Finset K} {s : K → Polynomial K} (hm : Messages6977 w Γ s)
    (marks : Ideal GeoJets → Finset K) (ctx : Subcase2bCtx GenericField (Ideal GeoJets)),
    ctx.P = (fun z => z.comap genToGeo) → ctx.w = (fun z => (marks z).card) →
    (∀ z ∈ ctx.T, GoodSurface2b hm z (marks z)) → (∀ z ∈ ctx.T, 2≤(marks z).card) →
    Bent ctx → 1≤(shape4 ctx.g0).t → Cover.persistent (shape4 ctx.g0).b (shape4 ctx.g0).j (shape4 ctx.g0).t=false →
    ctx.CW≤534 → capW8000 ctx.CW*CAP_UNIT<ctx.M →
    (∑ r ∈ Icc 1 (maxOrder24000-1), Module.finrank GenericField
      ↥(jetSubmodule24000 GenericField ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r)) < 697598338040624532

noncomputable abbrev rank {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι) (r : Nat) :=
  Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r)

end Koala6977.Low.Primary
