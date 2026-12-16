import ProximityPrize.SubmissionLower.TarDual90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical

namespace TarDX
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_4
open scoped nonZeroDivisors
variable {C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J:Ideal RootAmbient} {g n:ℕ}
  {R:PrimitiveRoot C₀ J g}

abbrev inc (R:PrimitiveRoot C₀ J g):= AdjoinRoot.of (rootPolynomial R)
abbrev raw (A:CoefficientChart R n):=
  (AdjoinRoot.mk (rootPolynomial R)).comp (chartRootMap A)
theorem raw_zero (A:CoefficientChart R n) (Q:SourceRing n) :
    raw A Q=0 ↔ Q ∈ chartSource A :=
  Ideal.Quotient.eq_zero_iff_mem
theorem raw_jet (A:CoefficientChart R n) (hg:0<g) (gp:g<K1.p) :
    ∃ B:RootField R→+*Dual (RootField R), (∀x,(B x).fst=x) ∧
    ∀ x:Polynomial (ConstantSeedField C₀), (B (inc R (insertX C₀ x))).snd=inc R (insertX C₀ x.derivative) := by
  let F:=rootPolynomial R
  let E:=ConstantSeedX C₀
  let ψ := polyJet ((inc R).comp (insertX C₀))
  have p0:Function.Injective ((fstHom _).comp ψ):=
    (inc R).injective.comp (IsFractionRing.injective _ E)
  let q:E→+*Dual (RootField R) := liftDual ψ p0
  have eq : (fstHom _).comp q=inc R:=by
    apply IsLocalization.ringHom_ext ((Polynomial (ConstantSeedField C₀))⁰)
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply]
    change fstHom _ (liftDual ψ p0 (algebraMap (Polynomial (ConstantSeedField C₀)) E x))=_
    rw [liftDual_apply]
    rfl
  have fd:F.natDegree=g:=(natDegree_map_eq_of_injective (IsFractionRing.injective _ E) _).trans R.degree
  have dn:F.derivative≠0:=by
    intro e
    have d0:=congrArg (fun p:E[X]=>p.coeff (g-1)) e
    change F.derivative.coeff _ = (0:E[X]).coeff _ at d0
    rw [coeff_derivative, Nat.sub_add_cancel hg, coeff_zero] at d0
    have cc:CharP E K1.p:=charP_of_injective_ringHom ((extendX C₀).comp seedEmbedding).injective K1.p
    have nz:(g:E)≠0:=fun e=> (not_le_of_gt gp) (Nat.le_of_dvd hg ((CharP.cast_eq_zero_iff E K1.p _).mp e))
    rw [←Nat.cast_succ,show (g-1).succ=g by omega] at d0
    exact (mul_ne_zero (show F.coeff g≠0 by rw [←fd];exact leadingCoeff_ne_zero.mpr R.irreducible.ne_zero) nz) d0
  have fn : AdjoinRoot.mk F F.derivative≠0:=by
    rw [Ne,AdjoinRoot.mk_eq_zero]
    exact fun h => (natDegree_derivative_lt (by omega: F.natDegree≠0)).not_ge (natDegree_le_of_dvd h dn)
  obtain ⟨B,hB,bc⟩:=carry F q eq fn
  refine ⟨B,hB,fun x=>?_⟩
  rw [inc,bc]
  change (liftDual ψ p0 (algebraMap (Polynomial (ConstantSeedField C₀)) E x)).snd=_
  rw [liftDual_apply]
  rfl
end TarDX

end Band78A1.Chart90
end

