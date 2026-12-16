import ProximityPrize.SubmissionLower.TarRoot90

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

open K1_14_6_1 (Dx Dx_mul rationalJet rationalJet_incl)
def descent {W:Type*} [Field W] (B:W→+*Dual W)
    (hB:∀x,(B x).fst=x) :Derivation ℕ W W:=
  Derivation.mk'
    ((TrivSqZeroExt.sndHom (R := W) (M := W)).toAddMonoidHom.comp
      B.toAddMonoidHom).toNatLinearMap (by
        intro a b
        change (B (a * b)).snd = a * (B b).snd + b * (B a).snd
        rw [map_mul]
        change (B a).fst * (B b).snd + (B a).snd * (B b).fst = _
        rw [hB,hB,mul_comm (B a).snd b])

abbrev Tx (R:PrimitiveRoot C₀ J g) := (inc R).comp (extendX C₀)
attribute [-instance] AdjoinRoot.instAlgebra in
theorem prolong (A:CoefficientChart R n) (hg:0<g) (gp:g<K1.p) :
    ∃ D:Derivation ℕ (RootField R) (RootField R),
      (∀ a, D (Tx R a)=Tx R (Dx a)) ∧ (∀i:Fin n,D (raw A (MvPolynomial.X (some i)))=0) := by
  obtain ⟨B,hB,bc⟩:=raw_jet A hg gp
  let D:=descent B hB
  have dc(x:Polynomial (ConstantSeedField C₀)) :
      D (inc R (insertX C₀ x))=inc R (insertX C₀ x.derivative):=bc x
  have eq (a:L[X]): extendX C₀ (algebraMap (Polynomial L) FX a)=
      insertX C₀ (a.map (constToSeed C₀)) := by
    unfold extendX IsFractionRing.map
    rw [IsLocalization.map_eq]
    rfl
  have da (a:L[X]):Dx (algebraMap (Polynomial L) FX a)=algebraMap (Polynomial L) FX a.derivative:=by
    change (rationalJet _).snd=_
    rw [rationalJet_incl]
    rfl
  have dp(a:L[X]):D (Tx R (algebraMap (Polynomial L) FX a))=
      Tx R (Dx (algebraMap (Polynomial L) FX a)):=by
    simp only [Tx,RingHom.comp_apply,da,eq,dc,Polynomial.derivative_map]
  refine ⟨D,?_,?_⟩
  · intro a
    obtain ⟨r,s,ns,h⟩:=IsFractionRing.div_surjective (Polynomial L) a
    have sn:algebraMap (Polynomial L) FX s≠0:=
      fun h => (mem_nonZeroDivisors_iff_ne_zero.mp ns) ((IsFractionRing.injective _ FX) (h.trans (map_zero _).symm))
    have h':a*algebraMap (Polynomial L) FX s=algebraMap (Polynomial L) FX r:= (eq_div_iff sn).mp h.symm
    have dz:=dp r
    rw [←h',map_mul,D.leibniz,dp,Dx_mul,map_add,map_mul,map_mul] at dz
    simp only [smul_eq_mul] at dz
    exact mul_right_cancel₀ (show Tx R (algebraMap (Polynomial L) FX s) ≠0 from fun z=>sn ((Tx R).injective (z.trans (map_zero _).symm))) (by linear_combination dz)
  intro i
  have e:raw A (MvPolynomial.X (some i))=inc R (insertX C₀ (Polynomial.C (A.coordinate i))) := by
    simp [raw,chartRootMap,inc,insertConstant]
  rw [e,dc,derivative_C,map_zero,map_zero]
end TarDX

end Band78A1.Chart90
end

