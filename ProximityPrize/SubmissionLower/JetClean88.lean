import ProximityPrize.SubmissionLower.R6960HelperPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JetClean88
open K1_14 (Jet Shape Seeds)
open K1_14_2 (Ambient toJet SeedField mapGenericJets OverJets)
open K1_14_2_2 (dual FixedPart fixedOn fixedIncl jetPlaneIncl)
open K1_14_2_2_3 (imageIdeal_eq jetInclude mapGenericJets_eq)
open K1_14_2_2_2_3 (jetEquiv jetEquiv_apply)
theorem clean {I:Ideal Ambient} (hd:dual I) {P:Jet} (nz:P≠0)
    {s:Shape} (A:FixedPart P s) : ¬fixedOn A.equation I := by
  intro hf
  have ht:toJet (fixedIncl A.equation) ≠ 0:=by
    rw [←jetEquiv_apply]
    intro h
    have hh:=jetEquiv.injective (h.trans (map_zero jetEquiv).symm)
    exact nz (by rw [A.factorization,hh,zero_mul])
  have he:toJet (fixedIncl A.equation) ∈ (I.comap jetPlaneIncl).map jetPlaneIncl:=
    Ideal.mem_map_of_mem jetPlaneIncl (show A.equation∈I.comap jetPlaneIncl from hf)
  rw [imageIdeal_eq] at he
  have no:I.comap jetInclude=⊥:=by
    apply eq_bot_iff.mpr
    intro x hx
    apply Ideal.mem_bot.mpr
    by_contra hn
    have hu:IsUnit (mapGenericJets (jetInclude x)):=by
      rw [mapGenericJets_eq,K1_14_2_2_4_3_2.specialize_jetInclude]
      exact (isUnit_iff_ne_zero.mpr (fun hz=>hn ((IsFractionRing.injective _ _)
        (hz.trans (map_zero (algebraMap Seeds SeedField)).symm)))).map MvPolynomial.C
    have top:I.map mapGenericJets=⊤:=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (show jetInclude x∈I from hx)) hu
    let : Subsingleton (OverJets I) := Ideal.Quotient.subsingleton_iff.mpr top
    exact hd.ne' (Module.finrank_eq_zero_of_subsingleton SeedField (OverJets I))
  rw [no,Ideal.map_bot] at he
  exact ht (Ideal.mem_bot.mp he)
end JetClean88
end
