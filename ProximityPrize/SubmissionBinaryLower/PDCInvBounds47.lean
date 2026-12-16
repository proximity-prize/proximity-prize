import ProximityPrize.SubmissionBinaryLower.PDCInvAlg47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem inverseBounds47 (p : Place F) (u P Q R S T U V x y A : F)
    {k : ℤ} (hu : u≠0) (uo : p.ord u=0) (aa : 0≤ p.ord A) (hk : 0≤ k)
    (hP : p.lb P (-k-p.ord A))
    (hQ : p.lb Q (-k-3*p.ord A))
    (hR : p.lb R (-k-4*p.ord A))
    (hS : p.lb S (-k-7*p.ord A))
    (hT : p.lb T (-k-8*p.ord A))
    (hU : p.lb U (-k-10*p.ord A))
    (hV : p.lb V (-k-11*p.ord A))
    (hx : p.lb x k) (hy : p.lb y k) :
    p.lb (A^24*(invM047 P Q R S T U V x y*(Q/u+R)^3)) (-9*k) ∧
    p.lb (A^24*(invM147 P Q R S T U V x y*(P/u+Q)^3)) (-9*k) ∧
    p.lb (A^24*(invM247 P Q R S T U V x y*(u⁻¹+P)^3)) (-9*k) := by
  have P₁ := ((hQ.div hu).weaken (m:= -k-4*p.ord A) (by omega)).add hR
  have P₂ := ((hP.div hu).weaken (m:= -k-3*p.ord A) (by omega)).add hQ
  have P₃ := (invLower47 p hu (q:= -k-p.ord A) (by omega)).add hP
  have aa0 : p.lb A (p.ord A) := Or.inr (le_refl _)
  have ah := aa0.power 24 (by decide)
  refine ⟨?_,?_,?_⟩
  · have m : p.lb (invM047 P Q R S T U V x y) (-6*k-10*p.ord A) := by
      unfold invM047
      have t0 := ((hP.power 2 (by decide)).mul hS).weaken (m:= -6*k-10*p.ord A) (by omega)
      have t1 := ((hP.power 2 (by decide)).mul hx).weaken (m:= -6*k-10*p.ord A) (by omega)
      have t2 := (hQ.power 3 (by decide)).weaken (m:= -6*k-10*p.ord A) (by omega)
      have t3 := (hQ.mul hS).weaken (m:= -6*k-10*p.ord A) (by omega)
      have t4 := (hQ.mul hx).weaken (m:= -6*k-10*p.ord A) (by omega)
      have t5 := (hR.power 2 (by decide)).weaken (m:= -6*k-10*p.ord A) (by omega)
      exact (((((t0.add t1).add t2).add t3).add t4).add t5)
    exact (ah.mul (m.mul (P₁.power 3 (by decide)))).weaken (by omega)
  · have m : p.lb (invM147 P Q R S T U V x y) (-6*k-14*p.ord A) := by
      unfold invM147
      have t0 := ((hP.power 5 (by decide)).mul hS).weaken (m:= -6*k-14*p.ord A) (by omega)
      have t1 := ((hP.power 4 (by decide)).mul hT).weaken (m:= -6*k-14*p.ord A) (by omega)
      have t2 := ((hP.power 3 (by decide)).mul (hQ.power 3 (by decide))).weaken (m:= -6*k-14*p.ord A) (by omega)
      have t3 := ((hP.power 3 (by decide)).mul hU).weaken (m:= -6*k-14*p.ord A) (by omega)
      have t4 := (((hP.power 2 (by decide)).mul (hQ.power 2 (by decide))).mul hR).weaken (m:= -6*k-14*p.ord A) (by omega)
      have t5 := (((hP.power 2 (by decide)).mul hQ).mul hT).weaken (m:= -6*k-14*p.ord A) (by omega)
      have t6 := (((hP.power 2 (by decide)).mul hR).mul hS).weaken (m:= -6*k-14*p.ord A) (by omega)
      have t7 := ((hP.power 2 (by decide)).mul hV).weaken (m:= -6*k-14*p.ord A) (by omega)
      have t8 := ((hP.mul hQ).mul (hR.power 2 (by decide))).weaken (m:= -6*k-14*p.ord A) (by omega)
      have t9 := (hQ.mul hV).weaken (m:= -6*k-14*p.ord A) (by omega)
      have t10 := (hR.power 3 (by decide)).weaken (m:= -6*k-14*p.ord A) (by omega)
      have t11 := (hR.mul hU).weaken (m:= -6*k-14*p.ord A) (by omega)
      exact (((((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add t10).add t11)
    exact (ah.mul (m.mul (P₂.power 3 (by decide)))).weaken (by omega)
  · have m : p.lb (invM247 P Q R S T U V x y) (-6*k-20*p.ord A) := by
      unfold invM247
      have t0 := ((hP.power 7 (by decide)).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t1 := ((hP.power 5 (by decide)).mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t2 := (((hP.power 4 (by decide)).mul hR).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t3 := ((hP.power 4 (by decide)).mul (hS.power 2 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t4 := (((hP.power 3 (by decide)).mul (hQ.power 2 (by decide))).mul hT).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t5 := ((hP.power 3 (by decide)).mul (hR.power 3 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t6 := (((hP.power 2 (by decide)).mul hR).mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t7 := ((hP.power 2 (by decide)).mul (hT.power 2 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t8 := (((hP.power 2 (by decide)).mul hT).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t9 := ((hP.mul (hQ.power 4 (by decide))).mul hR).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t10 := ((hP.mul (hQ.power 2 (by decide))).mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t11 := ((hP.mul (hR.power 2 (by decide))).mul hT).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t12 := ((hP.mul (hR.power 2 (by decide))).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t13 := (hQ.power 6 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t14 := (((hQ.power 2 (by decide)).mul hR).mul hT).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t15 := (((hQ.power 2 (by decide)).mul hR).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t16 := (hR.power 4 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t17 := (hT.mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t18 := (hU.power 2 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
      have t19 := (hV.mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
      exact (((((((((((((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add t10).add t11).add t12).add t13).add t14).add t15).add t16).add t17).add t18).add t19)
    exact (ah.mul (m.mul (P₃.power 3 (by decide)))).weaken (by omega)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
