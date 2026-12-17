import ProximityPrize.SubmissionLower.AxisSchedule93

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

theorem cover93c5 (x y:ℕ) (xlo:x<1082) (ylo:y≤78) (low:53≤x+y) :
    Covered 5 31 1370 x y := by
  by_cases cut1:x≤540
  · by_cases cut2:x≤270
    · by_cases cut3:x≤135
      · by_cases cut4:y≤39
        · by_cases cut5:y≤19
          · by_cases cut6:y≤9
            · exact deposit 44 0 135 9 13200 41400 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
            by_cases cut7:x≤84
            · by_cases cut8:x≤59
              · by_cases cut9:y≤14
                · exact deposit 39 10 59 14 13400 43100 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                exact deposit 34 15 59 19 13600 42200 26 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
              exact deposit 60 10 84 19 15400 44400 27 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
            exact deposit 85 10 135 19 17500 42100 28 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
          by_cases cut6:x≤74
          · by_cases cut7:x≤44
            · by_cases cut8:x≤29
              · by_cases cut9:x≤21
                · exact deposit 14 32 21 39 478800 12200 12 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                by_cases cut10:y≤31
                · exact deposit 22 24 29 31 479200 11800 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                exact deposit 22 32 29 39 478800 12200 12 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
              by_cases cut9:y≤29
              · by_cases cut10:y≤24
                · by_cases cut11:x≤37
                  · by_cases cut12:x≤33
                    · by_cases cut13:y≤22
                      · by_cases cut14:y≤21
                        · by_cases cut15:y≤20
                          · exact deposit 33 20 33 20 14100 41900 19 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                          exact deposit 32 21 33 21 14400 39400 18 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                        exact deposit 31 22 33 22 479000 12000 5 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                      exact deposit 30 23 33 24 478900 11900 6 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                    exact deposit 34 20 37 24 14200 41900 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                  exact deposit 38 20 44 24 14200 42500 24 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                exact deposit 30 25 44 29 479200 11800 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
              exact deposit 30 30 44 39 479000 12000 13 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
            exact deposit 45 20 74 39 14800 42800 37 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
          exact deposit 75 20 135 39 17200 43900 40 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
        exact deposit 0 40 135 78 478100 12900 33 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
      exact deposit 136 0 270 78 20800 49800 69 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
    exact deposit 271 0 540 78 28400 48600 70 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
  exact deposit 541 0 1081 78 34600 40700 68 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
