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

theorem cover93c6 (x y:ℕ) (xlo:x<1082) (ylo:y≤78) (low:36≤x+y) :
    Covered 6 31 1370 x y := by
  by_cases cut1:x≤540
  · by_cases cut2:x≤270
    · by_cases cut3:x≤135
      · by_cases cut4:y≤39
        · by_cases cut5:x≤67
          · by_cases cut6:y≤19
            · by_cases cut7:y≤9
              · by_cases cut8:y≤4
                · exact deposit 32 0 67 4 13800 41600 22 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                by_cases cut9:x≤47
                · by_cases cut10:x≤37
                  · by_cases cut11:y≤7
                    · by_cases cut12:y≤6
                      · by_cases cut13:x≤33
                        · exact deposit 30 5 33 6 14900 45800 16 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                        exact deposit 34 5 37 6 14200 46000 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                      exact deposit 29 7 37 7 439600 51400 2 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                    exact deposit 27 8 37 9 441000 50000 3 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                  exact deposit 38 5 47 9 14200 45500 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                exact deposit 48 5 67 9 14800 42800 22 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
              by_cases cut8:x≤42
              · by_cases cut9:x≤29
                · by_cases cut10:y≤14
                  · by_cases cut11:y≤12
                    · exact deposit 24 10 29 12 443800 47200 4 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                    exact deposit 22 13 29 14 448600 42400 4 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                  exact deposit 17 15 29 19 451800 39200 6 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                by_cases cut10:y≤14
                · exact deposit 30 10 42 14 443800 47200 5 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                exact deposit 30 15 42 19 451800 39200 6 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
              exact deposit 43 10 67 19 15000 42600 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
            by_cases cut7:x≤33
            · by_cases cut8:x≤16
              · by_cases cut9:x≤8
                · exact deposit 0 28 8 39 477600 13400 13 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                exact deposit 9 20 16 39 460600 30400 13 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
              exact deposit 17 20 33 39 460600 30400 14 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
            exact deposit 34 20 67 39 460600 30300 15 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
          exact deposit 68 0 135 39 16300 44500 44 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
        exact deposit 0 40 135 78 477400 13600 34 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
      exact deposit 136 0 270 78 21200 48600 70 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
    exact deposit 271 0 540 78 29800 42800 69 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
  exact deposit 541 0 1081 78 47000 40000 69 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
