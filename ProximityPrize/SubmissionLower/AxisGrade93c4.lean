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

theorem cover93c4 (x y:ℕ) (xlo:x<1082) (ylo:y≤78) (low:57≤x+y) :
    Covered 4 31 1370 x y := by
  by_cases cut1:x≤540
  · by_cases cut2:x≤270
    · by_cases cut3:x≤135
      · by_cases cut4:y≤39
        · by_cases cut5:y≤19
          · by_cases cut6:y≤9
            · exact deposit 48 0 135 9 13000 42000 27 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
            exact deposit 38 10 135 19 12400 42100 32 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
          by_cases cut6:x≤76
          · by_cases cut7:x≤47
            · by_cases cut8:x≤32
              · by_cases cut9:x≤25
                · exact deposit 18 32 25 39 479600 11300 11 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                by_cases cut10:y≤32
                · exact deposit 26 25 32 32 480400 10600 9 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                exact deposit 26 33 32 39 479500 11500 11 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
              by_cases cut9:y≤29
              · by_cases cut10:y≤24
                · by_cases cut11:x≤40
                  · by_cases cut12:x≤36
                    · by_cases cut13:y≤22
                      · exact deposit 35 21 36 22 12900 43700 19 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                      by_cases cut14:x≤34
                      · by_cases cut15:y≤23
                        · exact deposit 34 23 34 23 13100 42900 19 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                        exact deposit 33 24 34 24 480500 10500 5 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                      exact deposit 35 23 36 24 13100 43100 20 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                    exact deposit 37 20 40 24 13200 45400 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                  exact deposit 41 20 47 24 13400 45200 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                exact deposit 33 25 47 29 480300 10700 8 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
              exact deposit 33 30 47 39 479800 11200 12 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
            exact deposit 48 20 76 39 14200 43800 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
          exact deposit 77 20 135 39 16700 45100 39 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
        exact deposit 0 40 135 78 478600 12300 31 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
      exact deposit 136 0 270 78 20800 50200 67 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
    exact deposit 271 0 540 78 28400 48800 68 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
  exact deposit 541 0 1081 78 35100 49700 70 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
