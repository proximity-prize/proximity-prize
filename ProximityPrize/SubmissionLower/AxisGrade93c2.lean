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

theorem cover93c2 (x y:ℕ) (xlo:x<1082) (ylo:y≤78) (low:62≤x+y) :
    Covered 2 31 1370 x y := by
  by_cases cut1:x≤540
  · by_cases cut2:x≤270
    · by_cases cut3:x≤135
      · by_cases cut4:y≤39
        · by_cases cut5:y≤19
          · exact deposit 43 0 135 19 11600 47000 32 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
          by_cases cut6:x≤79
          · by_cases cut7:x≤51
            · by_cases cut8:x≤37
              · by_cases cut9:y≤32
                · by_cases cut10:y≤28
                  · by_cases cut11:y≤26
                    · exact deposit 36 25 37 26 11800 47900 16 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                    exact deposit 34 27 37 28 481400 9600 4 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                  exact deposit 30 29 37 32 481100 9900 5 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                exact deposit 23 33 37 39 480500 10500 7 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
              by_cases cut9:y≤29
              · by_cases cut10:y≤24
                · exact deposit 38 20 51 24 11800 47000 21 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
                exact deposit 38 25 51 29 12000 45200 22 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
              exact deposit 38 30 51 39 480900 10100 8 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
            exact deposit 52 20 79 39 13400 49600 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
          exact deposit 80 20 135 39 16300 50300 35 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
        exact deposit 0 40 135 78 479700 11300 26 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
      exact deposit 136 0 270 78 20100 50300 60 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
    exact deposit 271 0 540 78 28400 51200 61 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)
  exact deposit 541 0 1081 78 34600 50400 63 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
