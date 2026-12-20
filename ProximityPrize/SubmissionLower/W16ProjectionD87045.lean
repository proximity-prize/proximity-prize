import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.W16ProjectionD8Rows7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w16ProjectionD8Band1 : rangeTest 2601 2750 8 1 100 25700000000000000 ⟨3169183035711588,62986985322619216,275904894909475⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop2 : b ≤ 2
  · exact ⟨w16ProjectionD8Device1, 1, 2, by omega, by omega, w16ProjectionD8Device1_ok, by decide +kernel⟩
  ·
    by_cases hstop8 : b ≤ 8
    · exact ⟨w16ProjectionD8Device2, 3, 8, by omega, by omega, w16ProjectionD8Device2_ok, by decide +kernel⟩
    ·
      by_cases hstop9 : b ≤ 9
      · exact ⟨w16ProjectionD8Device3, 9, 9, by omega, by omega, w16ProjectionD8Device3_ok, by decide +kernel⟩
      ·
        by_cases hstop11 : b ≤ 11
        · exact ⟨w16ProjectionD8Device2, 10, 11, by omega, by omega, w16ProjectionD8Device2_ok, by decide +kernel⟩
        ·
          by_cases hstop12 : b ≤ 12
          · exact ⟨w16ProjectionD8Device4, 12, 12, by omega, by omega, w16ProjectionD8Device4_ok, by decide +kernel⟩
          ·
            by_cases hstop13 : b ≤ 13
            · exact ⟨w16ProjectionD8Device5, 13, 13, by omega, by omega, w16ProjectionD8Device5_ok, by decide +kernel⟩
            ·
              by_cases hstop14 : b ≤ 14
              · exact ⟨w16ProjectionD8Device6, 14, 14, by omega, by omega, w16ProjectionD8Device6_ok, by decide +kernel⟩
              ·
                by_cases hstop15 : b ≤ 15
                · exact ⟨w16ProjectionD8Device7, 15, 15, by omega, by omega, w16ProjectionD8Device7_ok, by decide +kernel⟩
                ·
                  by_cases hstop16 : b ≤ 16
                  · exact ⟨w16ProjectionD8Device8, 16, 16, by omega, by omega, w16ProjectionD8Device8_ok, by decide +kernel⟩
                  ·
                    by_cases hstop18 : b ≤ 18
                    · exact ⟨w16ProjectionD8Device9, 17, 18, by omega, by omega, w16ProjectionD8Device9_ok, by decide +kernel⟩
                    ·
                      by_cases hstop19 : b ≤ 19
                      · exact ⟨w16ProjectionD8Device10, 19, 19, by omega, by omega, w16ProjectionD8Device10_ok, by decide +kernel⟩
                      ·
                        by_cases hstop20 : b ≤ 20
                        · exact ⟨w16ProjectionD8Device11, 20, 20, by omega, by omega, w16ProjectionD8Device11_ok, by decide +kernel⟩
                        ·
                          by_cases hstop22 : b ≤ 22
                          · exact ⟨w16ProjectionD8Device12, 21, 22, by omega, by omega, w16ProjectionD8Device12_ok, by decide +kernel⟩
                          ·
                            by_cases hstop24 : b ≤ 24
                            · exact ⟨w16ProjectionD8Device13, 23, 24, by omega, by omega, w16ProjectionD8Device13_ok, by decide +kernel⟩
                            ·
                              by_cases hstop27 : b ≤ 27
                              · exact ⟨w16ProjectionD8Device14, 25, 27, by omega, by omega, w16ProjectionD8Device14_ok, by decide +kernel⟩
                              ·
                                by_cases hstop28 : b ≤ 28
                                · exact ⟨w16ProjectionD8Device15, 28, 28, by omega, by omega, w16ProjectionD8Device15_ok, by decide +kernel⟩
                                ·
                                  by_cases hstop30 : b ≤ 30
                                  · exact ⟨w16ProjectionD8Device16, 29, 30, by omega, by omega, w16ProjectionD8Device16_ok, by decide +kernel⟩
                                  ·
                                    by_cases hstop33 : b ≤ 33
                                    · exact ⟨w16ProjectionD8Device17, 31, 33, by omega, by omega, w16ProjectionD8Device17_ok, by decide +kernel⟩
                                    ·
                                      by_cases hstop41 : b ≤ 41
                                      · exact ⟨w16ProjectionD8Device18, 34, 41, by omega, by omega, w16ProjectionD8Device18_ok, by decide +kernel⟩
                                      ·
                                        by_cases hstop45 : b ≤ 45
                                        · exact ⟨w16ProjectionD8Device19, 42, 45, by omega, by omega, w16ProjectionD8Device19_ok, by decide +kernel⟩
                                        ·
                                          by_cases hstop50 : b ≤ 50
                                          · exact ⟨w16ProjectionD8Device20, 46, 50, by omega, by omega, w16ProjectionD8Device20_ok, by decide +kernel⟩
                                          ·
                                            by_cases hstop53 : b ≤ 53
                                            · exact ⟨w16ProjectionD8Device21, 51, 53, by omega, by omega, w16ProjectionD8Device21_ok, by decide +kernel⟩
                                            ·
                                              by_cases hstop54 : b ≤ 54
                                              · exact ⟨w16ProjectionD8Device22, 54, 54, by omega, by omega, w16ProjectionD8Device22_ok, by decide +kernel⟩
                                              ·
                                                by_cases hstop56 : b ≤ 56
                                                · exact ⟨w16ProjectionD8Device23, 55, 56, by omega, by omega, w16ProjectionD8Device23_ok, by decide +kernel⟩
                                                ·
                                                  by_cases hstop79 : b ≤ 79
                                                  · exact ⟨w16ProjectionD8Device24, 57, 79, by omega, by omega, w16ProjectionD8Device24_ok, by decide +kernel⟩
                                                  ·
                                                    exact ⟨w16ProjectionD8Device25, 80, 100, by omega, by omega, w16ProjectionD8Device25_ok, by decide +kernel⟩

private theorem w16ProjectionD8Band101 : rangeTest 2601 2750 8 101 240 25700000000000000 ⟨3169183035711588,46571005596410693,280859381140781⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop2 : b ≤ 2
  · exact ⟨w16ProjectionD8Device1, 1, 2, by omega, by omega, w16ProjectionD8Device1_ok, by decide +kernel⟩
  ·
    by_cases hstop7 : b ≤ 7
    · exact ⟨w16ProjectionD8Device2, 3, 7, by omega, by omega, w16ProjectionD8Device2_ok, by decide +kernel⟩
    ·
      by_cases hstop8 : b ≤ 8
      · exact ⟨w16ProjectionD8Device26, 8, 8, by omega, by omega, w16ProjectionD8Device26_ok, by decide +kernel⟩
      ·
        by_cases hstop9 : b ≤ 9
        · exact ⟨w16ProjectionD8Device27, 9, 9, by omega, by omega, w16ProjectionD8Device27_ok, by decide +kernel⟩
        ·
          by_cases hstop10 : b ≤ 10
          · exact ⟨w16ProjectionD8Device28, 10, 10, by omega, by omega, w16ProjectionD8Device28_ok, by decide +kernel⟩
          ·
            by_cases hstop11 : b ≤ 11
            · exact ⟨w16ProjectionD8Device29, 11, 11, by omega, by omega, w16ProjectionD8Device29_ok, by decide +kernel⟩
            ·
              by_cases hstop13 : b ≤ 13
              · exact ⟨w16ProjectionD8Device30, 12, 13, by omega, by omega, w16ProjectionD8Device30_ok, by decide +kernel⟩
              ·
                by_cases hstop16 : b ≤ 16
                · exact ⟨w16ProjectionD8Device31, 14, 16, by omega, by omega, w16ProjectionD8Device31_ok, by decide +kernel⟩
                ·
                  by_cases hstop17 : b ≤ 17
                  · exact ⟨w16ProjectionD8Device32, 17, 17, by omega, by omega, w16ProjectionD8Device32_ok, by decide +kernel⟩
                  ·
                    by_cases hstop18 : b ≤ 18
                    · exact ⟨w16ProjectionD8Device33, 18, 18, by omega, by omega, w16ProjectionD8Device33_ok, by decide +kernel⟩
                    ·
                      by_cases hstop19 : b ≤ 19
                      · exact ⟨w16ProjectionD8Device34, 19, 19, by omega, by omega, w16ProjectionD8Device34_ok, by decide +kernel⟩
                      ·
                        by_cases hstop20 : b ≤ 20
                        · exact ⟨w16ProjectionD8Device35, 20, 20, by omega, by omega, w16ProjectionD8Device35_ok, by decide +kernel⟩
                        ·
                          by_cases hstop21 : b ≤ 21
                          · exact ⟨w16ProjectionD8Device36, 21, 21, by omega, by omega, w16ProjectionD8Device36_ok, by decide +kernel⟩
                          ·
                            by_cases hstop23 : b ≤ 23
                            · exact ⟨w16ProjectionD8Device37, 22, 23, by omega, by omega, w16ProjectionD8Device37_ok, by decide +kernel⟩
                            ·
                              by_cases hstop24 : b ≤ 24
                              · exact ⟨w16ProjectionD8Device38, 24, 24, by omega, by omega, w16ProjectionD8Device38_ok, by decide +kernel⟩
                              ·
                                by_cases hstop29 : b ≤ 29
                                · exact ⟨w16ProjectionD8Device39, 25, 29, by omega, by omega, w16ProjectionD8Device39_ok, by decide +kernel⟩
                                ·
                                  by_cases hstop39 : b ≤ 39
                                  · exact ⟨w16ProjectionD8Device40, 30, 39, by omega, by omega, w16ProjectionD8Device40_ok, by decide +kernel⟩
                                  ·
                                    by_cases hstop54 : b ≤ 54
                                    · exact ⟨w16ProjectionD8Device41, 40, 54, by omega, by omega, w16ProjectionD8Device41_ok, by decide +kernel⟩
                                    ·
                                      by_cases hstop79 : b ≤ 79
                                      · exact ⟨w16ProjectionD8Device42, 55, 79, by omega, by omega, w16ProjectionD8Device42_ok, by decide +kernel⟩
                                      ·
                                        by_cases hstop114 : b ≤ 114
                                        · exact ⟨w16ProjectionD8Device43, 80, 114, by omega, by omega, w16ProjectionD8Device43_ok, by decide +kernel⟩
                                        ·
                                          exact ⟨w16ProjectionD8Device44, 115, 240, by omega, by omega, w16ProjectionD8Device44_ok, by decide +kernel⟩

private theorem w16ProjectionD8Band241 : rangeTest 2601 2750 8 241 485 25700000000000000 ⟨500000000000000,45218300438090627,303513207560678⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop3 : b ≤ 3
  · exact ⟨w16ProjectionD8Device45, 1, 3, by omega, by omega, w16ProjectionD8Device45_ok, by decide +kernel⟩
  ·
    by_cases hstop4 : b ≤ 4
    · exact ⟨w16ProjectionD8Device46, 4, 4, by omega, by omega, w16ProjectionD8Device46_ok, by decide +kernel⟩
    ·
      by_cases hstop5 : b ≤ 5
      · exact ⟨w16ProjectionD8Device47, 5, 5, by omega, by omega, w16ProjectionD8Device47_ok, by decide +kernel⟩
      ·
        by_cases hstop6 : b ≤ 6
        · exact ⟨w16ProjectionD8Device48, 6, 6, by omega, by omega, w16ProjectionD8Device48_ok, by decide +kernel⟩
        ·
          by_cases hstop10 : b ≤ 10
          · exact ⟨w16ProjectionD8Device49, 7, 10, by omega, by omega, w16ProjectionD8Device49_ok, by decide +kernel⟩
          ·
            by_cases hstop11 : b ≤ 11
            · exact ⟨w16ProjectionD8Device50, 11, 11, by omega, by omega, w16ProjectionD8Device50_ok, by decide +kernel⟩
            ·
              by_cases hstop13 : b ≤ 13
              · exact ⟨w16ProjectionD8Device51, 12, 13, by omega, by omega, w16ProjectionD8Device51_ok, by decide +kernel⟩
              ·
                by_cases hstop14 : b ≤ 14
                · exact ⟨w16ProjectionD8Device52, 14, 14, by omega, by omega, w16ProjectionD8Device52_ok, by decide +kernel⟩
                ·
                  by_cases hstop15 : b ≤ 15
                  · exact ⟨w16ProjectionD8Device53, 15, 15, by omega, by omega, w16ProjectionD8Device53_ok, by decide +kernel⟩
                  ·
                    by_cases hstop17 : b ≤ 17
                    · exact ⟨w16ProjectionD8Device54, 16, 17, by omega, by omega, w16ProjectionD8Device54_ok, by decide +kernel⟩
                    ·
                      by_cases hstop18 : b ≤ 18
                      · exact ⟨w16ProjectionD8Device55, 18, 18, by omega, by omega, w16ProjectionD8Device55_ok, by decide +kernel⟩
                      ·
                        by_cases hstop19 : b ≤ 19
                        · exact ⟨w16ProjectionD8Device56, 19, 19, by omega, by omega, w16ProjectionD8Device56_ok, by decide +kernel⟩
                        ·
                          by_cases hstop20 : b ≤ 20
                          · exact ⟨w16ProjectionD8Device57, 20, 20, by omega, by omega, w16ProjectionD8Device57_ok, by decide +kernel⟩
                          ·
                            by_cases hstop21 : b ≤ 21
                            · exact ⟨w16ProjectionD8Device58, 21, 21, by omega, by omega, w16ProjectionD8Device58_ok, by decide +kernel⟩
                            ·
                              by_cases hstop22 : b ≤ 22
                              · exact ⟨w16ProjectionD8Device59, 22, 22, by omega, by omega, w16ProjectionD8Device59_ok, by decide +kernel⟩
                              ·
                                by_cases hstop24 : b ≤ 24
                                · exact ⟨w16ProjectionD8Device60, 23, 24, by omega, by omega, w16ProjectionD8Device60_ok, by decide +kernel⟩
                                ·
                                  by_cases hstop27 : b ≤ 27
                                  · exact ⟨w16ProjectionD8Device61, 25, 27, by omega, by omega, w16ProjectionD8Device61_ok, by decide +kernel⟩
                                  ·
                                    by_cases hstop37 : b ≤ 37
                                    · exact ⟨w16ProjectionD8Device62, 28, 37, by omega, by omega, w16ProjectionD8Device62_ok, by decide +kernel⟩
                                    ·
                                      by_cases hstop51 : b ≤ 51
                                      · exact ⟨w16ProjectionD8Device63, 38, 51, by omega, by omega, w16ProjectionD8Device63_ok, by decide +kernel⟩
                                      ·
                                        by_cases hstop67 : b ≤ 67
                                        · exact ⟨w16ProjectionD8Device64, 52, 67, by omega, by omega, w16ProjectionD8Device64_ok, by decide +kernel⟩
                                        ·
                                          by_cases hstop69 : b ≤ 69
                                          · exact ⟨w16ProjectionD8Device65, 68, 69, by omega, by omega, w16ProjectionD8Device65_ok, by decide +kernel⟩
                                          ·
                                            by_cases hstop253 : b ≤ 253
                                            · exact ⟨w16ProjectionD8Device66, 70, 253, by omega, by omega, w16ProjectionD8Device66_ok, by decide +kernel⟩
                                            ·
                                              exact ⟨w16ProjectionD8Device67, 254, 485, by omega, by omega, w16ProjectionD8Device67_ok, by decide +kernel⟩

theorem projected2601_8_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2750)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 485)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 25700000000000000 := by
  by_cases hcut100 : a ≤ 100
  · exact range_count hlo hhi hl hh w16ProjectionD8Band1 hp ha hpos (by omega) (by omega) hs hz
  ·
    by_cases hcut240 : a ≤ 240
    · exact range_count hlo hhi hl hh w16ProjectionD8Band101 hp ha hpos (by omega) (by omega) hs hz
    ·
      exact range_count hlo hhi hl hh w16ProjectionD8Band241 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected2601_8_7045

end Koala7039.Projection
