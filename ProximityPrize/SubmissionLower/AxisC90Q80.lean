import ProximityPrize.SubmissionLower.AxisBank90
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90

private theorem Tile4N80A35D0P10000Q10000 {x y:ℕ} (aa:35≤x) (dd:0≤y) :
    Covered 4 80 125 x y := by
  exact deposit 35 0 10000 10000 12000 479000 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem Tile4N80A0D35P10000Q10000 {x y:ℕ} (aa:0≤x) (dd:35≤y) :
    Covered 4 80 125 x y := by
  exact deposit 0 35 10000 10000 479000 12000 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem Tile4N80A31D21P34Q24 {x y:ℕ} (aa:31≤x) (dd:21≤y) (pp:x≤34) (qq:y≤24) :
    Covered 4 80 125 x y := by
  exact deposit 31 21 34 24 14000 477000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N80A29D26P29Q26 {x y:ℕ} (aa:29≤x) (dd:26≤y) (pp:x≤29) (qq:y≤26) :
    Covered 4 80 125 x y := by
  exact deposit 29 26 29 26 12000 479000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N80A28D27P29Q27 {x y:ℕ} (aa:28≤x) (dd:27≤y) (pp:x≤29) (qq:y≤27) :
    Covered 4 80 125 x y := by
  exact deposit 28 27 29 27 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N80A30D25P31Q27 {x y:ℕ} (aa:30≤x) (dd:25≤y) (pp:x≤31) (qq:y≤27) :
    Covered 4 80 125 x y := by
  exact deposit 30 25 31 27 14000 477000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N80A32D25P34Q27 {x y:ℕ} (aa:32≤x) (dd:25≤y) (pp:x≤34) (qq:y≤27) :
    Covered 4 80 125 x y := by
  exact deposit 32 25 34 27 14000 477000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N80A26D28P27Q29 {x y:ℕ} (aa:26≤x) (dd:28≤y) (pp:x≤27) (qq:y≤29) :
    Covered 4 80 125 x y := by
  exact deposit 26 28 27 29 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N80A24D30P27Q31 {x y:ℕ} (aa:24≤x) (dd:30≤y) (pp:x≤27) (qq:y≤31) :
    Covered 4 80 125 x y := by
  exact deposit 24 30 27 31 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N80A21D32P27Q34 {x y:ℕ} (aa:21≤x) (dd:32≤y) (pp:x≤27) (qq:y≤34) :
    Covered 4 80 125 x y := by
  exact deposit 21 32 27 34 477000 14000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N80A28D28P31Q29 {x y:ℕ} (aa:28≤x) (dd:28≤y) (pp:x≤31) (qq:y≤29) :
    Covered 4 80 125 x y := by
  exact deposit 28 28 31 29 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N80A28D30P31Q31 {x y:ℕ} (aa:28≤x) (dd:30≤y) (pp:x≤31) (qq:y≤31) :
    Covered 4 80 125 x y := by
  exact deposit 28 30 31 31 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N80A32D28P34Q31 {x y:ℕ} (aa:32≤x) (dd:28≤y) (pp:x≤34) (qq:y≤31) :
    Covered 4 80 125 x y := by
  exact deposit 32 28 34 31 14000 477000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N80A28D32P34Q34 {x y:ℕ} (aa:28≤x) (dd:32≤y) (pp:x≤34) (qq:y≤34) :
    Covered 4 80 125 x y := by
  exact deposit 28 32 34 34 477000 14000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

theorem coverQ80 (x y:ℕ) (large:55≤x+y) : Covered 4 80 125 x y := by
  by_cases high0:35≤x
  ·
    exact Tile4N80A35D0P10000Q10000 (by omega) (by omega)
  by_cases high1:35≤y
  ·
    exact Tile4N80A0D35P10000Q10000 (by omega) (by omega)
  by_cases cut0:y≤27
  ·
    by_cases cut1:y≤24
    ·
      exact Tile4N80A31D21P34Q24 (by omega) (by omega) (by omega) (by omega)
    by_cases cut1:x≤31
    ·
      by_cases cut2:x≤29
      ·
        by_cases cut3:y≤26
        ·
          exact Tile4N80A29D26P29Q26 (by omega) (by omega) (by omega) (by omega)
        exact Tile4N80A28D27P29Q27 (by omega) (by omega) (by omega) (by omega)
      exact Tile4N80A30D25P31Q27 (by omega) (by omega) (by omega) (by omega)
    exact Tile4N80A32D25P34Q27 (by omega) (by omega) (by omega) (by omega)
  by_cases cut0:x≤27
  ·
    by_cases cut1:y≤31
    ·
      by_cases cut2:y≤29
      ·
        exact Tile4N80A26D28P27Q29 (by omega) (by omega) (by omega) (by omega)
      exact Tile4N80A24D30P27Q31 (by omega) (by omega) (by omega) (by omega)
    exact Tile4N80A21D32P27Q34 (by omega) (by omega) (by omega) (by omega)
  by_cases cut0:y≤31
  ·
    by_cases cut1:x≤31
    ·
      by_cases cut2:y≤29
      ·
        exact Tile4N80A28D28P31Q29 (by omega) (by omega) (by omega) (by omega)
      exact Tile4N80A28D30P31Q31 (by omega) (by omega) (by omega) (by omega)
    exact Tile4N80A32D28P34Q31 (by omega) (by omega) (by omega) (by omega)
  exact Tile4N80A28D32P34Q34 (by omega) (by omega) (by omega) (by omega)

end Research6966.AxisWitness89.Ray90
end
