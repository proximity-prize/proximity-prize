import ProximityPrize.SubmissionLower.AxisBank90
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90

private theorem Tile4N75A36D0P10000Q10000 {x y:ℕ} (aa:36≤x) (dd:0≤y) :
    Covered 4 75 240 x y := by
  exact deposit 36 0 10000 10000 12000 479000 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem Tile4N75A0D36P10000Q10000 {x y:ℕ} (aa:0≤x) (dd:36≤y) :
    Covered 4 75 240 x y := by
  exact deposit 0 36 10000 10000 479000 12000 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem Tile4N75A32D20P35Q23 {x y:ℕ} (aa:32≤x) (dd:20≤y) (pp:x≤35) (qq:y≤23) :
    Covered 4 75 240 x y := by
  exact deposit 32 20 35 23 14000 477000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A31D24P31Q24 {x y:ℕ} (aa:31≤x) (dd:24≤y) (pp:x≤31) (qq:y≤24) :
    Covered 4 75 240 x y := by
  exact deposit 31 24 31 24 14000 477000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A30D25P30Q25 {x y:ℕ} (aa:30≤x) (dd:25≤y) (pp:x≤30) (qq:y≤25) :
    Covered 4 75 240 x y := by
  exact deposit 30 25 30 25 14000 477000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A31D25P31Q25 {x y:ℕ} (aa:31≤x) (dd:25≤y) (pp:x≤31) (qq:y≤25) :
    Covered 4 75 240 x y := by
  exact deposit 31 25 31 25 14000 477000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A29D26P29Q26 {x y:ℕ} (aa:29≤x) (dd:26≤y) (pp:x≤29) (qq:y≤26) :
    Covered 4 75 240 x y := by
  exact deposit 29 26 29 26 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A28D27P29Q27 {x y:ℕ} (aa:28≤x) (dd:27≤y) (pp:x≤29) (qq:y≤27) :
    Covered 4 75 240 x y := by
  exact deposit 28 27 29 27 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A30D26P31Q26 {x y:ℕ} (aa:30≤x) (dd:26≤y) (pp:x≤31) (qq:y≤26) :
    Covered 4 75 240 x y := by
  exact deposit 30 26 31 26 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A30D27P31Q27 {x y:ℕ} (aa:30≤x) (dd:27≤y) (pp:x≤31) (qq:y≤27) :
    Covered 4 75 240 x y := by
  exact deposit 30 27 31 27 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A32D24P35Q27 {x y:ℕ} (aa:32≤x) (dd:24≤y) (pp:x≤35) (qq:y≤27) :
    Covered 4 75 240 x y := by
  exact deposit 32 24 35 27 14000 477000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A24D28P27Q31 {x y:ℕ} (aa:24≤x) (dd:28≤y) (pp:x≤27) (qq:y≤31) :
    Covered 4 75 240 x y := by
  exact deposit 24 28 27 31 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A20D32P27Q35 {x y:ℕ} (aa:20≤x) (dd:32≤y) (pp:x≤27) (qq:y≤35) :
    Covered 4 75 240 x y := by
  exact deposit 20 32 27 35 479000 12000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A28D28P35Q31 {x y:ℕ} (aa:28≤x) (dd:28≤y) (pp:x≤35) (qq:y≤31) :
    Covered 4 75 240 x y := by
  exact deposit 28 28 35 31 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile4N75A28D32P35Q35 {x y:ℕ} (aa:28≤x) (dd:32≤y) (pp:x≤35) (qq:y≤35) :
    Covered 4 75 240 x y := by
  exact deposit 28 32 35 35 477000 14000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

theorem coverQ75 (x y:ℕ) (large:55≤x+y) : Covered 4 75 240 x y := by
  by_cases high0:36≤x
  ·
    exact Tile4N75A36D0P10000Q10000 (by omega) (by omega)
  by_cases high1:36≤y
  ·
    exact Tile4N75A0D36P10000Q10000 (by omega) (by omega)
  by_cases cut0:y≤27
  ·
    by_cases cut1:y≤23
    ·
      exact Tile4N75A32D20P35Q23 (by omega) (by omega) (by omega) (by omega)
    by_cases cut1:x≤31
    ·
      by_cases cut2:y≤25
      ·
        by_cases cut3:y≤24
        ·
          exact Tile4N75A31D24P31Q24 (by omega) (by omega) (by omega) (by omega)
        by_cases cut3:x≤30
        ·
          exact Tile4N75A30D25P30Q25 (by omega) (by omega) (by omega) (by omega)
        exact Tile4N75A31D25P31Q25 (by omega) (by omega) (by omega) (by omega)
      by_cases cut2:x≤29
      ·
        by_cases cut3:y≤26
        ·
          exact Tile4N75A29D26P29Q26 (by omega) (by omega) (by omega) (by omega)
        exact Tile4N75A28D27P29Q27 (by omega) (by omega) (by omega) (by omega)
      by_cases cut2:y≤26
      ·
        exact Tile4N75A30D26P31Q26 (by omega) (by omega) (by omega) (by omega)
      exact Tile4N75A30D27P31Q27 (by omega) (by omega) (by omega) (by omega)
    exact Tile4N75A32D24P35Q27 (by omega) (by omega) (by omega) (by omega)
  by_cases cut0:x≤27
  ·
    by_cases cut1:y≤31
    ·
      exact Tile4N75A24D28P27Q31 (by omega) (by omega) (by omega) (by omega)
    exact Tile4N75A20D32P27Q35 (by omega) (by omega) (by omega) (by omega)
  by_cases cut0:y≤31
  ·
    exact Tile4N75A28D28P35Q31 (by omega) (by omega) (by omega) (by omega)
  exact Tile4N75A28D32P35Q35 (by omega) (by omega) (by omega) (by omega)

end Research6966.AxisWitness89.Ray90
end
