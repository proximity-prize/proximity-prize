import ProximityPrize.SubmissionLower.AxisBank90
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90

private theorem Tile5N99A30D0P10000Q10000 {x y:ℕ} (aa:30≤x) (dd:0≤y) :
    Covered 5 99 0 x y := by
  exact deposit 30 0 10000 10000 14000 477000 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem Tile5N99A0D30P10000Q10000 {x y:ℕ} (aa:0≤x) (dd:30≤y) :
    Covered 5 99 0 x y := by
  exact deposit 0 30 10000 10000 477000 14000 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem Tile5N99A27D19P29Q21 {x y:ℕ} (aa:27≤x) (dd:19≤y) (pp:x≤29) (qq:y≤21) :
    Covered 5 99 0 x y := by
  exact deposit 27 19 29 21 18000 473000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N99A25D22P26Q23 {x y:ℕ} (aa:25≤x) (dd:22≤y) (pp:x≤26) (qq:y≤23) :
    Covered 5 99 0 x y := by
  exact deposit 25 22 26 23 95000 396000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N99A24D24P25Q24 {x y:ℕ} (aa:24≤x) (dd:24≤y) (pp:x≤25) (qq:y≤24) :
    Covered 5 99 0 x y := by
  exact deposit 24 24 25 24 396000 95000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N99A26D24P26Q24 {x y:ℕ} (aa:26≤x) (dd:24≤y) (pp:x≤26) (qq:y≤24) :
    Covered 5 99 0 x y := by
  exact deposit 26 24 26 24 18000 473000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N99A27D22P29Q24 {x y:ℕ} (aa:27≤x) (dd:22≤y) (pp:x≤29) (qq:y≤24) :
    Covered 5 99 0 x y := by
  exact deposit 27 22 29 24 18000 473000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N99A19D27P21Q29 {x y:ℕ} (aa:19≤x) (dd:27≤y) (pp:x≤21) (qq:y≤29) :
    Covered 5 99 0 x y := by
  exact deposit 19 27 21 29 473000 18000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N99A22D25P24Q26 {x y:ℕ} (aa:22≤x) (dd:25≤y) (pp:x≤24) (qq:y≤26) :
    Covered 5 99 0 x y := by
  exact deposit 22 25 24 26 396000 95000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N99A22D27P24Q27 {x y:ℕ} (aa:22≤x) (dd:27≤y) (pp:x≤24) (qq:y≤27) :
    Covered 5 99 0 x y := by
  exact deposit 22 27 24 27 475000 16000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N99A22D28P24Q29 {x y:ℕ} (aa:22≤x) (dd:28≤y) (pp:x≤24) (qq:y≤29) :
    Covered 5 99 0 x y := by
  exact deposit 22 28 24 29 475000 16000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N99A25D25P29Q27 {x y:ℕ} (aa:25≤x) (dd:25≤y) (pp:x≤29) (qq:y≤27) :
    Covered 5 99 0 x y := by
  exact deposit 25 25 29 27 396000 95000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N99A25D28P29Q29 {x y:ℕ} (aa:25≤x) (dd:28≤y) (pp:x≤29) (qq:y≤29) :
    Covered 5 99 0 x y := by
  exact deposit 25 28 29 29 475000 16000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

theorem coverQ99 (x y:ℕ) (large:48≤x+y) : Covered 5 99 0 x y := by
  by_cases high0:30≤x
  ·
    exact Tile5N99A30D0P10000Q10000 (by omega) (by omega)
  by_cases high1:30≤y
  ·
    exact Tile5N99A0D30P10000Q10000 (by omega) (by omega)
  by_cases cut0:y≤24
  ·
    by_cases cut1:y≤21
    ·
      exact Tile5N99A27D19P29Q21 (by omega) (by omega) (by omega) (by omega)
    by_cases cut1:x≤26
    ·
      by_cases cut2:y≤23
      ·
        exact Tile5N99A25D22P26Q23 (by omega) (by omega) (by omega) (by omega)
      by_cases cut2:x≤25
      ·
        exact Tile5N99A24D24P25Q24 (by omega) (by omega) (by omega) (by omega)
      exact Tile5N99A26D24P26Q24 (by omega) (by omega) (by omega) (by omega)
    exact Tile5N99A27D22P29Q24 (by omega) (by omega) (by omega) (by omega)
  by_cases cut0:x≤24
  ·
    by_cases cut1:x≤21
    ·
      exact Tile5N99A19D27P21Q29 (by omega) (by omega) (by omega) (by omega)
    by_cases cut1:y≤27
    ·
      by_cases cut2:y≤26
      ·
        exact Tile5N99A22D25P24Q26 (by omega) (by omega) (by omega) (by omega)
      exact Tile5N99A22D27P24Q27 (by omega) (by omega) (by omega) (by omega)
    exact Tile5N99A22D28P24Q29 (by omega) (by omega) (by omega) (by omega)
  by_cases cut0:y≤27
  ·
    exact Tile5N99A25D25P29Q27 (by omega) (by omega) (by omega) (by omega)
  exact Tile5N99A25D28P29Q29 (by omega) (by omega) (by omega) (by omega)

end Research6966.AxisWitness89.Ray90
end
