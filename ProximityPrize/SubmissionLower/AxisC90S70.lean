import ProximityPrize.SubmissionLower.AxisBank90
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90

private theorem Tile5N70A41D0P10000Q10000 {x y:ℕ} (aa:41≤x) (dd:0≤y) :
    Covered 5 70 840 x y := by
  exact deposit 41 0 10000 10000 14000 477000 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem Tile5N70A0D41P10000Q10000 {x y:ℕ} (aa:0≤x) (dd:41≤y) :
    Covered 5 70 840 x y := by
  exact deposit 0 41 10000 10000 477000 14000 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem Tile5N70A37D10P40Q13 {x y:ℕ} (aa:37≤x) (dd:10≤y) (pp:x≤40) (qq:y≤13) :
    Covered 5 70 840 x y := by
  exact deposit 37 10 40 13 16000 45000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N70A33D14P36Q17 {x y:ℕ} (aa:33≤x) (dd:14≤y) (pp:x≤36) (qq:y≤17) :
    Covered 5 70 840 x y := by
  exact deposit 33 14 36 17 16000 45000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N70A37D14P40Q17 {x y:ℕ} (aa:37≤x) (dd:14≤y) (pp:x≤40) (qq:y≤17) :
    Covered 5 70 840 x y := by
  exact deposit 37 14 40 17 16000 45000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N70A29D18P32Q21 {x y:ℕ} (aa:29≤x) (dd:18≤y) (pp:x≤32) (qq:y≤21) :
    Covered 5 70 840 x y := by
  exact deposit 29 18 32 21 471000 20000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N70A25D22P32Q25 {x y:ℕ} (aa:25≤x) (dd:22≤y) (pp:x≤32) (qq:y≤25) :
    Covered 5 70 840 x y := by
  exact deposit 25 22 32 25 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N70A33D18P40Q21 {x y:ℕ} (aa:33≤x) (dd:18≤y) (pp:x≤40) (qq:y≤21) :
    Covered 5 70 840 x y := by
  exact deposit 33 18 40 21 471000 20000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N70A33D22P40Q25 {x y:ℕ} (aa:33≤x) (dd:22≤y) (pp:x≤40) (qq:y≤25) :
    Covered 5 70 840 x y := by
  exact deposit 33 22 40 25 479000 12000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N70A10D26P40Q40 {x y:ℕ} (aa:10≤x) (dd:26≤y) (pp:x≤40) (qq:y≤40) :
    Covered 5 70 840 x y := by
  exact deposit 10 26 40 40 477000 14000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

theorem coverS70 (x y:ℕ) (large:50≤x+y) : Covered 5 70 840 x y := by
  by_cases high0:41≤x
  ·
    exact Tile5N70A41D0P10000Q10000 (by omega) (by omega)
  by_cases high1:41≤y
  ·
    exact Tile5N70A0D41P10000Q10000 (by omega) (by omega)
  by_cases cut0:y≤25
  ·
    by_cases cut1:y≤17
    ·
      by_cases cut2:y≤13
      ·
        exact Tile5N70A37D10P40Q13 (by omega) (by omega) (by omega) (by omega)
      by_cases cut2:x≤36
      ·
        exact Tile5N70A33D14P36Q17 (by omega) (by omega) (by omega) (by omega)
      exact Tile5N70A37D14P40Q17 (by omega) (by omega) (by omega) (by omega)
    by_cases cut1:x≤32
    ·
      by_cases cut2:y≤21
      ·
        exact Tile5N70A29D18P32Q21 (by omega) (by omega) (by omega) (by omega)
      exact Tile5N70A25D22P32Q25 (by omega) (by omega) (by omega) (by omega)
    by_cases cut1:y≤21
    ·
      exact Tile5N70A33D18P40Q21 (by omega) (by omega) (by omega) (by omega)
    exact Tile5N70A33D22P40Q25 (by omega) (by omega) (by omega) (by omega)
  exact Tile5N70A10D26P40Q40 (by omega) (by omega) (by omega) (by omega)

end Research6966.AxisWitness89.Ray90
end
