import ProximityPrize.SubmissionLower.AxisBank90Extra
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90

private theorem tileS64_0 {x y:ℕ} (aa:47≤x) (dd:0≤y) :
    Covered 5 64 613 x y := by
  exact deposit 47 0 0 0 14802 476198 true bankX4020 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem tileS64_1 {x y:ℕ} (aa:0≤x) (dd:47≤y) :
    Covered 5 64 613 x y := by
  exact deposit 0 47 0 0 476198 14802 true bankX4020 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem tileS64_2 {x y:ℕ} (aa:11≤x) (dd:38≤y) (pp:x≤19) (qq:y≤46) :
    Covered 5 64 613 x y := by
  exact deposit 11 38 19 46 477135 13865 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_3 {x y:ℕ} (aa:20≤x) (dd:29≤y) (pp:x≤28) (qq:y≤37) :
    Covered 5 64 613 x y := by
  exact deposit 20 29 28 37 477690 13310 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_4 {x y:ℕ} (aa:20≤x) (dd:38≤y) (pp:x≤28) (qq:y≤46) :
    Covered 5 64 613 x y := by
  exact deposit 20 38 28 46 477135 13865 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_5 {x y:ℕ} (aa:29≤x) (dd:24≤y) (pp:x≤33) (qq:y≤28) :
    Covered 5 64 613 x y := by
  exact deposit 29 24 33 28 478260 12740 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_6 {x y:ℕ} (aa:35≤x) (dd:21≤y) (pp:x≤36) (qq:y≤22) :
    Covered 5 64 613 x y := by
  exact deposit 35 21 36 22 477962 13038 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_7 {x y:ℕ} (aa:37≤x) (dd:20≤y) (pp:x≤37) (qq:y≤20) :
    Covered 5 64 613 x y := by
  exact deposit 37 20 37 20 477541 13459 false bankX4020 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_8 {x y:ℕ} (aa:37≤x) (dd:21≤y) (pp:x≤37) (qq:y≤21) :
    Covered 5 64 613 x y := by
  exact deposit 37 21 37 21 478150 12850 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_9 {x y:ℕ} (aa:37≤x) (dd:22≤y) (pp:x≤37) (qq:y≤22) :
    Covered 5 64 613 x y := by
  exact deposit 37 22 37 22 478462 12538 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_10 {x y:ℕ} (aa:34≤x) (dd:23≤y) (pp:x≤37) (qq:y≤24) :
    Covered 5 64 613 x y := by
  exact deposit 34 23 37 24 478447 12553 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_11 {x y:ℕ} (aa:34≤x) (dd:25≤y) (pp:x≤37) (qq:y≤28) :
    Covered 5 64 613 x y := by
  exact deposit 34 25 37 28 478354 12646 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_12 {x y:ℕ} (aa:38≤x) (dd:19≤y) (pp:x≤38) (qq:y≤19) :
    Covered 5 64 613 x y := by
  exact deposit 38 19 38 19 17174 473826 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_13 {x y:ℕ} (aa:39≤x) (dd:18≤y) (pp:x≤39) (qq:y≤19) :
    Covered 5 64 613 x y := by
  exact deposit 39 18 39 19 17393 473607 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_14 {x y:ℕ} (aa:40≤x) (dd:17≤y) (pp:x≤40) (qq:y≤19) :
    Covered 5 64 613 x y := by
  exact deposit 40 17 40 19 17393 473607 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_15 {x y:ℕ} (aa:41≤x) (dd:15≤y) (pp:x≤42) (qq:y≤19) :
    Covered 5 64 613 x y := by
  exact deposit 41 15 42 19 17424 473576 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_16 {x y:ℕ} (aa:43≤x) (dd:11≤y) (pp:x≤46) (qq:y≤19) :
    Covered 5 64 613 x y := by
  exact deposit 43 11 46 19 17799 473201 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_17 {x y:ℕ} (aa:38≤x) (dd:20≤y) (pp:x≤38) (qq:y≤21) :
    Covered 5 64 613 x y := by
  exact deposit 38 20 38 21 17174 473826 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_18 {x y:ℕ} (aa:39≤x) (dd:20≤y) (pp:x≤39) (qq:y≤21) :
    Covered 5 64 613 x y := by
  exact deposit 39 20 39 21 17549 473451 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_19 {x y:ℕ} (aa:38≤x) (dd:22≤y) (pp:x≤39) (qq:y≤22) :
    Covered 5 64 613 x y := by
  exact deposit 38 22 39 22 478354 12646 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_20 {x y:ℕ} (aa:40≤x) (dd:20≤y) (pp:x≤40) (qq:y≤22) :
    Covered 5 64 613 x y := by
  exact deposit 40 20 40 22 17393 473607 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_21 {x y:ℕ} (aa:38≤x) (dd:23≤y) (pp:x≤40) (qq:y≤24) :
    Covered 5 64 613 x y := by
  exact deposit 38 23 40 24 478447 12553 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_22 {x y:ℕ} (aa:41≤x) (dd:20≤y) (pp:x≤42) (qq:y≤24) :
    Covered 5 64 613 x y := by
  exact deposit 41 20 42 24 17424 473576 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_23 {x y:ℕ} (aa:38≤x) (dd:25≤y) (pp:x≤42) (qq:y≤28) :
    Covered 5 64 613 x y := by
  exact deposit 38 25 42 28 478229 12771 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_24 {x y:ℕ} (aa:43≤x) (dd:20≤y) (pp:x≤46) (qq:y≤28) :
    Covered 5 64 613 x y := by
  exact deposit 43 20 46 28 18143 472857 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_25 {x y:ℕ} (aa:29≤x) (dd:29≤y) (pp:x≤37) (qq:y≤37) :
    Covered 5 64 613 x y := by
  exact deposit 29 29 37 37 477604 13396 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_26 {x y:ℕ} (aa:29≤x) (dd:38≤y) (pp:x≤37) (qq:y≤46) :
    Covered 5 64 613 x y := by
  exact deposit 29 38 37 46 477135 13865 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_27 {x y:ℕ} (aa:38≤x) (dd:29≤y) (pp:x≤46) (qq:y≤37) :
    Covered 5 64 613 x y := by
  exact deposit 38 29 46 37 477604 13396 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileS64_28 {x y:ℕ} (aa:38≤x) (dd:38≤y) (pp:x≤46) (qq:y≤46) :
    Covered 5 64 613 x y := by
  exact deposit 38 38 46 46 476791 14209 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

theorem coverS64 (x y:ℕ) (large:57≤x+y) : Covered 5 64 613 x y := by
  by_cases highx:47≤x
  · exact tileS64_0 (by omega) (by omega)
  by_cases highy:47≤y
  · exact tileS64_1 (by omega) (by omega)
  by_cases h0:x≤28
  ·
    by_cases h1:x≤19
    ·
      exact tileS64_2 (by omega) (by omega) (by omega) (by omega)
    by_cases h1:y≤37
    ·
      exact tileS64_3 (by omega) (by omega) (by omega) (by omega)
    exact tileS64_4 (by omega) (by omega) (by omega) (by omega)
  by_cases h0:y≤28
  ·
    by_cases h1:x≤37
    ·
      by_cases h2:x≤33
      ·
        exact tileS64_5 (by omega) (by omega) (by omega) (by omega)
      by_cases h2:y≤24
      ·
        by_cases h3:y≤22
        ·
          by_cases h4:x≤36
          ·
            exact tileS64_6 (by omega) (by omega) (by omega) (by omega)
          by_cases h4:y≤21
          ·
            by_cases h5:y≤20
            ·
              exact tileS64_7 (by omega) (by omega) (by omega) (by omega)
            exact tileS64_8 (by omega) (by omega) (by omega) (by omega)
          exact tileS64_9 (by omega) (by omega) (by omega) (by omega)
        exact tileS64_10 (by omega) (by omega) (by omega) (by omega)
      exact tileS64_11 (by omega) (by omega) (by omega) (by omega)
    by_cases h1:y≤19
    ·
      by_cases h2:x≤42
      ·
        by_cases h3:x≤40
        ·
          by_cases h4:x≤39
          ·
            by_cases h5:x≤38
            ·
              exact tileS64_12 (by omega) (by omega) (by omega) (by omega)
            exact tileS64_13 (by omega) (by omega) (by omega) (by omega)
          exact tileS64_14 (by omega) (by omega) (by omega) (by omega)
        exact tileS64_15 (by omega) (by omega) (by omega) (by omega)
      exact tileS64_16 (by omega) (by omega) (by omega) (by omega)
    by_cases h1:x≤42
    ·
      by_cases h2:y≤24
      ·
        by_cases h3:x≤40
        ·
          by_cases h4:y≤22
          ·
            by_cases h5:x≤39
            ·
              by_cases h6:y≤21
              ·
                by_cases h7:x≤38
                ·
                  exact tileS64_17 (by omega) (by omega) (by omega) (by omega)
                exact tileS64_18 (by omega) (by omega) (by omega) (by omega)
              exact tileS64_19 (by omega) (by omega) (by omega) (by omega)
            exact tileS64_20 (by omega) (by omega) (by omega) (by omega)
          exact tileS64_21 (by omega) (by omega) (by omega) (by omega)
        exact tileS64_22 (by omega) (by omega) (by omega) (by omega)
      exact tileS64_23 (by omega) (by omega) (by omega) (by omega)
    exact tileS64_24 (by omega) (by omega) (by omega) (by omega)
  by_cases h0:x≤37
  ·
    by_cases h1:y≤37
    ·
      exact tileS64_25 (by omega) (by omega) (by omega) (by omega)
    exact tileS64_26 (by omega) (by omega) (by omega) (by omega)
  by_cases h0:y≤37
  ·
    exact tileS64_27 (by omega) (by omega) (by omega) (by omega)
  exact tileS64_28 (by omega) (by omega) (by omega) (by omega)

end Research6966.AxisWitness89.Ray90
end
