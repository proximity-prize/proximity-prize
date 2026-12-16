import ProximityPrize.SubmissionLower.AxisBank90Extra
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90

private theorem tileQ64_0 {x y:ℕ} (aa:44≤x) (dd:0≤y) :
    Covered 4 64 604 x y := by
  exact deposit 44 0 0 0 13468 477532 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem tileQ64_1 {x y:ℕ} (aa:0≤x) (dd:44≤y) :
    Covered 4 64 604 x y := by
  exact deposit 0 44 0 0 477532 13468 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem tileQ64_2 {x y:ℕ} (aa:12≤x) (dd:36≤y) (pp:x≤19) (qq:y≤43) :
    Covered 4 64 604 x y := by
  exact deposit 12 36 19 43 478512 12488 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_3 {x y:ℕ} (aa:20≤x) (dd:28≤y) (pp:x≤27) (qq:y≤35) :
    Covered 4 64 604 x y := by
  exact deposit 20 28 27 35 479325 11675 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_4 {x y:ℕ} (aa:20≤x) (dd:36≤y) (pp:x≤27) (qq:y≤43) :
    Covered 4 64 604 x y := by
  exact deposit 20 36 27 43 478512 12488 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_5 {x y:ℕ} (aa:28≤x) (dd:24≤y) (pp:x≤31) (qq:y≤27) :
    Covered 4 64 604 x y := by
  exact deposit 28 24 31 27 480012 10988 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_6 {x y:ℕ} (aa:32≤x) (dd:23≤y) (pp:x≤32) (qq:y≤23) :
    Covered 4 64 604 x y := by
  exact deposit 32 23 32 23 480262 10738 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_7 {x y:ℕ} (aa:33≤x) (dd:22≤y) (pp:x≤33) (qq:y≤22) :
    Covered 4 64 604 x y := by
  exact deposit 33 22 33 22 480356 10644 false bankX4020 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_8 {x y:ℕ} (aa:33≤x) (dd:23≤y) (pp:x≤33) (qq:y≤23) :
    Covered 4 64 604 x y := by
  exact deposit 33 23 33 23 480262 10738 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_9 {x y:ℕ} (aa:34≤x) (dd:21≤y) (pp:x≤34) (qq:y≤21) :
    Covered 4 64 604 x y := by
  exact deposit 34 21 34 21 13803 477197 false bankX4020 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_10 {x y:ℕ} (aa:35≤x) (dd:20≤y) (pp:x≤35) (qq:y≤21) :
    Covered 4 64 604 x y := by
  exact deposit 35 20 35 21 13647 477353 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_11 {x y:ℕ} (aa:34≤x) (dd:22≤y) (pp:x≤34) (qq:y≤23) :
    Covered 4 64 604 x y := by
  exact deposit 34 22 34 23 13803 477197 false bankX4020 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_12 {x y:ℕ} (aa:35≤x) (dd:22≤y) (pp:x≤35) (qq:y≤23) :
    Covered 4 64 604 x y := by
  exact deposit 35 22 35 23 13647 477353 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_13 {x y:ℕ} (aa:32≤x) (dd:24≤y) (pp:x≤35) (qq:y≤27) :
    Covered 4 64 604 x y := by
  exact deposit 32 24 35 27 480012 10988 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_14 {x y:ℕ} (aa:36≤x) (dd:16≤y) (pp:x≤39) (qq:y≤19) :
    Covered 4 64 604 x y := by
  exact deposit 36 16 39 19 14147 476853 false bankX4020 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_15 {x y:ℕ} (aa:40≤x) (dd:12≤y) (pp:x≤43) (qq:y≤19) :
    Covered 4 64 604 x y := by
  exact deposit 40 12 43 19 14553 476447 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_16 {x y:ℕ} (aa:36≤x) (dd:20≤y) (pp:x≤39) (qq:y≤27) :
    Covered 4 64 604 x y := by
  exact deposit 36 20 39 27 14615 476385 false bankX4020 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_17 {x y:ℕ} (aa:40≤x) (dd:20≤y) (pp:x≤43) (qq:y≤27) :
    Covered 4 64 604 x y := by
  exact deposit 40 20 43 27 14678 476322 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_18 {x y:ℕ} (aa:28≤x) (dd:28≤y) (pp:x≤35) (qq:y≤35) :
    Covered 4 64 604 x y := by
  exact deposit 28 28 35 35 479325 11675 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_19 {x y:ℕ} (aa:28≤x) (dd:36≤y) (pp:x≤35) (qq:y≤43) :
    Covered 4 64 604 x y := by
  exact deposit 28 36 35 43 478512 12488 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_20 {x y:ℕ} (aa:36≤x) (dd:28≤y) (pp:x≤43) (qq:y≤35) :
    Covered 4 64 604 x y := by
  exact deposit 36 28 43 35 479325 11675 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem tileQ64_21 {x y:ℕ} (aa:36≤x) (dd:36≤y) (pp:x≤43) (qq:y≤43) :
    Covered 4 64 604 x y := by
  exact deposit 36 36 43 43 478510 12490 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

theorem coverQ64 (x y:ℕ) (large:55≤x+y) : Covered 4 64 604 x y := by
  by_cases highx:44≤x
  · exact tileQ64_0 (by omega) (by omega)
  by_cases highy:44≤y
  · exact tileQ64_1 (by omega) (by omega)
  by_cases h0:x≤27
  ·
    by_cases h1:x≤19
    ·
      exact tileQ64_2 (by omega) (by omega) (by omega) (by omega)
    by_cases h1:y≤35
    ·
      exact tileQ64_3 (by omega) (by omega) (by omega) (by omega)
    exact tileQ64_4 (by omega) (by omega) (by omega) (by omega)
  by_cases h0:y≤27
  ·
    by_cases h1:x≤35
    ·
      by_cases h2:x≤31
      ·
        exact tileQ64_5 (by omega) (by omega) (by omega) (by omega)
      by_cases h2:y≤23
      ·
        by_cases h3:x≤33
        ·
          by_cases h4:x≤32
          ·
            exact tileQ64_6 (by omega) (by omega) (by omega) (by omega)
          by_cases h4:y≤22
          ·
            exact tileQ64_7 (by omega) (by omega) (by omega) (by omega)
          exact tileQ64_8 (by omega) (by omega) (by omega) (by omega)
        by_cases h3:y≤21
        ·
          by_cases h4:x≤34
          ·
            exact tileQ64_9 (by omega) (by omega) (by omega) (by omega)
          exact tileQ64_10 (by omega) (by omega) (by omega) (by omega)
        by_cases h3:x≤34
        ·
          exact tileQ64_11 (by omega) (by omega) (by omega) (by omega)
        exact tileQ64_12 (by omega) (by omega) (by omega) (by omega)
      exact tileQ64_13 (by omega) (by omega) (by omega) (by omega)
    by_cases h1:y≤19
    ·
      by_cases h2:x≤39
      ·
        exact tileQ64_14 (by omega) (by omega) (by omega) (by omega)
      exact tileQ64_15 (by omega) (by omega) (by omega) (by omega)
    by_cases h1:x≤39
    ·
      exact tileQ64_16 (by omega) (by omega) (by omega) (by omega)
    exact tileQ64_17 (by omega) (by omega) (by omega) (by omega)
  by_cases h0:x≤35
  ·
    by_cases h1:y≤35
    ·
      exact tileQ64_18 (by omega) (by omega) (by omega) (by omega)
    exact tileQ64_19 (by omega) (by omega) (by omega) (by omega)
  by_cases h0:y≤35
  ·
    exact tileQ64_20 (by omega) (by omega) (by omega) (by omega)
  exact tileQ64_21 (by omega) (by omega) (by omega) (by omega)

end Research6966.AxisWitness89.Ray90
end
