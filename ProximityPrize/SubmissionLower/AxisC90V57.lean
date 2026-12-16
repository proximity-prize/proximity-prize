import ProximityPrize.SubmissionLower.AxisBank90
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90

private theorem Tile5N57A54D0P10000Q10000 {x y:ℕ} (aa:54≤x) (dd:0≤y) :
    Covered 5 57 760 x y := by
  exact deposit 54 0 10000 10000 16000 475000 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem Tile5N57A0D54P10000Q10000 {x y:ℕ} (aa:0≤x) (dd:54≤y) :
    Covered 5 57 760 x y := by
  exact deposit 0 54 10000 10000 475000 16000 true bank2888 (by decide) aa dd (by intro h;cases h) (by decide +kernel)

private theorem Tile5N57A47D4P53Q10 {x y:ℕ} (aa:47≤x) (dd:4≤y) (pp:x≤53) (qq:y≤10) :
    Covered 5 57 760 x y := by
  exact deposit 47 4 53 10 16000 35000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A41D11P53Q16 {x y:ℕ} (aa:41≤x) (dd:11≤y) (pp:x≤53) (qq:y≤16) :
    Covered 5 57 760 x y := by
  exact deposit 41 11 53 16 20000 35000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A29D22P35Q28 {x y:ℕ} (aa:29≤x) (dd:22≤y) (pp:x≤35) (qq:y≤28) :
    Covered 5 57 760 x y := by
  exact deposit 29 22 35 28 477000 14000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A38D17P41Q19 {x y:ℕ} (aa:38≤x) (dd:17≤y) (pp:x≤41) (qq:y≤19) :
    Covered 5 57 760 x y := by
  exact deposit 38 17 41 19 20000 35000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A36D20P41Q22 {x y:ℕ} (aa:36≤x) (dd:20≤y) (pp:x≤41) (qq:y≤22) :
    Covered 5 57 760 x y := by
  exact deposit 36 20 41 22 477000 14000 false bank2888 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A36D23P41Q28 {x y:ℕ} (aa:36≤x) (dd:23≤y) (pp:x≤41) (qq:y≤28) :
    Covered 5 57 760 x y := by
  exact deposit 36 23 41 28 477000 14000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A42D17P47Q22 {x y:ℕ} (aa:42≤x) (dd:17≤y) (pp:x≤47) (qq:y≤22) :
    Covered 5 57 760 x y := by
  exact deposit 42 17 47 22 20000 45000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A48D17P53Q22 {x y:ℕ} (aa:48≤x) (dd:17≤y) (pp:x≤53) (qq:y≤22) :
    Covered 5 57 760 x y := by
  exact deposit 48 17 53 22 20000 45000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A42D23P53Q28 {x y:ℕ} (aa:42≤x) (dd:23≤y) (pp:x≤53) (qq:y≤28) :
    Covered 5 57 760 x y := by
  exact deposit 42 23 53 28 477000 14000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A16D29P28Q41 {x y:ℕ} (aa:16≤x) (dd:29≤y) (pp:x≤28) (qq:y≤41) :
    Covered 5 57 760 x y := by
  exact deposit 16 29 28 41 477000 14000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A4D42P28Q53 {x y:ℕ} (aa:4≤x) (dd:42≤y) (pp:x≤28) (qq:y≤53) :
    Covered 5 57 760 x y := by
  exact deposit 4 42 28 53 477000 14000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A29D29P53Q41 {x y:ℕ} (aa:29≤x) (dd:29≤y) (pp:x≤53) (qq:y≤41) :
    Covered 5 57 760 x y := by
  exact deposit 29 29 53 41 477000 14000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

private theorem Tile5N57A29D42P53Q53 {x y:ℕ} (aa:29≤x) (dd:42≤y) (pp:x≤53) (qq:y≤53) :
    Covered 5 57 760 x y := by
  exact deposit 29 42 53 53 477000 14000 false bank2916 (by decide) aa dd (fun _=>⟨pp,qq⟩) (by decide +kernel)

theorem coverV57 (x y:ℕ) (large:57≤x+y) : Covered 5 57 760 x y := by
  by_cases high0:54≤x
  ·
    exact Tile5N57A54D0P10000Q10000 (by omega) (by omega)
  by_cases high1:54≤y
  ·
    exact Tile5N57A0D54P10000Q10000 (by omega) (by omega)
  by_cases cut0:y≤28
  ·
    by_cases cut1:y≤16
    ·
      by_cases cut2:y≤10
      ·
        exact Tile5N57A47D4P53Q10 (by omega) (by omega) (by omega) (by omega)
      exact Tile5N57A41D11P53Q16 (by omega) (by omega) (by omega) (by omega)
    by_cases cut1:x≤41
    ·
      by_cases cut2:x≤35
      ·
        exact Tile5N57A29D22P35Q28 (by omega) (by omega) (by omega) (by omega)
      by_cases cut2:y≤22
      ·
        by_cases cut3:y≤19
        ·
          exact Tile5N57A38D17P41Q19 (by omega) (by omega) (by omega) (by omega)
        exact Tile5N57A36D20P41Q22 (by omega) (by omega) (by omega) (by omega)
      exact Tile5N57A36D23P41Q28 (by omega) (by omega) (by omega) (by omega)
    by_cases cut1:y≤22
    ·
      by_cases cut2:x≤47
      ·
        exact Tile5N57A42D17P47Q22 (by omega) (by omega) (by omega) (by omega)
      exact Tile5N57A48D17P53Q22 (by omega) (by omega) (by omega) (by omega)
    exact Tile5N57A42D23P53Q28 (by omega) (by omega) (by omega) (by omega)
  by_cases cut0:x≤28
  ·
    by_cases cut1:y≤41
    ·
      exact Tile5N57A16D29P28Q41 (by omega) (by omega) (by omega) (by omega)
    exact Tile5N57A4D42P28Q53 (by omega) (by omega) (by omega) (by omega)
  by_cases cut0:y≤41
  ·
    exact Tile5N57A29D29P53Q41 (by omega) (by omega) (by omega) (by omega)
  exact Tile5N57A29D42P53Q53 (by omega) (by omega) (by omega) (by omega)

end Research6966.AxisWitness89.Ray90
end
