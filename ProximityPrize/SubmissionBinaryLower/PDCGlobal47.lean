import ProximityPrize.SubmissionBinaryLower.PDCOrd47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F) (p : Place F)

theorem poleC47 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0)
    (ns : ∀ z : F, z^2≠u) (zero : tri45 s u=0) (an : e*d.d1 J+J*d.d1 e≠0)
    {z : ℤ} (hz : 1≤ z) (eo : p.ord e=z) (uo : p.ord u= -z)
    (a : p.lb (e*d.d1 J+J*d.d1 e) 0)
    (b : p.lb (num2 d J e) 0) (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (jetC47 s u A) (2*min 0 (p.ord (u/g s u))) := by
  let A := e*d.d1 J+J*d.d1 e
  let l := min 0 (p.ord (u/g s u))
  have hl : l≤0 := min_le_left _ _
  have den : p.lb e z := Or.inr eo.ge
  have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ gv
  obtain ⟨q1,q2,q3,q4⟩ := jet_lowers s u d J e p hu hg a b c r den a1 a2 a3 a4
    (j₁:=0) (j₂:=0) (j₃:=0) (j₄:=0) (by omega)
  have one : p.lb (1:F) l := Or.inr (by rw [one_zero]; exact hl)
  have fv : p.lb (u/g s u) l := Or.inr (min_le_right _ _)
  have z4 : p.lb (A^7*y4 s u/g s u) l := by
    rw [fourth45 _ _ _ un hg]
    exact (q4.weaken hl).add ((((a.power 3 (by decide)).mul
      ((a.div un).power 4 (by decide))).mul (one.add fv)).weaken (by omega))
  obtain ⟨y5,y6⟩ := tail45 s u d J e p hc ht (Or.inl htv) hu un hg a b den z4
    (x:=l) (y:=l) (by omega)
  have y7 := y7tail s u d J e p hc ht (Or.inl htv) hu un hg den y6 (x:=l) (by omega)
  apply directC47 p s u A un hg ns zero
  have b0 := globalOrd47 p s u A un an (P:=0) (d:=l) (by simpa using a.resolve_left an)
    (by omega) hl q1 q2 q3 (by simpa using z4) (by simpa using y5) (by simpa using y6) (by simpa using y7)
  simpa only [mul_zero,zero_add] using b0

theorem globalC47 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t= -1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0)
    (ns : ∀ z : F, z^2≠u) (zero : tri45 s u=0) (an : e*d.d1 J+J*d.d1 e≠0) (u0 : p.ord u ≤ 0) {P z : ℤ}
    (hz : 2*z≤ P) (_z0 : 0≤ z) (den : p.lb e (-z))
    (a : p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b : p.lb (e*d.d2 J+J*d.d2 e) (-P))
    (c : p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r : p.lb (e*d.d4 J+J*d.d4 e) (-P)) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (jetC47 s u A) (-24*P+2*min 0 (p.ord (u/g s u)-4*p.ord u)) := by
  obtain ⟨e1,e2,e3,_⟩ := p.jet_bounds d hc ht (Or.inr htv) e (-z) den
  obtain ⟨B,C,D⟩ := p.coeff_lb d den (e1.weaken (by omega)) (e2.weaken (by omega))
    (e3.weaken (by omega)) a b c r
  have g0 : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨g1',g2',g3',g4'⟩ := p.jet_bounds d hc ht (Or.inr htv) _ _ g0
  obtain ⟨q1,q2,q3,q4⟩ := jet_lowers s u d J e p hu hg a B C D den g1' g2' g3' g4'
    (j₁:= -P) (j₂:= -3*P) (j₃:= -4*P) (j₄:= -7*P) (by omega)
  let A := e*d.d1 J+J*d.d1 e
  let l := min 0 (p.ord (u/g s u)-4*p.ord u)
  have hl : l≤0 := min_le_left _ _
  have one : p.lb (1:F) 0 := Or.inr (one_zero p).ge
  have fv : p.lb (u/g s u) (p.ord (u/g s u)) := Or.inr (le_refl _)
  have z4 : p.lb (A^7*y4 s u/g s u) (-7*P+l) := by
    rw [fourth45 _ _ _ un hg]
    have v := (one.weaken (m:=min 0 (p.ord (u/g s u))) (by omega)).add (fv.weaken (by omega))
    exact (q4.weaken (by omega)).add ((((a.power 3 (by decide)).mul
      ((a.div un).power 4 (by decide))).mul v).weaken (by omega))
  obtain ⟨y5,y6⟩ := tail45 s u d J e p hc ht (Or.inr htv) hu un hg a B den z4
    (x:= -8*P+l) (y:= -10*P+l) (by omega)
  have y7 := y7tail s u d J e p hc ht (Or.inr htv) hu un hg den y6 (x:= -11*P+l) (by omega)
  apply directC47 p s u A un hg ns zero
  exact globalOrd47 p s u A un an (P:=P) (d:=l) (a.resolve_left an) u0 hl q1 q2 q3 z4 y5 y6 y7

theorem multipleC47 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0)
    (ns : ∀ z : F, z^2≠u) (zero : tri45 s u=0) (an : e*d.d1 J+J*d.d1 e≠0)
    {f : F} (hf : u/g s u=f) (hp : f+1≠0)
    {m z : ℤ} (hm : 2≤ m) (hz : 0≤ z) (eo : p.ord e=z) (uo : p.ord u=m-z)
    (am : m-1≤ p.ord (e*d.d1 J+J*d.d1 e))
    (b : p.lb (num2 d J e) 0) (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (jetC47 s u A) (5*p.ord (f+1)-6) := by
  let A := e*d.d1 J+J*d.d1 e
  let w := plusOne s
  have ratio : g w u/g s u=f+1 := by rw [shift_g,add_div,div_self hg,hf,add_comm]
  have hw : g w u ≠ 0 := by
    intro hn
    rw [hn,zero_div] at ratio
    exact hp ratio.symm
  have ac : p.lb A (m-1) := Or.inr am
  have den : p.lb e z := Or.inr eo.ge
  have gv : p.lb (g w u) (p.ord (g w u)) := Or.inr (le_refl _)
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ gv
  obtain ⟨q1,q2,q3,q4⟩ := jet_lowers w u d J e p hu hw ac b c r den a1 a2 a3 a4
    (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)
  have hratio : p.lb (g w u/g s u) (p.ord (f+1)) := Or.inr (by rw [ratio])
  have t2s : p.lb (t2 s u A) (p.ord (f+1)-1) := by
    have eq : t2 s u A = t2 w u A*(g w u/g s u) := by
      unfold t2
      rw [←mul_div_assoc,div_mul_cancel₀ _ hw]
      rfl
    rw [eq]
    exact (q2.mul hratio).weaken (by omega)
  have t3s : p.lb (t3 s u A) (p.ord (f+1)-2) := by
    have eq : t3 s u A = t3 w u A*(g w u/g s u) := by
      unfold t3
      rw [←mul_div_assoc,div_mul_cancel₀ _ hw]
      rfl
    rw [eq]
    exact (q3.mul hratio).weaken (by omega)
  have z4 : p.lb (A^7*y4 s u/g s u) (p.ord (f+1)-1) := by
    rw [fourth45 _ _ _ un hg,hf,add_comm (1:F)]
    have eq : t4 s u A = t4 w u A*(g w u/g s u) := by
      unfold t4
      rw [←mul_div_assoc,div_mul_cancel₀ _ hw]
      rfl
    have ro := congrArg p.ord ratio
    rw [eq,←ratio]
    exact ((q4.mul hratio).weaken (by omega)).add
      ((((ac.power 3 (by decide)).mul ((ac.div un).power 4 (by decide))).mul hratio).weaken (by omega))
  obtain ⟨y5,y6⟩ := tail45 s u d J e p hc ht (Or.inl htv) hu un hg ac b den z4
    (x:=p.ord (f+1)-2) (y:=p.ord (f+1)-2) (by omega)
  have y7 := y7tail s u d J e p hc ht (Or.inl htv) hu un hg den y6 (x:=p.ord (f+1)-3) (by omega)
  have gs : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨s1,s2,s3,s4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ gs
  have t1s := (jet_lowers s u d J e p hu hg ac b c r den s1 s2 s3 s4
    (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)).1
  have shift : u⁻¹+g1 s u/g s u=(u⁻¹+g1 w u/g w u)*(g w u/g s u) := by
    have gh : g1 w u=g1 s u+1 := by
      unfold w plusOne g1 c1 c3
      rw [show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
      ring
    field_simp
    rw [gh,show g w u=g s u+u from shift_g s u]
    linear_combination -CharTwo.two_eq_zero (R:=F)*u
  have cc : p.lb (u⁻¹+g1 s u/g s u) (p.ord (f+1)-p.ord A-1) := by
    rw [shift]
    unfold t1 at q1
    have ha : m-1≤ p.ord A := am
    have h := unscaleOne47 p an q1 (k:= -p.ord A-1) (by unfold A; omega)
    exact (((invLower47 p un (q:= -p.ord A-1) (by omega)).add h).mul hratio).weaken (by omega)
  apply directC47 p s u A un hg ns zero
  exact multipleOrd47 p s u A un an am hm (by omega) t1s t2s t3s z4 y5 y6 y7 cc

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
