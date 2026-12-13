import ProximityPrize.SubmissionBinaryLower.JetInverse39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F) (p : Place F)

theorem inv_finite (du : d.d1 u≠0) (un : u≠0) (us : p.ord u=0)
    (hg : g s u ≠ 0) {A : F} (z : p.lb A 0)
    (y : Coeff F) (inv : g s u*g y u=1)
    (hy : g y u≠0) (l : p.ord (g y u)=1)
    (v : p.lb (u/g s u) 1) (a : p.lb (g1 y u) 0) (b : p.lb (g2 y u) 0)
    (c : p.lb (g3 y u) 0) (r : p.lb (g4 y u) 0) :
    p.lb (psiV s u A) (-3) ∧ p.lb (auxV s u A) (-2) := by
  obtain ⟨i,j⟩ := inv_algebra s y u d du inv hg hy un A
  rw [i,j]
  have P := (a.div hy).weaken (m:= -1) (by omega)
  have Q := (b.div hy).weaken (m:= -1) (by omega)
  have R := (c.div hy).weaken (m:= -1) (by omega)
  have S := (r.div hy).weaken (m:= -1) (by omega)
  have X := (P.power 2 (by decide)).weaken (m:= -2) (by decide)
  have B := X.add (Q.weaken (by decide))
  have Z : p.lb (1:F) 0 := Or.inr (one_zero p).ge
  have K := (B.mul (Z.add (v.weaken (by decide)))).div (pow_ne_zero 4 un)
  have v2 := p.pow un 2
  have v4 := p.pow un 4
  have low := ((((R.power 2 (by decide)).weaken (m:= -3) (by decide)).add
    ((Q.power 3 (by decide)).weaken (by decide))).add
      ((X.mul S).weaken (by decide))).add ((Q.mul S).weaken (by decide))
  have lo2 := (((B.div (pow_ne_zero 2 un)).weaken (m:= -2) (by omega)).add
    ((((P.mul Q).add (R.weaken (by decide))).div un).weaken (by omega))).add
      ((P.mul R).weaken (by decide))
  exact ⟨((z.power 10 (by decide)).mul (low.add (K.weaken (by omega)))).weaken (by decide),
    ((z.power 6 (by decide)).mul (lo2.add ((Q.power 2 (by decide)).weaken (by decide)))).weaken (by decide)⟩

theorem finite39 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (du : d.d1 u≠0) (hg : g s u≠0)
    {f : F} (hf : u/g s u=f) (ns : ∀ z : F, z^2≠u)
    (hn : e*d.d1 J+J*d.d1 e≠0) {m z : ℤ}
    (hm : 0≤m) (hz : 0≤z) (eo : p.ord e=z) (uo : p.ord u=m-z)
    (a : 0≤p.ord (e*d.d1 J+J*d.d1 e)) (am : m-1≤p.ord (e*d.d1 J+J*d.d1 e))
    (b : p.lb (num2 d J e) 0) (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0)
    (mm : m≠1) (ν : ℤ) :
    let A := e*d.d1 J+J*d.d1 e
    (psiV s u A≠0 → Trial.Local .psi m (p.ord f) ν (p.ord (psiV s u A)-6*z) ∧
      (m=0 → 0<z → min 0 (p.ord f)≤p.ord (psiV s u A)-6*z)) ∧
    (auxV s u A≠0 → Trial.Local .aux m (p.ord f) ν (p.ord (auxV s u A))) := by
  let A := e*d.d1 J+J*d.d1 e
  have ac : p.lb A (p.ord A) := Or.inr (le_refl _)
  have a0 : p.lb A 0 := Or.inr a
  change 0 ≤ p.ord A at a
  change m-1 ≤ p.ord A at am
  have den : p.lb e z := Or.inr eo.ge
  have fv : p.lb (u/g s u) (p.ord f) := Or.inr (by rw [hf])
  have go : p.ord (g s u)=m-z-p.ord f := by
    have := p.div un hg
    rw [hf] at this
    omega
  have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ gv
  have base : p.lb (psiV s u A) (min 0 (p.ord f)-6) ∧ p.lb (auxV s u A) (-4) := by
    obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg ac b c r den a1 a2 a3 a4
      (j₁:= -1) (j₂:= -2) (j₃:= -3) (j₄:= -4) (by omega)
    exact normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
  have strong (m1 : 1≤p.ord A) :
      p.lb (psiV s u A) (min 0 (p.ord f)-2) ∧ p.lb (auxV s u A) (-2) := by
    obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg ac b c r den a1 a2 a3 a4
      (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)
    exact normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
  have zerom (zero : m=0) :
      (p.ord f=0 → p.lb (psiV s u A) 0 ∧ p.lb (auxV s u A) 0) ∧
      (p.ord f= -1 → p.lb (psiV s u A) (-2) ∧ p.lb (auxV s u A) (-2)) ∧
      (p.ord f=1 → p.lb (psiV s u A) (-3) ∧ p.lb (auxV s u A) (-2)) := by
    by_cases hz1 : 1≤z
    · obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg ac b c r den a1 a2 a3 a4
        (j₁:=1) (j₂:=2) (j₃:=3) (j₄:=4) (by omega)
      have pole (f0 : -1≤p.ord f) : p.lb (psiV s u A) 0 ∧ p.lb (auxV s u A) 0 :=
        normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
      exact ⟨fun h => pole (by omega),fun h => ⟨(pole (by omega)).1.weaken (by decide),
        (pole (by omega)).2.weaken (by decide)⟩,
        fun h => ⟨(pole (by omega)).1.weaken (by decide),(pole (by omega)).2.weaken (by decide)⟩⟩
    have den0 : p.lb e 0 := den.weaken hz
    have unit : p.ord u=0 := by omega
    have reg (h0 : p.ord f≤0) :
        p.lb (psiV s u A) (2*p.ord f) ∧ p.lb (auxV s u A) (2*p.ord f) := by
      obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d hc ht htv (g s u) (gv.weaken (by omega))
      obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg ac b c r den0 r1 r2 r3 r4
        (j₁:=p.ord f) (j₂:=p.ord f) (j₃:=p.ord f) (j₄:=p.ord f) (by omega)
      exact normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
    refine ⟨fun h => ⟨(reg (by omega)).1.weaken (by omega),(reg (by omega)).2.weaken (by omega)⟩,
      fun h => ⟨(reg (by omega)).1.weaken (by omega),(reg (by omega)).2.weaken (by omega)⟩,?_⟩
    intro so
    by_cases hp : 1≤p.ord A
    · exact ⟨(strong hp).1.weaken (by omega),(strong hp).2⟩
    have az : p.ord A=0 := by omega
    obtain ⟨y,iy⟩ := eighth_coordinates (move_coordinate hc.split ns) (g s u)⁻¹
    have yn : g y u≠0 := by rw [←iy]; exact inv_ne_zero hg
    have inv : g s u*g y u=1 := by rw [←iy,mul_inv_cancel₀ hg]
    have yo : p.ord (g y u)=1 := by
      have := p.mul hg yn
      rw [inv,one_zero] at this
      omega
    obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d hc ht htv (g y u) (Or.inr (by omega))
    obtain ⟨l1,l2,l3,l4⟩ := jet_lowers y u d J e p hu yn ac b c r den0 r1 r2 r3 r4
      (j₁:= -1) (j₂:= -1) (j₃:= -1) (j₄:= -1) (by omega)
    have undo (t : F) (k : ℕ) (h : p.lb (A^k*t/g y u) (-1)) : p.lb t 0 := by
      by_cases zero : t=0
      · exact Or.inl zero
      have av := pow_ne_zero k hn
      have h' := h.resolve_left (div_ne_zero (mul_ne_zero av zero) yn)
      rw [p.div (mul_ne_zero av zero) yn,p.mul av zero,p.pow hn,az,yo] at h'
      right; omega
    apply inv_finite s u d p du un unit hg a0 y inv yn yo (fv.weaken so.ge)
    · apply undo _ 1
      rw [pow_one]
      exact l1
    · exact undo _ 3 l2
    · exact undo _ 4 l3
    · exact undo _ 7 l4
  refine ⟨?_,fun q => ⟨base.2.resolve_left q,fun h => (strong (by omega)).2.resolve_left q,
    fun x => ⟨fun y => ((zerom x).1 y).2.resolve_left q, fun y => ((zerom x).2.1 y).2.resolve_left q,
      fun y => ((zerom x).2.2 y).2.resolve_left q⟩, fun h => False.elim (mm h)⟩⟩
  intro q
  by_cases z0 : z=0
  · rw [z0,mul_zero,sub_zero]
    exact ⟨⟨base.1.resolve_left q,fun h => (strong (by omega)).1.resolve_left q,
      fun x => ⟨fun y => ((zerom x).1 y).1.resolve_left q, fun y => ((zerom x).2.1 y).1.resolve_left q,
        fun y => ((zerom x).2.2 y).1.resolve_left q⟩,fun h => False.elim (mm h)⟩,fun _ h => by omega⟩
  obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg ac b c r den a1 a2 a3 a4
    (j₁:=2*z-1) (j₂:=3*z-1) (j₃:=4*z-1) (j₄:=5*z-1) (by omega)
  have gen := (normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4
    (v:=6*z+min 0 (p.ord f)-2) (w:=0) (by omega)).1.resolve_left q
  have pole (h : m=0) := (normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4
    (v:=6*z+min 0 (p.ord f)) (w:=0) (by omega)).1.resolve_left q
  unfold A at gen pole
  exact ⟨⟨by omega,fun _ => by omega,fun x => by have := pole x; omega,
    fun h => False.elim (mm h)⟩,fun x _ => by have := pole x; omega⟩
end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
