import ProximityPrize.SubmissionBinaryLower.PDCInverse47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F) (p : Place F)

theorem ordinaryC47 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (du : d.d1 u≠0) (hg : g s u≠0)
    (ns : ∀ z : F, z^2≠u) (us : p.ord u=0)
    (zero : tri45 s u=0) (an : e*d.d1 J+J*d.d1 e≠0)
    (a : p.lb (e*d.d1 J+J*d.d1 e) 0) (b : p.lb (num2 d J e) 0)
    (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) (den : p.lb e 0)
    {k : ℤ} (go : p.ord (g s u)= -k) :
    p.lb (jetC47 s u (e*d.d1 J+J*d.d1 e)) (if k≤0 then 11*k else -9*k) := by
  let A := e*d.d1 J+J*d.d1 e
  have aa : 0≤ p.ord A := a.resolve_left an
  have an0 : A≠0 := an
  have v4 := p.pow un 4
  have a7 := (a.power 7 (by decide)).weaken (m:=0) (by decide)
  by_cases h : k≤0
  · rw [ite_eq_left h]
    have gv : p.lb (g s u) 0 := Or.inr (by omega)
    have uv : p.lb u 0 := Or.inr us.ge
    obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d hc ht htv _ gv
    obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg a b c r den r1 r2 r3 r4
      (j₁:=k) (j₂:=k) (j₃:=k) (j₄:=k) (by omega)
    have t4v : p.lb (A^7*g4 s u) 0 :=
      undo45 p hg go (l4.weaken (by omega))
    have Z : p.lb (A^7*y4 s u) 0 := by
      rw [y4_eq s u un,mul_add]
      exact t4v.add ((a7.mul ((gv.add uv).div (pow_ne_zero 4 un))).weaken (by omega))
    obtain ⟨Y5,Y6⟩ := tail45_regular p s u d J e hc ht htv hu un a b den Z
    have Y7 := y7regular s u d J e p hc ht htv hu un den Y6
    apply directC47 p s u A un hg ns zero
    unfold t1 at l1
    unfold t2 at l2
    unfold t3 at l3
    have x := unscaleOne47 p an0 l1 (k:=k-p.ord A) (by omega)
    apply directOrd47 p (g:=3*k-4*p.ord A) (h:=2*k-3*p.ord A) un x
      (unscale47 p an0 l2 (k:=k-3*p.ord A) (by omega))
      (unscale47 p an0 l3 (k:=k-4*p.ord A) (by omega))
      (unscale47 p an0 (Z.div hg) (k:=k-7*p.ord A) (by omega))
      (unscale47 p an0 (Y5.div hg) (k:=k-8*p.ord A) (by omega))
      (unscale47 p an0 (Y6.div hg) (k:=k-10*p.ord A) (by omega))
      (unscale47 p an0 (Y7.div hg) (k:=k-11*p.ord A) (by omega))
      ((invLower47 p un (q:=k-p.ord A) (by omega)).add x)
    omega
  rw [ite_eq_right h]
  obtain ⟨y,iy⟩ := eighth_coordinates (move_coordinate hc.split ns) (g s u)⁻¹
  have yn : g y u≠0 := by rw [←iy]; exact inv_ne_zero hg
  have inv : g s u*g y u=1 := by rw [←iy,mul_inv_cancel₀ hg]
  have yo : p.ord (g y u)=k := by
    have := p.mul hg yn
    rw [inv,one_zero] at this
    omega
  have yh : p.lb (g y u) 0 := Or.inr (by omega)
  obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d hc ht htv _ yh
  obtain ⟨l1,l2,l3,l4⟩ := jet_lowers y u d J e p hu yn a b c r den r1 r2 r3 r4
    (j₁:= -k) (j₂:= -k) (j₃:= -k) (j₄:= -k) (by omega)
  have t4v : p.lb (A^7*g4 y u) 0 := undo45 p yn yo l4
  have Z : p.lb (A^7*y4 (plusOne y) u) 0 := by
    change p.lb (A^7*q4 y u) 0
    rw [q4_eq y u un,mul_add]
    exact t4v.add ((a7.mul (yh.div (pow_ne_zero 4 un))).weaken (by omega))
  obtain ⟨Y5,Y6⟩ := tail45_regular p (plusOne y) u d J e hc ht htv hu un a b den Z
  have Y7 := y7regular (plusOne y) u d J e p hc ht htv hu un den Y6
  apply directC47 p s u A un hg ns zero
  exact inverseC47 s y u d du inv un hg yn p A an us aa (by omega) go l1 l2 l3
    ((Z.div yn).weaken (by omega)) ((Y5.div yn).weaken (by omega))
    ((Y6.div yn).weaken (by omega)) ((Y7.div yn).weaken (by omega))

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
