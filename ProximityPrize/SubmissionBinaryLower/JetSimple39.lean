import ProximityPrize.SubmissionBinaryLower.JetCore39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F) (s : Coeff F) (u : F)
omit [CharP F 2] in
theorem improve {x : F} {a b : ℤ} (h : p.lb (x^8) a)
    (test : ∀ n : ℤ, a ≤ n → n % 8 = 0 → b ≤ n) : p.lb (x^8) b := by
  by_cases z : x^8 = 0
  · exact Or.inl z
  exact Or.inr (test _ (h.resolve_left z) (p.eighth_divisible x z))
omit [CharP F 2] in
theorem one_zero : p.ord (1:F)=0 := by
  have a := p.mul (one_ne_zero : (1:F)≠0) one_ne_zero
  rw [mul_one] at a
  omega

theorem standard (hu : u≠0) (us : p.ord u=1) (n : ℤ)
    (h : p.lb (g s u) n) :
    p.lb (raw s u) (n-2+min n 1) ∧ p.lb (alt s u) (2*n-2) := by
  obtain ⟨a,b,c,d,e,t,i,j⟩ := p.weight_lower s u hu (Or.inl us) n h
  have u1 : p.lb u 1 := Or.inr us.ge
  have u2 := p.power_lb hu 2
  have u3 := p.power_lb hu 3
  have u4 := p.power_lb hu 4
  have C : p.lb (c2 s u) (n-2) := (c.weaken (by omega)).add ((u4.mul i).weaken (by omega))
  have D : p.lb (c3 s u) (n-3) := (d.weaken (by omega)).add ((u4.mul j).weaken (by omega))
  have Z : p.lb (c0 s u) n := a.add ((u4.mul e).weaken (by omega))
  have L : p.lb (lowPart s u+u) (min n 1) := by
    unfold lowPart
    exact ((((a.weaken (by omega)).add ((u1.mul b).weaken (by omega))).add
      ((u2.mul c).weaken (by omega))).add ((u3.mul d).weaken (by omega))).add (u1.weaken (by omega))
  have N : p.lb (g2 s u) (n-2) := C.add ((u1.mul D).weaken (by omega))
  have J := u4.mul (D.power 2 (by decide))
  exact ⟨(J.weaken (by omega)).add (N.mul L),((Z.mul C).weaken (by omega)).add (J.weaken (by omega))⟩

theorem principal (hu : u≠0) (us : p.ord u=1) (n : ℤ)
    (h : p.lb (g s u) n) (n0 : -4 ≤ n) (n1 : n ≤ -2) :
    p.lb (raw s u) (-4) ∧
    (raw s u=0 → (∀ z : F, z^2≠u) → p.lb (alt s u) (if n= -4 then -8 else 0)) := by
  obtain ⟨a,b,c,d,e,_,i,j⟩ := p.weight_lower s u hu (Or.inl us) n h
  have u1 : p.lb u 1 := Or.inr us.ge
  have u2 := p.power_lb hu 2
  have u3 := p.power_lb hu 3
  have u4 := p.power_lb hu 4
  have a0 := improve p (b:=0) a (by omega)
  have b0 := improve p (b:=0) b (by omega)
  have c0' := improve p (b:=0) c (by omega)
  have d0 := improve p (b:=0) d (by omega)
  have i0 := improve p (b:= -8) i (by omega)
  have j0 := improve p (b:= -8) j (by omega)
  have C : p.lb (c2 s u) (-4) := (c0'.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
  have D : p.lb (c3 s u) (-4) := (d0.weaken (by omega)).add ((u4.mul j0).weaken (by omega))
  have L : p.lb (lowPart s u+u) 0 :=
    (((a0.add ((u1.mul b0).weaken (by omega))).add ((u2.mul c0').weaken (by omega))).add
      ((u3.mul d0).weaken (by omega))).add (u1.weaken (by omega))
  have N : p.lb (g2 s u) (-4) := C.add ((u1.mul D).weaken (by omega))
  refine ⟨((u4.mul (D.power 2 (by decide))).weaken (by omega)).add ((N.mul L).weaken (by omega)),?_⟩
  intro z ns
  rw [alt_reduced s u ns z]
  split <;> rename_i eq
  · have e0 := improve p (b:= -8) e (by omega)
    exact (u4.mul ((e0.mul C).add ((d0.mul D).weaken (by omega)))).weaken (by omega)
  · have e0 := improve p (b:=0) e (by omega)
    exact (u4.mul ((e0.mul C).add ((d0.mul D).weaken (by omega)))).weaken (by omega)

theorem sixth (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0) (h : p.ord (g s u)= -5) :
    p.lb (raw s u) (-9) ∧ alt s u≠0 := by
  obtain ⟨a,b,c,d,e,t,i,j⟩ := p.weight_lower s u hu (Or.inl us) (-5) (Or.inr h.ge)
  have u1 : p.lb u 1 := Or.inr us.ge
  have u2 := p.power_lb hu 2
  have u3 := p.power_lb hu 3
  have u4 := p.power_lb hu 4
  have a0 := improve p (b:=0) a (by omega)
  have b0 := improve p (b:=0) b (by omega)
  have c0' := improve p (b:=0) c (by omega)
  have d0 := improve p (b:= -8) d (by omega)
  have i0 := improve p (b:= -8) i (by omega)
  have j0 := improve p (b:= -8) j (by omega)
  have A : p.lb (c0 s u) (-4) := (a0.weaken (by omega)).add
    ((u4.mul (improve p (b:= -8) e (by omega))).weaken (by omega))
  have B : p.lb (c1 s u) (-4) := (b0.weaken (by omega)).add
    ((u4.mul (improve p (b:= -8) t (by omega))).weaken (by omega))
  have C : p.lb (c2 s u) (-4) := (c0'.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
  have D : p.lb (c3 s u) (-8) := d0.add ((u4.mul j0).weaken (by omega))
  have M : p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 0 :=
    ((a0.add ((u1.mul b0).weaken (by omega))).add ((u2.mul c0').weaken (by omega))).add
      (u1.weaken (by omega))
  have L : p.lb (lowPart s u+u) (-5) := by
    unfold lowPart
    rw [add_right_comm _ (u^3*s.d^8) u]
    exact (M.weaken (by omega)).add ((u3.mul d0).weaken (by omega))
  constructor
  · have id : raw s u = c2 s u*(lowPart s u+u) +
        u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u) + u^8*c3 s u*s.j^8 := by
      unfold raw g3 g2 lowPart c3
      linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
    rw [id]
    exact (((C.mul L).weaken (by omega)).add (((u1.mul D).mul M).weaken (by omega))).add
      ((((p.power_lb hu 8).mul D).mul j0).weaken (by omega))
  · have nd : ¬ p.lb (c3 s u) (-7) := by
      intro hi
      have g0 : p.lb (g s u) (-4) :=
        ((A.add ((u1.mul B).weaken (by omega))).add ((u2.mul C).weaken (by omega))).add
          ((u3.mul hi).weaken (by omega))
      have := g0.resolve_left hg
      omega
    unfold Place.lb at nd
    push Not at nd
    have dn := nd.1
    have dc := D.resolve_left dn
    have z := mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 dn)
    have zp := p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 dn)
    rw [p.pow hu,p.pow dn] at zp
    rcases A.mul C with lo|lo
    · unfold alt; rw [lo,zero_add]; exact z
    by_cases x : c0 s u*c2 s u=0
    · unfold alt; rw [x,zero_add]; exact z
    exact (p.distinct x z (by omega)).1
end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
