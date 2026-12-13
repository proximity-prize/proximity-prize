import ProximityPrize.SubmissionBinaryLower.JetSimple39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F) (s : Coeff F) (u : F)
def plusOne : Coeff F := {s with b:=s.b+1}

theorem shift_g : g (plusOne s) u = g s u +u := by
  unfold g plusOne c0 c1 c2 c3
  simp only [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring

theorem near (hu : u≠0) (us : p.ord u=1) (ν : ℤ)
    (h : p.lb (g s u+u) (1+ν)) (v : 1≤ν) :
    p.lb (raw s u) 2 ∧ (2≤ν → p.lb (raw s u) 6) ∧
    (raw s u=0 → (∀ z : F, z^2≠u) → p.lb (alt s u) 4) ∧
    (4≤ν → p.lb (raw s u) 12 ∧
      (raw s u=0 → (∀ z : F, z^2≠u) → p.lb (alt s u) 16)) := by
  rw [← shift_g] at h
  obtain ⟨a,b,c,d,e,_,i,j⟩ := p.weight_lower (plusOne s) u hu (Or.inl us) (1+ν) h
  simp only [plusOne] at a b c d e i j
  have u1 : p.lb u 1 := Or.inr us.ge
  have u2 := p.power_lb hu 2
  have u3 := p.power_lb hu 3
  have u4 := p.power_lb hu 4
  have a8 := improve p (b:=8) a (by omega)
  have b8 := improve p (b:=8) b (by omega)
  have c0' := improve p (b:=0) c (by omega)
  have d0 := improve p (b:=0) d (by omega)
  have i0 := improve p (b:=0) i (by omega)
  have j0 := improve p (b:=0) j (by omega)
  have C : p.lb (c2 s u) 0 := c0'.add ((u4.mul i0).weaken (by omega))
  have D : p.lb (c3 s u) 0 := d0.add ((u4.mul j0).weaken (by omega))
  have lp : lowPart s u+u=s.a^8+u*(s.b+1)^8 +u^2*s.c^8+u^3*s.d^8 := by
    unfold lowPart
    rw [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
    ring
  have base : p.lb (s.a^8+u*(s.b+1)^8) 8 := a8.add ((u1.mul b8).weaken (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · unfold raw g2 g3
    rw [lp]
    have L := ((base.weaken (m:=2) (by omega)).add ((u2.mul c0').weaken (by omega))).add
      ((u3.mul d0).weaken (by omega))
    exact ((u4.mul (D.power 2 (by decide))).weaken (by omega)).add
      (((C.add ((u1.mul D).weaken (by omega))).mul L).weaken (by omega))
  · intro hn
    have c8 := improve p (b:=8) c (by omega)
    have C4 : p.lb (c2 s u) 4 := (c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
    have L := ((base.weaken (m:=3) (by omega)).add ((u2.mul c8).weaken (by omega))).add
      ((u3.mul d0).weaken (by omega))
    have M : p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 8 := by
      rw [add_right_comm _ (u^2*s.c^8) u,add_assoc _ (u*s.b^8) u,
        show u*s.b^8+u=u*(s.b+1)^8 by
          rw [show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
          ring]
      exact base.add ((u2.mul c8).weaken (by omega))
    have L3 : p.lb (lowPart s u+u) 3 := by rw [lp]; exact L
    have id : raw s u = c2 s u*(lowPart s u+u) +
        u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u) + u^8*c3 s u*s.j^8 := by
      unfold raw g3 g2 lowPart c3
      linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
    rw [id]
    exact (((C4.mul L3).weaken (by omega)).add (((u1.mul D).mul M).weaken (by omega))).add
      ((((p.power_lb hu 8).mul D).mul j0).weaken (by omega))
  · intro z ns
    have e0 := improve p (b:=0) e (by omega)
    rw [alt_reduced s u ns z]
    exact (u4.mul ((e0.mul C).add (d0.mul D))).weaken (by omega)
  · intro hn
    have c8 := improve p (b:=8) c (by omega)
    have d8 := improve p (b:=8) d (by omega)
    have e8 := improve p (b:=8) e (by omega)
    have C4 : p.lb (c2 s u) 4 := (c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
    have D4 : p.lb (c3 s u) 4 := (d8.weaken (by omega)).add ((u4.mul j0).weaken (by omega))
    have L := (base.add ((u2.mul c8).weaken (by omega))).add ((u3.mul d8).weaken (by omega))
    refine ⟨?_,?_⟩
    · unfold raw g2 g3
      rw [lp]
      exact ((u4.mul (D4.power 2 (by decide))).weaken (by omega)).add
        (((C4.add ((u1.mul D4).weaken (by omega))).mul L).weaken (by omega))
    intro z ns
    rw [alt_reduced s u ns z]
    exact (u4.mul ((e8.mul C4).add (d8.mul D4))).weaken (by omega)

theorem simple_all {A f : F} (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0)
    (hn : A≠0) (az : p.ord A=0) (fn : f≠0) (fp : f+1≠0)
    (hf : g s u=u/f) (ns : ∀ z : F, z^2≠u) :
    (psiV s u A≠0 → Trial.Local .psi 1 (p.ord f) (p.ord (f+1)) (p.ord (psiV s u A))) ∧
    (raw s u=0 → auxV s u A≠0 → Trial.Local .aux 1 (p.ord f) (p.ord (f+1)) (p.ord (auxV s u A))) ∧
    (alt s u=0 → p.ord f≠6) := by
  have go : p.ord (g s u)=1-p.ord f := by rw [hf,p.div hu fn,us]
  have p1 (n : ℤ) (a : p.lb (raw s u) n) :
      p.lb (psiV s u A) (n-4-2*(1-p.ord f)) := by
    unfold psiV
    have x := ((p.power_lb hn 10).mul a).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))
    apply x.weaken
    rw [p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg]
    omega
  have p2 (n : ℤ) (a : p.lb (alt s u) n) :
      p.lb (auxV s u A) (n-2-2*(1-p.ord f)) := by
    unfold auxV
    have x := ((p.power_lb hn 6).mul a).div (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hg))
    apply x.weaken
    rw [p.mul (pow_ne_zero 2 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg]
    omega
  have base := standard p s u hu us (1-p.ord f) (Or.inr go.ge)
  have princ (lo : 3≤p.ord f) (hi : p.ord f≤5) :=
    principal p s u hu us (1-p.ord f) (Or.inr go.ge) (by omega) (by omega)
  have nr (h : p.ord f=0) (e : 1≤p.ord (f+1)) :=
    near p s u hu us (p.ord (f+1)) (by
      have z : g s u+u = u*(f+1)/f := by rw [hf]; field_simp; ring
      rw [z]
      right
      rw [p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,h]; omega) e
  have s6 (h : p.ord f=6) := sixth p s u hu us hg (by omega)
  refine ⟨?_,?_,fun a b => (s6 b).2 a⟩
  · intro nz
    have v := (p1 _ base.1).resolve_left nz
    have pc (lo : 3≤p.ord f) (hi : p.ord f≤5) :=
      (p1 _ (princ lo hi).1).resolve_left nz
    refine ⟨by omega,by omega,by omega,fun _ => ⟨?_,?_,?_,?_,?_⟩⟩
    · intro h; have := pc (by omega) (by omega); omega
    · intro h; have := pc (by omega) (by omega); omega
    · intro h; have := pc (by omega) (by omega); omega
    · intro h; have := (p1 _ (s6 h).1).resolve_left nz; omega
    · intro h
      refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩
      · have := (p1 _ (nr h x).1).resolve_left nz; omega
      · have := (p1 _ ((nr h (by omega)).2.1 x)).resolve_left nz; omega
      · have := (p1 _ ((nr h (by omega)).2.2.2 x).1).resolve_left nz; omega
  · intro zero nz
    have v := (p2 _ base.2).resolve_left nz
    have pc (lo : 3≤p.ord f) (hi : p.ord f≤5) :=
      (p2 _ ((princ lo hi).2 zero ns)).resolve_left nz
    refine ⟨by omega,by omega,by omega,fun _ => ⟨?_,?_,?_,?_⟩⟩
    · intro h; have := pc (by omega) (by omega); split_ifs at this <;> omega
    · intro h; have := pc (by omega) (by omega); split_ifs at this <;> omega
    · intro h; have := pc (by omega) (by omega); split_ifs at this <;> omega
    · intro h
      constructor
      · intro x
        have := (p2 _ ((nr h x).2.2.1 zero ns)).resolve_left nz
        omega
      · intro x
        have := (p2 _ (((nr h (by omega)).2.2.2 x).2 zero ns)).resolve_left nz
        omega
end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
