import ProximityPrize.SubmissionBinaryLower.PDCY747
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F)
omit [CharP F 2]

theorem unscale47 {A x y : F} {m k : ℤ} {i : ℕ} (a : A≠0)
    (h : p.lb (A^i*x/y) m) (cost : k≤ m-i*p.ord A) : p.lb (x/y) k := by
  have g : (A^i*x/y)/A^i=x/y := by field_simp
  have r := h.div (pow_ne_zero i a)
  rw [g,p.pow a] at r
  exact r.weaken cost

theorem unscaleOne47 {A x y : F} {m k : ℤ} (a : A≠0)
    (h : p.lb (A*x/y) m) (cost : k≤ m-p.ord A) : p.lb (x/y) k :=
  unscale47 p a (i:=1) (m:=m) (by rwa [pow_one]) (by omega)

theorem directOrd47 {A u P Q R S T U V : F} {x y z a b c e f g h w : ℤ}
    (hu : u≠0) (p1 : p.lb P x) (q : p.lb Q y) (r : p.lb R z)
    (s : p.lb S a) (t : p.lb T b) (u6 : p.lb U c) (u7 : p.lb V e)
    (cc : p.lb (u⁻¹+P) f)
    (cost : g≤ y-p.ord u ∧ g≤ z ∧ g≤2*x+f ∧ h≤ x+f ∧ h≤ y ∧
      w≤24*p.ord A+y+a+3*g ∧ w≤24*p.ord A+2*z+3*g ∧
      w≤24*p.ord A+y+e+3*h ∧ w≤24*p.ord A+z+c+3*h ∧
      w≤24*p.ord A+b+e+3*f ∧ w≤24*p.ord A+2*c+3*f) :
    Bound47 p A u P Q R S T U V w := by
  obtain ⟨l1,l2,l3,l4,l5,h1,h2,h3,h4,h5,h6⟩ := cost
  have fa : p.lb (weightA47 u P Q R) g :=
    (((q.div hu).weaken l1).add (r.weaken l2)).add (((p1.power 2 (by decide)).mul cc).weaken l3)
  have fb : p.lb (weightB47 u P Q) h := ((p1.mul cc).weaken l4).add (q.weaken l5)
  have fc : p.lb (weightC47 u P) f := cc
  have al : p.lb (A^24) (24*p.ord A) := Place.lb.power (p:=p) (x:=A) (m:=p.ord A) (Or.inr (le_refl _)) 24 (by decide)
  refine ⟨?_,?_,?_⟩
  · have m := ((q.mul s).weaken (m:=w-24*p.ord A-3*g) (by omega)).add ((r.power 2 (by decide)).weaken (by omega))
    exact (al.mul (m.mul (fa.power 3 (by decide)))).weaken (by omega)
  · have m := ((q.mul u7).weaken (m:=w-24*p.ord A-3*h) (by omega)).add ((r.mul u6).weaken (by omega))
    exact (al.mul (m.mul (fb.power 3 (by decide)))).weaken (by omega)
  · have m := ((t.mul u7).weaken (m:=w-24*p.ord A-3*f) (by omega)).add ((u6.power 2 (by decide)).weaken (by omega))
    exact (al.mul (m.mul (fc.power 3 (by decide)))).weaken (by omega)

theorem invLower47 {u : F} (un : u≠0) {q : ℤ} (c : q≤ -p.ord u) : p.lb u⁻¹ q := by
  rw [←one_div]
  have h : p.lb (1:F) 0 := Or.inr (one_zero p).ge
  exact (h.div un).weaken (by omega)

variable (s : Coeff F) (u A : F)
theorem globalOrd47 (hu : u≠0) (an : A≠0)
    {P d : ℤ} (a : -P≤ p.ord A) (uo : p.ord u≤0) (de : d≤0)
    (h1 : p.lb (t1 s u A) (-P)) (h2 : p.lb (t2 s u A) (-3*P)) (h3 : p.lb (t3 s u A) (-4*P))
    (h4 : p.lb (A^7*y4 s u/g s u) (-7*P+d)) (h5 : p.lb (A^8*y5 s u/g s u) (-8*P+d))
    (h6 : p.lb (A^10*y6 s u/g s u) (-10*P+d)) (h7 : p.lb (A^11*y7 s u/g s u) (-11*P+d)) :
    Bound47 p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
      (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (-24*P+2*d) := by
  let k := P+p.ord A
  have hk : 0≤ k := by unfold k; omega
  unfold t1 at h1
  unfold t2 at h2
  unfold t3 at h3
  have x := unscaleOne47 p an h1 (k:= -k) (by unfold k; omega)
  apply directOrd47 p (g:= -4*k) (h:= -3*k) hu x
    (unscale47 p an h2 (k:= -3*k) (by unfold k; omega))
    (unscale47 p an h3 (k:= -4*k) (by unfold k; omega))
    (unscale47 p an h4 (k:= -7*k+d) (by unfold k; omega))
    (unscale47 p an h5 (k:= -8*k+d) (by unfold k; omega))
    (unscale47 p an h6 (k:= -10*k+d) (by unfold k; omega))
    (unscale47 p an h7 (k:= -11*k+d) (by unfold k; omega))
    ((invLower47 p hu (q:= -k) (by omega)).add x)
  unfold k
  omega

theorem multipleOrd47 (hu : u≠0) (an : A≠0)
    {m d : ℤ} (a : m-1≤ p.ord A) (hm : 2≤ m) (uo : p.ord u≤ m)
    (h1 : p.lb (t1 s u A) (-1)) (h2 : p.lb (t2 s u A) (d-1)) (h3 : p.lb (t3 s u A) (d-2))
    (h4 : p.lb (A^7*y4 s u/g s u) (d-1)) (h5 : p.lb (A^8*y5 s u/g s u) (d-2))
    (h6 : p.lb (A^10*y6 s u/g s u) (d-2)) (h7 : p.lb (A^11*y7 s u/g s u) (d-3))
    (cc : p.lb (u⁻¹+g1 s u/g s u) (d-p.ord A-1)) :
    Bound47 p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
      (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (5*d-6) := by
  unfold t1 at h1
  unfold t2 at h2
  unfold t3 at h3
  apply directOrd47 p (g:= d-4*p.ord A-2) (h:= d-3*p.ord A-1) hu
    (unscaleOne47 p an h1 (k:= -p.ord A-1) (by omega))
    (unscale47 p an h2 (k:=d-3*p.ord A-1) (by omega))
    (unscale47 p an h3 (k:=d-4*p.ord A-2) (by omega))
    (unscale47 p an h4 (k:=d-7*p.ord A-1) (by omega))
    (unscale47 p an h5 (k:=d-8*p.ord A-2) (by omega))
    (unscale47 p an h6 (k:=d-10*p.ord A-2) (by omega))
    (unscale47 p an h7 (k:=d-11*p.ord A-3) (by omega)) cc
  omega
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
