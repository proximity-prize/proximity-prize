import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess

namespace Price92
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section

abbrev Grid := Fin 3 → ℕ
abbrev atX (v : Grid) (i : Fin 3) (z : ℕ) := Function.update v i z

def Arc (g : ℕ → ℤ) := ∃ a b c : ℤ, 0 ≤ c ∧ ∀ z : ℕ, g z = a + b*z - c*z*z
def Tilt (F : Grid → ℤ) := ∀ (i : Fin 3) (v : Grid), ∃ a b : ℤ,
  ∀ z : ℕ, F (atX v i z) = a + b*z

theorem Arc.mid {g : ℕ→ℤ} (arc : Arc g) {x z y:ℕ} (a : x ≤ z) (b : z ≤ y)
    (lo : 0 ≤ g x) (hi : 0 ≤ g y) : 0 ≤ g z := by
  by_cases e : x=y
  · have eq : z=x := by omega
    rwa [eq]
  have e1 : 0 < (y:ℤ)-x := by omega
  have e2 : 0 ≤ (y:ℤ)-z := by omega
  have e3 : 0 ≤ (z:ℤ)-x := by omega
  obtain ⟨p,q,r,r0,h⟩:=arc
  have eq : ((y:ℤ)-x)*g z = ((y:ℤ)-z)*g x + ((z:ℤ)-x)*g y + ((y:ℤ)-z)*((z:ℤ)-x)*((y:ℤ)-x)*r := by
    rw [h,h,h]; ring
  exact nonneg_of_mul_nonneg_right (by rw [eq];positivity) e1

def ArcBox (h : Grid → Grid → ℤ) := ∀ (i : Fin 3) (v w : Grid),
  Arc (fun z => h (atX v i z) w) ∧
  Arc (fun z => h v (atX w i z)) ∧
  Arc (fun z => h (atX v i z) (atX w i z))

def vertex (C D x y : ℕ) :=
  x=0 ∧ y=0 ∨ x=C ∧ y=0 ∨ x=C ∧ y=D ∨ x=D ∧ y=D

theorem interior {h : Grid → Grid → ℤ} (arc : ArcBox h)
    {C D : Grid} (shrink : ∀ i, D i ≤ C i)
    (test : ∀ v w : Grid, (∀ i, vertex (C i) (D i) (v i) (w i)) → 0 ≤ h v w)
    (v w : Grid) (cv : ∀ i, v i ≤ C i) (dw : ∀ i, w i ≤ D i)
    (wv : ∀ i, w i ≤ v i) : 0 ≤ h v w := by
  suffices aux : ∀ n : ℕ, n≤3 → ∀ v w : Grid, (∀ i, v i ≤ C i) → (∀ i, w i ≤ D i) →
      (∀ i, w i ≤ v i) → (∀ i : Fin 3, n ≤ i.val → vertex (C i) (D i) (v i) (w i)) →
      0 ≤ h v w from aux 3 le_rfl v w cv dw wv (fun i hi=>by omega)
  intro n
  induction n with
  | zero =>
    intro nn v w cv dw wv edge
    exact test v w fun i=> edge i (Nat.zero_le _)
  | succ n ih =>
    intro nn v w cv dw wv edge
    let j : Fin 3 := ⟨n,by omega⟩
    have pay (x y : ℕ) (xy : vertex (C j) (D j) x y) :
        0 ≤ h (atX v j x) (atX w j y) := by
      have sj := shrink j
      refine ih (by omega) _ _ ?_ ?_ ?_ ?_
      · intro i
        by_cases e : i=j
        · subst i; simp [atX]; rcases xy with k|k|k|k <;> omega
        · simpa [atX,e] using cv i
      · intro i
        by_cases e : i=j
        · subst i; simp [atX]; rcases xy with k|k|k|k <;> omega
        · simpa [atX,e] using dw i
      · intro i
        by_cases e : i=j
        · subst i; simp [atX]; rcases xy with k|k|k|k <;> omega
        · simpa [atX,e] using wv i
      · intro i hi
        by_cases e : i=j
        · subst i; simpa [atX] using xy
        · have e' : i.val ≠ n := fun h=>e (Fin.ext h)
          simpa [atX,e] using edge i (by omega)
    have left := (arc j v w).2.2.mid (Nat.zero_le _) (dw j)
      (pay _ _ (Or.inl ⟨rfl,rfl⟩)) (pay _ _ (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
    have right := (arc j (atX v j (C j)) w).2.1.mid (Nat.zero_le _) (dw j)
      (pay _ _ (Or.inr (Or.inl ⟨rfl,rfl⟩))) (pay _ _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
    have fine := (arc j v (atX w j (w j))).1.mid (wv j) (cv j) left right
    simpa [atX] using fine

def ledger (F G:Grid→ℤ) (r:Fin 3→ℕ) (u z:Fin 4→ℕ) (v w:Grid) : ℤ :=
  F v - G w
  + ((v 0:ℤ)-w 0)*((u 0:ℤ)*w 1+(u 2:ℤ)*w 2-r 0)
  + ((v 1:ℤ)-w 1)*((u 1:ℤ)*w 2-r 1)
  + ((v 2:ℤ)-w 2)*((u 2:ℤ)*w 0+(u 1:ℤ)*w 1+(u 3:ℤ)*w 2-r 2)
  - ((z 0:ℤ)*v 0+(z 1:ℤ)*v 2+2*(z 2:ℤ)*v 0*v 2+(z 3:ℤ)*v 2*v 2)

theorem coeffArc (f:ℕ→ℤ) (c:ℕ)
    (h:∀ t:ℕ, f t = f 0 + (f 1 - f 0 + c)*t - (c:ℤ)*t*t) : Arc f :=
  ⟨_,_,_,Int.ofNat_nonneg _,h⟩

theorem ledger_arc {F G:Grid→ℤ} (hf:Tilt F) (hg:Tilt G)
    (r:Fin 3→ℕ) (u z:Fin 4→ℕ) : ArcBox (ledger F G r u z) := by
  intro i v w
  obtain ⟨a,b,h⟩:=hf i v
  obtain ⟨c,d,l⟩:=hg i w
  refine ⟨coeffArc _ (if i=2 then z 3 else 0) ?_,
          coeffArc _ (if i=2 then u 3 else 0) ?_,
          coeffArc _ (if i=2 then z 3 else 0) ?_⟩
  all_goals
    intro t
    simp only [ledger,h,l]
    fin_cases i <;> simp [atX] <;> ring

structure Fees where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ

def lens (c x l r:ℤ) := (c-x)*l+x*r

def interp (C:Grid) (P:Fees) (x:Grid) : ℤ :=
  lens (C 0) (x 0)
    (lens (C 1) (x 1) (lens (C 2) (x 2) P.a P.b) (lens (C 2) (x 2) P.c P.d))
    (lens (C 1) (x 1) (lens (C 2) (x 2) P.e P.f) (lens (C 2) (x 2) P.g P.h))

def vol (C:Grid) := C 0*C 1*C 2
theorem interp_tilt (C:Grid) (P:Fees) (r:ℤ) : Tilt (fun x=>r*interp C P x) := by
  intro i x
  let f := fun t:ℕ=>r*interp C P (atX x i t)
  refine ⟨f 0,f 1-f 0,?_⟩
  intro z
  change f z=_
  fin_cases i <;> simp [f,interp,lens,atX] <;> ring

def isZero : Fees := ⟨0,0,0,0,0,0,0,0⟩
theorem vol_last (C:Grid) (p:Fees) : interp C p C=(vol C:ℤ)*p.h := by
  simp [interp,lens,vol];ring

end
end Price92

