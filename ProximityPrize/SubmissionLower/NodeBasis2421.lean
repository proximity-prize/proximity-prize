import ProximityPrize.SubmissionLower.Fast076
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.TrimBank.Window2421
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2 MvPolynomial
open K1_13_4_2_3_1 (grade)
open scoped Polynomial BigOperators

def box : Shape := ⟨6789,2258,1129⟩
def clipped (F : PhysicalRow) : Prop :=
  ∀ e ∈ F.support, grade e.some + 2*(e.some 1 + e.some 2) ≤ 10480

namespace Pivot
abbrev T : Flat := MvPolynomial.X none
abbrev A : Flat := MvPolynomial.X (some 0)
abbrev B : Flat := MvPolynomial.X (some 1)
abbrev D : Flat := MvPolynomial.X (some 2)

def Inside (q k j i : ℕ) (F : Flat) : Prop :=
  ∀ e ∈ F.support, e (some 0)+e (some 1)+e (some 2) ≤ q ∧
    e (some 1)+e (some 2) ≤ k ∧ e (some 1)+2*e (some 2) ≤ j ∧ i ≤ e none
def Deep (r : ℕ) (F : Flat) : Prop :=
  ∀ e ∈ F.support, r ≤ e none + 3*e (some 0)
def Pivot (q k j r : ℕ) (F : Flat) : Prop :=
  Inside q k j 0 F ∧ ∃ P, Inside q k j 1 (P-F) ∧ Deep r (shear P)
variable {q k j i r q' k' j' i' r' : ℕ} {F G : Flat}

theorem Inside.mul (f : Inside q k j i F) (g : Inside q' k' j' i' G) :
    Inside (q+q') (k+k') (j+j') (i+i') (F*G) := by
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul F G he)
  simp only [Finsupp.add_apply]
  have := f a ha
  have := g b hb
  omega

theorem Inside.add (f : Inside q k j i F) (g : Inside q k j i G) :
    Inside q k j i (F+G) := by
  intro e he
  exact (Finset.mem_union.mp (support_add he)).elim (f e) (g e)

theorem Inside.relax (f : Inside q k j i F) (h : i' ≤ i) : Inside q k j i' F := by
  intro e he
  have := f e he
  omega

theorem Deep.mul (f : Deep r F) (g : Deep r' G) : Deep (r+r') (F*G) := by
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul F G he)
  simp only [Finsupp.add_apply]
  have := f a ha
  have := g b hb
  omega

theorem Pivot.mul (f : Pivot q k j r F) (g : Pivot q' k' j' r' G) :
    Pivot (q+q') (k+k') (j+j') (r+r') (F*G) := by
  obtain ⟨hf,P,hP,oP⟩ := f
  obtain ⟨hg,Q,hQ,oQ⟩ := g
  have hQ' : Inside q' k' j' 0 Q := by
    simpa only [sub_add_cancel] using (hQ.relax (Nat.zero_le _)).add hg
  refine ⟨hf.mul hg, P*Q, ?_, by rw [map_mul]; exact oP.mul oQ⟩
  rw [show P*Q-F*G=(P-F)*Q+F*(Q-G) by ring]
  exact (hP.mul hQ').add (hf.mul hQ)

private theorem piv1 : Pivot 0 0 0 0 1 := by
  refine ⟨?_,1,?_,?_⟩ <;> simp [Inside,Deep]

theorem Pivot.pow (f : Pivot q k j r F) (n : ℕ) :
    Pivot (q*n) (k*n) (j*n) (r*n) (F^n) := by
  induction n with
  | zero => simpa using piv1
  | succ n ih =>
    simp only [pow_succ,Nat.mul_succ]
    exact ih.mul f

private theorem shA : shear A = A+T*B-T^2*D := by
  simp [A,T,B,D,shear,shearImage]
private theorem shB : shear B = B := by simp [B,shear,shearImage]
private theorem shD : shear D = D := by simp [D,shear,shearImage]
theorem shT : shear T = T := by simp [T,shear,shearImage]

private theorem atoms {i a b c : ℕ} :
    (T^i*A^a*B^b*D^c).support ⊆
      {Finsupp.single none i + Finsupp.single (some 0) a +
        Finsupp.single (some 1) b + Finsupp.single (some 2) c} := by
  simp only [T,A,B,D,X_pow_eq_monomial,monomial_mul_monomial]
  exact support_monomial_subset

private theorem atom_cases {i a b c : ℕ} {e : Exp}
    (h : e ∈ (T^i*A^a*B^b*D^c).support) :
    e none=i ∧ e (some 0)=a ∧ e (some 1)=b ∧ e (some 2)=c := by
  rw [Finset.mem_singleton.mp (atoms h)]
  simp [Finsupp.single_apply]

private theorem atomInside {a b c : ℕ} :
    Inside (a+b+c) (b+c) (b+2*c) i (T^i*A^a*B^b*D^c) := by
  intro e he
  obtain ⟨ha,hb,hc,hd⟩ := atom_cases he
  simp [ha,hb,hc,hd]
private theorem tInside (i : ℕ) : Inside 0 0 0 i (T^i) := by
  simpa using (atomInside (a:=0) (b:=0) (c:=0) (i:=i))

theorem tDeep (i : ℕ) : Deep i (T^i) := by
  intro e he
  have he' : e ∈ (T^i*A^0*B^0*D^0).support := by simpa using he
  rw [(atom_cases he').1]
  omega

private theorem aIn : Inside 1 0 0 0 A := by
  simpa using (atomInside (a:=1) (b:=0) (c:=0) (i:=0))
private theorem bIn : Inside 1 1 1 0 B := by
  simpa using (atomInside (a:=0) (b:=1) (c:=0) (i:=0))
private theorem dIn : Inside 1 1 2 0 D := by
  simpa using (atomInside (a:=0) (b:=0) (c:=1) (i:=0))

private theorem aDeep : Deep 3 A := by
  intro e he
  rw [A,support_X,Finset.mem_singleton] at he
  subst e
  simp [Finsupp.single_apply]
private theorem bDeep : Deep 0 B := by intro _ _; omega
private theorem dDeep : Deep 0 D := by intro _ _; omega
private theorem t1 : Deep 1 T := by simpa using tDeep 1
private theorem tIn : Inside 0 0 0 1 T := by simpa using tInside 1

theorem Deep.le (f : Deep r F) (h : r' ≤ r) : Deep r' F :=
  fun e he => h.trans (f e he)
theorem Inside.le (f : Inside q k j i F) (hq : q ≤ q') (hk : k ≤ k') (hj : j ≤ j') :
    Inside q' k' j' i F := by intro e he; have := f e he; omega
theorem Deep.add (f : Deep r F) (g : Deep r G) : Deep r (F+G) :=
  fun e he => (Finset.mem_union.mp (support_add he)).elim (f e) (g e)
theorem Deep.sub (f : Deep r F) (g : Deep r G) : Deep r (F-G) :=
  fun e he => (Finset.mem_union.mp (support_sub _ F G he)).elim (f e) (g e)
theorem Inside.sub (f : Inside q k j i F) (g : Inside q k j i G) :
    Inside q k j i (F-G) :=
  fun e he => (Finset.mem_union.mp (support_sub _ F G he)).elim (f e) (g e)
theorem Inside.neg (f : Inside q k j i F) : Inside q k j i (-F) := by
  simpa using (show Inside q k j i 0 by simp [Inside]).sub f

theorem plainA : Pivot 1 0 0 1 A := by
  refine ⟨aIn,A,by simp [Inside],?_⟩
  rw [shA]
  exact ((aDeep.le (by decide : 1 ≤ 3)).add (t1.mul bDeep)).sub
    (((tDeep 2).mul dDeep).le (by decide))
theorem plainB : Pivot 1 1 1 0 B := by
  exact ⟨bIn,B,by simp [Inside],by rw [shB]; exact bDeep⟩
theorem plainD : Pivot 1 1 2 0 D := by
  exact ⟨dIn,D,by simp [Inside],by rw [shD]; exact dDeep⟩

theorem first : Pivot 1 1 1 2 A := by
  refine ⟨aIn.le le_rfl (by decide) (by decide),A-T*B,?_,?_⟩
  · rw [show A-T*B-A= -(T*B) by ring]
    exact (tIn.mul bIn).neg
  · rw [map_sub,shA,map_mul,shT,shB,show A+T*B-T^2*D-T*B=A-T^2*D by ring]
    exact (aDeep.le (by decide : 2 ≤ 3)).sub ((tDeep 2).mul dDeep)

theorem second : Pivot 1 1 2 3 A := by
  refine ⟨aIn.le le_rfl (by decide) (by decide),A-T*B+T^2*D,?_,?_⟩
  · rw [show A-T*B+T^2*D-A=T^2*D-T*B by ring]
    exact (((tInside 2).mul dIn).relax (by decide : 1 ≤ 2+0)).sub
      ((tIn.mul bIn).le (by decide) (by decide) (by decide))
  · simp only [map_add,map_sub,map_mul,map_pow,shA,shT,shB,shD]
    rw [show A+T*B-T^2*D-T*B+T^2*D=A by ring]
    exact aDeep

theorem third : Pivot 2 2 2 3 (A*B) := by
  refine ⟨(aIn.mul bIn).le le_rfl (by decide) (by decide),A*B-T*B^2+T*A*D,?_,?_⟩
  · rw [show A*B-T*B^2+T*A*D-A*B=T*A*D-T*(B*B) by ring]
    exact ((tIn.mul aIn).mul dIn |>.le (by decide) (by decide) (by decide)).sub
      (tIn.mul (bIn.mul bIn))
  · simp only [map_add,map_sub,map_mul,map_pow,shA,shT,shB,shD]
    rw [show (A+T*B-T^2*D)*B-T*B^2+T*(A+T*B-T^2*D)*D=A*B+T*A*D-T^3*(D*D) by ring]
    exact ((aDeep.mul bDeep).add (((t1.mul aDeep).mul dDeep).le (by decide))).sub
      ((tDeep 3).mul (dDeep.mul dDeep))


theorem assemble {a b c K J : ℕ} (hb : b+c ≤ K) (ha : K ≤ a+b+c)
    (hj : b+2*c ≤ J) :
    Pivot (a+b+c) K J (a+min (2*(K-(b+c))) (min (2*(J-b-2*c)) (J-2*c)))
      (A^a*B^b*D^c) := by
  let n := min (K-(b+c)) (J-b-2*c)
  let u := min n b
  let v := min (n-u) (J-b-2*c-n)
  let w := n-u-v
  have hn : n ≤ a := by unfold n; omega
  have hu : u ≤ b := by unfold u; omega
  have hcost : v + n ≤ J-b-2*c := by unfold v n; omega
  have hsum : w+v+u=n := by unfold w v u; omega
  have hgain : w+2*v+2*u = min (2*(K-(b+c))) (min (2*(J-b-2*c)) (J-2*c)) := by
    unfold w v u n
    omega
  have hp := (((((first.pow w).mul (second.pow v)).mul (third.pow u)).mul
    (plainA.pow (a-n))).mul (plainB.pow (b-u))).mul (plainD.pow c)
  rw [show A^w*A^v*(A*B)^u*A^(a-n)*B^(b-u)*D^c = A^a*B^b*D^c by
     rw [mul_pow, show A^w*A^v*(A^u*B^u)*A^(a-n)*B^(b-u)*D^c =
       A^(w+v+u+(a-n))*B^(u+(b-u))*D^c by simp only [pow_add]; ring]
     rw [hsum,Nat.add_sub_of_le hn,Nat.add_sub_of_le hu]] at hp
  simp only [one_mul, zero_mul] at hp
  obtain ⟨h₁,P,h₂,h₃⟩ := hp
  have h₄ : n ≤ K-(b+c) := min_le_left .. 
  exact ⟨h₁.le (by omega) (by omega) (by omega),P,
    h₂.le (by omega) (by omega) (by omega), h₃.le (by omega)⟩

theorem vanish {i a b c K J : ℕ} (hb : b+c ≤ K) (ha : K ≤ a+b+c)
    (hj : b+2*c ≤ J)
    (hs : 5000 ≤ i+a+min (2*(K-(b+c))) (min (2*(J-b-2*c)) (J-2*c))) :
    ∃ P, Inside (a+b+c) K J (i+1) P ∧
      origin (T^i*A^a*B^b*D^c) = -origin P := by
  obtain ⟨_,P,hp,hd⟩ := assemble hb ha hj
  refine ⟨T^i*(P-A^a*B^b*D^c), by simpa using (tInside i).mul hp, ?_⟩
  have hzero : origin (T^i*P) = 0 := by
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    change shear (T^i*P) ∈ restrictWeightedOrder contactWeight 5000
    rw [map_mul, map_pow, shT]
    intro e he
    have hdeep := (tDeep i).mul hd e he
    change 5000 ≤ e.weight contactWeight
    rw [show e.weight contactWeight = e none + 3*e (some 0) by
        simpa using contactWeight_eq e.some (e none)]
    omega
  rw [mul_sub,map_sub,hzero,zero_sub,neg_neg]
  ring_nf

end Pivot
end
end Koala6971.TrimBank.Window2421
